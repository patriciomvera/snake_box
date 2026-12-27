import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2474796 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 125354526933016) (lf 1400995) (lf 1400995)) (lf 106115557138605) (lf 14564384981)) (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 16913006716) (lf 97318121824393) (lf 97318121824393)) (lf 55530236715075) (lf 14832803997)) (node (node (lf 7822230220957683957892) (lf 3228003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702699) (lf 114912455614601) (lf 130307766132933)) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 16040730831) (lf 7315742765))) (node (node (node (lf 873787397950718084) (lf 2089087) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 16711885001)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 14967070935)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 12175256455500821782594) (lf 60480052314150)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 941365585509941392) (lf 130307900350637))) (node (node (node (lf 1237127) (lf 2089153) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 139650057355316) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 423388398255423514)) (node (node (lf 369309464572100627) (lf 3309885) (lf 369309464572100627) (lf 369309464572100627)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 252219172996677640) (lf 13422862408) (lf 252219172996677640) (lf 252219172996677640)) (lf 1482805) (lf 5167996997) (lf 128108608430249)) (node (node (lf 12819112095) (lf 12483436602) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 50583239802900) (lf 8523735143))) (node (node (node (lf 368645) (lf 3227913) (lf 368645) (lf 368645)) (node (lf 8486322021408760414342) (lf 117660227125306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953460897) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (lf 15906250925) (lf 8486466157489772093574) (lf 6778806339)) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 12953329821) (lf 15704662122) (lf 12953329821) (lf 12953329821)) (lf 33539064504365) (lf 52232641470487) (lf 140203773485231)))) (node (node (node (node (lf 548883) (lf 16712016057) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 138548666662936) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 14564384969)) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 119860189937736) (lf 128104447402121) (lf 128104447402121)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 2214830101) (lf 13422878792) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 14966972615) (lf 68726792478797))) (node (node (node (lf 303109) (lf 8523595838) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 9150562459341049888920)) (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (node (lf 10994736881380318609451) (lf 125358687682646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7822338331541218279556) (lf 14967038159)) (node (node (lf 118209782210711) (lf 10201636888) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912544912) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 1302559) (lf 16912539772) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 5704933395) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 2040001) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 116560447045686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 122060556427466)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 113812943986883) (lf 14967054497)) (node (node (lf 119307280490633) (lf 14362386518) (lf 119307280490633) (lf 119307280490633)) (lf 33538661720085) (lf 6241787981) (lf 136904835670185)) (node (node (lf 12819095703) (lf 13422960712) (lf 12819095703) (lf 12819095703)) (lf 34088820228122) (lf 121510599237829) (lf 8523735087))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 128655343566906) (lf 22542605918217) (lf 22542605918217)) (lf 5033730115) (lf 12839492372788570325020)) (node (node (lf 86321931657363) (lf 3211601) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 40136939708425) (lf 6913024035)) (node (node (lf 102815008792731) (lf 1187847) (lf 102815008792731) (lf 102815008792731)) (lf 34088619008038) (lf 5436465223) (lf 131407546245291)) (node (node (lf 2617548835) (lf 16912621692) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 51682885648406) (lf 1144045712696983726)))) (node (node (node (node (lf 1335429) (lf 8389492828) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 119311441666201)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 128107668906121) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 14362402902) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 1712209) (lf 7315693613))) (node (node (node (lf 1351813) (lf 17114718399) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 52233044189211)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172896167501956) (lf 17114587295)) (node (node (lf 7896026205551489900678) (lf 12080685108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482915) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 2080595991) (lf 10201735192) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 6107586627) (lf 1135037413930401964))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 126456051843126) (lf 127004935774371) (lf 127004935774371)) (lf 12953575609) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 139653412798566) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 1810641)) (node (node (lf 7969822186296669536392) (lf 15301910628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32988905898004) (lf 7315628109) (lf 1117020816129196200)) (node (node (lf 1318945) (lf 14362484822) (lf 1318945) (lf 1318945)) (lf 12685107355) (lf 120960776315076) (lf 69826438324303))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 31338833158153) (lf 13423345736) (lf 31338833158153) (lf 31338833158153)) (lf 6644359235) (lf 14832853149)) (node (node (lf 117110136283283) (lf 3277149) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 360328107062231048) (lf 1876069)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 34088551759894) (lf 7449731147) (lf 130857723322538)) (node (node (lf 6644097059) (lf 98966247473176) (lf 6644097059) (lf 6644097059)) (lf 11658900734477227884572) (lf 119311441649815) (lf 7449976881)))) (node (node (node (node (lf 1597575) (lf 16980484317) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148511) (lf 14564368537)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 119860995244116) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 87421443301523) (lf 1105925) (lf 87421443301523) (lf 87421443301523)) (lf 3288719405) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 12684861595) (lf 15301927012) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 114912858317001) (lf 68726792429613))) (node (node (node (lf 188423) (lf 2089213) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 52232909905947)) (node (node (lf 5570207763) (lf 3309881) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 31337759301653) (lf 12483338298) (lf 31337759301653) (lf 31337759301653)) (lf 1499283) (lf 1053955576194228418) (lf 128108608659657)) (node (node (lf 6375596055) (lf 12080783412) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 51132995624981) (lf 7449960551))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 139650191573046) (lf 127005338427555) (lf 127005338427555)) (lf 12953559217) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 138555109113976) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 1712289)) (node (node (lf 32437539397651) (lf 15704563818) (lf 32437539397651) (lf 32437539397651)) (lf 12685058197) (lf 15906480331) (lf 61030076801099)) (node (node (lf 10805829785) (lf 15302008932) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 120960574849172) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 252227970163572744) (lf 15302393956) (lf 252227970163572744) (lf 252227970163572744)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3277151) (lf 117110136348821) (lf 117110136348821)) (lf 7449468971) (lf 43985364615176) (lf 59380406698052)) (node (node (lf 120409073868947) (lf 12080701492) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 4058707078566841499718) (lf 1941613)) (node (node (lf 11476967587) (lf 109961363914776) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 122060287959190) (lf 7382859824))))) (node (node (node (node (node (lf 548869) (lf 802898) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 119311441764553)) (node (node (lf 253959) (lf 3211543) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 17047224446) (lf 128104984289447) (lf 128104984289447)) (lf 46734412128323) (lf 16980353229)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 1946378261) (lf 1572871) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 13893198023) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 136350717116456) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 14564270233)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 125907840344261) (lf 14967070927)) (node (node (lf 118209782161559) (lf 1089553) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 14832345237) (lf 16643981319) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 5839167571) (lf 139104127639757))) (node (node (node (lf 1368199) (lf 2072825) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 102266795671606) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 10134659219) (lf 3162431) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 128658162139236) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 1827037)) (node (node (lf 88520954929301) (lf 14227767301) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 6241755211) (lf 136904835899593)) (node (node (lf 10671579287) (lf 1572881) (lf 10671579287) (lf 10671579287)) (lf 34088887476266) (lf 46734747664404) (lf 7449927759))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 119859250413626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 12839352759550854397980)) (node (node (lf 83417800140907063963435012) (lf 3293515) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992677) (lf 8486466157489704943750) (lf 6778806307)) (node (node (lf 50031738707987) (lf 17046683653) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930791) (lf 15906611405) (lf 486447590205374506)) (node (node (lf 12953329817) (lf 16643981329) (lf 12953329817) (lf 12953329817)) (lf 33539064504349) (lf 47834326425623) (lf 140203773452495)))) (node (node (node (node (lf 548899) (lf 136904768684216) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 139648178307096) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 16711885015)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 125357748158536) (lf 97318121808009) (lf 97318121808009)) (lf 55530505183301) (lf 9298154428528259072156)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 4093911069) (lf 14227767303) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 16040714439) (lf 68726792478765))) (node (node (node (lf 565253) (lf 69826371108926) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 1794139)) (node (node (lf 1187977) (lf 3244331) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 126458199326806) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 17114587351)) (node (node (lf 6715326495144419672198) (lf 11274616837) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912512144) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 2214846487) (lf 17046683655) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 6107619411) (lf 1135037413930598604))) (node (node (node (lf 79790579942186610048679940) (lf 139654890193088) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588483047582) (lf 122060556427418)) (node (node (lf 1237139) (lf 3309887) (lf 1237139) (lf 1237139)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 118210990497987) (lf 1827025)) (node (node (lf 6789122479188201341064) (lf 14630469637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32989107363876) (lf 7315529805) (lf 1117020816129425608)) (node (node (lf 14966579351) (lf 14227767313) (lf 14966579351) (lf 14966579351)) (lf 12819341499) (lf 121510599237781) (lf 69826438324327))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 14832853205)) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 44535120453641) (lf 7181459523)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 34088619008022) (lf 6376005711) (lf 130307900137643)) (node (node (lf 2885984291) (lf 17046683665) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 47834259308566) (lf 1144045712696787118)))) (node (node (node (node (lf 1597573) (lf 8389492796) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 12886278184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 136903762043033)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 128104984289417) (lf 138551887888456) (lf 128104984289417) (lf 128104984289417)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040583343) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 6241624093) (lf 14630469639) (lf 6241624093) (lf 6241624093)) (lf 11511025036863824265240) (lf 5436465225) (lf 8389501005))) (node (node (node (lf 1613957) (lf 17114587327) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 51133398278219)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 139652339056726) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 122610245099727)) (node (node (lf 7896026205551422750854) (lf 12214255621) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482899) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 4228112411) (lf 11274616849) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 6107586579) (lf 9298226494919463764140))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 128655075131446) (lf 100617059377319) (lf 100617059377319)) (lf 12953575601) (lf 1810525)) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 127008023060679) (lf 1810593)) (node (node (lf 7969822190145161576584) (lf 15435874309) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 1297054836638056464) (lf 14630469649) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 103916399583387) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 252227970163589156) (lf 14228652116) (lf 252227970163589156) (lf 252227970163589156)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3342685) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 360328107062231048) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 12416639127) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 100065759117336) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 122609976533143) (lf 7449747505)))) (node (node (node (node (lf 1335443) (lf 16980484285) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 136903762026697)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 125358553464916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 100615582834835) (lf 1089543) (lf 100615582834835) (lf 100615582834835)) (lf 3288719401) (lf 8560262142083443753096) (lf 60480052543558)) (node (node (lf 14832345243) (lf 15435874311) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 14027448525) (lf 110016824868412175078228012))) (node (node (node (lf 319495) (lf 17114833089) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 128654940913716) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 423388948615282762)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 252219172996694036) (lf 1572869) (lf 252219172996694036) (lf 252219172996694036)) (lf 1532067) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 6375858207) (lf 12214255633) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594008) (lf 46734814781461) (lf 8523735147))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 12886425658) (lf 127005875298467) (lf 127005875298467)) (lf 12953559201) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 16643981317) (lf 50031738724379) (lf 50031738724379)) (lf 12148056213) (lf 14027432133) (lf 61030076801067)) (node (node (lf 12953329823) (lf 15435874321) (lf 12953329823) (lf 12953329823)) (lf 12550758555) (lf 990910679573102740) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 15436611686) (lf 97318121824421) (lf 97318121824421)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 114912455614661) (lf 59380406698020)) (node (node (lf 837756402579759250) (lf 12214255623) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 14027448523) (lf 7315742821)) (node (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (lf 139100906021045) (lf 118761685827734) (lf 60480387940400))))) (node (node (node (node (node (lf 286727) (lf 2039929) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 128653061865496) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 136903762043093)) (node (node (lf 385055) (lf 3227927) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 116561655005256) (lf 101716168335497) (lf 101716168335497)) (lf 55530505150531) (lf 16980353181)) (node (node (lf 30238247673875) (lf 3342691) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 128106595147913) (lf 128108474179749)) (node (node (lf 4093878299) (lf 1572999) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 14966972619) (lf 59930565189709))) (node (node (node (lf 73733) (lf 8523726942) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 11732412989545260630046) (lf 16711884953)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377215173) (lf 17114587355)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783081) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 14832607389) (lf 16644104312) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 6107603027) (lf 139104127639725))) (node (node (node (lf 1630343) (lf 16980582593) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 12886392886) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 10403094675) (lf 3211583) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 136354743648356) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 14967087265)) (node (node (lf 101715094462613) (lf 14228168788) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286613) (lf 7315497035) (lf 136904835899561)) (node (node (lf 12819095707) (lf 1573009) (lf 12819095707) (lf 12819095707)) (lf 34088887476250) (lf 414377900465750036) (lf 7449927727))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 12839492372788973043740)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218149) (lf 1646665) (lf 7181492323)) (node (node (lf 10404224882845128286226) (lf 17046741118) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930775) (lf 8707854109071898132676) (lf 495454789460115498)) (node (node (lf 7084274890716363292816) (lf 16644186232) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860085) (lf 52232641372183) (lf 140203773452463)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 14564384921)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 55531042054213) (lf 1826911)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (lf 16040452267) (lf 128106595131529) (lf 127558718357668)) (node (node (lf 6241394717) (lf 14228185172) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 16040845519) (lf 8389501029))) (node (node (node (lf 1122437) (lf 69826371108926) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 12886376500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 52233044189267)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 128657222615126) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 14967038111)) (node (node (lf 7895918115861830975622) (lf 11275378728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499317) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 4228128799) (lf 17046757502) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 5839151171) (lf 1135037413930598572))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 119858981978166) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 999920078253801626)) (node (node (lf 1269907) (lf 3350935) (lf 1269907) (lf 1269907)) (node (lf 7315267629) (lf 136354877866086) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 1826977)) (node (node (lf 7969714099905612644488) (lf 14630821978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32989107363860) (lf 6241755205) (lf 1117020816129425576)) (node (node (lf 14966841503) (lf 14228267092) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 119311307415701) (lf 61030076833871))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 138550948364346) (lf 31339370061861) (lf 31339370061861)) (lf 6644342851) (lf 14832853197)) (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 44535120437257) (lf 7181459491)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 30790016876566) (lf 7449747535) (lf 131407411765419)) (node (node (lf 6644080675) (lf 17046839422) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 51682885550102) (lf 1144045712428351662)))) (node (node (node (node (lf 1204359) (lf 8389361724) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 14564368585)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 139651399532616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 61029808365639)) (node (node (lf 10805813403) (lf 14630838362) (lf 10805813403) (lf 10805813403)) (lf 106115288719541) (lf 5436448841) (lf 8389500973))) (node (node (node (lf 1105927) (lf 140203773386943) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 119858847760436) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117047) (lf 51133398278171)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 1253401) (lf 12214902838) (lf 1253401) (lf 1253401)) (lf 1532087) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 6375596059) (lf 11275477032) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 1744981) (lf 1135037413527748780))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 12953575585) (lf 51133398294605)) (node (node (lf 29139004465171) (lf 3342661) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 1777873)) (node (node (lf 7969822190145161560200) (lf 15436128358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622741) (lf 13758980293) (lf 1925227)) (node (node (lf 106113677910173) (lf 14630920282) (lf 106113677910173) (lf 106113677910173)) (lf 12819325099) (lf 120960776315028) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 252224121671548936) (lf 14362869846) (lf 252224121671548936) (lf 252224121671548936)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3162463) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 40136872591368) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 12819292311) (lf 7449731143) (lf 129758144315562)) (node (node (lf 441375855776923683) (lf 102264782405656) (lf 441375855776923683) (lf 441375855776923683)) (lf 106115557187757) (lf 122060287959238) (lf 7315529777)))) (node (node (node (node (lf 1597587) (lf 16980353213) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 126458065109076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 118207768879251) (lf 1106053) (lf 118207768879251) (lf 118207768879251)) (lf 3288703017) (lf 1663051) (lf 60480052543526)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 14027448521) (lf 139104127639781))) (node (node (node (lf 581639) (lf 2089209) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 423388948615282714)) (node (node (lf 5570224147) (lf 3195197) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 138553095848026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 252215324504653832) (lf 1572997) (lf 252215324504653832) (lf 252215324504653832)) (lf 1532051) (lf 1679437) (lf 136904835915977)) (node (node (lf 10805829787) (lf 12215001142) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 51132995510293) (lf 7449960527))) (node (node (node (lf 630801) (lf 3178761) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 109963645616186) (lf 127005875364007) (lf 127005875364007)) (lf 12953526449) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 6913040483)) (node (node (lf 32437673615379) (lf 16644087928) (lf 32437673615379) (lf 32437673615379)) (lf 103915996881045) (lf 15906513101) (lf 495455339820105802)) (node (node (lf 106113677893785) (lf 15436226662) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 1761367) (lf 131407411994799))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 15705047146) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 14832804045)) (node (node (lf 7822122132367603810436) (lf 3342687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468967) (lf 128106595147973) (lf 55531914428452)) (node (node (lf 981871590655615122) (lf 12214919222) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 14027448519) (lf 8389501035)) (node (node (lf 11476983971) (lf 117657945423896) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 999917878962077846) (lf 7382630448))))) (node (node (node (node (node (lf 286739) (lf 16712016089) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 119311441764505)) (node (node (lf 647199) (lf 3277079) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 117661166649416) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 47830433718291) (lf 3309933) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 6241361947) (lf 13422362631) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 16040714443) (lf 59930565189677))) (node (node (node (lf 172037) (lf 8523726910) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070832476190) (lf 136903761928345)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 14967070879)) (node (node (lf 118209782145171) (lf 10200743941) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 8117414157133615939732) (lf 16912449543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 5704933443) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 2072769) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 109963377180726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 1220755) (lf 3244351) (lf 1220755) (lf 1220755)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 98531217821735768159698950) (lf 1827033)) (node (node (lf 88520954912905) (lf 14362001413) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 5436448837) (lf 128108474212521)) (node (node (lf 14966579355) (lf 13422362641) (lf 14966579355) (lf 14966579355)) (lf 32989308600346) (lf 50583239688212) (lf 8523735119))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 126456320278586) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 12839492372788972978204)) (node (node (lf 83418980840616371454885892) (lf 3178833) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15906349229) (lf 44535120453701) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 139271) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 1695823) (lf 131407546245323)) (node (node (lf 1335331) (lf 16912449553) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 51682885648454) (lf 1144045712696983758)))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 100066832859176) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697964) (lf 136903762043081)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 128656283091016) (lf 128105521160357) (lf 128105521160357)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3342703) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 128107132035209) (lf 129757741613220)) (node (node (lf 4093878293) (lf 14362001415) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 8781650092566125297862) (lf 7315693645))) (node (node (node (lf 1220741) (lf 17114718431) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 109963242962996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 52233044189259)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 17114587343)) (node (node (lf 7896026202252887867526) (lf 12080021509) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1532085) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 10200743953) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 5839151123) (lf 1067481769849749676))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 12953575613) (lf 120960977551514)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 138553901154406) (lf 4094009381) (lf 4094009381)) (lf 118211393167559) (lf 1810649)) (node (node (lf 7969822190145161576596) (lf 15301640197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30789882642452) (lf 7315497029) (lf 1049465172316979368)) (node (node (lf 8191210140627843104918) (lf 14362001425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107371) (lf 121510330671253) (lf 61030076833839))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 139650460008506) (lf 26940786647049) (lf 26940786647049)) (lf 5033746499) (lf 16980353243)) (node (node (lf 117108525670547) (lf 3195229) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 43985364631620) (lf 106993846205060452603936802)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 6375989323) (lf 130857723322570)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 122610110881991) (lf 7449976913)))) (node (node (node (node (lf 1335431) (lf 68726725247036) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 116559507521576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 34638576148527) (lf 16711885013)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 117661971955796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 84023517546408279781031942) (lf 57349) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1450033) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 10537361557) (lf 15301640199) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 12396576851988690042896) (lf 68726792429645))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 125356405981236) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 52232909905995)) (node (node (lf 1812111379) (lf 3326257) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 1499299) (lf 981897982156300482) (lf 136904835916005)) (node (node (lf 4228112407) (lf 12080021521) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 12953559225) (lf 68725718605909)) (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 1777825)) (node (node (lf 1269787) (lf 15704342533) (lf 1269787) (lf 1269787)) (lf 12685058213) (lf 14832738507) (lf 59930565173291)) (node (node (lf 106113677910169) (lf 15301640209) (lf 106113677910169) (lf 106113677910169)) (lf 12819325083) (lf 118761551593620) (lf 110621361574202983892762670))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 252227970163589128) (lf 14631305306) (lf 252227970163589128) (lf 252227970163589128)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (lf 4228243499) (lf 43985364631560) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 12080021511) (lf 120409073901723) (lf 120409073901723)) (lf 12282290327) (lf 7449862223) (lf 130857655943338)) (node (node (lf 11208532131) (lf 12886147096) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 999917878962077846) (lf 7382859856)))) (node (node (node (node (lf 1597603) (lf 139104060407996) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 128657088397396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 12913288357382577569822)) (node (node (lf 100615985504407) (lf 139269) (lf 100615985504407) (lf 100615985504407)) (lf 11215841098488869093392) (lf 50033081278531) (lf 56631426072614)) (node (node (lf 14832378013) (lf 15704342535) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 14027432137) (lf 130307900350669))) (node (node (node (lf 1122439) (lf 17114800321) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 138550545711156) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 414381199000682522)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 139652607492186) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 252219172996694024) (lf 13422362629) (lf 252219172996694024) (lf 252219172996694024)) (lf 837769598329962642) (lf 5436448843) (lf 136904835915945)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 50583239802948) (lf 7449960495))) (node (node (node (lf 237573) (lf 3211529) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 116560715481146) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953526433) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (lf 12685025453) (lf 8486430125394151096454) (lf 7181475939)) (node (node (lf 50029859659795) (lf 16912449541) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 14832738501) (lf 495455339820105770)) (node (node (lf 10805813401) (lf 15704342545) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 52232641470535) (lf 140203773485263))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 16644571256) (lf 128104447402149) (lf 128104447402149)) (lf 46734143692867) (lf 16980353237)) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449600047) (lf 128107132035271) (lf 59380406452260)) (node (node (lf 981886983952621714) (lf 12482723847) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 14966989007) (lf 7315742797)) (node (node (lf 1368227) (lf 119856968712216) (lf 1368227) (lf 1368227)) (lf 139100906021021) (lf 122060220711062) (lf 7248412720))))))
set_option maxRecDepth 524288 in
private def p2474796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf41c48bf29863096c39a4c2f908e2712616c6df0df530ae29c865098531f2c38d4c27897a1c7a612c7cb0e39308e24586f89843120425a84f4983f16b44274c1d8d1a192260dc77b17d930663bc881e982f1e0c4094c15847e1c7a609c5a70b522c22608c331066600823c2c6df0f0a123c37c4c0f84de0502606c06b124a0d7c19980fc981725a449080a101a603745844c098dbe301e3bd86f890a324544284c05875e2712589cb130115300e2d18c01821a17aa5ffc10d06d92ff63b2875f0a8a14825fdc0db06992e1606f8b8497f31a343254bf790c601a25fac77d10212fce14e825713792fc62d18bef81be17025f6c48d0df12c3642089c495e72bcc432484f909e2c325f5c4bd0bcd2fa606f834c97cf196c32e806891bf244c46f441188ee1554257440f882201d42074be5819604aa5f1c25705391016203840497c315742ad870897bf157c2544bdd8abe12ba5edc38b17b301240a046798cf619e25ebc4d508f52f4e1d781e302a52f46268872a977f03dc30c814e96c712643864aed864e0a7a49fc24d05351b163068152833f1b145d38bbf033e250c02f892702062e1c4a3893f0c1a17ea49fc19f12862e1c4a3893f00be249c576892f020618445e885fa95db067c4a18aed16a72e1c4a34aed80be249c306810316a617ec49fc93f09662bb25a9c6c506fa017c493810300a2054c0a880eb0bf6017c49380510d8a0df449089190046133c2658021043624ec23081d7052a093404f419f8d8a2e9c5df805f124e18640cf4aed8056009427a419f974e2f4c4a386c506fa040c4908919033e24bc1c1893b12662bb449f8b5312a6095c1bd8415086210d42198b6312c6027c26b873517ab1edc4134aed8d8a2e9c0cf892f070624cc49d837d00be249c081891900a2054c0eb845506f62d8c5768497099214542bd847a833f0df402f89270206248401180f7033e053a5e9c6c506fa017c49381030c0e17e45e9892f01ee1b340a74bd38206017c49386070bf612cc015802517a213d449f4bd18d8a2e9c1c1893309962d8a5dfc92b070e0e345df46c58d8a2f1a5e7c7790e112f36119873497971b340a94b9d89661cd2362c6c500be249c5ce8b870c32250a5a9c02b004a2d4a5cec05f124e18344a346c59796017c49381031242246401186c5170e250c07b8151029e2e7402b819f8bae1754329855f033e01ec111835f07be102440a895e973b2f2c02f89270d8a2e1c4a180f71232008c19983310bae125c01046c58206251c3628b9d12851b1602f8927020603dc0a785d50d8a17e25e5c05f124e0e9c49d4bc584661cb25cfc613101513c6278895280bf2e8c4ad805f021a24cc5e2838f173d2f260458425119321d448588c8978b017c0868bc512652f1e5af892e917b245445e4bc58052009c196834f125d2f0e3728bc1897a1c6a02fcba312b6017c1c78b5e80bf017c5dfc933173f0cb44974b7b8ad62e7a47ac91311e9017e4a3893b00be2dea5d0c32508c513c65b4894e80bf00940138ba312b60e240a081090206017c48f802b122e074c448884f10de2e8441388250842022c5bb85730ad618242784ba1923e245c5d0487991fa216e045885b10f12ef61f283c4977711d426f4bb98fa620925dbc39910152ed6252870897671f045d8c6dd0e352ebe36e871e975b1b743e0871c9757095c39644f189e224fa5d4c4d30e552e9e5d1895a974b0c3c04f4ba3909224ea5d0c7c70f92022a5cfc56d10492e765a6894b17371a842fc4b9989421742444c91311112e5e3a48b6e972b20a42bb88269727194c3254b918d7a027a5c7c08b02ce21c4445c91511152e363c68b3e9717179c2ba882497131f1c412435d86ba1c3a5c3c02b004e2e162d185c2970714cc3284b81893617425bfc7a900f52df6346882496f721044b14b4d8056009c5a64b798d1a20a25bbc68d0bf12dd630086ab0bf12dce35b85fe96e319ac3254405880a01ea5b7c3ab10152db63e0882696d31b745b44b6b8f1a253a5b4c02b00521bf25b3c6b50bfd2d9625d871a96c724640118b6186720cdc01048a39222228a5afc029004e0d3a5aec4d316952d6e252851a96b313042f385770e352d5e269873096ab21cc46dc91111b52d4e25e84f496a316ac34784c10bcd2d3e259871a969b16942e14b4b8c0617ea5a4c7390e612d1e045886f109e22440e94b4587ca0d2a5a1c6e70b5a200a5a0c48d0df92cfe36e86fa967b1e4c3ca8068967716944014b398c0a17e259bc8df1226233a59ac70d0e1615842544b2d8b162cb2599c2b70eed2cc636f877b0ebd2cbe36f87830eb92cb6189809e96570f443254b298222043c57b4b2786962c96101870e9647110435f88369643033c1a74b1f82f2192a58ec10d06d52c6e11f83688cf319e403d4b1987fe2c1258bc33b067a008258ac7710eee0b9c2ac807a962721c4588c06910a7214c4324b0f8f721c72586c84d00192c2e29a877496130034034884d1226218a583c86f1226239a582c7a50f4601ea581c53316031ae43244aff8836209a57ec4d30be92bee2648af98a5e11ea57bc243048a2bd6006808b10a224544384af390a62bc6438808a95df11dc3b74aed84a6027c05580ad13622bae1cf815295d3048c2fd4ae784ae1cc2572c2270e192b8e5228ae1870628b256fc02f018a065c0bd808d00f5) (q (ReplayFast.packedGroup 6 0x340c5514d0f866a2924626874915421d0454e846303a234944208d0f15493496023805113f604341c4813e82630cd45248131065e28c43a38103189a17744c6833d025e01446924131931a31342ee8335067a0cbc518812f00a22a6c0988103149234966968aa10c463492696c6271015347e3ec8836826331342ee8741153a04c41498d0f1a3e2a92687c7c1108e343c3c68aa29a3f0cd44c6883b067a2a8c099878d0396343c3db8836826304c4288c841154904c63a08a9d066a31342ee898d0f82211c5518d1f0f1a04c40e581bf18c6343c329850f0a221b6a68fc741153a0cd452489cb128601443118d2c989b0cd45248a971a3e2a742698741065e3134398872b14622a8411982550f6e0e0c5c8c98d139a0db408185ff17222df45524d418f6e1caa5c8c82f172134fe119836c9a631b342314d1f952e347c6984d2b87061f0469e8827084610846954d3d84861ba438e4d3b954a272c4c58825104e2dec2cb81bb08422c1a69cc59f0db534c64a2898d0c1234c2464c7c30f8a022c46484269a6f15643d84d358f962092583cb07011534ce4238aa297232c8c5c888369a632c5c697c4cb0bf534b63e086dd09ca0994687878f0f222eb45d98233048a12cc14a82030dfa11f423384910a2a234c2c889110ffa22cc18f4d238e92202a68fca971a46347a695c7c10ff21ff43ca8b7b011621c448a8d2990ca226459e821501b60d3a693c2030695348e3a38841154a0cd4524832f1462040c69389fb07020db41198d1d131a25143e08d1b08c60c5c3fc87791a45349e1978a310e8e1844028880b154234961c1836d04660a7414d846104062c840aa4d23962e348624c87089a3b0f7c22c8d1c9a3f2a6c68cc8411a322a5a68ec34b04060a5a68dc1bf17c9346655287c1176612cc4128d178c12345634685f49a27132c2fa4d0f8dba1bec3fc871d0406343a688c6b5106d343e18b8233052934363e087209a1701440f1862302a534263298bf49a0f2e4c5fa4cfb99f61c6a682c3df1025340e3c688129a031d246264cff8a6211ea67ec5ab153133ee40085ea99f31f0454e4cf789461c2267ac37d070628c4679c3f308c533c63bc87fe99df1de43b847ad8e4217941b647ab8f5601e43d648d79226235a676c6fb0dfe1b842484ceb88360f12674caff1489339e03b80750f5d33960e481cd1671338e25e85ec99c3108c66fc69b10513376344868700f51a0e341868500f5336e2b485e699b301dc03c840c99af1df43fb4b35966a00cc3864cd5891a2a22669c21d0e152e960218ba499a318142ea4ccf839217fa666c6dd0dbe2b2a665c91310dd332623b8538993f00bc01985d8992b327c64a490992262422663c08b022621d44858886998b1e0c4084c77816202ac25984bd18ed330e36e8c6e902f0f7c40b4cc1891a16fa65fc5e509ed324664889d0997b180c57e4cbb8cd61d6265cc6e50f96312265bc1030bfd32d6113829480d702340358cb3819a05ea658c0df0b8d2d86492896d16c132be1ce89c4995b02340358335067205ea648c6cf192132ae00e84d9025617fa653c6dd0f1a2fb2648c653193e32446538ca9865a26e2653c9e918d2326619a89c09923327c4f486c30ca632644ee85f509b23242652c48d0b8d3246492896d182232444dc4c11924a25b46084c999942327c4f486c30ca617d464484b3137a02bc05687c1102a1c8441383df047e10544da8c99138a328e1d7846299431b0c2fc4c9f8cde1d6262ccc5913b932762318c9b882a209a64cc08d12da2f923acc06b00de1d64617868a98db31b41a747598cfe1d6264bc20f069d31ce63985f8988f1edc62347598eb232564ec89e91927194c6314c85829a26c263cc2510e5931663e0871a8eb332243678c2f00d601bc34589e90eb21b0c05680af011e249404886531042321462c89dd18f2204440a89c50ef20f7c3f687c117ea209c4f084150ede118c29b801d08ee11e42eb85f7028a03ea63cc6530d8631e2646c04904e931e662c85f50bf2323423a8c78991b25b404884df094a31e62eb832d18f1316641089e90bea17e425984d31392324c4dc8c590e76212c64689b4992717d426c892512da32466348b171381316641080af0156212c64689b5074a3162646cc8d065a02b40558c790bae055423e89b1191f012427a4c8d872a0e9c63c89b10bae0124645c47d09e91d663ac8c89961a27b2643c9e5190b21244e2475993a230bc4f489d50ca631c434885ab0eb12d6e05880ab16b5320e113873b0e1932063bd8c2c98ff1cec3844c7d86ce1c82439c873011531ee25e85ea97e70e445f989b498f302344b680f701e204aa615c01d02f230aa63bc515139131d6329881098e7040c1b54c718ef22042637c78d0df131b610789b498d716ac61e4c6987ca2052633c3df1029319611f836c98c71e344084c618fda1dba62fc0f702a931763dc86e50e35316e1078b3e98b3089c14f4c578ede31563db882498a71f044124c518ef21be25aac4c316aa022a627c4d30e7a183c28c4c4d8c1e202a625c0df069d312611f871c988b048c1ce81528eb318ec40188250a3a1d643db8c44988f1eec622c76f13c1310e09181529883054c4d84c3f820617a261ec10d0bd130ee2d185be98731eec4124c3787be207a61ac5a30b8130ce034852111be218a5f9c0af0156) (ReplayFast.packedGroup 6 0x1a3469d8a970d222a646aac5330c9134ee4c685f50bfe18345f24d338a661f6c3b74d2b81d2069a693c64d1531346e299858e9a332a74098842f154a332e3e08c9a96871a3436d4b3d8842209a58bc05102a92bce1c18d3a90df089438548658f3e1dbc2aa870890c716ac54b48539996022a3d6c2d1069518b61f688148a230bfc17e836882630cd45248849154204c454282651396250c4c5862d06fa0ebc1d289fb146214443d68a97021a0dac1b68421084608cc4238aa310e2218c41288530d322bcc59e48638846108408689cb13161f043e38a9d0116349443a873b12162a6c44a878d03a634aa3d6c51102622a1431683af13f60cd452483a514620df413289cb1286262c4238aa30f5a209c210842310a61e544388b3d10c62194489891510de22c4045831f0b261ff2438c0db07da0d323d6c98d128a1edc3e08b43153a0a1c58b462d866a29244248aa104ca272c4a1898b10822a943168a970f5a211c5518ce1104e20942108699011621c44378915122621944578d57167a0cbc5188cf5870621ae1f68be710291eb619a8a4910922a840988a850c5a2a5c4208aa50f5a272c4a1898b139a25143db87c90f8e1eec54f8847154633840458871122a21944358317064e33d43bc878d167a1dbc54d8181065e01ec518855507060fb4693871099eb272c4a188130ffe20440c9859500d20fac69d486b93961f1c4c587c9066a29244248aa1026233840458871122a21944a1886b03c6118c67a83df07e6204c40a8a31167a2f9e0c8834c90d726344e6894513f6015408683891a7e0a72316cd330f5a21045528849168617745508335149204c45428265131a272c4a1898b1a321e541978a310706209c4128421084618b468d83170ffa164c045887110ea2454485886511f22cf434e83ed17ce2052316c68d0f1a2a6c3bc89cb128627344a283df07ee0fd440a886b069601ec32981ed0406200c388862d0aaa192454c4d198f5a21045528b43066a346418b87f89a3326346828d1a968726344e689450f6e1f0454e872b0e5a136c26c825504a2027c01086ad03b605cc09281ce8f5b1eb4699486b8f2a20541a5834d042a064444e886b1679214e40987f71a320fb41f5859510a52c56034886b91f621aa3d6c84910822a945508335149204c454282651396250c4c58b15152e33846aa8827104a108434c808b10de244c4578d570f1a2a6c197873b14622a741c184bd16861eb45948cfa9aaf204c3fc82cb063d355667089cb13161edc3e487c10f8e2a74045873b10e221d454d891512161e344778895102620441ef819303a634ac4fd81e308c60c5c14187ff0e6a165425986631aa31a446a4c5ab0bcd34ae0868389027e35242f685e909d2200437c4b1590822a9458a8d51062e11841498d2b0e762a6c3c687f89a5721245508335149204c413289cb1286262c4a28a9d0e961bc41978a311a5627ec3068155067a1ff441281010b221a346a9c1a30db535464248841154a2c545508335149209944c689cb1286346c1ef83f308b628c467a8813102a0d2c1a6878d0f2a064454d8b3d0e76219c54e89111a7a226c10a4b15866a26344a287b70f821eec54e8a9f162a346c1418b17962e1cd268dc4630d9a1b5c0f18d1b0bf1353e3be88129a770cbc5184d198ff2204c1f5831e9a2b11f42774b15939a25141fb83cf162932de25985f490a312cc4284b1789b22c5a5c8ccb706d9214668a88248e6721440064131866a292409883af13f60df427282651396262c68c8a9b0e8e2e44086836d06d60bec4208aa508461ccc4128699108e022c551886f1aa2244c3ca8793115e34ec18f87fc8e6708cc3db87329a53194c3244b9182620ec41d789fb066a29241d28a3106fa346454d8747152e353c1328b91153a21042728847154a2a8469e89cb1286262c5518d2b104e0bc46a887951a520c7c48a88b09aa32a8c3fb8d5110212e463a384d30e6208cc12a8b909a531e546944d4f9082353c5524d1982620df419a8a49075e27ec2728d191aaa04341b6836b1aae21046a94d59863e214e03488531161355e119810d0f6e21045528733904617b425987190e65234e48888d29aab2a5c68c8335149213944208aa51a9e354e4238aa30f1a1fdc6318d518a9234ea6a7c7b70f822ea454e4d4d85e20bbc1b44d198e822a7436e8d1910822a945d987c1104a352e2ef88029a331d0468c8a9c9a93208c1b548d1922a23426a3c77b153d34963db88231a49350e0628197020134962f68d0f89661cba685c1f9046131363c68d04826304c419a8a49189a139413289cb1286262c68783171a4a2a6c3a3832f14622124550838310822a9468589fb021a0db44238233154634ac54e872d0f6e1fe43fe87931a7515b62b687fe9a4b343c18b83351492313427289cb13162104552884715461e3463187ff0ff233842a48b7b0b2e1f245834d1d89661caa687c335149231346878747065e28c469283df08b6212468e4d25866a2924687832f14621d1c0988c4d08c607444248aa10706349414e823306da043468589fa8e671ccc54e4d0f9a1e0f7c1fc8d43154534765508cf5069634741018233053e0db40288d45821a27ea6a1cd031535343e54d8d0f02620cd45248c4d08c607444248aa11a4a0a741198d0b13f60434696c38906d9343e68783df07f2))) (q (ReplayFast.packedGroup 6 0x38062d185e89bff0f8c6fec0e1069937ee00c8015008537e602482768ecb1d7c2a287649bef222c45482a7078e02dc0b34df58f421c3a6f9c04909f137c6107834a9bdf083c37f4ded8f822b3a5c7c2f9171d37ae2c28cc89bd31b9c6f3c6e915e9379632a8da89bc71eec57f4de188fa170a6efc3170ff937761c68dc08b770d3c40085bb0df9376e3e08afe982708141058c129bb3169c2d4884e9baf29e439b8a7a8b6716cc42a4dd58ae22c4a263c467098d374e4ed899b162537463038dcf824617e26e6c6eb1b9716c44014dc98dca200c2d985b11b8e1c743e7887310aa0a8c10281f49b8f08f411c8af49b8b181c2e84dc38e1a1c24172822a9b830f84105834a9b7f09e413b81e9049536f612f801f03ee2cd26ddc41b06d536e62c584dc9b6f1cdc3954db5893e11ea6d9c31b0ff936c620f841d162536be0b18b089b4f02ec32049d593aa006400a80171201233e23885690b8216fc06c84e70a8e233a46bcda702c9233e24988cf11ae213c37484c49b5b10746634dab910a21ca6d4c48f0b7d369e4458af09b4b16ac2f44da394260e345164da19b420e1c1c68a289b4328341c18a0e9b3f0ab43b94d9d8d7a1afc00c457f8afe162428c4d9b821a17b26cccd99141e0e444f94d9987120e1c4f74d9794a61e0c5274d958722012413c4d9384b21cd26c8c09d0b0a363e3bb89750571363602280410bf5362e4fa8d7313e530963728c249b13361452d4d87883629126c2cd73148935ee6bd8ad70f062b226c1cd731872294a6c0cad715a235fe3dc875c9afb071c0bd4d7b95ae35d45644d798f061be26bbc925121635d636f86f89ae7106c4144d71894214526b7c4970a2935b605580569ad71df43c68ac29ad305ec3274d6792ba279403d4adf893e14d42ec876f12ea193c3cf8ade9acb27fc0868a4c9ac7007c10085370eed3586019849f1351357e2eb81a30ba1342e23b849b132926b663488110f1a28da4d4c33f0082010c1bd49a580ee05ea4d0c031005e0d7a4cec04500861cd24ccc5e306d926563b789750f6925c60fc89709323083c5a2498d8a6a14b432184ab0ba1262630d89858e7a202a4c0c53508f525f630d89798e86202a4bac76f05b61dda4b8c2d7045525b61068b3e80432524010496b928a260249ec93d12f9255649a8978929b25844ba493992ba25c2494c96512d924964ac896a9233250448c491592622452489c929122524464aa8910921725444854905925a2412481c939120524064a68900813f249404f48ff924a23fa47dc92311f500fe016803e806b246c01a48cd8046233248ec0311a15015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f247404f40198032027a00bc017013d005600a809e804326440104981931a00824bec985004125e64be802092eb26a40104971934a00824b6c9ad004125ae4d0802092332624010491592f20082489c971004124464ce802092172664010490592ea0082481c981004124064ca802091ff25b401048fb92d6008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a8020919b24640104097812e0082020c041004101a64668068916f233445b408b91f6022a006c8fb0019238e47d88e290d3242c43448599216216242bc90b10ad21d6488887490ab244442a489b9222226a442c911110921f6488887c90c3244443046ef922a1bba477c91511dd238648a88e0915324544544899922a226243dc91510f5230e48988c2914f244c453489f9226227a440c91311011bbe47f86ee90ef2414377487592021bba436c9030ddd022e43b808a90d321d4045406990da01a2433c86700d121664348068801b2164006485790ae003242ac855001923263e088c8965300e45944af780762bda655c01919552136014884c9abb1ee45e14d5b87062d7a08ac0390229074e05281d281cb009c07240e7804e039a18fc0a7063d085e0148216842700a410942158052085208bc039022d044e01c8112849300ec12442478076091a125c03b0495130e01e84c2898f00f426344c5807a1312249c02b0925124601584908b2f02a42cb404d804a0132025c0250095013e012804e81c7009c0714d0b85ae342a5ddc04517752f7e0198bde97bb00cc5ee4be580822f92271c04509c5137602284dc89c3011427044df808a137a256c0330959015e01f80568b4302c42d040fb805e03ea07fc02f01fd03f601780fc820300bc080432b815e0caa0f2c0ad03c9014e01f805280ab00fc02a4b2d808a2cb2095c041025504b6020812c825f0104097425f8086097a099c041026512a601984a8865302bc194426180860982131c04304c512be01984ae895700cc25544b1806612c2118c031046108b6018822c845f00c4117422b806208aa6a1c02f1a8533262aa8cc8882300cc2084d578e8a202a426c6dd0dce1ba40068215109a244c44b4d2780a2054a68cc5330ee92bce26d8734826304c44248aa11a3210bc552842914921054693873b15e6209c3db8d3b8e5a08cc1b44d27826210bc5528415104e04c42178aa51536211c551878d0f6e1eec54f8d19026210bc5528847154610a44c689cd085610b404f8415102220a4329868d1a76160c26d8777152e0f643488d269a77) (q (ReplayFast.packedGroup 6 0xe343468665156232f47458aa3158e3c2e06f8c968ccb0e345fd895f13ce269c34d869110b62bc44798ea91e122b1c788854d170a199276ac0df0b853726346841b14ae372450486231daa373c5584ed58836295c504839d0c46078c41184151bba0e344af89e7134e1a343488abd00162a8c3358f0f0db62b1c2c88df11c631ff41ef831708c5002e34886991bfe3a1c70a800a9b93208c20e841f1bba0e344f4895f12c2279c4d3813517f6014c7188acf1de63c2c73a8e8710b636c447e853d1e122b1c7888ab10d3a18246e48ad51daa2a8c789ce2d17dd3b562528ed51abe01ea788c691157a2fc45518f0d8c2a3c3a785c69516f61a642b98abd0ffa2ac45d987210c122b1c1338f0f069e037c5514e31871a2fec4118ddd12be279c4d3868d1e1639d47438db11e122b1c39c8e310d222af4786861517e22a8a786cf0d0fee153c61d8aa31e1f19ac7274f0d8b22151c28d84a518762a8a785c68d0d3238c65588afd8c122bf21f1c829083a106c20f84e5104a1edc7858a8114fe368c49d89c3130630e43e087c714fa29ec73a88731c2221844518a791bba083c6f883e31b623c243c7804d0df638c413a4f0b904a1edc20e841b083e10542728847134e279c56c8a57071a1f043e38acf1cea21cc43088a31e16282402681e30c460e746df831708c60f7c6f8834d158e033c39c814f0e5a1cac08d825b099a2532785c38d12be279c4d38ea91e122b1c39c872d0e5608cc2598f0b1d162ac2785c38d0bce17b44008e93040a07d41df834a9e13083c3c7834f0df603447194f078e3620042f34f0584d613e2677ccef0ffd3c0e3e488269e030fa440a4eff8f2a3bf618e87fe9df70f9c77cc79510253bde44c80491b2a041427a821709021cca77ac2f305fa09da3c5c78b10253bce37482390e393bc626987390e620ddc2ff4e118f3a1ce470887709ddf1744776c4771dd7155425548d191a22c441068cec9dd3192c74885d89dcf1ce45da4ee590c2219a771c61115f93b8625a8ec29dbf129476d4edd819e176276dc6030ba13b667548af09daf1b745684ed5894a180c6fa85d71643080c5904ed38c0e1752768c2f104ed3b3e33a85d48eaf07cc3ab4ecd8c620f12765c62712f1391658a88ad07ca39126b0c5d50ba203b419b8d609d930c7c3ff4ec78e161c3c3a184a89d6b0e2c5f44e45968a391475a4ec5894a175a761c5ad0bcd3b0653d8d3514f93afe18e87950ff13af6013802906a13aee05387fc9d7311cc2914eb785421edc3e482a7115a2c543b889de9d6b0f1c10282a69d67168c2f349858c4e2612758c36914893abe23884c49d5b0ce419b893c9d57183c57e4ea987162fec6e08b109d4f02dc1e44e5b87c2396a752c61b1c9d3a8e6688e910c953a6674c86489d4325c43ba4e1192e21c2a2bcc7791c21147e5888bf715e2213c3e3851f0af11dfe2ca877f0fed3a7e0248bdb027e034408b4dad9b5a200a74ec63d0a8619026d6c41f083a21cc46d88851cea397c2f484b308e236b439584c5000e139437786f10ea53a6e2918640973b08cc5ce4e99838e193a74bc339066e14d449e4e9584ba1cd2749c1070e6616b440184710bcd3a460cb80c501f53a3e0cb85d8898f13dc26384f89d1b19d464f85d10baa192c32480cf032e03140bd84770aaa0d3404d808d07be14e4582881e9d171ce45d44b8f869a0f141e180d9036a2e3a743ce751d0e1524588400b883a106c20f8e751b5a120c43988691622002c46d88f90d3a168c2f588030b7e1ba424484c49d131e7440f4be787c62f9a743c8231cea1fdc2a88b109d0b13dc4e34e83854e0f22740c205069d39fe3ce870e9cfb0a9c0f7827497f70f8c5fd4e7b87860a843b84e799b9e281a73bc3e710260b1c1e14db38f9236ca73ac41f083a2bc2739c79912d939c630e8e4e9cdf26e400a8019002e24520d8c1b10176059a736c049027d39ae0db81ad027d39160d98e44817302dc05c83c710060bdc3ab4e6987ca31a440985511b8239940c383c49ccf0f9463488130aa237044388e658cc621644784e63802e2412730c0171271356e6ad89329cbf17b42f380bd0225397605a85af0bd1396e105835095bf2a844f2895d158a395456f80f501da17443b88939094e0abc03d47578eae0a9a72cc027004a017c09e4e57894a1c4272ac5d51541394e05180a9069a033c2ec847d094a394627c89c69c9f12942e84e4d86963704725c205161139262d780bb0bd1391e24f85d09c8b37041a68859016e223c0b34e4390a631a432f86611b822fda3adc75b054d2e2e34c8b8a8aeb15d42f34e418d322ee271fc2a7078d120e429848315e138f636f8a3a9c771f0451c4e398f7628ea71bc48d09e9120e5fb84830e6538d626985fe9c671b8c37087329c631b8c1254e2f986a15342e14e178aee168c34d88030dc61b8470b4e2d8b4e16a43994e2b83fa0ae26d6c41f1b592dde0818b769c53168c5594e27866e0ce44944e258c22134c2fd4e2384b6136c6fd4e2190c2013270fc0a3014e09e270ec48d0b7e20045a04e1b85e60bf41394e1988da200a70bc85710aa223c439816705f20f2270ac5a901b21702241c5a7090616fa6d5c36b0a2236ac08a4e138b7e384623e870e9c1f123437f4e0d8f8229ea705c7c11bad38263dd8ac29c0f1eec53e4e058dbe2ab2701c2af0ee1) (ReplayFast.packedGroup 6 0x3c6c1be838d071625744f28aaf14aa281c6e4812300ae0dec19b83390bf6132c0214f1b87ca0d34067841d0836107c4128c390f821fc41258f1b0ddd2b7e5038ea90f26204a3f8c7c70f8237045af841d08360f94634881317ce1e4c3f888671b62228c01b8dbe9323002c4c8838d0716281c0f1882913220e344f189a312b62b7c78ecaa11cb720943e38df798d23bec61fc6610cbe36c256fc991071a0e2c50389e31346256c1be83e5077a2b7c55d85ab104a1f1c6fb80cf187e053a6fbce5b18d2359e32d865d1b612b7e2da838d0716281c76c866b019e03d42e88351041e2b142538d67158a209461c87b715a61e8456f49919e3a20a405ccdf71e4216ac05c86ef9396147e32b8c6881732d141028dc1132220943e38e7511521f0461c841d083e0f941a68b5f100631a440986ef08e22f9c32d87ef0172147a790c41d0836107c6fb882518723c8c3e0824a9bef00f4759898a84972d141028dc11e42092c6fb88a09e4720943e38c39083a107c5a282051b8239d46fbc3e5069a31a45f38df69e43028c05382769e3f2f9c6344f1d87ca0d340678f1b8baa194c6344f198b46285a75dc8491d753c5e2bd85a09e2b13f4789c47509553c465788e751e053c265c78af09db319ac2ea4e9f81be0e2c6ff81d317b521e643c869c8017002c74f8ebb90862a02758c4790b06137274fc84900153a4e1078c809d1b209461c87c11595002e0058a130016211c5124e8391ce165a73ec6ad0d5237ea718c0370076265c10782749c4302a475d4e17883a3c0a5bfc7a716fd384670f820f13ad37261c5837f140e258452a4c458356074a5c7ce3310052d1e33f85d492c3078c3068c4491f300f401c85ea8ccb217402643e38dca200a0f9c59700d223aa005c3e303e6212c60c866512c21a346e08b5f00162e5441389c3130629c44fb87bb0f9229f45a38a750c1a2e3c5398dff11f206e41b58cbf9b9e291247cc86915e223e434e85a5162231ce24486550b7d2e3e6e88c7314892d1e4c189c316be1a341de869b0d222bc453b866f168e29cc2d18dff171e2c441ef84891d12170c53c80d91c2d002e3468d8713ee002c53a8c438c1a373a005c9f71306270c5af868d077a1a440058a7714e62d1e30c8e8c92c330646e08b5f17f625845ca88270f92270c4c18a71197e29d46e48b4714e525864e1898314e201246d68c428ccb0ef453f89c3130619944148d73104a30e46c4841f083a1edc3e087c714fa29ec434888712c212cc72f8a7509b23ab24b0c7350e56097412d87530f3a1dc44b882b90e1e01e416c8aef1d1219fc25446659276270c4c18a71105235cc412841f083a1f1c73a8869110e225433241f39ada211c4d389e715b22a4c1c68dc112c2384450481e303e62ac43068c4514ae106c1b5836915fe08dc5ca81b905fa1eec0458dab115a02ec74141f39412078c346838d1b822a4c4af89e7134e1a6c34c8691157a38844138b6d0f761f2456a886915e2223c7178aa30b4637fc4018b110b2a12242df84ef0b86154425a80d91bde1bbc0b381f3079138be30c866b0c921b6c299852d0b4138863488abd1412078c346895f13ce269c20a841b1046002c52b8aa3073a186433581550db6033c2c88e31069938461c68dc112be279c4d3804917f632fc5588dad1886209c3e48dc915462d1e06f8bdb035e2d1a6eec89503a53726024868d0c0217d42fc84b3020613dc09f8595035e3b626d6cb7b0ae613da65fcbfb0092370434d86991886209c3e4886915e2225475481d30b2a32fc09f4c43904636c42ca87f70a9e37ca4b0ca9315b2257c4f389a71ada20a46b988251872107c20e8a570f6e1f043e3886915e2221c44a86651412078c1ce89611562183462149619412295c56789e7083a269c20f8869110e2b546b68e5f09661cd4395825d04b61d4c4b08aa30b4636b24b0c9e912c218640aa815301da047c4a68dfb093e33fa332c38d00922fec75481d30b2a04fc74f84f71d26178c10285fd900607c413a43e387c6199442585fd18330e3453f45fd983237743468dc9104e1edc3e089f714f629d431184d30e6a17f411981231d61372660c8ddd104e1a4434c869b1832377434684e5077a1eec3e48a771b922d7c53f89c3130629cc4398e211c5d37763468d8714fe27dc1c686231bba38446e78a749c23260c4e1893b0d1a0ef4348800b1cfa29da60ccc1907161a345af8b95104e1edc3dd87c10f923c4434b8e111386260c53c8af11e123aa2708ca7d1c2229ea788c38b077a3c4453b8dc914e6037c1a7820f14f13c461c583bd1e2219bc6e48f131d6a0f7c7448a7c9e272a7c7088a9c9e232ae47088ab698330e2c346882314fe24ec4e189831bba2fec7888a751e2a29cc75a80df07be0d3c1028c191cea3a1c7894c198d2a2dec53b87f70cde306278ac6090cfe32f42fa8a7b1c9e12cc5d98a789e232fec4c189c312761a341de86990d223a1c53b8bf11cfb29cc6e4c6151d191996346884715b20e346e48b95104e1edc3dd87c10f922b3c3328a090c4639f455884d30e6a17f4119812306d2295a73eca090c4637741c6895f13ce269c34684e50d361a444398af1157a2184454804d1c5e2a8c3358f0f0c962b1c0ab820f1cfa0f22717caf11152222c6ee838d0b4637fc5c78803162238bc1a480d904ea059c0f88e828ccb)))) (q (q (ReplayFast.packedGroup 6 0x213a7a3c29b053e0c0c1944f459002170a7a1c8070db53d0600780110026212449e4f3f8b4630f23fac7f504f13cf641f893c9e770bfc5894f398ef21e3438789509e6f16143274f358c021752616c21118593cce3d0879f00f53cc611f86e706da043c42a47b380ee01d43d94f2f897a3002205c4bf09822bd2204c409081601ea796c47509c53cae0de86da9e530bd40f782a49e4f089c38548d18b2e2344474498d9db219ac748864b131a193a248c54109213c961f58f238f32204a78dc6e310053af636e87c11d7a1c6a787c03d1e353af63e088250ae63c3c01e88271d7a06ec36e878d1c421fdc42988e70df215cc2a385969e4318142fa4f1b962239a2788c6010ba13c3e3e086dd0f1a1fdc27386f89d7b0bec5d64eb790060dac1b486e7020a042457b4eb587ca0d32743c1c3025539a62b98e6783762bc272dc36b05f60db2729c5ad096a17aa728c25707420a6a721c0d1069938fe3a380510a2d2c3e3728b0e9c5f1c0c38285649bef128476d4df1802e00640204dcf8d2a2ee26e0c38d1be135862fd8589177532fe05480a31ca12e8e34a88248173169431e4057818603ea005c00b000a015c05c882912e624ac4d983e518d23bec32f866116220f1470b8b95036a2bc24c8ca231092284a377c1eb05860a9a05cc92b1366394c4144057942621244b9892b1366288c02b80b90dde285c4c8838f13de18346e08a1893231bbc50b8973125626cc1f28df7069a1a6406f8a190c1a27ba377c973125626cc3008619143227bc34c838f18d23bec4388e8681731a34509841b141e25cc49589b307ca02e41c789ef1b9e286434c869114361bbc6fb8a168ddf078c409878d0efa28745108f0f1c5d02e605c868d0836283c20f8973125626cc6348efb1bee197c3308699162228644498dcf0bf2074c4f7810301be04ea05cc973125626cc7214057944625cc49589b3132202e450b8057071e27bc311860d142a28642d186ee8173186405c838f13dd26464c88973136624ac72d4adf83da08524c8ca17144602e41c789ef06fa0f9463488130f1a2874329841b141e10541de8d60817325cc49589b300af0f9463488131df620943c987c717ce36c2002c00b00ae201405c8eb515be189430b860b174e0f944c88005071625bc4fd89fd1e361a6c71f400587ca26440028e6695bf2e8c7228adf06fe092c1c58e690d1a31a477d865f0cc22c4465f869b0d323c4265fceb7109232fc53a4e6997463914729c3e518d2204c77d8e53078a1e4c0c38e6495bf39147348ba3000b31a43308efb0cbe2c5445683e510261df456f83c31c2e00141534e69974639147298e689d6b02e41f28ebd0c4a185c30589911d6a0e2c4fd896f124e3c6c6fb4eb587ca26444028ba71cce3c6c75a4f1d81be04f275ac3e51d6a25bc6fb4f1b8d323ad44fe4e6787ca26444fd8a970d22399a75ec0b91d7a1a341f28c691026194c32b877d1092361c53e8a771d2f3a5c3244ebd9d7a0f94681838b06fa3adc74f8c690ca6212420a83bd14f235846c34ebd9d7a02e2766c84914ed3af6722824b1746390e1f28c6910263bec3c98be71c853ade42489f69c87399434a8db08173390c312861710520f944c880b9071625bc4938e5b13f502e61f28991100a2e9c05c4e9f909229ca4c8c9af1d6a272a05cc3e510261e4c77d8c6917ce26446348657017126464c589431321390e72188289cab1e343ff4e4387ca204c3c68e551c8539e64248a789cab314c1be880b1092375a721ce431c8b21244e14e4387ca204c3c98c691df62e8c1258be713232e246d847f1909229d2125c849130502e61f28c6910263bec3be8be70f26107472240578016015c05c895b1346278c12587f113220e2c503860d0c322abc550869b0d3238fe6348efb0cc2197c72147f181721fc47294991817238fc3f8c9e31346256c4c887f10716281c3068619155e2a846e0c6991bed264620e841f13c6268c34a869110a62abc44886090c1a18045488a071d3e2a823f8c9e31346256c1f289911bee1a643f8499193c6256c55086191cce281a125c0b90d1a092c1c5837f140e29544c886911b81264605c837f14aa0e2c503868d1b9e2abc34d8699157630644f189a312b60f9463488131df6194c3c9878d0efa2b1456989910cc2390e5888f108497092c7218e5387ca3b346344e43817238fe4f189a312b639a456fc3e5078a385c5ca81b51c85092e05c824b07162b7c5034dc98f1a1fda56fc9e31346256c1f28c6910263bec3c6877d15a62b7c562865314fe106c52a89e31346256c3468991187e1a646e0cdcf155d2b7e55d86951acd26465508e550c963c3c74881e31c5d092e05c824a92bb16543fb424b9b82106c52a89e31346256c34683e518d2204c5f3879310b236c447886950d32198c5578eb51cf102e61f2838d18d2204c77d8ebd0696385c5f387790f261df410280b907863adc41340b997ce0f9475e88231c422fdc72288a70c6238fa02bc00b12ba015c414824b13c6268c4ad80b90716281c30c8f1c8ddf179c25c8df68173092c05c8b8913c6268c3778e7481730f9455080b90fe33ad4557860d140d1bbe4f1895b07ca186456f424b87ca0e346f88c69105235cc4128c391c2e194c20f87c10fe2275c1258e530ddd257660c89c310521fc441240578016264441484150836) (q (ReplayFast.packedGroup 6 0x139405880ab00de04340858107137a2d8428a847d1fee301425785e708ca27744b480a11242209441487b70f8e1cd41198fe696c313345b04ff78e8226d423e849709fa20944b480a112421edc3e487c70e6a2bc412d8e3311fe1bf41078333137130164b480a1124220042d688250dfa1f247fb4bf398ee2d6c64a8ff513b227742ee80b1015601bc28c851b096611d42578bf30bda040c60289b11b362d844de4ff7840e1ccc3e38af0980b02b4055808f011a02440a68153019e03dc737834f041e30144da4ff5816202b45a14bf3815e02b4055808f011a02441be8bf31362054c0aa80c3026603dc47f825b1cde0a741c689b496b731dc4ee80b101561ce45ad85190a362734259847d1fe7168c05880ad0bce1a3436d86530b7d3fc61be815317e626c263bcc53011a023c048869113aa02b434680b10db619ac4e685a30cde27a432986990d3625a405089210b7e11f463b85c1102220540c7854f05a62c4457887d50e420bec4134fef81ee1752796c5191e5a146a7f6c08b114a091a679c0af015a33ca7f5c73b0f69101e2038b049fd31dec3ae4fe7898a236446e873310b6081c17882729dd72bbc7754fe5948629bc65c8a689fc7068c5ef8fe1803a03f27efc2b70ee93f7642d890e9fb70cec19e89549e070bc47814b6f8e7e2dba7ecc811102a1e4c1f48bf69faf0eac1d680529fab16f41a64fd38626113404d87ea9fa318142e845b38ac6069403d45b18b6216ca46bc6410c7606cc0c388d69f9f09543964c238f2e308a7e6c3e507d610944618bf69f9726f400b8015003225527e4c66b1e693f1e1998331133a0cb41978d8f0ab211dc23c873504be320c3da4fc5805600a437f4bcd88362bfc1b487b717993f0e4d88017003200544894fc18f7228ea7dfcb1b15553b0e2858bde8813119c761400f801e102273ec00f1cf937c60078df096ff003c5bf4f33801e3cca711c00f1c4537ee0078dfa812b003c04a4093801e024a020c00f008126a600789a8812f003c04b4043801e010a6c6c00f1b1901160078044933b003c4ce4cdd801e3372341c00f0d05101600784048cf3003c33c407b801e01ea582c00f16092c660078b189f7b06940cd83dc9f7715842554fb98c2a393a7dbc69110493ed636f88029f67155429b4fb1833205ea7d7c7b70e693eb615f82e89f570b5c15c4fa7801e3e9a7d4c383069532d61d28cb49ccf15ac7334fa78f6e1f044ce89109f4b07bc1244fa38bd615cc2f44b09841a081c5844fa184120d3a7cfc39b06f53e76086813a92b31f744ac4f9b8d1a17b27ccc1c302593e5e3488c389f2b137c2ff4f938cba20527c8c69710513e3e32b85be9f1316ac7c44f8d8f96209a7c5c4810dc21bf27c4c6910bd13e1e3db87709f0b1a444144e518e7e39427c1c5a30bd53e063248f7f8b1a1dba7bec7df0d7220da7bdc1d31ef306b40d788289eef048c3068b9a9eeb0e740f184629ee7076c36d4f718b52200a7a2c48d1e8a2fb27b7c65710293db62d286570b813dae44d82149ed315cc38d4f67914609227b2c31308953d8e088836a9c97082c7254f618d3212e42f34f5f8f76209a7acc1bf02653d0639f880a9e7320a45ca88789df31eec5984c9f84be1cd24b2c7831aed25465bd85969293108c1b581b9105125163cb8def126b15344084931816e0592496c3eb1df1248e2a48ec89237108c45fc10906d511761f88859117d027e423894c80e7197c408402388d21482009c859117e0fba008c6bb0c91003e01180130022003c038c847127900ce6a687fc80631f1c34c882a805f151c2a48c3a805b064c0c78c348047003c0098011129a24c44818335126a0cbc48a8f59128a3ce4491891b00462044409893d0326197c1f58b1110822594018802d0d1a209441487c90f8e108c578402d801e004c008893112063ce41978915066a24d449e8f59128a204432b890110822594491881307d6008c0c9865f1622194c325864902ee24b40f18533013e00b43118948805b0044009800f1e8224e479c893112060cbc48a8335126a0e0c49e892d03c620443298f59128a195c480864b07b60f5c017802d02aa053436d845d020616441b687f704661edc18a403180260044007894d00e200cc03980310f621c3c4a849499246246c039809f0b420bac36d860d1292338457889418d322e22496c00f002600444988903066a24d419789151e8224e41c18f59128a3ce440886571202194c325817707b60f5c324892310260fac01181930cbe2c44449893d00e6244c74380df128200842ff85830a72027c496813d188a05024a0c9230046168c0868c3d06d6396c78785ea925b24b430485f8925b004c4a084df009224b43ee825513430c9418a493193423ce40098011001e204c1f28931127a0cb449a8c9f108225924d0cf3906fa204c1ef83e513413d761f288129e6f3cdc3254f5b84a610c41bd4f59802600440078033005e1764329867f129a3ce44084f578c1a17e264fcf391022194c64f89450cbe204c0c989231236008c20d8e771ae6385c5ca836b162206e45784f39806600c479c49a1934224c27aac4210a22209a4acc2b50ee11bce379881092a325440098011001e25643c186df102235dc7a9c5b710053d4637b85c29e9f16f41a746f390061bcc2df4f4d841e1bea7a5c1cd038e0f727a4c6e10dc6) (ReplayFast.packedGroup 6 0x32261ef8c88981b30341ef8779191330bc40989e8981b1de464889d1185e27a405880ad011e02340488c0d1392182436d86a10eb22752606c9b10ef201b40378c2f0f62322464889d113d2023c0468091181a39bc06f8f6d13aa1a847fac64b0c923fce29a80cd00d60cec47f4c0d936216d472f8ff3181a271461789e9011e02340488841072a27b440888250cae1f044ea89dd0d4232ac6084ff3985e27a44b480a11242080c11389b50092365418d831d138a21044f68811104a20a4330865f0f8e39ac5894e5f93620df41c78391137226d41138c0c9913322418ccc910d1a3fc461789e9011e023404888110cc2195c32f89d5063236fc72f4ff18ad615dc3fb4e5f811e023404881b9035e304473780df071e04ea18cc9690142248434e88f711fa2c4442d83190f921fe26dfc5350c9132a639d8ae6992b1c6c39086e9048d321605880ad0db61a841cb89d098ef079c47f4c05856e23fa5f4c38f17d12fce30484de979f033c7b64b618cb62042415c1270bfd1e0e3c186fa8eb3195c40845e382f2193a1cbc3971392178c7708ff5195232122f1c759179e040c63b89dd0bc61cec4da8b61180a0e5c4e48969015a02ac050808f011a24840488c95019e02d40a689b1021601246548b891056228c5f988551cde08d406d80df10a636fc4e6831d1976176c5fb847d0b2a37ca415cc95105632a65e78103015602b4067814d136230144de8ff50ca632ec4e68bf11951325664a8759179e040c63b89dd0bc61cec4da8b61180a1bc44b4808f011a24840488c3910562fcc7378e8110aa21d4657c5af100508d618d823504ed20ae5e7810318ee27743ac85e30e7626d44158b61815a02ac5b0482b872e272463b89dd0eb2178c5c48c050e7626d45e78969014232bc085804910e61f2418d882b05f609da657c9bd020602b405589b1195e054a602cc7713ba1d642f1873b136a2f3c0818397139225a405680ab014224840868111021e26c40a9814d019e301472f8ee1171231b457a4e5f979e040c05580ad021a26c40a680cf192b3fd4642c653197630d44e64c05870e3012636c4210f9220aa602c08f011a02444e283a71d0239ba2f1cbcf020602b4055808f011a02444ec8c951fea20a42f18365021a26c44e28153029a0e9c1d780cf18da39ba2f1cbcf190a178c2d685af1002276464a8ff5072e272460289cd1052209417f81b7011e023404889bd065a39bc3e389690142248457888730e6622141048e5f0dfa0e3c23e8fa11ec3033c2e94c8598ee27744ec8c951fea0e5c4e48bcf1052209417f87b7036e25a4050808f011a24840488f610bce2bc443984b3096a32144de832d0e6a39bc12b8f1b136a21541c6820f016a0d3a642c96912422e3e0878b8e980b040c05680ab0b4612342e18c85019e26e40a689b1021a2fce19689bc8eb30e5c4e48c7713ba2f3c0818bf30bba02443ac89d9192a3fd460289cd104a1edc39584dd08ea1742602c10312d202b405580a11242168c24685e70b7e170c25984b5019e064472e814d1362043409b89bd09f21524398823304ae26d458482748eb30e5c63b89dd0eb23fd441287b7180a27342d18d1d0bcd301672385dd012213743954759980a27a45e78969014224843298811102a0b4c3ac8829104a06dc17f87c719761e4c57889cd005a2c423accc0513d22f3c32988110ef21d642f2866b139a3fcc7f3c47d0e113016047808d012230143ce89e118721a447fa866f13a930161cb8c7713ba2f3c0818bf3011e023404887090e1611f41018fe71cde32144e68c05019e173c61b8352990b02b405585a30b86033c06f8c849fcf1c2c101870908fa040c5f989c9015a02ac0378f27044226d47f389cd0952168c2e18475019e05344d8804904ea08cc3984fe7893e23fc0788c058baa3b3c3ac4bf3815a02ac7f84bcf980a27345f98bce9a8305540a980c302652f3e2d1808f011a02442f48f891fea27543298c950cde16fc4f4847d179e2042602ccbb17e631dc4ee8ff50bda12cc6a0882497e730145f989cd197617425f9cc7713ba2fcc39d89b5072e27244b480a1011e023449080910b4617a47c485eb1f461a6c7fa89d50ca619bc2df89e90912139c40a881105a600b45888db315e1301623e8c051fee27342df86531fcd3fde6028cbb1fcf3fd42f44c05811e023404885a30b5627344ea8c050cd63fd2602cc7713ba2fcc2d189cd093e023404780910b562754380873b072e27244128c390f6e27843b88ed9136a033c60289b118830e44024813c980b2084047808d012203dc0768e6f001623fc15b89c097e70e5c03789d9192a3fd441287b70bd2380440089cd0f7627842e8847d095631445774b5b871a325a1cbcc7713ba25a405880ab124213945ad89d9192a3fd45f98741136a0e5c2f685e9104a12cc40085af0b5a1f1c28a84c508fa236437e82070e650e5e63b89dd16b62fcc3a089b5015a02ac081839716c30df41c88c40872f040c4ee8741136a32547fa89d912d202c405680ab0142023c046892101222d844d8814d019e0e5c4de8111021e301423e84090a2a12cc2f385a3104a27343e487c701ee2bc47378fa10e653016067808f011a024460285c3139a03dc7f34397815602b40a680cf02a61d044da808f011a02441cb8fe7992e39ba5b0c9dd0e8226d464a8ff513b2))) (q (q (ReplayFast.packedGroup 6 0x3d6a248c601168d11a62348490858f0b1c3ab4e2b861238aa037c58300dd37ee0fc8faa9bab03247434d6f8a2e15f428d4d6380d6005c00a80191221342e0358017002a006449e4bd197a232b2679c0c91f3132b603580150032005c4ce4ba580d62e9264cc0171bf53246115870e87470e8c7654c878406321623e871098db106c1b44c4781a20d3a036cf0300d930be6648648980b006c07d4b4f803a05ea586cb111ccd27b606f8381069927a616782cb04e527960ff825e93c31cdc40549dd8b4633024ecc26f09f127461fd881e939b2d3c28a49c9856e1dc24e2c01b020127061d4861d01ee2c5a45bc8b7063d26f6084813e913f092444f88af063d26c637181e90df51b067ee87d681631f5441382fb011d02be1f38f22815b0b3c58940ab8dba1be2048c01d01f5023e36e871c811b1e445fb406f88f2137a036c7c90ff901ae643806b139a023c4e48615015e02b405886db161a024404689ed190a1b0472789d9185e27a434680ab00da01bc75e87b513ba134c6b788250a6e311a4b4c10d197523fe30c8c5e872f16ac3488bea811f271442489e5108227b4057806b139a02c4056839713a2180436d8c850d1a209461c87b713c2023c6b988ff1381248632e865b162123fe057806b139a30bc048806f1ac60cf42e888ff0143127c685408f938a21044f6884913ca02b405780b100d627341cb89d10c021b6c346882510521f243e3808d011e024464289d5137a028420f8c98814330bc4f489c5108227b44b480a11242214c6488c6c872f271442089ed10922794057808f011a02441cb86c713621a444ea8c05104e1eec7fa89e0980b01ac046808f0122271442089ed13621a444ea869b0d3221244f283970d8e30bc4f480af12d202844118c050c92192c656813915e223bc7f989e117ea1df43bf88130326198a65dc4bd19f532b64e08335137931b64b480a1179130164f680af083626f4656864a97131fb43b849b180d627344e2884113da21244f283970c3226c43638c2f13d225a4050808f011a2484048882510522e243e48c6d13aa16ac6028c3d10a6022c465842519233bec6b38fd898db21044f68c3913c202bc7fa49b9803605ea057c06b19762732035c0af00d602c4056808f011a02442d185a513a232444ea860d0d421b6a057cb0d13da01ac636860d13a230bc4f489c517163cec05786611baa3fdc4de89b919e632627fdc8291ff306dc2f44cf39242028458889691b62385c414869b15e126e64968efb137227042148cf29fef2e2c4b480a11242338409c8af1162224b477d89b9065e27026eac9690142023c046892101220e741d389bd1cde338409c892d162502be58689ed00d631b430689d11baa1a6434d8b0d13da01ac30689d11e76271461789e912d202bc05089211022205416983df005a2fdc42981391c2e26f44e084291ee9375661789e900d631b430689d1161a27b479d8969014224844a08811102a209441485e905a600b43e481b7162531b679d89c5161a27b40358c2f13d202c405680ab011e0234048884913ca0e5c4e88c9112c21b6c64289bd0d1a275432b85c1019e05544b480a1011e0234490809106fa0e9c7378949102a24b431d882518da0fb46ea4f3b985e27a432f8811185e1e4c4f44e5f8cc22052644c65f091216fa63bc15502a6030c0804c598746202a608c6ab0db53036384870f051e1d425eac63b102214743bc876e967b10545ea406b990e01ac4e245fd8b2e1ffa09cc7c9167901ae4028c2f13d204e432f866100d6168c4d885dd0b6a25a40508921108227b41cb8b8b0c5213942fe87c9180a2bc44298b1111ce1e544a8881318170b2c3ff4c0582161a6c2f445fd985e27a4412869b0bfa26d63ca88130feb0b2c3fc45fd92d202844908069162223ac57889511e061ff22bac5770ae90c663ea8826827301ac2d189b10bba30bc4f485b5014224842e085bf17e2205440880dd08fa153c4dc82d30ef21e3403489d911aa1c3c3848203044e26d458689ed0632139409c84bd13ba1cdc4f28629072d04e602485eb09ee04e43fa431993b22724249873908da119c62c406b990e26c403589d9138a21044f68c2f13d217f44e4878d063117f661789e919222744047808d0122182464289d50ae31e343ac4319891a2fb47a2881310221bfc37086e30cbe0b3c605406b936232444e88c2f13d225a405880ad0142023c0468921012201ac30486db0d1a1aac35089ed13aa195c2d285c101ba16fc7b78811017218ec41288290a8215c2035c9b10b6a304472f8c0d13920234047809113a232242fe8b0d13da01ac7378be9185e27a449680df011a023c04889d5192225a4050892107da0f944e0864b0c9205e46028319101e1df43c985c113c22fdc6ec853518ed0c6661789e90142248440883190cbe01a447e4c05904a30e43db89e10ee214d4602431986323fc434e89e103763d7a035c08d011e02444ea8c910c960cbc03545fd985e27a42d286570b82037c4dc85bf1ede204423e848908fe0b4c3878c0b0406089c4da80490bf9322661789e912d20284047808d1242024434686ab0d4227b44ea86570b4a170406e85bf1ede204405c863b104a20a4244857185a606cc2b88f3a98230f7c4d889d1185e27a4047808d012232247b789d50d422fa44dc8c910efa278432485351821) (ReplayFast.packedGroup 6 0x2b1a6b4c33b1ad144d63469102a2671dec56a512d88561a34893c41510522a0a6b4d11d224e35a439c87470e8644b4664912f002e0734897901f002d44c64f78b1b13e544be189830b0ee144b620a86490d1a0cc419b86a5225720a4894ca2715b629041c68a2715a22c6c52c4d69803e12bc20880771ad1449e00f84a900ee15546b4cd69224b07340e2864c9ad3006c6b45123832e05ea88ec33b223a026c04e83370899309e5598ad1184e2a5288ec33b013a026c88e51218a16175288fc841088d44764208337088d446e0a88153033a040288cc6e50e39445e56a8a2514ae2b3c88ac7b922271b946245111880a207a887ca610b46297a886c17b00ee0654254910b8a16141c36d51098a16441e27e85f4a20b113c40f5103905235ee6bd8adca2032b0c3e58ac0a1ff29ec25e8a70999b333456186e5158143f63518648a1f72b546048ac6a1f32a6c6048a9ea1ef2aa46048aaca1eb28e45198a3b1aba28ba879ca3b181228da867c093012e203441084e50f6e2094346884b16e219ac76c8197219e05ec0f1832f1d2143c63fc87f7102620442ca819321df0b2c73250ed8a92399275bcb7d0c9137a675b8803084237a2875cebd121543a6187844aa1cf070c0648132a1cb2b3c32b8ab6a1c701dc03c8412a1c305546ab8d6ca1bf105c20c8af0a1bb089c1d2835ea1b70cc419d8a4121b30f9453750d7847a1f3c38e5093802e424a86acf371992193a869c67515b60e0c1ef90d3094e101454150d38bb2033c1a650d184364022867c6db0ba2156c2d050cd8c2a3672865c33106660112864c251212d431e39587350e76097a862c73b2187087459a50c186660cc484d50bf8c0e3fba85ec22306bd42ee2fa85f909b604846f850b981ee414a6d7c73b0e59056e0ad8daea16f0c3c12f507d86720cdc0384d9d8e7240c212dc25b0d7e1af44178cad0672097419b909b0e69096e19c825b106e41f419b909b0bfd096e22184451062096c8468cad012e36741bc8734a16b0cdc04950b3908229ea858c39d06f542be1f28d4ea037180c80d50ad80aa0a52855c5d71abe03ea854c25306f5429636390a495cf1d042668ae6a14f0e7c85050a58d861742851c3250529367600c84d51b394286222909f823e0dea84ec0df14b63ad4540509b89b2011283ec12920f942667e68730a12f1cec398509589b21cd2849c015003224a2848c7dd0fb637c2847c89b10cd423626c84db002a011212dc25b002e1f8c579508b8032005400b8020a1130a7414d82dd0651421e03d84a70ba1421603b819d2107168436d4c8d87223232840c6c70ba941fe30c903b0ba941f63f187e51be136766ce85fea0f710f441b507994be0cd452441598d4e056283bc1ff03f60a6283ac333066224a2839c6570c7d41c6201840100f541be6688fd10342158403d506d8c9619240b8852d00f541ae3a4861b0742202a834c9f7071229126dcc21d0e19359e3968db90e61248670b89211ace2e8e3e38ba29acf107c77d8d6710a63f62490ce171df620a45ca869710a62bc44908fd8a0cf0acc00b50658e6a1cb439c84dca0c7096c1278750a0c30fdc1fa807aa0bf207c82ec3ff080f0ff403d406b80d6101a2d9c06b0b653f5e0358fd6801f01ac0074e7d80d639f25bfc06b16fd3cce0358f329c4701ac711401780d6005a00ac06b0029006603580189b3b01ac6ce4cdd80d63372341c06b0d05101603584048cf301ac33c405380d6014a02ac06b00a92cb60358b2c80f701ac03d4b0580d62c1258cc06b1631416e1698012a0b3169c2d48af6a0af2af47c28adca0ab01ac33b867300f5414e30385d68f071b7c3c1505185c608c2827c06b052a2d5c02a4e6180d60064730504d8ac2158c2ec504b85ce0b941af504980d62c143b84e6380d6006473150478ca22d9c324904583363ff2821c0c302554106398872b207f0c4412f503d8baa176430a84aaa07701ac33e868100f540e6339864ea06f1dd43b7830d057140d60358017002a0064481503386160ae2818c06b094a393c384870d1abe158c172807a8577007c29882ba82b301ac296807b0ce205ac32540d796221ccc06b815901812d5e3a08b56a05f0cf419d8914a05b026404e84dd2057007409650298fca20da7fec1c31ff9409e0ce81e4a04b073480f5023891a13ba810c7390e59407e0e2864aa03b0ac43b8501b899e17d280cc7cb1475405e1c48a28a02b08fc1218212a0273ca44538bf6926318fc31d81b5126140462d18802a01f0494049500d88360dc2805c11901254026128829aa00f182c2fa4d798dbe35e2802c4bd1761400e2ab8538a0031944324819b02f53ffe3c68a649ffb03240bd4ff790221e3453c4df180d600546f84fc19f8228e27fac1210bf13fce0358017003200544a64fe989c6145c28c855b095d3f76028829e9f9b0c4464c4fab825217e264cc06b19313bde02f8ef6919f20044674f998f1a316a005c3410015001613280049e77208479d4c2d87022c723c3c78718591fa6035819700f51f9e3f3809d0fd13bde01c8ef691a302a44684f5b87da3f32005c265001500164108004961300a4584440b807a102a79dc3410015304e0148c129b8f00ec6e34dd392a6374a791c6df1fd136462c68d9098531b946144c1b8dbe306a733c0a91ccd39a601e8e689d0f1f6439a47578736)) (q (ReplayFast.packedGroup 6 0x44bc88f51bb865a466c88f51b9867e32cc5c18014a2b334cc39d87d922b2279439a51b7987625aa8dac387163546ce892912f079a20c488385c920aa17e40e480cb1a320102418c01d0a6a20c2883cbdf1d86441a892d1250d860f328d8c67100f53efe61d8fbea35f2a8c2d18ab0a30f0cc41998d8ca24b0f348c39124a31f2a7c8c78aa4a35b31a48d5cbf5147546a65d28734a34f3f048d191731e7630ec518518f9f1a2a72892c3cd0cd6449241fc09b231d111e41f8446a34b298408689f4a33f41c486e5125980e1c141e6855f17be3b0c76384fd0e721d1c8cf866f2249468e52f910f0b7d449689284150bea468c86c9128a3470ccc198844ea24b212c2189124a343297c5528f3b1461467e337855f0ce201ec329919f203e445c88f830b060a319e63382e8a33f110c892d179224946762c680189a330abc68c8016a3370ccc8ccc3310125465e1f28a2ca32b368c53f519394ae2b3c58d8a24980f0f343358c06a323095c39a518f813a11328c6c5f71ffa19424b2cff30032005c00a8964a30f007423b8830a2f30cdc19c8096906744cc419513d902a2a02892d01f19920054418501f8136071466486509ad310d47564d5598762a6a603c3cd0d860f342088bdd003a20c64188650967b212454049a5954630ec55848339022301a418c19b038a05ea1e6c4151ad20f3441889a5225e20cc24f9025167a35548a6809722412cf659e8d5587ae192a419c3cd134a44bc4188d69082a20cc80f81cd229a355424c8b789aab407c0e68831079a44bc4198d69082a460c6aa501f90660f344d2912f106235a420a8dbf163e192480f80971252460c39c8b6d1ac52cf641a83d50ee1269641989a5204a20c459e9187229a0f346b48415224a125c5bc5125a04a10547768d559aaa163400c9120906720cc59ec831079a35a46df8b1f20da0ac48928771167a24a2892cd69079a20c458f8dbf085e24f24d2c831079a35a420a8411224a178c32489a51aaa20d42c6801916f13cde39e87ec9aab1dcc1ec864e934b0c4c57780949063269479b849f1ad240941e6912f1062364420a8d55224300545bc4d559e6e40941e689a51ad2127c4198831a25e105432586491aaa055c0bd8533120601d40cc9033103e1dc44a68831089a0cb45de8e6e9e6f0f348978d691e6e36440e6801500321a3420a86a522f13cde1e6912f1ad236fc775850b0a0e407c79b8d559aaa005279bc6db08aa24f2775d183227a12a24d2d1871ad20f344d290252316463400a8f370b1a448c8908eeaa31b1a346b483cd134a40948c68415231e125c8bc518f9dda193c0bd8075206d46366b483cd134a4094419918a9dd73bac3b7518b8c92192c77691232241461e89783cca2f70d345205163958a2b6c56c8ebd159944165278389140126962089125220a26946c88648934b10444d2513d80f240da882c3130edd2de65bc8928889f25544928905222a24421e6cd69227a1c1422783cd22c6105488291270d1a45348a59179905224a2882c42f22090f3604e830b060a33242f1864f012a0f340b8849d22f1453600a85850bc5449e58f91410c914416352843f22c62c7c8a0914c889f449c882844ea15f29ac5698ad9215e28f28b4cad7152a2b446ae8ab2a2bb2b5452b8acf197228928abcd4f153d43668ab90d91465455e79d8a69221e0f8c53350d9947628c489f8a389f8329bc8bd8adc889f45a486c9163089a0c3c189809d227a35a420a91470d1a113c7e087390e6a11d435084dc889f45a48b190d9089a02746649127227a1c14227845106be448c3274fe594ce3f9450850d9a24e10c48b49163082a4574346832d230e3f067e08ad518722b727e0d15722fe3f0441490d8a3133cec81a51878d4646163f58caca2eb45d45364e399c7229028c1c55508ee12a28c0ca6b15b63cec51e517f904e45f6537917b95ae42bc5204fbf94963efc50c517985d201ea8bbca6d15ba45d679d8a3ea2e7298479d8a32a2e312f47595157902620a48b55127a2ae1a348b49126a2af458c8b49157089145be72c8926a2db1df4534516b8efa2b5a8b4c83322b9459e8878a61187a27d28b2ca7d14ea29c46ae8a7aa2c7026c6649124a2c329f47c68a7aa2bf0274223515d9ad2451e3258649019a450289ecd69082a44f486a8179079a207c8a0864922ba10bc8a3515da27a35a486a8179228219241e6881f204a105423e9135087e45365808d0aa283332423b8096a27b4504812914d21aa448c767850b1dda44f280cd0191471453e52c8383148145368a79141082a11f489a914ca2b7448c86a515989fa45528abc09d185d455623a84dca2a70324096514f9066453a8a8ca69181229928a7d141229b43540e291230c92155423b91210955327e39f8c9ea2971a8c00c4965924a2594485514995c629fa8a3c47d226926963278019002a269425751459f62207a8a0c4110c9220cc346841508fa45028a1c1991ff945064149138a2470314891513f8b460f8a89bc0c91baa448c0aa4c07958e301c56a512d9ad6204a88ec5070ab612c2256c4fd08ea12b26b4d11d204a005c8978d69223a409400b843f199244b43244d69a23a35a4812801706160c4c3b89137199244f636386488bdf17bc26e513b95262b545678d5d156144e65648c0915ad44de00d85d522464352899cd6b2266) (ReplayFast.packedGroup 6 0xbdc1534c2f897a1c82008d20b0d76192c0b580110aaa01ec16083cb079a30bc8ec87b7038606f468f809b08fa18ac8cd90b5221616d425284df0b422d9c42086db0c322a0453f8cbf1f3a25a652e8a6714c2290c4b489f49f3b41a45e39197102620543c98e6517ce06440c68a3314523e744f8510ba216460a617c6bb013630ba905c3cd0796484425386a50c96445c58192011082482a900c01502de480403d51178d4a445a910d19714b5487e5238a5114a63574525520ba416342a90cc32d06720e6c4d452118d4a192432591830a16141c36d8195196545ee03a816f012a0ae2795d1831dd6486c00b4dc1a11e084a6c9c5c3032216fa223ccad1b2626721e6c3cd088e370474c8eed0a16141c3538f2b0c95407e087840a9b830f34223901f2422487c40f918b07be1b1c34686a31db2033c8ed81a10a5a3bb403d800f0a1a0b7c17182d91b821d3482487b71f9a0a541be9039904a45ea6e0c3cd088e487c40f901f23161b1c76c91db0a5a003c35183df2072486400a80171cde39847318dc11215487e1e68447095e104403b8cb30c9d48768b38d85242f2acc5528a591e7e282a8b3d167148547fe0618040a03f0f34223901f0d46332432791ff1d9f1b1c76751ffa3fe12ba8f9ca4f1812294a875c17b20ce163432643cda3960f3435388450c96142c2838f2a879b0f3490892170d1a1a8c8f9874b0a163b5c8e5847d2436104476b85d523ba1edc87551dda43614b48f08771055a477290dc76f061a1dd28f9c3cd2422485c35191cb23e640e43a9850b0942486400a8017206a424c5bc8f3b083624541968954a4331f748f08771055a47742ea5217a39619248c58410a42b0e0c1c789f2a427299457f8a4ea423472c35288450c92192c285850708221b6c0de918aa41f1f04906ca671ae62942875c82518dd3b5e00a90ea98df2b2476b8c6ea1d73fcc6b1801721d6424a903c015240d482e3f09209a3c20252903cff31ac6005c661890aa40b02643f691d8a40702643f652018fc20ab43b850b5867242d28fac78d1eb940e63a08d3323e63bb425588450ede40e403b87dd038e0f62417cd1f1a661aec4178e870ee20c2465651f39a662f74257841100f21dd474c9067206d47b63f282550e69445e41b91f10c910f3623e91f5222e47b41e690d523e6071c28584ab23ff01dc65951cfa39e29a28fec6a10be947ee75e8a4ea3f329ec53c8ebd150147de0668d7ca22f194c2af84ab0e82445a8fac7530a1647bc8e591f3879a43548e885d4a3e3161c66451ef97ba47b6257841123d701dc8f4c64f1d3232ca8f3c3e5078d47962fd80c31b19478e20d8b1aa3c3419c3b851df8d4e192a8ecc16b02ea476403d51dd80f60ae40778094a3b719248e8864ea3b3380c04951d7984a29ea8eac3a702a5474e20d8a489d9f435476791d1838e448a881cd89150535e66bd91031af247328e7c41b14a54736536841b14ad35e66cb841b1af13d660aa83331eb205428e0ca6d159e2b5452b87cb15fd35e66bc8a649b2f365c5275135883633ac57f8dbb129239dc5ca83e90a2200e45894d799af229a26cbca531b2e35d280fc649079a104263bc6011735211677684ab0abe1922227c20f147d111e33a8bdc87b300540bd43cd8c92462c04d8cc887970f342af844718ee113c23b83d9203e21143828335238246c41e5884908953b1e3e087bb15950f2e18283ca908b0f343358447089e0f6480f847718ee0f342af847d09621d2439e91c11d8e194c88b8335108a0ff4225918f23853b1e20a867900f605c489a8650889f31dc22383cd0abe113c8e687050e6e1d147639055239e3642227cc77088e473439b8745066a0cf419d844ea39f10fc217832b079547361e691cb8abe19ac257518f865e463a8e1c30b060a0ba28e0d1c3238146763be8a7c87b311dc3ba912f15de0f6432881cd2339472687c8c3b21ed31de2238c77079a11dc36191c0a38f2a6c61d8aa8a38b44cc87b86f91aa9470e21f86b9003147061eb8650a37f293c1c18a36a37b0ac43ba51bb954a30ec5594c77879a19ac63b4c6f959231bc56e501f839a407a8dcc33d06763632702ce05155146ce6ea85f6a31f0cec1175131956228fc52b8c2d1411346e35c87df1a35445e66688329ad31ad42fa4c77879a3464223855f08fa2f745ef850d0e721d1c6b4867100f631dc6c8d12f05621dc43ba85330fd931de33786710ca610541978335224a445c6d08d912356463c228913103c631da898c5c701be44c45015195987629d2894c1c91be144965698a23159a445452a511f8efa294a6c8c81122c245aa6b4c3cd17ba2f7c3a38705088e10fc217832b0abe19c41e5807a980f46dc01043cb87aa0f2c1744447879a157c6038705224a44bc6b484470cd63b1a6b4c01f106236440e68018888f0f3433583cd1a32111c8928c07225e194c20a847d17be13f439c87471ad2447c22681c90bee466c89491a1187645ca88fc5f5065a3efe8d08c3b1d8745cc5594d698c861dbc2c687ec9a3317247614835807e0a52223d125180e44bc38283cd0abe194c41a88311f7e3b1c33b867520aa35a4223911f087234648dc511f945a296c6348a80888f466c22348358c8620d43b74fbfa24a301c1e6865308fa46cc418866b17be1ce43a3912f082a46ec6b4911f087246547df8a72a23f))))) (q (q (q (ReplayFast.packedGroup 6 0x9941ef92370d1a192c7d8819907b2489c059807b055a0df416090490f6e29d44c18a71145a2f04426834aa46f38344125229903e482c3a852239b8e1c7a905c7470946003c20291dd9506475652d917d9e7628b28bccaab14a2280c8a9c10d1b7544365348a211cba294a22fc6191fdd0c8664c8df106f504b655284130b850036190800d00220f34096845f22a644328adc58909bd454e8ad8fc8a28f1a8432451258f7643663be87f896f33624346914688bf117c8868b7921b229ac56d8f3b147a0ccc1988938a1b343642da862b22a644948a35153a2ee368478f87bb178e388479551478662451a5bcc73b16f1443686c910d224b1a346c1cd83187229a2886c45f2306192286cd0751f8140e63468d8888bf117c425850709fa142c35086db0bee07847fe864a88bf1ce43a391251096117c065813288bf128c25287390e8e116c86c90710e0a116c86c850d0a16117c0f191d488bf116c86c8ec70a0e142c6cc88250d1a1b6c7f28aff03a2117c5288a53149627cc1af8c5d0bca033c09d445b95ae2b44513911514b104b6190800d00220f2c096903908b6443289acf5d148144363a8884b21df0ce491b5063824e44d222dc45b22f2461281cc6a1221104b60088321001a0f3409690390e7643bc831915b0baa18648a990d4a0c70f341e5870500220034190812d20721cec87784a710960cb48b4847d0c561d5c7cf90d504660a0c831804322460afc0b785d500f60b0417483df215e16d430c8cbf227643d440a88130aa244348bd838f0efa28128bdd16f245944365348c2514cd43be8c191691d6f3b1c75b5039802248a2795c77d1a9e2fd43dd87f90fee064c2a490ee9e3f29a479d8a3a9c530324020445b866e0ce404a412d80220c8400683cd0e0a129439c874709461f9c425832d22ee45f476388250d1a141c27e850b079604b432686db0b1e44340ca845f08b6118400a80c900f60dec18482e8825b141c2858cc9013a161436d81e103c6117c22d846100f60ba415f801b03fa04b41bd4c2795a2289c52c823f15ae2b443728c26864300341904b79a2d221b6763921f15fe1b265348a5d2416299a2f7c1cb03861932209ce2915490c8604d8cc91d31003600883cd0e0a003420983210e7234cc79584a70d921cec699873910962de48c08da11e3e1dc48f08cad061221b48ee87350c9617bc2ea4f1f8fba1c8c7e59035179a424a5bcc333066241d48658447120625544b4c7b715fd21b68bd807b23c60f62364c3cd0022104c190873b1a661ce479584a7109611f474c8d330b4216d431592230d4e056430c864b058247640ba87b70126466c8bb91811b422f1c65f86c9104a209c4368a5d142228ac52189f521e204e443880490f263c3c27a486d9e7648ea364cbc714de290478f923886430044209800d079a1c141e5847d10da1d4487584a71f02212c90289690c961b243468f8116f20cfc8f080170f6e0c1c8f1807b03c20c8423180cf06fa209481c90db15b925a67c085b50c56448c7e4919f0baa186402a80cd19660cfc0c081ff23c2005c3db8307052a0df44b4523595fe29524b4cbc7197e48e441391cd246a25a491ec3e524772bfc514523995ba436c91a522b81ea1752364c0c7002a17543648320a42303d483f4f818a663e028f1c2ad215b0c8c1744e5d870e478a436d211079a12943a385070a160044209847d244643f4856868d0d423974199801523423b0c175886d2257483c4124e5d8d1a2de48d08ec3067e478400b87b705d62094436c5a3170e404489585c31c02179c72e81b710d92de683a83311206255420d8b78a15b0f34252864b019a4432209c011079a1c141e58413245643ac90884a70ea243f490290ad246f0cdc918c04100863e7a915c01124560f32775c3371dd53dfe2998f7ea44f094c1bd80c9226b0cdc0204321a436191c0d3807b055a0c84174441380220f343a39228801b00441e692272422003439c873b1a6611f479585b5094e41c48bb91811b422f1c89a864b0d1a104c840513587be205440985510c56055c65f923503220d345208a2b226a28a2795d1831d323caa006d211244e00441e6800d21d6129c918441387be033c0d0841305b21dc43db9039104a453a918d071240a48bc3259231018e420291ac813102a15443ca8e64a46348bc325868d21fa18ac19f91e10f6e48c44128adaa4631a343639230a46712f478352318b6a0f7c2ea81a108260b049188a6d15ba35cc52b52319026205471088250aa2258c5378a41229e48b65f38e64a2871a843009142a1d7460c2548eeb0ede1dd490d8077003643ac04d87ec801b48440089227079a1bc423e850b09fa141c2528747094641c49119181234236845e3922d1d86168c80888f90b8643f4917864b0d1a44ac7008e5d0bce06dc006833f002a0bac436920d0e2a2092436c9eb15a21ba4205400d88e21d540f3801723c2003417587b710da20944f5840aa45f0664659522d8d42450e32591430bed489e00883cd244e48ae39d9229865a4892913d2110796489c3a88337243142b61cd801504a61d5c192811b2159481687e86a7240a192a913c01124220f343a384a320e2489671383370672240c79d8914a1fb14cc87e52238d4e3dca908c84b002320e4008520b9aba2982885c3c30366059a166c7fd059a1fda7cec3c7078a) (q (ReplayFast.packedGroup 6 0x492c0bb8f370ca6494a79bc47500ea3cdc00c86d10b1d494e7678a80a4a3285c11f8a48a49f30ec54f524da2321c8425e8a8e971346f415886450a660cec5c483dca497194419d833d2281492639b873d0961490616c8774a45f41841ee5207861a0c2439a51f3828e118a8c7c6c300410a1e3358021804211dc1438648a28b1acc35b8018a1ef1a8c3538018850f008423b83d3050e212441e91589f633ec46ba8a3aa1e30c1c18187349f6335d46f78a209e6f1c1424e8d7da0c23cdc03d4d319e060b2c5864287804211dc324802108ee007469882870c9e3a648a24d79870e2922143c6a5050d2de65248bff13f50a1e01084770c9e34c41e991db1d320f2c143884b003a35f40ca80751f621a3400f847d16f208b489c90f11b060e541af4b798d1a1a8c00c832508c60e6c6bc4287803e007423b864f1afa01d415e81951d323ec434687050932127c143873b21ee2a0c878832d16f143de8ed914721ee2acc2098fc1065a0d7c1d390f994b230f450550f7a1e20cb46c150f198723c7a143c7e70ea21a8c00c884b064a118c14383149a6334c401084770c9e0f4440f50ad9462083c50b4407903e126c2034d318d4a008423b83d30c9e3a643468d311e7a2a0a698c3d108fa05c485692070d460064175868d21f20f2c878807b0a7a12543a98335064a35ec8f986a121ee0e9469850f7a1f644cc87b8813104a2e1c2d1802d1716338471c8cbf11f24922878d0f1231e3cda903c171215a11f487d91331a0a05c424d807b215a125c3a983cb21e24566541914b8d1a3cf2878c3270d46006479b828f1a6142b6382849d00f642b456e916b0d46204c00c83df1e6e2a0a856c68d1e7a452c7c0c3f51e6d3cf661c8a7c9e6f0aac8564d77948a191e1c38a1287a73a647c0921b0031008600680211656003401083d31bd60f44327402187a60084006881f0c8e0cec89346479bd6178c323833b1e79191e19d8deb0bc611f4492894d0efa35dc2f189290e6e1d144888905066a32e44aa43d3801a191c5958647004220f400683d31e6e003419d80210b0a3bb439e8b889e6f003419d80210e6e43c2323c021001a0cec40f8647163e19248368095012e0ac43b88f3d0fda3cdc39b8eec8c8f008441e800d0676008432391590c9e0f6c3ba51599dda1cf4630c33d1dad191e1e5800d0676008439b8f8118c2191c1ee833d056a024c88bc8491a1520be7d4895480430084417800ca1e33e045c44c559222314c4944b89867a0f3c489c095171120be19d86a5219d0f4e32783d30ee900864898021001a11f458f86490c9620bc299817718aa0cec04a920698ab244c006906d05622c7c3828c5516560ba419d832712793156006891320da0ac43b887050c9214cc0108c5505d20c1c3f6884106553156595800c9227003419d8021001a449c3468deb0bc6244449286a51a6a24a2010c00d06760034010833d00e120be006906d07f30ff440f4021a22e0fe4010800d105e1d0477688450bc61dbc3468c54905f445c1fc8021001a48bc23e90cf163e49021fccd33079620bc3ec84fd1a221372010c00d0676445c0068959066a1ce439d8d6d1a6648bc0108e8907f20ff41ff83b920da01ec34686c70d9a1a8435384a7229a3f2c8458d4112d63cfc4894021a22e00344ac833522b20084867c68d067a24a47d3882498ab31544944021a22e00344ac833522b248bc39c873b0c562c7c324906d008a24e448a8041006a233447d8929123225544a6918305820ac46d085b50ee21edc41285ff02722524010869921e22bc48678793162218644388912a2b30f2c3ec8d1122b149261f58b12a48f1eec3fb52458b12163439a5117801a0f2c86a8179222e490e19d923e889f113c5125241922a242c4a689050f1a37ba91fc095012e024c8c2523b8f762b7291ccb87128530ce6a78bf50efa064c3fc875f0ec20b2c3758c32a45f0cbc0065229821a338a913c10d1881482e04a80970126481a8f7c0b116253f7e7ef8097180f1dbc90d87ec801b00344218c069daf025404b80931dad472e75e8a64980f00348f790eb2396185c76c8c070e7a4812603c00d23de185c76c90eb2396301c902ceed23b5301e0068849180e00343a491dd001a47bc30b8ed901e243ac8e584a1180e465490290fd0662025476b51efa1d647ba8ebcf3b1472376c51450eb801a2124875800d0e8a301c8ee5195a3b6435466491438136448a875c00d109243aa883d1d714f9318690d8f8118c143ae1998eeb866224f2603c83d00190f365fa8924801b3bac00683cd180e19ac5ef4c079a32194c23e84fd094a1d1c8fe8c071f7d434e9108814980f0cc41998c069dd7003433586a5220e3baa81cc84114fd3bae23e866b109b21044264ecfa33a2042426c653055b465453940118126342a006c3cd055a1cec008800d103e482c423884d230612a466c8a83065a40e432442ad80220ab41e6800d103e482c4238eeb21aa3b3c3248cc9013648ba775d183095233648a39169065a21b2202c84714fd0ab615683cd0e760044006881f2416207c4238405109b129c00791d51482434c7138a58880b460c775876f0f6e2a0c1eccce914b50ab61e68011001a207c90583cb245243ac253881f080a2a0c52d881f080a48147c084df22860f641568a7a87b348bc325868d1b090ab6202800f1f02) (ReplayFast.packedGroup 6 0x45ee1e1882705423e1a0d7c1b9035d3fb625e882717821c8420e841f0dd23fb28a6c1031f0544861f283c2a21b0e744f84fe58dd23cc27a5c55122f53b461c6839113e13ade11e8ed0835f06bc09f482d8d3620b2730c66b08bd1d961f383e9077e1d946d84d818fd2192a6beca11070e290a5c4c701057d002e7f2800b147628e45148cb91419002e5c4800b143d2e2688687cb15fe002c507445b98d22902130c3ff04c23ccc3d0879f02e2212c830896520da193c3b585330a6a48bc7a5841508560cec8904261865e0ffc3808b8910961d1c19a87e708b635f47638d8100f20b8416d922f067605dc1304b89866a2e226c0c7b10ab2158c75b4b899b021a345c48e8d15b92e261de8e61171136061ff8d810f6215647efc5630c9136061ff87791b022b4c56c8bf50ca62b3437287b90c9214743ae4d8187fe0cf403a87011b0219ac2ec85d11e53186407d4d818ea2212c1ff8779026236044af89e7159e2b7456a8a571d8e1fdc4128b6d07c615ac0dd9059161d36061ff884b0ef20ef45c4875102620b041328c751b02487c76388270842204c40890f50326197c1c18e210ff22f1c6ac4d818c92192c03781770bfe17d43068be497133ca45204b019d8e209a40ed0550c951c168a68b1e8bc71c1458043ff801a360440e870f20262e2433c8e8907fe01ec29685e31fbd2e261718d9117123a2240ec81d1b02463e4238a82a19f2df4325482f812e024c04a8915064220ba7bfc66f103d36066c0918f1efe301c29a833b219d463e0068d810e1e404c19e8fdf231e14b429982b7043e1dc4836807b0fda44bc7de518f801a404c04b80950fda1dc415889a4a02714d423d876f0b16301a6c0c81d15ba0ef47948a41001a1c3c1138a2715ae2b443dc86e522d6258c4f58bf51a9e36043af8ebf0e3a064c2a190129e532b5c56887b90dca45ac4b189eb17ea353c4968d810ebe064c2a18b15115a3ca4587481d865e20728c6d0550bb12446265847a903b3b1c7308c9b103a1d1c006870f044a0a3413f8910a1d725948a04911922225943254911867a0cec3f3817102ee0f6c03d831521d624428a0c64b0c9205c4294807aa2132454918882e9223246404b8911124a24e46ae908aa1d714a4858c9650c913f6e62e8ad49f7f194c40a4bd7959e2b545498ff3129a35742978bd715613eb63be8bf50ec23e563298f378a3a1922730c68d1d1920766be800d103a05dc387833b004135f67638c9a903b35f40068751103a0cec115481d92e23b1c3f382dd043e098664d833d066a098418a8afb0032398c6b1881d1f952bee57d80969afb0034387402192e200841154cab8f6e2df2633c0151cc12f7e2d18c7a96e70cd47ed49a5a0da259633691b0927300646f88f94920b10a485848338cd617423c5c3eb0f15207665c892483eb081411c81f48e0b14bc04b43cb8a5e0062195c0df18810b564aa8911127246d448242878d9e17d2010c2e307b9003615f918f0042157c32983cb08fa0a1c68f800d0cea0b54258910923910b56143918f07960afc006883b0042207433a86791a3e20dc8f887e320521c1439c873b17be0cac00f82ad1f5900361e582bf231e0a1c68f883723e21f8c39190290042194c00682d5208e19ac63342d588fa19440bb8964801b0f2c15f918f050e347c41b91f10fc61c8c81480210ca611f416a800d208e127c79b42d58abe194c61582ad0ca205dc19d83cd1fe50ab600c81770ca10a1e010866f231e00842af8653055a3c54143800d003a11dc328819b1ffa05ec5b9866b08fa269463191c6850f0a1c15680210abe3c548c7865308fa1044258850b0bea2694338807b237a44cc40842ad804219ac15f873b0e72463c010855f0ca60f2c23e91830952007400f84750ca2066c03d88331ffa05ec04d8099037a2dcc6558b0b05b20b54156846306fa3efc19691bb23462f345258c3b149132ae3f591a7065a431a419c07b0ca20cd48de81770b1e26945fa8d7c8b1f17d43068caa89fb2a7461d8aaa857f008433782be895f47e454142bf850e0afc010855f1e2a194c23e91410042157c14382bf095e463c33884110ca20074258850b1e2a194c23e84fd02f6463404d8c07199a471227ec0210abe0a1c15f84110ce201ec8de8ccd0ca611f441942bf804219bc2c7883d0042157c8c7870509fa43ac23b858f0e8a007c00e86530ca2066c0bd807b0136026460382bf10920cac174840f065a2a0c767915ca49f066c328458f804219bc2c751b79b0e2a0a2c7c4fd21d611d423b8287231e0084329858f208e319e420847d0559213650c8aab155a444c525458f89fa43ac23b918f0ca20074010819b02f6026404d855f00f60a1c24c8475003e1c14329847d0ea2301c15f858f134a0ab41938c668b1f066c7fe86cf0bed13f62c78287004211f48db850b09fa35a442651b78b1e0a1c010855f0ca611f425484752283346479bc841055935f69278aac9a331b3c6b4458f804219bc143918f0042157c32983cb08fa163c03d81711f7a0cec19e8651228214d429982b51a32363404991b68b1f463c01083cb1e6e13f4283849917121f9c6be858f0c8a492a6bec3cb00423cdc24c8b8900ea0a1c382918f0abe194c23e8c2b221226947678d7d236e495619d8092a36f005c8db908a9e6f00848c782870abe460c25491bd0fce))) (q (ReplayFast.packedGroup 6 0x2c13f879d0e1e0984423879d1efe4754171879d0442003c296903684ff09fc196800b108e0ffc5808a7d14f61b943a38a711d823b1c31581bb17821c6c38e803d09760bec710887887ff0984005884723a909fe00582611d8e211c1ec426180160ffc5bf867b02e21e745fc8e8c801709fc196826100163f04520827f15ba29bc5c48f5d0ef2404c713427f80162b741308a6f17122a0c13f8b5517ae089c387879f1e6641d48cf85350346476a5ebcadb1482453c5924b5595062b745688ad722d61ee43728fc1044e0e943ae851d1a9e2fd41ef865323b60d7a13fc261001629bc52c8adb15ba2b444d5896313d61d4451383871636106420b8efb04fe1f0c4298fd91e1a2a943b2c6610cbe2fda13fcad1047e0e1c537836d1636105c20c896313d634f439084b304fe407c559427f82061a8430485f6801709fc3b28b5500162b343e082611712209c41284150d1a30cc0cdc535202636fc328819b1e652d5613f800b04c20cb48574765801609fc1308a6b1e760cb451e427f80162b343e08261246a29aa005c00b065a09fa190c11b008109fe005826117120c8427287470eca09fa49cc0f306bd1d963b28939159e376c52b49399272483c2bb882316aa1f045284b558f6e39dc5aa87791e661e844088181231a1f043e48a1f153a0e1c32f89491ba52d56809870f0ee208846fd89a98666025249ccaff104e2094507897b126626ec528841d1d7e3bcc49c881310221fdc7f883e90a9236c249cca51137624cc4bd87790f26404c3878229044240dc4aa852d016601ec0c088671e1e2154436c6e70e3509fe6be827e8ecb3b1c8ae83770bcb3b1c7468b0115fe294c4bd89331376294488f86e51a9e3fc43b2437794ce2844534911314850c860058261171218ac3a8822706421c3c3bc83770bca2b3c8e68b6c8bcb089c6fa870f0f3e1de4408865310da483c2f28e0c90db209467485e58d1a36048cf437792fe26fc52e8a6714861f043fb8827104a04e42c98423052221e2190c62b06420ddc8e08ec715fe447a1bbd1c110da18ac1908ec70d42204c5808aff077e3eb4529432194d229b43be8a4314ce29744df89371d8e2fd46a7877f1e561fe46148e8d160204e433080c985963c3a005c26100160324272874722ee0ddc2f28f0d2362468479d8977125e26dc8bb91730642168c20e841f17163bec4298c3f1fb117963a38b8914ce1f04412868d0bc9140e2ff85030bf117962728bd706ef36848eb827f92fe26fc5338a1114861f04624823f0272252441286e706da1c842f2857316a90326130800b0ea20324606836104ca2e2463e832104fe0dda417cf5d14590dde4d389e7159e2a4c55887c11c823fb213fcb8904c2002c3a880c9181a31f41b0841506ee209491b8e3b07360f947ae8c69164a1de4329838f20261c3c101821d04fe0d44417837b019e046c08185d913fa38044fd4377882a09943468823135224e41f28f5d18d22c943bc865306fa1c3c324864b04060874112852d06ee20ba49cc9b712ee28e45178939146531f61908415186614d4809847b1e6631f4927864898fb17cc34691450eae48da619c33724323ab2606cb8914da299c3e088250d1a2f5e19b8339120626a66df90130fcf194c63840c98ea2002c1308b890fce032249cc6991fd91f9e1908415239a361c20d8a5114521f041f28f5d18d220943bc86530d1a404c38786490c96080c10e82250a5a44241bbc16f00f50c864138e3b1bda0f947ae877922f503261308a5d14ce290c3e08827052203245304291897a31f465d40c984c228ac1c18a670f822094346875100162e240648a5f05221c3c6fa879f20aa207415ec7e90bb10a461018225069e415476e40c98bba098453387c114560e0c4138a5b082a252409c8825137e25fc005862b01921de48e440c987061d441308b89202630343878203043a0a441468fa9069e312c48183df019e27d408e84630dae0542005c2610fce002c3a391a718660af41be83770e8e3b1c413841521ea44ec746916507ca31a47ae868d0ca61de45c486490c96055c1e382a10e1e080c10e827f051a3e7c18a81c301920c84297882e86ef09843f3800b0e8e469c61982bd06ee28fc1c78f7714110dde13087e700161d1c8d38c33057a0df43a38ec70fce2e248bf8415235a3a3419c86530d1a19243258bd700de055c3bc880f066e26a42ff83c70e1e14bc1bb812905420a3418a8938857b1d1c5c482bd21ea44ec592cf5d168a1de459242bd9d8e209c20a88250d1a0af43bc85dd104e107c20e88250d1a18ac5eb89a713ce47267f8887897af3d744098a3b077e3eb215ec339066e1d1c5c4870f181a089413f828d13520af41bd831502522f5c49c91ad0a5e471e329914698673b1c315893712fe26fc5368a5d14ce29a46ae877d104a1fdc8bf85950b2606ec61982f710f1469e31591a71d8e470491e8aff1a9e294a8e2ca2f0706291a8ddca31070629228d3cec712fe26fc5368a5d14ce29a45218d5d0efa1fdc412917f0b26108c210887880171d448bb8f1f00160d848d38f3b14723c348dd86090d4217d42598c5ca377468489f8ec2a363182435085f5099648928d3cf1f0efa3b1c49b89bf14ce284451586e50fee20948bf81bb1a9e2fd486b85491eb50e56049893d012a0e5419051a3866625528c6c0f92319) (q (ReplayFast.packedGroup 6 0x43563b88dfb0e1d19ee299867a9f5b276c7d689c69ea7005c00c890a983b0ea41af4c0d86760252586c82f14b5273689185d887a714d41e94951887e1104685492980ea463245bc11d00811d363e2808f05de1fe215fc2b1067a2c2c494400b857e211c0058a8283e7476c2ec400b857e002c0f9884714f1101647188b483e70afc20281f3057e211c53d41f380161d2c15f89510e9a13944e6866f161a3b1c60e877904ca07cc03180650ff21fdc5d98bad05de15a42cb88b711d52da674890d4961b002c3a582bf12a227343bc8b0503022c3427281f38f822da459f80ab1c421fdc5d982110a8e07ca586c847145907ce2b481f2939b27344a882bf00161d2c0068b0d181a3b1c5fc8c1d103e0f7c4238f5313ed307660e8a3a961b0034005874b181a2c34005874b057e25444e6800d181a44448ae517b8bbe20928aecbf9103e0f7c4fb8a2d1ea72fa45394f3794560e3c4fa49cd857e211c4e64ec1861207f41314c1d9e4630e428e8c1c98fb05e404b49cd94f631f44e68d178ef629f216fc2e305be0a5263ecc7d00161d2c3118d17181a1d340288951057e0034586905d14f61f0479b840d03be068476081549e6f1f0416f82e3175a08cc14a8ec1873e0f6268bcc0d057e207c63ec77914f62736005874b0c461d3402889cc97af03d476c49cd8f821fdc2c886dd0f822f5c4e64c6f960a207a606c66f057d254615f8847057e002c3a589510c2a3b645fc80f9181a33345eb4951857e19bc4a88ec71d8229f43468f371e45254600589510e9a1d2c15f8c6f0cde0cbc196921d0d1a36fc199833100e131be6288c0d1d8e0cb462ac32f07b130363378b05001a303440f4c518c460ea407981df162d3036337800f10362c362cf8c7c92a3002c3a5860912471a84689467b92ea3b7215fc2bf15ba002c5648ad1171a31bc3c686dd12c627ac315881310220b3c0c9854d1cca13f67a988108823184485c8497230d0afe005841115821f04412841100161d343a59163109619ec5548ac715821f044cb89d7129e139434684fd146e248c50089510cd618543258e910ba60afc3bc8811161a204a4a8c92d0d32275c4a78a9b18a230cc5f88f030cbe1ff458888e912a1248e56387c11552209c20a83af0c4601440f1815502a6030c34689230cd645fc07a807b064e118c32590610386448a491ca37125a1a64346810118a219c478186db0b221ff227ec41100162b0419687c109f919ee56087c1104a182435085dd158e2b043e0899713ae253c132862b0cf628dc4918a01071e24b441381bb18aa293c09c887110f230347f88a9b0ef219ac5b8800d1d22174a62ac5f509960ce419b8ed6981b1f0441381bb071e34f409c8c4b10f208547f8889d0f262c52491ca370c1217744cb89d70c560ebc0f180511eee05540a98a4f237e033c090834d07be209c09c8949082a21e42318567064a37c233dc6090d422b043e08827082a0cbc90985f50672133c2658337072913f619792128823212c00591630e961d346068acf0f1a19ec208892314722b3c3c6881110263d744128e8d1052194c1ef819314ce1f243e384150676345c50184fd0c2a174419e849718a9345e1d781e30c4601440aa815308c647fc19290f71b7d248e005874d109630343a591630cf60cbc196920c89fb2aac4a9899b13b62a7427e8e01036e041c6e98af11c661e62208c6a1082228e456788111eba3a343298a671b7e3182208c6a1159e45ec40888251d1a194c8a3841122b919ee56784e504ca18ac68b8aab0d361a643c689531336276c408881303262c343e48853115e23b433d85b50cc6019c491467b95561a644ed899b0d36254c3c6881110262c343e4885311ce2a7427e867b1817165c60551b18b221b6a68bc5dd159e1e344a9899b13b618ac40888131fe22c343e488231a2e21e451c81b91eba4514533833514a12c360c987f90fee209c1658f030a922c3268bc3a5159e1e3440983df1022194c7f886090bba1a344cd89db0c563b1c3e490fd10f2192c0d48d631a2e280c8d891c1865a29428d8c3891291345e19281e300a20554231842b22453036629800b0e96303468b51ad849a428a68bd13b0dba002c3a58bb30966345c8d648f380d223cc33351ada022444a8d3c32f14d945fe2508bf8a2f718546894c0d8dba30328aec6a10c123ab4630920f0bea0ce419b804498c30cec630514587060daa689cd13230d44ee75e8aa2a2273af455851098c3a3fba87acdd91005433e2d18a489e570e94111829490bf217c79547998f321bec16788129fdb19ac8a38eed0cd63c427d6c0a90146273c25e84f69eff0764891481d812e14e215ed055103a192429682bc8433086415782e89e57012c27c4f018a6a25d276ed05520d93ab629a89109cc700547314e778ad21c6a72fc00f103d389e3308f009bdb386c41382f105f609ca27eca9d091e197c27e4d81847a1f540474d558aa21be249ac2b100f51e5e3cb8935015531f6296856498a32a6c4cb89d7129e19ec32f8d55187f153c4084c3387da397a606cbd717f318544194bd788fa314415f4b558966040c2fb467b8d362bc458886798cc200b440a43ff891e1e5c37c427f8ade008a130c103027d002e005884715062e24005827f0f3a1c3c13083ff043a089481b86790a5a3a24888807b0332383486743ff9712) (ReplayFast.packedGroup 6 0x41ba06bce2d01ad23467e288d0919f00f44674ced9f8a33b289bc9372469163e26c858ea1c3070c89b508583464212765cecb21c100161a0800484831ba4120520f8032483a6b4c6a71ad10e5604b8394a32b173c8ca50c5803e431286bc6e521ad49ce00f9040a08f1ad48234bd78c322f5a795c3271e5549ae389926a83eb1ba40fa52618c0247f2418c8311b7d41be173906e9d030e347404e2384ba388a13fc54104fd0aee04e82ba804715040114fe38b9e3f8a817c32f205d3ece23b8fb28b670b9c2d94fdd875e3f7292dc79d0e1509063e282410e3948663e18af08f9f1f3c1229118a2c302dc7ce4e978f3a1c24939870a86e7210c1b94d45891a297227dcd45152d0dce74b860b06e6344c92d43739d2e066c305880b0bf20dcc74b860b0bf249840cd8849107a401c6c3925b01960cfc0fd870d0e1613ec3d089652431361e52d8a831b0e458269bc7091a6e11ea93cc331044e0a7c14d832504c53a5e4248e96983f16bc60f5277844e1c3424c90749d2f3a5c1969276909b29ec5398a75148a27dc4268a709d2f296c41e819b24ee29d453d8a2d15063cec1d0880b0c421b3c53884bd18ba3a5c53e4c598c4a316293bc83d24eb296c5418e0d19d13a86384870b23063a82939d18324e3486c6fd8774a16b42d441b526f876a3b2a930c8491502212453c8a7b107a4982785c38b1e1549b61c089f6a27744ec54d40fd818a065c07e4453876a202a0cdc4531086066a934ca371e762b220cdc19b08a6499e4248a7a8337114c41e819a9cf345f4541419b8336114c73c8849145a296c3a28f3b150535ee6bd8ac8a4bf2b1c5498ab11dd64012901c30f04c53bae3e08adc98071f045644b898136480a494c5630f69066e229819b12522e248d149299806114c936819b24ce114c1d5874912523bb4422800d0c92126c3da85cf209524a6229874924be24a493489811dd61382936c19b08a61d3c19891a308fa003424b8779066602ac4855213a4262b22935cec70f722b5a934c33306623b5a933c7ab24b300348d1c66b184f185c2e8419b8336300e41e8452909b12f4601419b909a066c2298849200e12cc50acc5d14f921360cd84531cf21d143a1832d184e213450a50d59092296a809c57b161f154c2d0484d9d8e21346ae8b0e9e5f21245414b0f909229f24d4c233161d066e2298e790e862e2419689a924b2066c8cd861321962f942ff49a99cf22e244d487a112ca36fc83a84530e860cb45c489a91e661f043d089651b7e3cbc52e8aff148d3cbe3a1901321aa29848878a431e5e27d286ac7c115fe0cc48d15013875a189407981df21c126a638790130452088481b853313521fb486a5263891a2a5273cce79167a114a6bdcaa5152a12346bd4e79a4c639e422952658a5a19b4324526388a620f49318452a397472c53752639092498675e8a829ea700547a94f5981ee0eb430f8f58a4bf181492c4f199e32286292ec01d0255474e8e98a5ea4b7182c92ccb9b0bea01bc8224a15942a2a3c65c8a46a4af0dfc51e4c1da28e3074822c649208a194291ec22505d1114e229903900154896114870ea4031b9453d51e18b0e14e21aec35d103d464e6408a78a2bf404453a50b58136457a798c443106d3bae04d801d0a5e05ec328445388a620e400542a1854247826aac54d1aa9114e005921d001621042298ecf0ca6192428e8ead94f629f4372877d23a9140e2c5858708f6025a27ec60d0255114e27e8eeb0016114c3a892010fc23ab47f98d6917121c3c6fd8b0b0f6e140c8c98ab09d5b002c77587e10f6e13f4229875124023cc45c485031d5a487a6b4cf330ece19c46b44eada49e0b043d08df505ae07ec1148b0b012642d40ba8da10c96194c91e88411c4220443c988151b4229ec8cb8eaca43f21046854eeb80163bac90e4b0d90822c32775c00b09fa2e2441b88412222487c3bc8671161a36fc32580cd1dd548063ef8533216348948584c1d8d9e2e6a229c4fd1712002c90089651b7e43f460e84530fc23fcc927c96502b21922229c453150135a60b5864c983b002c27e8b8924021d1c4b28dbf1e6243f426f8d690c92192c29681592246168403d81950332210436d8629183a1f846854c1d906e444492787031839493e8888779161935a64b28dbf228e17fc6b4815901960104306833702553cc65c48f0d057a1d42756d23912fe284452f8a431de640440168f3110cd140e75685031be2070c09280410ca207ec3b3870ea32706a45128a6d159e279c4af919b216a368452b9193047e312420b872106da1ba480f523d94c22c9451942bd857a48061128df486ef0ddc53387b914d147860ab83c8906b4784900809488a720dc21c843708a611448888ba5002e005438188349aff1b946bf5235937e004a912c53312e9487e799911089fb13f4005921d90822a0227ec00b108213f453d45079f461a7a27ec00b1082141c27e41c1838207240a944fd94f21b743c680ab09fa29ca90cc64b0db63ff40ef8dd4880b101418f520f802a005c3c6890aa3170e9410d835e8a0f1d2c30a8b710cd6462c0de86db0a0e2fe28c5c66b231547c61938462a317462c4e651d59afe29f22e9d1230ba547265518ab117e228fa4a8c33d012510be2178950a31b0da4524517f9cde0f9481a515d8c9617640e29122939b27343255111a25e)))) (q (q (ReplayFast.packedGroup 6 0x2e0e35c87df0cf5254600a8019007d24569478951122a39bc0bc8b82a493186c5cb523f94b63ad451651599dda1dda5c1c6b9170545063ee8fcea27b13746bd50f1966a370c1158079095143ae65384791af521361b9884d001942c63ee8776930b0eb44c25073887e40a2836c83d050b21241424c2b949631842f349e58b121634395484d8ac24922142c37313ca0a14615906d0fba0ad4426506d8d4e342a7c0c62525850c1e18383030e590c36184830d0e5930ae8ac828493cb0a141b9809d248a16242c6872b0e7e0cd44f24af99566290452c8c2d14150ab65418e0725950a1619d884906e60ab46158843050a1cdc3d5800d15f241ca142c84306e60ab404e8c0d194e1924328866d12ca05e404b84d708f61cac2c08285066a097a142c65315020a14258822518e21c2a5bccb79152d0a163108519050a202a785caa525022aca615c5330fb642c2595ce0715050ab619d8843055a0dcc78587370f561cfc1978c2b045e48fc59590eb1f020fd48c28177066a41b2595c84306e60ab4615923f1e161cfc39b832f045e1eac8998b2b066a2a04836817707b6461463a91410c920ba423c90f0a0db30ac91f873f0e6e0cbc11788430f561944325847912ca41b415591c307b92cae42183df1656194c89e511b94f22cbc53e4f0b855a0dcc9258c2b008a49fc23a89651726212442191330ca626764088a8088971eec54743b39c122b22156c33b06e6446c39b873f1086112c4d2832f00ea0ab419e8101133a497c3ee909107663c2a92fc99d0fba342a4cec99d0a6a2652156c2ad12a1446e42183730896269488d833d24be4a243d0853500321f744ca52cb904e2a0a618c5870b0630c2963cd7b174a2cb439647eb86261faa945c7bb1e454a2602180450e6149fe324864b02ee35ec23c804495f3135c57c527d8032005c95a4d179a2e29e292fc33d24aa256400c8017008a4262925c7310e560c443f55099a132111a844c4cd24e541b63f58c9e9b231eec54f4d7b8e623f343954ca78b0e160c3954c0d8e5a162c3984afb894641721b9c83d06e5112e03c866d20d90dce424844b0d420dcc4218afb095d2c7e6538ac895f71a84803833b15f6132c19e804495f71a8442190070c164a9c03786530ce225947a1925288974a24424844a9227244c50445038dca1d7a225c32f15f60cd4281841515062c042258313061621363bb8535067a3032225c44b0d4e21346c889652599140e2818afb908612ba281c5030c421d0c8448afb00a635ec04e8f2d0da21b2c58f925e9af72bec84485030e860cd493e924a95f7140c3a18afb067a303424c8b9312ca35ec8a04afb8a061884691908924fa342c19e833b15f6126404b527d8d4e4b1a88dc6a724a942262818743211249f488d525f8676497a93ec33b067a497e6e184990129446e3a1911b2497342c19e924b09320cec04b524b8676370a88dc6a702ee4954966896524962e4a844c3a30e86188402883b52112026419e81332235422684481ff04c53c2e7e18e631ea649f47858e6ea227007c6e145038a064a22867ca6514ce29bc75e8a6c8a0721242814f4385623ccc3ba45038a0635ee346927e8a0721242814d4397261c242ac807a87670ecc0f18625029d31868678a4a927b444c555491394063af4500484d8f422692281c843109a497c28189131af5140e19d850325962c7a281ced70a6a36fc33684b1132a260428184e092274a2c53d484d909a194c489884324a5213619a89130676449c32581710c922c7c4268133127a14bc29491410b422e4c19787451e86350c6b681e50c4a20240a84913922619c44b28f33237a0ac419d85330a6a1dc419e80950fd9244e6df8b1f21fa192c836833b07b61e844894b938e1a0b94384484d908605dc426925f18c235ac5c98810a59b05dc8ef4c61909a210c1568c60a597194c89d8a75259329c44ee8a78a58b29648fd8a50a4bf497c5675255855a0cf492a42ad8132026c156484d866a4b1442652c782ee0cf409781cf0da6192a615cb1f0cda30aa962c1d902ee0cf431292c31ada192c328833b0ce2460c19781011b8620240aa52c3876a355a960ca39148228fc75e8a36a57f01dc03a87b4a57b0c443bb52bb92ae267c4ef8b12a573253c4cb89d716254ade2b187b0a56b011402085fea56728fc52b8a0925630e0462552af84a60a72697cd8d025634ba956c0df02814aae03488d509252e7e1d68b9ea5530ed45cf4d238742348a801c6512006192a130c2610bfd4a9e2fa806f0c914a962b084b0a5274a8c9498d0aa5474a3c94a8016a27744ec54e4c858ef23212950c07700ea1ec294fc70f001a1c2a94ec01916e521b625f886c809b21745fb804d041609e294dc10f06d94a6694a8ff2a52f4a547a9928f867a4a3a94ac33b2527026435d82ad12a14a4631384538e92114a156c53505594a3e3f082b5181a14d43bb5113a2262aa28fdd1fb14ad407e088901ea27744ec552528990924a241b9868d246d4a363108978a5173af453c528986e61a945415287853e0a6c1818262a50b06c4675528386620252854c39f21514a065f88a0aa4fb005400c927ca4ff48dc5414919802a006400b8918a4fb005c4b5433f803a007c19f527b864e08947ee524381c2170291ac79104222cfa7eccefb1fb141ce19e9242a0df16948394e2d8b66) (q (ReplayFast.packedGroup 6 0xc6c429481d8d4a0cb440e4b9d9fe2336c3fb4835a2e21c145ef40738f2601ca382c1b90d3d178e4208a7d206a342441a846901361c1419d85e286df17ac5ce836e906b40d44208469243e29f40bb86a51a0d162e83d85870b1634648a342878efa1a945fa8f951afd051e352864b028e0a1a234c839108202643528835088640a419c9047200214742345047866a20d641a88391082411c540907314fa1df453d86e523aa3b3c28e91c6a0e72a0404c809d0d4a163c85a8b6714fa1df46a786bb2196465c5155047908229f404c8835067a13f42598c5d10821a948398a7a89fb1a945b384fd0be920d64208a750022210441a8a7314fa4804808503590823ab641c8a80906b00444208099013a1a9483987e520520c3c41a90651d59409653e8fb514f1149623c84dc8797026c26d83cb0a4a411a80fcaa318c62a6a80bc01524f91d9677d87651fb13b7669e886d183e3b744278245082e043c1b841fd83fa097a801cd1f0fb211146564f7d86c210f47be925525393fb67ee81f704c53d8e3be85a32022204c37586ed07d20f9c5fa865f1f5a10647b14fc994960e0c51943cd80320f327d6c86717ee215476e810f1cb53e1e0b383c69e97080c94f4f0784ae36ba3c0c781063a1fe276ec853109e043c7d14ead94e629f453a8e0394f236e62d18fb49a4f00f401c8f83131d34561288c0c986312342e14b83952212345624b0394e2306c53c49519992350a109c899042520d600e873508f240023d2c7371af50f3600a801707990ee62d188030dd23acc80f8e0085ab121c584878282f71d046184147906a1942062c9b71c2226ca008c6a500222dc430a8147018a3b620a3c1470d4a19ac324852d00223c345b88dbf02f640f48cc832f224505ee0a386a516e2004478688390cd62c0c6df817b0c2a254423e8b83012640940de8d1f0db614243528839028e19ac5819295002218545b881bd1082103c36d8591107a3c340e1924f0c9214b46df903d066e3a440a983b905aa1e943db87671bbe08625c1cc99002e0114743920a82f702643f08b8302f531de3c68a248f4b380c3bc80ab146e29943d28ac697ff2b1c5d88ace97f32ac45048a3f14ae0e3c5ff417b81324a3c0bd4b8380ee01d44ca87b50a6a482259bceb514b52c8e3a38db8961b2b3c51c8f5d14cd273690a901713e1051e008866b0d4a18545b88f0d107219243d589511992003404d859d0b061b6c28c8841032a07940a38ed892a32fe40084915844a0a5a422c739172520d62c1847920051d2e1d78d268cf7088438745d38cf6299a234cead15010fe62348b3700450b563a58ace857b133423d40fb9476353c51f4011907a40e42e986a50cd636fc5b880fb07f20af4197819b108a19ac2e986a50c9214b46df8b0316e200443f082d48023174c3358b030d4a36fc00a80171082004216ac8351e6605bc94142bd87f2174c352866b1b7e2dc407d82bd03360b54422d24f02ea1e84415809285ab03ec35282bd0336174c1fc866b0c922c0c41c8b7122463b6430c82d50fc21d9c7f990351cde3f0c385838f04062d1216ac6a50cd6192415e8b7122463b6430c8fc901f620e42e98b030a5a36fc2da862b243a3eb416a90351cde3f0c77d8c691eba0e3c7a542d5906a1de458642bd907a1a942e983f90cd636fc5818b7101f63b74947833d02ee4a8c94e82b10f4237c46b1891911f623341b0877116ea1edc84584bd1e0e33ec390886d05222ca416a856b1a2a0af21fcc5d30cd61a946df8b7107f205d404983310d4a174c3358b030c9214b42d08b7107f206f436d86191b7e2114774474b9472299c8fa8ac087f31a942e9866b07f20cbc4e643f98d4a19ac1fc89cd0ba50fe641e80fb0e963fb42e986a50cd636fc5818edd251e0fe49518915252e0ac464c8d6312322544845920f0dba3e6437d8e6304060a6480282e11f0d27366df8845139920de1148df487f31a942e98edd251e2e0c1fc92988f4b3d7463487790ca61dbc6df864b0a5a47621fcc6750f4a0fe22e9c6a501f619ac324806f24c221042e94261896613ac130482b843e1c2a171cb7f00f6207c171870a8d6b03dc1af467b94720f9456745d3a2ca03ee41b80fb0cf61ad42e9866b1a3e2c0c325915d038a3ca496345d381f620dc35a8d1f0cf620c4422866b18ee2dc430081c90ba519ee3ec86b520e619ec5918cac87971ad404e84db103a20ac1e54f23958e28fc7a68a24906f03ec33586a516e22c0c6df8d1f038a13745d28e8681f71a9407d8f230cd620e432486b9994e332438492a11a8503ee3358f231e521a9435c883d0b6a18ac324864b019a45744e685d90ba220dc0b587b72236024c294807b058220e4420861901f60cb4114870f0ef229fc834916f1502494c4098a7d0326270c538877f1cc9446e00f81fb23c215643874f298e020032791c66b0d4a1ae4324851d1dda20e44208f290f6e446c56a8f23158d3ca68ae88368d772a047ae8a5a8d733ca43ec928f0d7219ec68f844119591ae635c86bb19593ca6352833b0cd60cbc19e91270c9617642e881711e514b4e19d8070a5a30fd41918462a59f127c19d833d2511328e0eb8ca2a59b09546d7528194f249fe53e8a131d2628b291fd23f150142d68228539200601dc7fe4c3184aa1cba40ec7e321690f2e80083cb1862207292fc61f2585) (ReplayFast.packedGroup 6 0x2cb6356860b0bf112ee11f84bb0f861c822a2c811102a15140c2905a9383072c2fa48358bf617d40e588349223244482149a58c0a358459c49118136072c5dd8f20906b410c09585d5003a1a1c25540c38bae42ac061801d1672456c2fd408d8f1e02323a4ca5918ca2b42323c25716ad132619e92d2896f12dc25d8af4886f2cfc3fc89b10592099c6e043798dda200a187c3b32425050e6538538826738ac95e411d90b623742d18e010bce331c00484c482372eac654843316590106311804082330ebc0288fed05390106020805117a501064238143023204cc090811d0c46132409183af00a2046c1bc8325061e0a54795821b00f6010424a852b12210de6197844c823710dc6f884cf06f104660a18623023604cc3a387ab0232461a1bcc6bd0be9046631184c90266048c208811902361d24005874700a2007c26583790a2a1254838807b04463cac8e1826289930ebc07984ad83ba2c5a1bcd11d08f6154c2bd853a828704cc311805106f2461c26585150b3e188c1d78143162e077440e4143875e03cc0a1893c86f304cc0908123023a046431183af00a20de40a181dd095a37c440e84950082086c8d644ad813a461c00f849504c63cac03d43798266104408d8747095a048431183af00a22c5c079893d092a47fc10d91ad1be21aa41bc4133865a13244e081d7066604ca264c623075e014426481e31a81002e008800a8993046c3a381190c46040c1d780510392075c58b80f3127a01e426484b309fe191c34188410d4b44ec7c187048c8f072c36d44c9839224f426491ff092a167c28a44c9839224f40e58747003e0de2230c5a50b462a9a1bcc59f0a2a2f7436d411b8232188c1d780510236026c090811f03ae49e44e08379003e3fa21bcc623075e046c0eb8b1701e6048408c811f00a2026c79692870446167c03d411b8232188c1d7805106f22c5c41a86471be2133c26486a50036046c13184610539191e311883502320ebc02883251fba0a7410d82530c8e047426585f325690de608c8623075e014407580f302860cc48ff83790a2e13242658df102660c949574379a3fe1254838807b064e0de208cc623075e01443a08909023237c426888350a3203ac2c08bab175204ca08cc741075e01448688623023207240eb8093162e133407985190a2e156c49ed07123e201ea484c255064a0a721bcc89f053a118c1bc8262913f027404c8325053a2e942314835875e014458b85190a2e07742ad881da0e242f403d464784c6027404c86468e0b24f455946a5808204cc10d824f0535191e271801d0265178e1c78c468b171e0c10487870dbe331460b8d5507da200c43385b11cc9141e39c870889fb169455f44df8bf2048480b43b187623d041b943b187622a0a254c1e905de0b2444f44698e6e303483243cb94863d7451441ad83fe303439687dd0ece3a6400b419b9e661c3c1148221206e155c03d4175835a06ac1b5415d8dd6200a0a3caa524c62b22092cb831541004641e80112071035e114870a8023051c06b8533024a05742b3801110822084315903514ea296c4e18a73127605d453d876511ea20d4538859d1a3612cc7c187051d6505d60928d330ef220720aec6a51839049629987df0d4a2ccc4d286511e0231f206bc14701ae05d43528839024a066c4208a8114ea296c53d801114e6260c4e18755104218ac1969197145a30cc0ae41758d4a0b540cd81750252405a0aecefb0b462e1c0ae876485db00bc1b787f685ab1f84798419b9a3e110c80141258d4a4a3c7be40d7828e0bb44208a4500221a94420883905aa066c06b8175208a14d40818a8114b629ec0928df10fc2344420a8ba5060a46d4509836b06fa2b8c834829d052e047410d803e824b1a940e181250c964ad43298c69066228b20bac6a517362d9c30486cf1b7e137a06bca8101ae29120aec8f5114e222440186e70dd2213c7ce81b11c92057428340d794ea296c4e18a73130624ec53d85a310063bec3b280730dce1ba4427810f1f06035c7d1817486df153c2a88c3a85db051c176884105aa40d43528d1f106249940088afd09521f641b787790f1a444453c436f94b61a9468f8831105e2044329864b038a2e948658e8685db21045228011028e210441c82d50d4a347c20a883115021f643898755104218ac53a8a5b14e60dbc5718647070e0bb43bc878d14f20be639d8f2685db168c49d89c30eca3bec0398813111224241f48b1111620be43fc831f05de0bb41e542f98aea1f5c17c82fd07970f240d8837086df29d42d1893b1306270c8af876506d20dbc119810f20ca3d2453c42d5a51e4a4a143c77d0f0a0b546ba4147828e40e20bac71721be0dc20a3c84114fa178c0a38841206a11a427e8175050e29ea0bac77d14b60f2c68581c302ea2d9c84d8331105d13f62f18147206a11a4352817902ee405c2c584fd0b0634248a3458b8d4a162a2f1c8410bc629f2492c019002a005c49245e3908229d4420801114e6168c2f18d2987c629ea2f1c469206a00442f18f63108229cc2d18d291f2a342c81a88410efa296c40ec81d105d3e561be832d145a368c1c78257214227da694c841002229cc40686a515c6291432390250e76320c35c847d1a5216fa7b1c011108229cc3be893b1306296c4e188131ec6465c68cc32d1489341e2cb87f699b7))) (q (q (ReplayFast.packedGroup 6 0x2af2416ce75105a2bc2481c01f00f2158481b48bf8fee1fe42c98d4d21be22fc57849019ae617846dd48fb96ee36ea46bc0f7119b18645a347899506004453b46658eb229ca0f9d05503e5117601c803b06da25ea223c82505fe20a2222c747176910d652c8fb714950f363a1897d094a3f5c28d86d11d4902b62228014813f15842e84045891a27e201fc5d10baa15843f440199a8e2a6a00acd0b002e006400a8035129a02b441d9092806b11747a9809f1ac600640569093002a005c02290990e72246422387b70022275464c8e87124a00fc73188fb119a00d46f8877d079a1fdc40981930cae15242c9896b1d7e43645ba8b110636342c8458af10b561a4c2f48111021625547e1839d086911760569093002e005400c801113aa011404f8d6319323a1c492803f1cc623ec46680350dbe1dec37d820d040e19947f98cc5182e064c6aa88670b62200a056c821015a027c8c28d62872b197c3c48810815b235c412868d015a19947f9845d002e005400c809f1ac632b464c80450e62235c413839516e6108441281bb0d1a0d0447d88cd006a3edc34c890115e2240c4b5866b0c921d9c0068ee9120b18642e84903925a30cc1768b1091af027c6b187b7195911761ca8019205d0e5601f8e630032005c00a890308ba1054002841b1cde0e544aa445d8032005400b809f1ac60114812882685e30d3c1a5818f05a6117204fcd0b002a006400b809f243e424c01f8e63222e319c00c8017002a0bc44818b491cba2554665839485e3487c84982f116d9231e32b869c85e3487c8498c5305e2005c00c801511ae25ac88b8c67007e398c90f909311f6233401a882303763bcc463929d070e08fc62485e7171e1b9c42d836d10aa23f405a8f6d0d39231e88b8c67007e398c90f90931de6105417888d3002e006400a88d712d6233401a8df11932360411e84210e3a255440086e7072a241442a8e6f1f863b4406c8e151d6e170c32f804909250bc600b8019002a235c4b5911718ce00fc731921f212623ec46680351be232645948e6f071a30cc5a483bd160e363441281bb118e08f421082f10e3a25541398801120a082c7e188670cbe2fba463c8c710e6109476bc23f171d363690f9093002e006400a8b2916922c1c47d80350fa61f54439842316e52d26737803f23112ca690f909316da487c849803f1cc6006400b801511f600d420a83951f9608fc2108423171e21ca583d21f16da424a46bd11718ce00fc731921f21262c1c11f8b8f070e235c00c8017002a23ec4668035100646d44a486e90dce10845948873169221525c7cbb90fa615cc3904b49a11600fc731911718ce08fc1c3836d020a3f0c3038fe8965325247f28e4110e52c1e00c8015002e255401f8e63243e424c1968e6f16e60014481490b9002312441191b491af200401f8e63243e424c00c8017002a23ec46688d7211639042d785ad12161a6c2ef92229217487c7ee48d7802e006400a86011b1919964238d0a8bcf08fc1c3871d06da0da40db86e70e423bcc148810d021e102c42786651d6d0ca6170832888df16ac34888d70bce11bc291403f807e342a056d017211500fe01f908b0032005c00a80ad1f4e2df480b47ed96a216ac5f584bd18f61a4c594403f807e02b64209092807f005c00c8015013e02b42728821002e006400a80451932203401f8ed70e821cbc3db88250d361a6400c8017002a242c47d8035241e318c3fb87f90a92165c7818b06807f02b401f8b490fda39046b1403f8e8e005c00c8015008a24947f6869112023c344b5803f062e44923f6c0ad1692358c3f6900313a91fb66b1874709ca208400c8017002a23ec4668f0d12d600fc18b83270fda1f0403987fd10ca1fe42cb807b0f2a23a40c08b10969302b400b8019002a011464c8b48815b005c00c8015008a326448c901d171e211c7f990290d361a6484b82650032005c00a920f102602b44aa832d066a45fa056d20f1026006400b80151216318c0c988fb006a04e4578885311de22bc056866300ce165476440ada41e204c00c8017002a242c63181930b46322400c8017002a242c47d88cd006a483c09c8813015a383a814c015002e00640228825204b1edc2234b8f8d2216ac00b8019002a011447d88cd006a32645c58f85104a3e2420a81b70f6e0bfc918872f15e23f2c39d8b8f1215407648c8d630032005c00a8e41097a23ec46680350f82314c65d886d104e1a6c59484152462255201fc019002e005401f8c99053a0a641be83a5075e080c7378c4b1f85400e3488c52886b10d41bd500181ea077c0a64d718b3e35c27f6cc991a6a20946b187b70e5d3fa600b8019002a36348454fdd98a6424a727c6150cfe393a7cec075056241226f3c7a1203905762d6815c9653043c59487210e3e1f146f34f958c32391a69cc67d1a713df62f981cb1af52706196833117ca426c4e04f639b6e40fc3984f31871e0d32780cca909b21cec19c8337251139261c3832d14b135861d08d56834b16cc0d2855f08ee490403d4d33893e17642d9870e9a37274c00889ea9a23002405b906f017234262b7852283370ccc198832f1b1a127c0cd8e4699fb3ca48d14c7d8c2e3b625b3c6df14f9104e209801108c32d9c2308a96988f46dc52d4c1d8b862eee549848d158d2d9e2308cfc967f2a04599c65714e5) (ReplayFast.packedGroup 6 0x2d9c5b4cc7d234619ac5b44b678c3e0ed47a043b19cee2ea2118ce5117c60b74118428586e60044142884916ce32647f6862107613fb67038fec96cf2124421913314f229cc538848d16ce1be27f9c8491c0d3fb662388269dd30cc47744fe995ae2b240a38c089fbb0e847a04fcd89b21caa7e5c7452185244e4898a0a9f8727dc516838b14253e9e79d89f49efb1b7459d4f7394e627dc84e8a2c9cdf1f7c3f080149a5f39bc51b4d01803e0074680860f09960e842fa85fb039634ba7a9c1ef17f93d1e9368a2c96af09445ab4ee9865a0ccc84d90409d570c2c74a8525216120d62fa85fb106a072c82185d69d33474c5524e3d9c7a28da27ec4fd154939de307873d09a63aac2c685849cdf28bc60d8a3091c715bc15288ad11c6022c34b827e9cc7127c3874df18c222ba26e5ca0d1b4636844208a271e76363619a8a10868f0d1c2e14d818dd2200a022c04513f5350e1988d4292730ea449c4d638756089c17c829f05c2089c7a34d478e12127403d46b186620ccc04946af8d5e1ac2312c3ad0c4a27826a1c32f066640dc23b80928d631ac400a4d0b8e6e350a19ec33d012533fe2c481cb002933561cf909e999f186c8184ccb8676370c19e849f012533169678dc281cf04fc0a080b501cd32b660687311ace45548894ca382b23a6264cc741074218844054c678f8639dc3fb4c1d8dba1b8c12444858e6612145884c178ee2161c3ba4af38fb62bca5bbc7710eee156429b49e589b627947904b73813602742244437a46a1e4421b4b2995262a2c75e8a8c8d7f1afc00a4b238c2e10e42ea8e47160f03bc04947d58faa107441349d58dce372a4e0c4a516451ece00a825920ce1f7418a47278d5a3dca2f8c4d90bdf17d435485858bf63df42fa4439a076421a0dfc1bf0db510b62c2853a85cb1c2c3848229094e01ea161c0f9052b1a042ea416186660582144ca0b0f762812141c01504be4912116c73903890756172822c838b27946bd416193820712038c04320e215641f985b300d6211c2e58f330ef247a403841499f8a253a038c3f320e214f41ef8041068209940a4802700e2204c4f389a715262b1c55e8bbb14da2fb470785a51b261b843718dc105860b241e183c70ff21ffc0b0816305fe164c57a414987be01040a480710b4a204c55e4149902617c2038c8131545010e03880eb00860cc4049404380e20d6c02184d708f2136403888470b963ccc020806b074a07543db87d90fba1c8c394801505360a5c0eb8149064e1ed4494855d1d322d0c230872683ab010c03881d50e5a11e426b801f108e0e94197877712ea363c5b98295064a47ca0eac04308f2007c12a832f1b1d010e03880eb00d6010442385cb1e664a940ea87db0e6a094467f804283ab01c407580cf00d6010442385cb1e664a941d287790bde1cac39a825504a20a240218283002a07044c08415085a10e430684610be21ecc0ea89cb1316250c54c892114bd075623085f10b86075432b8cd5156917c660e8aa28bdf01ac02088470b963ccc95287670fba005423d919a85171f6c13dc7dd002901c60f183a5108e172c40e855906be080c799904b125201ac02092a50ef22c1c192828d04f60a2c3968731181a052c0aa87b70fb21da4259832d002a040c2f785f10392070c1ee8461165227543d991d31f06349c0384b0786660e94231918b00822c1a5b9d03306162d26216801496532a4c5638e0f15452c1e0498415065e47a423d903321361ddc23087b70fb21c9c4ea8abd15ba1a4455849d5904e1eca393c727104a1ece55f8aa5028e3e3a393c82515b9172e03b8075080603cc86e87b4850709541418ca300290dc6505838914b10716198909b0bf502560e68cce8127024c04a4097821a3e22038c9cf128e2754558406b874a0cc4199806b251201c44238097093e15843d9881d01ee0d6c0e24097908e01ac0388c830f5501ae04b88470e821cec2b084ab0f563fac050806b0e4a03dc02a8f2a812f1d04199833106e201e42ac85630bb203dc1ad8055108e0a5423d919b012b025c04a8014852b1cec3d583a50e4e1c8c14a83251f8d0dc639d8371108e1eaa1b8d0710e820ccc19883a50ef201ac07c80f7160a01ec02a83271e5608cc12a87270086260423d8531002a172c42085d10c020cb419781db08c610541b88aed931e273c4a38ab1156627565308921154d0dc64ea8a0b14b204341b849d59f0a3594526900d14c51e8e3488d728b97194c2e581db1082118c20a81cd0bea07564089057156101c6035835b066203e458280f701e20e9494481c500e201ec193829f00aa133415e87670e5507162b0849700f601545764071a28201e42ac8fc708f60af43948055053501ae3d1914100d641341d2904b233e1ed2035c7a3074a412c3ce8b0500d633741af918b065e0ccc0388dfb0bb2125c23a91590e621f6c13d8fcd03aa069c0e284628f470e9482587a3160e2ca441d8b0500d63374196835f034e0cbc1468463038a11323d1c73b074a412c3ee825513aa412c3d18cdd0e6a3c542ec4b078e762c1c00a87db165201ac8c5832f066601c42988d8e96531cec1d2904b13ab24a44ea87b4960f0e9482581d5160a207449489d58ac217624bec5530edd05ae0b5864e92d7195c552495583c6188c3a5494d954a195c55f49259542195c55d49198d22)) (q (ReplayFast.packedGroup 6 0x1e840648f33203a0ccc00b809302de03bc5b886c71db1005e3d08965019243f4186801505da1e74799901d081e005c786815917ae002c008877903f6015419b816b127e105c1dd416b82d645da20bc32520ed05ae19b8ec31b422c3440990db0f8205ac1e58bc71c4225fc2f38a10861b259465142ed8f42407406483330d6103260ac840f0022005c3ce901d01922b644d18adb14d62a845668aaf18a6385c20b40c9819205642078011002e002c3ce901d1e6606043d0879f05da299c54e8acf15a22aac4a989db13363d6418642ed92ca18ac3bc846905da1306693898a88d300445378add1eba2a0c5208e49144e089c8cf92770e1a460c8ed42ed86fa06043bc87c105da279c5368aa3156246bc7208c53035a1a6c47787f70ff2209c5408e1715fe00bc18b841503c2216c3338b6911d630d48e48a3f0b2e03646638c7a85db1f040c0877910260bb449b89bf14be01cc62987f70ff234c441342ed8ef220443e08efb05da10662a487f685db1f040c08779083248e471082ec88331f040c08779128e273c176cb11035b1fdc70b88251cce209a064c1590022005c3ce901d0c563ccc0c08779019200ec0d682ed1562251c55989cf155629843e088251fe201cc77d8db1104d06b652f8aa3154a250c4e581ad15390bb63bc879d1e660604008901d002e032431582ec882f278c4ad801115b61a6c34c832b90a61d92176c5a3170e0bb45378add1a362b440398efb0eca2c4447a88e9082e3fc434f81b90bd62f7c19544179d6645c4260832b8e32341a176cb870b4600ec5c582ed14ce2b3c4ed830d9c2e01cc77d8dd31b62337a176c5a317162e1c01d87c116da314c71082ed0fee1fe40dd82fb10a621cc4738bf71146165c18e82911b02091a159cdb119be214a0acc7a112ca3ccc8a386a102b2192c29a820182de024a064c01701922a7400b879d159e40745338f3303021de440980731df6174c4a989db1336004456882010f8e36c41b491c0840300445688aff238103263ce8011203a18ac79981810ef2032452f8aa3154a250c4e581ad8f821fdc4088efb21d90326008879d203a3ccc0c0877901921de43ce8f33030218ac008901d035a08041598f5d065a2902159c7c1104e00443bc879d0c5608047998181083a107c3e088250fee3fc405480731df61c84787803d170e21e2100cadd134e279c77587f7104a3fc439088271c2e107c43c8853005e12f474141ad819206b456e8a57239a0da20d6c1ad1356346c4b18a5906d2106420b876510a61f0c3fb85690e4106b63e087f9104a029c78180731df61c844138aff12663c3a064c937137e29b453787c1104a1fe4781881300e61c840648826832b3a648c64159881e005c3d08965203a0044799879d0ef21a8487e864b032a212c19b86a10c96007c008833102b2375430692a70bea1b6c2c8850121c20ebc8bb9181035a44d453741ad82d6299c3e087f682d73cec5148a0d1cba28e20acc5f917e617fa00bc79d0022103c3d08965203a18ac79981810f3e1de4186816b035a14cc3b38159002e0bac12c82010bba1a8457e87350c96168419892cd0966065436d91770c1a0cdc8c091a11b42204c86d80730796252415984691b76284452e832b145511a65e38039020a11a44df8a1114ba28ac0248c4b09ea11fc72544699ae63cec7f889b710f10ace7d389f08403005c12c801f20c905660d687a102b106b618681ad056608043bb42b3861a1f6c6b48016835b0acc858416b861a1e844b28f3321fa06b40b5833f9d4a005a0d6c7a112ca43f4186801f02b21d9c00b8259035a17443009064835b3ca40d6430d8f42259480e8f33061a3c3487e8333012605bc077864f0bb23cd40ac8f2922790cce29a849f03e50c3600887a112ca40747998333012636fc29a90f70d1a1a848ed864f02661f740cc833f09660c341968f0708d10cfe4c08f290e5d0c3680e853521620044259833f061a1c0c1af8c2b09ba0e9c53a8eb314e5137690b8d7322cd0cfe80e833e86671e844b290fd1e6605bc32586a7002a1a843278767003a1e7480e879f0ef21fa47f5873909ba3a5400886a10d1a05bc1999177234235ec1e585a3102630f41ef8d8b03be34aa6c5cd8b242d1fa60b789650c961a9c350868d0fd140a65588eb3154535ee5598a4b1ae629823f4c015002235ec9668333096611a68d08eb31d85103e3d08965203a3ccc3ce846902de192c19980c710921b3420781a688d31e844b28469012636fc29a90f716460dcc39b830d216111a63f4833108d11fa63d089650f3e1fa463e83730e6e06b2752d067216111a63d089651e66193c32590fd02b21d9c34686a1002a0cdc234837317ae3a9463e4469803e09642344ea58f42259487e901d002203fc75291a322aa36dc8958f2ea04b0cec591501d9e6605c43d08965202f193c29a833c9eb3168c5c5433d86760cf27a3c1e30c461b6a5e8c0150fb62f427a0c801102216dc37c4c65a192431a60ac3870bce319460a811110023f942ba851110e539de03582f89ca30f7c63746139ada184c7ac4be39dda02847dd876e8c270eb43098fef0da6317a1dac61315d20ce41da4b698806118a1dac33721350a1614288430f5649641428be3076a0eac5b44be3850a185c40543a1850a185c5f142318e7e0e841184c999e8e29125f1c28516de) (ReplayFast.packedGroup 6 0x397a344c68919ba2dfc11487a79cc61ac2280c4d30a011d3e03c87a71921140639c873103fe4102257ce250c22048411685f48533089414c42838196182c14184af0d8619f43408b391e42015c78985d6895f3f4425784751e6a032c14184ab00ee301406344af81960a0c79a88431092182c41e90070bf62e7c35486ad0342005482185010b0a12ba280c5011d22033c7e1874f1d2a481c3ee87eb07ba2a044ce90d4973f024460291e497373be456a499d9d6a06b4520482ba086497425585d68507182c0658283200e17ec35686c31e6a0cb48214283908620f442490c1095d032e3058283075a2e7c0658fef217203dc36986c30cfa3b2c78a8f2081970a0c5cf8849107a032c378832f065a2a0c70583d8876b269476740cb9086212454088430196212453c906d134a318a065c843107a032c1b9913b076a2b245688f7d157d0ed60658843109247e2065c849107a2a0c14183b50c16210c86a884914f22914540878d150220446b98aff0ca626943468e07173636fc19880ca8507210c404883d1056212414185018e7e12ba141c809107a0a0c86a917715063cec0d64283907a20ac404874f076a182c6b68a8105062f2c0908a790f1a49fc40991b921220f7c19d84d90b1e327c39a86a10d9a481c874815507ba065c8174283901220ac3a79281076a182c8dc833b09b217d42fd86a10d5a0a0c0a29091240e25643bc915920a61402415c83d0c1620244248843255220ac54191f9105f17c48dc482ba1aa45dc417878d24d1202630592c3101221244218ea10be241cc66886530d8640ec2fc88b710561de44ce4cd19086182c40585f106fa212466880cf01da0cec91f50739012182c9618ea10be243c40fd8b34a0cb06841ee4ea18c16210c424883d1cf23a8435092a70cd60dca750cccb0a021de475090649013182c9618d6d109220245e58103024641ca16dc2db07b941ce51686f11bae284c522823f06fe0db2832d19d15012f2e5e585f89cf339e486a4dbd8c6635fa656c7c524312f8618991288f4b2f842d04259995a36f404e809904b244f43d2905788ea370a6decdbd195909c64ff80df153106b682b8a370f1a204c1f489ad015e20849608a0d136e25dc49781ad04e236044908a3484e3283451785b50f1a26dc4bb892f124228d473292610a9a165425986ff0ffe09bc27941ad946e1e3440983e9135a02bc1de8821258226dc4bb892f1462197c3ac8b11146a1a846c085f5145e12cc26c848d035a1f243e38e0f09ea2bc4064827112920f2a82bca370f1a26dc4bb892f0c0218243068a31145e27c45f6876520ae3d124b0c12312c238946b6505781a63d2282ad0d5109245f2826ce910bad17a62d58693021617a280dc6530db53eae354901a8d7f1ab47d542fd8e3e0bf438d415181da054235ec6bd0d7d412e32e862ca08f16ac4014e6d821a39b2740c0e51d0140fe35b86b3002940ce2fd85f5024207127fdc69b1ff510ce2188433002940be81781c3003540be71481c302f94096300901d89b617d206ac0d501813da65fb808d04221bfa5dcc55f0955217e5dc87d31ed1121603385510a9212146f7885e8dfb123440086fd17da083c10882091bb221745fb85510a96171c27c80df00951eb61f587ad10253fae39d800a9f9718345744fa7870625227a7c7d316c93ca630c85da9e1b063c7b64ec38dba200a752c6f71e9d39760db88289c931a3465e4d8b8c3e02421d8c73d0761360626991fc9af749c494f47178e2e0db22ddc2090b763c6a6b4c791041a383a698c52b016534ae52f8fff0eb1183e3078b9700a6313c26986cb200d341e2d2863d0c7634440b280870a45337e1128682999f1ab40908e34998f1984651c0dd0b8130fe32f8c3f187531ce3cb91ee8be71a342f98faf1049319e06c834e890b38cc37d86f904121212615cf3305c92fce301903097af01ac7934bd18c3217545b8ce4701d92da62d0857d0d5217d258dcd7f0c5e2042216c60109b2391c6da85f50cfa10b2273c4e70b7d10de0338436961b1b7463342bf80220afa573c01f1f9505e63ec876e81e32b9c064409381e2024a0b6c16d012505ce0b98092824f049c04940e981d2024a076c0ed012503ae075809281ff05e404940cd819a024a063c0c70125032e0658092816702cc049401d803a03fa080c01d020105f600e817c82ff00740bf401b803605f2095c01b02552bae50d8657142d269659f8a769303169463945478b4a19542a385be927f01445754911802e1e743bc80c3167a212453b8b3f1021105e9598aa2818715a43a282ed1e6624fc20b92a90c0a030c6b089a50d02244479a4417802e212441e84171e5d24fe3a28cce8ad33ccc2b4893f0f420cdc234493f8ad21e7441e82ed127e0cd48bb493f9d3e1de400b87591d991fa641e8f2e8e33185c6af45d38cae2fc22b4c8490f3a20f43bc801705da14042b485d3188d1c0e7db8a748ba73ccc34087a1204915a653d8a2d142629141bf8b1a8a032a043328a7689c7007c27144dd819e040c0a8412f819604ba176c83d05d911a63408b2285db0cbc176441794ee103e91b83398d2229d2199cf8514e90bb6424832d24e90656928819482df439454e416b9c1a209a0accadd1dd6209a077d14117a1032619c83370125005e3ce901d0ef2103c1768017147a2b647ae8a6a802f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef41a087e902b63d743bc878d07ca205405f85b50aa224b4446895b15762b148c08feb0e16080c1a881911cc902fe44687e9096a256c0ad8aa10eca229c4448c3315b611141f288151eba001405f83510b7203640b38803058e0f1225ac44502b63d743c6892d07ca353c40a8763124a2a9400281eb817e061c8f3838b03d63dac45540bf80523d743c683e5102a15444968d4f111a216458a8ea9111e22744568803042a0e2c05f84b4924b1d8c0148f5d0f1a0f9440a8551125a353c4468c330eca2c5444488a7113a0e2c0b3834d071a085400384b583d6442a0b3cc3307ca20547ae85b901b2200c0b381b309691d8e1f2815b101a20543298f5d0aa21de44968d4f111a0d041de834b06a20e3c013819110b22c54447887f115a327c2dc80d9100612d41638fc1157e401c8a742c7883a107c1638f86896b44845de8b25058d11161f287e902b620547ae8551125a353c446862b1ede19744928aa51286262c42c8b1510ce21fc4568005088a0d2c1a8838f193d11161f288150cba3d742a8888d0ec640e20adc3e5101a00444208815134a0f94420881500223ddc2228be7111a2d7c7ae8551168a0b4458a88ad1a9e056c1c5c3e5078a479c17b86ee82b721047ae80111eee11145a282d107ca20545f38b5f0aa2223442c887f162a22b41a685b51a9e327c732889d0c6a200c56f81ed096a056c01b838a896b0f9400888411eee11147ae8b4505a220545f38b5f0aa2223442c887f162a22b41a685b51a9e327c72184b5113a2b7c3c680cf08d6323c53c8e1914e112d64208f5d00223ddc2228b4505a20f9440a8be70aa222345af8b15113a2b7c01e84711c9911161f288150ca63d743bc880d0682368c1c789a513ee1e3430c8a7915c6111453a84b514e140e675488029eef1fa481c4eb58ca63cd449247638c6a16c40f591e685470a8c3b14ea985a2423c56f47e98fd2147e424851f0c2e0f941a08f5d102a1e343bc865314f2391c7548f3b0e8a35843858c99043a3ad2754c341168a080c385874522f92c9604281668a3f212428f91f506e61c4c1f283bd14f2375c7ae8d4f0ef229f4699870b040649c41a5918306fa4a3228fcecd0a3e3a7a446c9c3111a21244f1488d80ba016403f808100b601f444691f52571223644689cb18d2194c754888d13962c9423e84a5197d3aa61c1838f137626bc68dc61913af391c0644967908227ac3e087fc911b31a4446891f9c8a278a446c65713a60f945f489af111a168c2dc89cf069a3ddc1c189ba911b346c4d983e50cae3d743bc880513a6194c401888d01b20d4410186f513ae3fac6f08710911b200c7ae89d300fe01f402c891f111a22ac0b382c723cd247e401877912ce247c02d83e511362b7c1a5838313763aa442a86ed13be401e1e980c89d5311940644adf8dea2b7a68dc657000a346a70cc4a50c2a175a1c5c38b07ca390c5fd8ea91c9a224c04180390716074c09f446b88d638627f7cadd0022324e10f8c931591087e10f865300222594337822915ba31c494f43b592b2005210fc0110ca625943378add076a2fd456b8017043e4a7a7b1d14f1e293d2e7978a27071a2b6a78acf2f15b53bae52c8387144d0afe8938deb0c9d04ae65e8b5d039604aa10fc21f057d26163848b930f61183e39c800a8ad3227410a445b8316063c0a043b588b629ba1aac3b5130a183c424873d0ad20d5219cc33910490ed642483a323f23cba1d1c849076a3cbc7758335076a0e8c1db928c9e2741b467490d48e87195c7674339867229da1dac7430ad23be41da4e798b3e128c28d45698c422eda1dac32f1e5e311c0b543a390861d0c1da83a3130a15a41b9870b0e12128c24c832f0c4e49c46fd809d1f650e8e789874307463c54266833d1cf13c567b181ff0e613c4e42183b50e8615a41b9870b0e1225c425184990c4d3be619690890d613b2e24f833c880f17542e880f5160a101a648c0f7192120ae3028f210bf6072c4154eb581da1752313c7710eea161c29b43b59d9616d475a862710923cbc76585b51d6a49bc1da898514ee41b4775d17d21a90ed61b983b48c4f189c55e837320da261422991769d97212453986270e8640c275acb3d0cae21247674af58756355a085c10b020e2bd2750ca87152e33045544dc38e1a07dc6e14e258f762ae24eec0ed02990ace4ee865f0cc21d9477d82b29657212441e8b2a9c1749ac5684dd19dd62b3a6c2c60b200e17ec356925c9aeb12346ba4d338e6e1c22426c6b11dd214d426c884d08f50b7e219801523e2094c16f4cd182461afc6e887570d520052648c99d0bad1a26344835e8b5b1fdc3ff82c905e6356225ac5b518d23d746a7892d0ef21e343c98a79096a064432e83511e9629da25aca791276270c5fb8867114e21f444d84b5193e32442d68137100512d653c834d06a20e3410184b50429327e072800722c132464c1893b071e390c1a5884f040612d60f6929f208e29da09bc4b508da394c09b84f498fb1d045d54ae39fde3cd47238ae3066e03b21aaca7515060d5453b880b8d220cbc6c4435595060d546c2832f21a90d5653a8a83130624ec4e186990d36210c540832f14b6385c429876514e631f430b835510152f2e1ef8fbe8d1334cc358435d8d120d745bf80f9173f17644cec49f0d610d765cf899d06b92e7e2ec899d894e) (q (ReplayFast.packedGroup 6 0x262c31a899b00fa3c0469347e5931618d44cd84c112e6349c48c89870e7a265c780807c8e7b00dc01e8e3680fb25ec22e807d1356092c4d1803b007240341c1897f065e25da260c24b13461cf41c3838d098225ea39ec2650e7a25ec3f28977066a25fc03e8f3b13551f9639e888c84b721646ee407d8496268c03e897304b625ec1c3873d807600e41b6425b84b61306196897684b701f44b984c1131e092c4d1863513360e3412d845c80fb13044c7898b0c6a266c01b803d0d562bf44c3807d0e7638dc4cb407d931613044c7873d12ee18d44cd824b134601f44b7838f12cd01f6306807d0fca3f3a4b3c03700723c7248fc38f1e391cf6260898f0c6a266c39e86ab15f924663a084d30c2240ca39ec98b0e7a00444c985a5130e24642df473d8022264c32b873c923318d44cd847d091a320c4cb44c18bba130231ac983108218d2446c32d12f51cf641c89a68c6b26ac01d803d1a1915e642089828a271ce42698ba90a2616042c244b580b238040878f59088e3c22224cb7308920c4c755445994be29b47b78a62818b0adc158817302d214ac03d40a983ae402c3a540a792322ac2052c459053a0a7c1289050814726947fb40819e260ce203fc70d08ea2cd203ec6bd217501c632f8da880bb01640128ee5009d016e02c8025006e2c4a02cc91f00b6017403e807f0102016403892b9014e02a43ff878d096a279a038c73d0af218d403880a313be38843db8ec10ee1028e03e807f00b6020402c805d00e2374c4d4873c80e301c406289b30c6a1cec7f38cbe80e303144d9863505f226dc03880a3014a3b9c4e5888d255a26ba446c579137603144d9873d046601c41b6810312aa270a257c4d3095d1cf606289b3014e020403f807d00ba0164054805b12ce270c39e873b2572211c446473d92ce1cf4396496780fa01fc02d808100b201746e989c3014e02a44b349d38e8e089c5b186b082db05b403d49bf8cae30ea31ac7790c6925a630c907f115703d421c483b83c60e6c311874712aa014458b927b023e39e403d81a10346227c00a859d0afe3d1a038c57913760e0c1c489b7135e270c41d80c51366020403f807d00ba016402d8e210f761f044ef89db108e01c44f382f911564ae22bcc9c31c4215e441dc84113d515e63db80c51366028c05487c113b6095c39a8bab09661d047424469939e0322062c46900fa01fc02d808100b201740628dd30f823882234c9eb1082270a117c0df17b5031606289b708d2029c0548e11045e387c39c82030ffe15e465f40c5865a26ec19789bf00b6020402e807f00b201f406292bb12d2279c4e1883b1bc627aa4e7c4970ba1271e26c8d8492d3016c040805d00fe016403e80c52576029c054877d0ffd07de6b58810818b099406281f7014602a44b484b309ee3be44e349698e7a1caa4adc3a703c6317a455c0a701523952117c0a70152387c101822e83ef12d44f380a7010201fc03e805d00b202a402d81f71caa4ae20fbc1f7018a029c054822f99e21c2a0fbc265010201fc03e805d00b2016c45592b9045e07dc25a89e7018a029c054878d12d122ae4e189b704ca25c44ad8203018a029c05488ab13c634cc6e1877912d31cb43db87fa92b71c1c25a89e704ca25a400881ab16160cf44ad49698ee21dd43ed8fb292b73cec4df48ab871a387a25ac8471385031606284699c8a278c1c3838d13760cb44db40c588d2099406280a7014612d411982768e7b1edc71044b5896a278c19689bb0e7a0cbc4df89c7014602a427b84b30e6a3a1c4b48f2e896b11a413280c5115612d2492c129212122ae234880504ca029c05180c504ee08cc3a9832f0d6226fc2668e87179a27aa446ce5513cd1d8e24b85d68c6b029c05487fe88d311a439b89e3014e028c31a89b7071a09dc1198faf1c4118d639c89c70c6a029c05180a91c3e13e4101847d19e21c3a31ac73713c60e1c25ac32d137511a639c89c70966028c05484f6888b415c93943d3904e20940dd83b907a62bc44e98fb7139d0f4e4c98fb7131d0ee634c8695154d07ce781831e835707cc64983d3035629bc05f86b114810c363fc8b9d19b507ce3bc8c75088a07cc32785350d6107ce0d5846914b2111400b880d12c627ac87e84b50f6a0c3403b852d1fbe158489180151ffa451c34682eb156607cc552921707720e9c0f18ad100e2056a25ac1ab088a01d425a8b4f20e912d60e38dbf20e911a61968445835629bc05f8a4083573cbc56d896313d606ac3bc801715920cd4197833d14b2290429a88110ca6192432783db0eee1edc87b87f705d642c42a48ad1246a316c67a8d590ff106ae19e853507a646f44b24141827a06ac0a0438b80f640ec5cc43518e121c2c253821d044a11a403d42c7843a089459141eb8c1236020b3ce230e59056e0a5814f0c4635b205fc15b0fd222341f28f5d102a353c4968551017e16d40b3862b0cba07ac1a58351004e033c5888859162a21fc4568c9f071e268c56d8eb5155e250473a8f8483d7059c1f2815b1a9e24b440a8f5d0aa2223432e8029162a22b41c581630c6a227442c887f017e16d43c6880315be099400289ab1e962b24726834d08e211ac0678c9f1c32323c54a4167817e16d41f288151eba1544496888d02ce1d8c01481eb071a48b20f5c1670ec63d743c683e5102a24b46a781ea82cf) (ReplayFast.packedGroup 6 0x18ac1d381ab1b763d5420d8c6d050e2bfa0d5c059006e258c56e8aa503562acc209916b15ae01cc8088efb1022204c0ae86ed03263eb2125c62303c60474423808300720e9c04c8d41008e078c31181891cc20104272824b15ba06ac2098c9315ae3d1c7da850f0a122614564424b80b200dc1d39071065e0bac31583410496097c6dd8c6d08362bfc4a4828782062e5479c814f10d2022c48080f3111e22b4401807b03e20b043ad81b187860f240c281b084bf016401b82eb14da29845088a5f19c23d6461f885b11d6165c12f88271ebe1edc534828708c644bc3bc881110261ffc0c9831d226d0a1e18b830119dd097e20a88231bbe118a125cd73049620a208ec0830d1a04744238add1ae6469a08ec3a70d4e188c0f18d41008e1a34730808300720104402811d1ae6209441487b704960f7c83883f310263ffc6c1860f10c9092e20a832f08c629845088a5f062e38041b38276823b016401b8805101a0e9c3468e610c46078c0208a27154a06ac559916b15ae3acc7008813102212cc081810f032644540a7828715a2033c564812d0c1e11f442283311a6e03aa041c059006e00e402083a7141e211c52b8623023a0744125801114b2020c34686a1104a20a42238a4b18c2097c2ba8ffb179109d6016905a84bf016401b881507d2292440882d307be24cc5258c61186a3d6461f8ffb019e36c4588835f104e2bc41018e1a8107092c31181e30312211c52b811d03a2292440286b11a26318404186f3149d092e01b8059149a188c4238a57023a20540e88a49102224cc1a0884114b21e4c4908f0d20b50476311884714ae0474526865703a2292208ec6230ca6211c52b8041141e00447308a591492198432f8923006e0164499813509ca292c08e86990d361a347a385911b662bc4106ceff162106262cf866d0db5047602c80371492292c6308c531eb2111c7fd811c8073078c020832f1afa062401c8387074e08341258ef90e72293c3c6884114b2097c3db8c4d0ff20c5c64e425f80823be439c8a4f0f1a1ac42668331074e1cd412f8309216e0c0c3b8846314a641c436f87bb0eba125428e82bc8497203412588412589092e01b8059041a1ac4499880509321c240058841149a248452c420d8c46078c40686b100820e9c106907108020d5c1ac84950ab2092c0aa884108f64b14282870c841b2034358832f008220144208a59041a092c962825b149a020c4b2852923d5096e01b805912662482125c6b11df21ce43da84950ab20af2106c3a70082078c4208623101a1ac4198832f05c2118c20a883f216e083424c8475258a1cd477c8be10a1a054a106ca59101a08345b68a50841b133442282bd0e6a1d9c3d5418980720e1c4238a5680fb1ac430e818880730104507803900f90746358818981ee1d8a03ec0411436188c03e832f142235cc34686911a26286201cc6b1065e01044028e61108e289401c808300ee19b429491e8807300e450e40838932020a01cca170022289c31186f11d7a287c6c08f1900721bca041c60f0e12005c4c2407d9082289a01ec6a90d5a005201dcf8906ca3e1201cc03700b2287401c8011144e203450b8a0f12561394330865f03d6286478c8c7710263d647fd813910b62bc44758c0b162100e65758c62806f092c4d18983010600dc216803912f60e1c1c48973008225ba01cc32d085900de041807d0c6a266c30a8d9d006e265c323878d134d00de01e89731c6225dc0418647134e01f401b896f18ea442201bc03d12e6265c01b803b04ea083403e8e3112ee020c31a899b026a00e44c78b5d197a1ab41968be48073016432389a700fa16d401b8039122e23e409f813d100216ac0c488111aaa399201ec08300fa18544c18635133600dc01c803d0e82096c4bb8041074a25bc16184c1131e17b409f813d0d1a07440678d391039130603e80830c2a18d44cd845d89a617ba041c083085b25dc12589a30c8e269c12d838312f60cd405f897e84b7191c4d489a68107261c216898300fa18d44cd806b12e635b4041896f0c32256a041c0590496268c01d8037010600e448b803d07223104646827709ee04fc16485950312096a216c9870496268c03e8037007200f4216898f09ea13dc2f5847d0b2a16ac4c9866b08ba18644b784c112ee1764067813d07122232260c0590c8e269c12589a3006e020c01c8917125a0e3c438825b027d1176419807c885b261c2bc89ab00fa191c4d38601085a25dc161845d0ca6318c5fa89970336267a22ec07d006e00f464585d0885b01f43008635133613044cb842d0f6e259c412868d0bf217d422e84d90e7a049a4b3c24b13460e344c589728e7b18d44cd873d06761c2c4bf873b1e7510b6260899712ce18d44cd807d13661a843568015135e4b342168f3b12b225fa4d9c24b134601f43008635133617e42fa84d9135e1afc090921508b926be03e84c1132e18d44cd89670c0200549668f3b237225fa260c647134e13044b9898b135302fc4bf833508b9262e03e86011306092c4d18383071e25ec668896e8983083c260496780fa18d44cd87e58d52409239ec203043a08844b989770983092c4d1838d0981191e4238982898300ec01b827480fb130403e89968983262c12589a30fca25bc26089730c6a266c01d80391a4e1cf44c386471a5a25ea03ec4c112e6))) (q (ReplayFast.packedGroup 6 0x3dca1d1c849074628b441e860b1ac23cbc229cf3b066a43521d1c84918b20d5451685c51d99096639b825884fb1cdc6d78db704fa01fa1aac5b520da212491090d503d626dc40687e901f507ae2da883d1e5e188422989790746212469183551d9a0dcc0f580810f6e3fcc6d7801704fa4a7a1aac80d0c4220f422988490b6a0d541d192910cae2c54680833d21a52c5651685c593ee195c5f88a7488a720342da883d0c420d544248a2d101a16d441e862106aa171442492211626114c4fb80df107a3cbc40691f91fba32641a64b13a0aa3cba2e2c8490b6a41b476686571fed0d565cb8354805700ac01385c493b7276c2494b11945e037c4fc49b7936e0dca0c1c0b7030605924dbd06d002e26dc8c18d3296130fa42b84af781223eea578c69711e52bb611d836895d717b422c4ae3997a1b2c62748eb8b2e01a447541eb83d60dca0fec30903f9135e00f84d7218d2b7e23b870894470cec39b8cc492df22a422c493f8efa2c6a070c0d901c225ba35ad0230fde2fb22ccc3a70d690c8607a8320895b38ec7db4321875e12b20dec1bd0386054a127c11f127d0546028839f0b3201ec6b7849705ba093c190815085bb0a6c16e829c8b3312842cc851a93d70e7c58b4613865a184a312c7c708b108c619b823089ab353442d43ab88f21352176cae70756015431282ec8757089c3a283ab1ac60cb494344d589aa301a4f3c47b0679091e21688a3048d279636a8e2e93c70e148a941e583ca304442549df93ca094412a8e7d002a403c59c49db80d223524e5c61f1921241e46f83008f370d9c483879a938717a420849bb802e4a7a4dbc0171af50ea61d490bc9367024c2ea4819903248ac5824231846241ac02a444391c21162170c4d91b690a6607b83a9044e1a2202bc5f9210a015a143c2e10531041e0838286815b110c05649af81f2489403d49ab88223a0a4d4d22714b1269e07a81a69347072c5f243c587920b141e2462f8c022ac2001c0030f823fc441240039872268c5b681bb07e6239422c87c11afe140c409881103260b142a1862f0606000c29049a38f821fe41778c24933f1f044cdcf030ff10afe07f82be93072cac4c14997813a0e6c2198ba09327082c1f58fa8931f064c287498b95a628ec1c18a52930f0ac491749838f762b4a4bfc41506d125ee6d08a2324ae29524bbc8b70bf125ce1c385e70de6144421645098a12223a31dd1d721a9074675f8aff194607422a2c63d0c7635cc2a2496f892a0c024b3c48d16821be4168887892cb1044180495b94f61f0453a8a1314e208fc61744b5a076027c03d430d96560ce201bc0370969016601b80590619248e02c8ea88dfb00dc02c86fc890b00dc02c848492430164876410b806e016408545ad80b216b248bc0591ed1240601b80591e710ace02c8037056523e601b8059195923ce01b80591791238e02c803718e5232601b805911c510de02c8436811b0164046482d80b200dc41648bf80b200dc72544b7806e016425b488d80b200dc45f45e7806e01642f347ed80b200dc3f646c180b200dc360446f80b200dc237454580b215122c5c059006e162a178c05905e121e602c8dc090e700dc02c8edc90d300dc02c8fac8ecb01643b24867806e307a42dc0591ab1013602c804c90b300dc87a485780b223ca009c0590025215602c803710f1214e02c803721bd213e01b8f48908b00dc02c8de8907f016401b89209067016482d480580b241622d8c0370b611d8e02c8f5a8eb701647ec473d806e01645844733806e399a379c0371fc9191e02c8e6888170164205463580b23c3a307c0371bb117b601b8e328af300dc02c8e748aef00dc02c8c128ae3016401b8db08a1f01647324483806e0164241450d806e01646d54509806e215a282c0370e65130601b8854892b00dc4274459806e0164578442d806e0164439441180b200dc42943f3806e016442d43c3806e0164434408b806e016404543c180b221621b3c059162901a602c806886570164433430380b22c42180c05917ed0a1e02c8dc684f700dc02c88c884eb016457b425f90922912116c059006e12f460a41aba0763cd20b7d20d15a103be3a080ee814f2bcc13d4083908200e6053861102de360442384d3199e104404180391dc61a3411681ab0bf6040c41287b71a7e1cd20b7c0a70c22248c1978083014e1044423884104be1844020816f04ea1a34689416f84be205422c894d1bb605ba13ad12b144e2afc5378ad109fa253431e83c12369097e5368acf1bb62b72125c1d70242053a106d02f0bf503ae07588b7029d02f602c803715fe35cc20d8dbb1eaa25242bb8dab011602f405d88ad100633ac1e482c50eb5029e42080a683a3016440a80730025029e42380a6823b01645c38274814f188c0e8811d03c6020c01c84e5074e0cbc05341ab957e2b740c4caa50ae22b22053caed03560624081814f019e029c74c8f851531029e5c38f59014e298c7b68a6c814f00dc02c8ce11ae63d5419580a6835701644b18abf15ba2a9453786571ede01cc61d8efb18c60fa423592aa831336ec7c48a62823b188c0f1811d0312211c730808300720104272824b041a00542ce86db065e06ac4a48fee841b06a419781ab806e01640d58a6d14de298449b8a1114be04e47ac8c3f10b62bc447585970cf208320d5c059006e) (q (ReplayFast.packedGroup 6 0x2c6c53b808315122cdc1a48ab4966f3b3455d8b45149a29dc1c489ff03c62c6c041838714362cdc2da837d101a089c5b18ab719061cec17c807f0b963ccc2b0872b127a21047e94b63966e2d145268a7714c6376c4a64b45865a2c6a5a0cf591ff62ce670b84110ec92cde1978b1a86931e341a48e0e966b0cd45264b1b963628d2127c1d7049d2cb637d8b278686204a592c61903c601443a083211a720b7403d4b23807a310a58dcecd15760e0c52680bf066a298a58ac2fb0e412b9e084841095b73d9c21649b193620da24f4c9b1049126de1968082929b210455f47d38a92263a3d6c18f0025120e3a3903085a31ff43fc82d10a960c0a238c47109d227fa238c1351532198432f894b10263f5416885c30e22036444185b7202222fc2388eb30bd606e408942a98dd213020facab70f5a3b3455d8abf1eaa3e9c61985b512960aa412181f508b21c4470a848283eb252c7668abb157e07d47aa8c330fa62dec039873190b61ff2154c94b1d9a2aec55f8f551f4e30cc1b68b8f0b6a104422c83c306021c444438c3f102238542a78cb1022907d67aa8fa7186602fc2da8993047e32e45c7845911521c441548e1503ea120a37bc6f71005034e06985c286931e347a0820312963224409848d1e8a2fb41ef82cf1b26033c1a486e30dc228d443c873d06be034c53b83a713fd16b6370846710d115d62ba8b9c89fb2b440088ab6898b2ad40088ac888cf04441b581bb1c010c465c58c3f12c909a67aa88030f5a30cc1b6836b04d227f461f85eb0c6a3802134c0df2562170409e82690b59087e86684e5154a13f410f841308cd087e10f87391d16134c3988311207e17fc6ea864a88cf29645058ab3021a290406f8f2f15b627343898af91cb643e47d185eb037610b446d84c508ce170a27ed18f219a2a9452084fd1416037c5528add129a1702310c3a50c41269610e873b201106fe0e581be894317442ea84a1160e01ea4bccbd7053241a23dfc5750f7e11624adcecb164d0bf636e8baf05fa091a488c8411489213642480c28fd3203475d42e38baa174407a84a705c51c46388865b0cae250c181471192962a6432f83028b6f2a64330865f1296200c49188128b5b198432f85c3069e0d3475281ed07d616a67b5832a89d33b3455d8a99071e312c7668abb1532037c4a585c308d6037c2e086610cbe24b419588d311360c0c44980df071e1704330865f0b86200c75281ed092608545ed81e9988a31020a0ca9901be3b3455d838f069e080c79883eb10e216a42d3880112961fa455a80730b5a22fc181832b08fa16dc50d84c1102207a43bc87110e762adc38f871d09d2050447c45ad9d9a2aec1c78a9901be252c2e185c70b4e16a4798865f0cc20d3c40783eb117e2a6432f866112960c0c4588301101a269405f8a631d9a2aec2d6859310822afc0f987f90f92202e20887f1866a3e9c52647e9891a170c65286610df90096012802904f11d163ca89e910251d0e1c88df88e5302fc41f8a348e1b27fc531838922a6106c31dc91b1201188619782271e4e0cb438687790ac21ac48cf8499093e3f8423b847501fa01547f192790536193c423872b04664a843ec88490c761ca474c8aa1149218844fd463b94ae282456c8a6d0c762b72394c729129a2042394c759149a2aec4ff8a630c77106c310c38906d1182e04588b48b8b21045684525a0ba3a2466f925a88a731b411b80bc8747089472b43739e4a0c020f5c44711e5030e41e8f2f03d6185c061880d23f2358422940c3948a0dcc509837f14f608fc41e8f2f03d6185c1a0880d23f23cec1b490d5082a0d5476683a301860cec19e8e47093e1a0481d870f056200843b88b8902f90dce0f58617107a3cbc1a0880d23f2497c1b98c9907463b3476c8355019e2cda1d1ca7d14f624fc74643738e8a030c1a843559d96468a0f5c08114e5074651d80df1409028e65385248103212405185b5107a3cbc040860b03a23b341b9906d16de43544268ff315fe34620e8c1d114f2195c2d281eb198229c2040c0a3065a0202176cce108210ace05a836a810307440f585b501023b34230865725923a82040c5b5107a3cbc53a89410102074453c81eb14e229d449d85b520da435441e8f2f0f920aca0e8c0a303d60d540e887370b6a0bb47748a75107a0d540f585b51e5e0e8c766906d136e43547f98ce8874720f41aa80a310163cba0e8c0a303d616d4176883d1e5e0dcc76681d10196256c528900314950d5619680a283a316d41b98ecd0cae169405181eb05da0d0441e8f2f142627dc522893b1c1a074213ecc47066509660ec811f02a5029e08088b6814721240538a2d0b6a028c83687e921a9028e40685b50145029e1aa8ecd0cae212476780a7074607ac12c80cb10920d5476686570b8a434a053c2590c1616d431088491aae07ac573874506aa3b342f885ef04fa1ca43a180a7201e2cb2310c1eb04b2182c06583a30c4221241db89e08c4307ac12c80cb07460d547668657107a3cbc31d85c51d1a1a5c34a8f6f102246ac58082d307da447c210807317ea4aea2e2c83d12220cf41d58d8484b30d5476685c504b21fc22e2c8491f022c5212cc3a306aa07ac2da82591d9a20f4797900324cd0e8e41e83a30e6e17141aa8ecd1e5e212420745c587461d140f585b5101a21240658fc3066a) (ReplayFast.packedGroup 6 0xf561eb833510920cf41ea843f19ca1b2c3bb847708f23f443618f20887f210c1ea8849082a0cd421f87770f6e1b2c22088271e5d10fe59e833d10920cbc33e841508ee14c421f8f2f0c2e17446af865300421b3c7c28a328d9f030c6858ff6887f110421f91168d9739bc7b2467d8cd6405a316c0c3258108c65b382308c4f030c51645bd94fa3e5c53a45b987620a0a2dbc7e9167a020474f45ada1aa29aa147ccdd051d00d601a85d48afb119c22c440b995e102a286cb95017a001c28645538c063b122a1c8011ea1149e15381b08a43133c00a44e9903e1dc41588cdc8943200c242c7170bd511c67d281b08253095c57984331f3e032409490912129118638e87210dce130a228c2fb11e510a60828844880f063c2e0431988420c62202c0b50a0900860108a7687a7123437e8ed50b8616fc06c848510ad0ee686085f487471f044a084bd17821c84374824686931864648431580ee186407a85db080e12aa147c9cf094109c63a383a282b7273c4d94035880e03b2010c0210f6e00d43468841104a2afa011d2351d261dec604875d0ff22c343a68405004505063c98ff0806b253401087b70cfa28d44a58847157a0a3c3ca879302b618b418188270cfa00843db8847157a0a3c3be8ab908a210a40a087950f26056c18a8ab70fb60cd452684210fba00d40d48459104a0ee43068270862b00843db867d146a252c5b68825102a06ec1f68303060222c419a8a4d08421ccc20887fd171e08fc0f942718f6e1f6c00a8335149a10847fa83d283eb01e403b86190871056e2148847157a0a3c0a0867d0f1a2ad43be8ab908a21e4c3ca894b0ca6056c2da86190a1e391c0c081f500f210e20fac9350c4d056e2148847157a0a3c0a08a9902b600843db8847104a2af4413894b051e1e543c986610606203c21481410692208433e8a35073a293421081f5069a1ccc1e986350b7a13bc57e8a8882b71e4c3ca894b15321984180880f0cfa28d41a4877d157211441a685b9153219f451a8349069a0364067834b03c600844a588030b6e081424a826508ca1b9c0ad8ab721220cec80541418cfa00843be8ab90f1a114423887930f2a0c54010867d146a194c3678bcb028240ec15891bd07ba161c7d9904c828327fc4a58a9904e217042d381410b8e30cc4ed43159d9a2aec33e8a3506921e3455a84510f261e544a589ff08c22a6413884e9062a30cc2d38f3100d2203c46a84930b8d118633e8461146911c620a8b4916da1f6c55b44619d961c3c59085d888ab01dc25385d90122031a228c94b0e52298a214c779051e286a15dc4151ebd0a3e01087b70cfa28d4408892d10260fb4228428d862607342c6801484eb36ec48d810504e905b617d8854828b435c372885f19723e3469a80c5837623ca010ca1b0cfa28d44a58841157e1ca453180c5125a0082062c34907da204c61987790f1a2a644ad8ab4804311540a284290cfa28d44a5872914c60cec23087790f1a2ad43b78771056a1484238881507be031419e8adf0a622bbc00a870f03b60084147828d08c5031615a82b1018a005429382bb02d911c64a58793060223d44618303069219f451a8653101e143c2da8543011204e4223869d0b4611c41a545438cfa28d422c85670f8e2e5400a83d3084a1c9c4f6860d13fd148676687f1157511867668abb0cfa28d4408865308a21f043e387c9156e11842a6865f0a922a6419a8a4d1f4e022c45a8ec9128a2ad48668a891be62f444ff44619d9a2aec33e8a351296202c18044519296209441384191336114222ac67d146a252c55c877d129a38944968d4f17ea3d7c61c83ed088a0bdc20c845186061ccc3fb44458ebe1d8437585430ade241c29041458b22211c55e8841157e051455c8e2519ad051633e8a35108e2af44208abf12961ca453186d50da2154c49686cb0852114440983df07da05142228349129601ec22a89750562026c7d987710b422bf42e887a1066a2a9c54c8461156a29348088c3f0b7616b2222c55d12f905162c8867d146a211c55e8841157e10a44a5872914c61b54368855308a21ffc18b87f70f921f1c40983ed07be204419d892d0db21b2c03b8145013a15ec2be8995066a431a18ac14109d1051603b8463067616840a2801512b20ad418a80ef257e2ddc12e8739088905160d4816908b20cd40d381cf0e22051465e812e8aa72afc1a48591156e3af43e08ab50fee1de43be8ab90ede15ec2a985371c8e2a640fa8b3488ab01ec4ba82b10af614dc0be83dc88a31de43c6876f156a15ec2a98fb30a0e1682214c67d08522c6c50d44299d9a2aec4208abf108e2af420a867d146a252c228845516da1ca4531892d104e3d7c4148b9508521f245268949228a0da421684591202040c4518d65021e178440181f10bda21d4124846504ca056c67a831115320cec0764b4988562d2233ecb81065a293450d8841157e0d244a583bd083636ec33e8b951292040c1d381e3177e2ce454c4b979fe221525c0c32f14c52dce11f8b45971e21520bac17503a5286e4238abc8e1b32f45ae8f350d5a410a33ececd15763d5438644b58cfa01e425a85d10aaa1dd21a4cecd15762c6c1a48a1b070e0cb4526434996360d2454c8a771d9a2aec5a28a4d071227fc5b1c0f720fe10041d44b37970226ca1a4cecd15762d14526838913fe)))) (q (q (ReplayFast.packedGroup 6 0x94e24c8e3e802f16e4008c61f1459002e2dc8da3145a0e3c4fb80110616188c02881cd14f60df419a8a5b0016186c541400b819229d412980170016125c1bd914d14e5002e20a8305053a002c14a401794ea094c706862d14e63e0c38d8c5302061b74348837b14f2005c010462d890618a62e8867f23f1004600884b30893073450a8a7a8023073453d8a7d18ba16e4516838f13ee3f2c53a81cd14f629f4372843b15060044823802088771b946a58d34839b368c2dc80f114e20df42dc8da3145a0e3c4fb861f15060a3453a8257089233540e6843b019210547af8f8514fa20c4010444986fa16e46d18a2d071e27dc30f8a83051a29d412b844914fa381c7cb8827104a008420a868d066a0dec06490450a3a43ac945873b14f111261be838f13ee0a34272861f0892189e19a8a5a889329d412b83bd017e2a04224837b0192040c8488f890e6a0084259866f1f3636fa30fc33514b6186e05f8eac851b048c14646178c920082309c64d00410a3612b837b0192136484a828d0bfd0c4e32880208617048c6218fcb007a42a41858313019211e43bb4017802e44ba302c123215117be1c48a02801b00344c545b9801a45222dbc00d12f5079600681e4824b0034092458d801a2e0a005c00d0015160600691628ac70034857451f801a3062274c00d15a50eee00683ba8953003452a449b801a2b6223bc00d152111060068aae87b7003431443d7801a2a821eac00d14790f360068a06876f00343a843b1801a2b321d6c00d15890e8600687528733174423e80aa86ff024c4d98bb90bad028e051872a86ab1b84371886886a300348348a7e861b2b545638aa317763022163cccd0ebe28845618f4d14750afe0db827a850f1abc68f42858c3a40c2141c00d14fd097e5058add1e2a0cd446b8a41229e097c56484910cfe033c07a834d16fe30da12fca410de2282c56e867f0c0e3b4c2e880cf01ea11f41a68e51227108c6006884a82d7003461e8aae8197099c254400d90920032061c011004102863588d130996268c5a540818bea268c2fd400d9d760204539800d21aa3aec41e8f2f0142030c065851f1459032e30b8ebb101a20f45b7924915ea0a0c38240c39d76203441e8f2f0c2e02840618af516de47e2061c0a1107a3cbc00680c3050e08c4623829516ce185c76c866b050a3a444c691df01dd030e0508617107a3cbc0068d61188e0a5430b800d1db219ac8d182c713764652050c0a101860082050ca13057e028430b883d1e5e003486a8cfd019629d479d8a2d13962edc4fb89e304bd032e30b866b1c8e032c35086b11d45030e05082bf0c2e003486a883d1e5e0c3453a80cb0186311c0b58f3b0e6e271c2f790cb1459030e30b8ebb065a28b40618737067317c4064430d8de2003486a86910b5645f44e589f7200630f46eb8bb704bd0afe050883d1e5e003486a828314ea45f430989f7057e1a442d58c3d065a097a15fc617001a008476c866b240a468a14acf850041028675d880d107a3cbc050829506fa0afa14ac0a11d76203441e8f2f052a0afe4c491f8852b0a5400690d5107a3cbc1cc83ad04be0afc53a915313ed0afe14a8fd701423aec406883d1e5e2b8c8fc4295907a003458942879d76203441e862c8143185c75d83cd219a189a006c0a1001a213475d40a181423aec040884914e6185c516880d107a3cbc0068af523f10286424800d14f620f479783350142097c509823f220d06764b782a4801b00340108335107a3cbc05085b70c2e0cbc0ce8287219a21244f083b7101216f2143c5b70b722124006883d1e5e0284186400d8b6e210c41e80a10cd6468c1aa833b224e0afc3d586a308ea0034925419d9092210c0ce83b10b6e181439f8b6701420cd402a8283138e277c1a8809f050e1ec20cec0a1107a3cbc59583390b6e02841aa83a081433aec04080a11d3d04be08785ec81430cf405083d507b604bc3ba8477033a3ef4747419d81420f6c097877508ee0cbc30b819d0bad04be05083db07aa1de40978fbd160a31d459e412f865e04bc30b819d0ba904be05083db07aa185c22040a181420f5419e832f025e1da41ee82e70b662c6414a849b093e1ed214ac5d90ba206846c5412f867a04bc14a83d70936158c03d4295867a04bc197819d819e02444248ebb065e0cd412f8a2d01862d9c5118a1314f20dfc64b412f87aa028427487b7066a0a540d081a301ea06741ee812f056a1c642e6883d1e5e14c400a8b7d039d14c62c685810db50a5630b829489d30cd4274833d0c0a357c03a8077092e127c23a9211105513a619e84e900f6126c81d8fd089d313a430285310ba2158e19e8477237914c630284e9067a46f423c86c30be9083615883dd067a46f45858479041913a630280a107aa1da43b38e2d067a0f742208f3309d2279c265828289d3125c141444180ea3ef401f443f807a17d204fc563013d028605083cf067a0cbc1588849087e1dbc577852b08f201ec6af84e9167a201c3958626887f0cf42208475087e309a220c0a10ed60cf46da847b092e3aec4068be2887f0284158903a814310fc05083d5065e0cf43bb84770ba2187c0488e9120c910fe05083d50ca63ef42e78771160a2cf4197877710921b3c51640a187aa10fc7de80a0887f17542ec861b1d964562050c33d209202841ebc6170bad) (q (ReplayFast.packedGroup 6 0x4b1431588b68a3727342db80510b72188c5e981e306fa21147b1851b0b9e026412a824d1a82294445b884723f618ae26582528b9f01443118bd303c6173c0e5803d1a81173e311805103c605540808f470346211c2af8263258a27044e2455f8c46078c028891904a213340548d408a37188c02881e302aa2f4c2e78a510e82246448482dd0a32146c6a0884719fe06fc59281a30abe18ac4054845908216e22e7c62300a2078c0aa829d064e211c8fd87471cf2146414d851b00f6087423a80e8853b0a743a388448203188c0288f470a3214540d185cf0e8e04045ee4845908e47ea324c171004110ee32490cd108e1d8421d8ad71d8e3edc3e5c66b1f7110ee42187cb0dca1c6c3be843b15b9210e3be8ace8c9309c43248053219a12942da8615108e210c4228ad112a62aac50f8acf1d8e204c3c087f71f6e1f4c40848458dca1f2c38d84b30a2a16443fb484392ae2b5c5568acb14423b1c7468b011e761a644cf85e7018920f61a0838d05291f2e3e58e0a8c9321147dc42719c9e3ee4421864904e22b7433590cd107a09c45589003159d09c6329903b18e209c2422c4e91e2a110461c86910cd5210e3a384a515c9192606190cd107a210c42286490b562ab43b08dbd1021211686688451595192632490cd107a152c14288431092244419a8845109702fc534484987c62ab4502810d09411926866883d0a960a144218649079a0e0448883350ac519262a5838f242a281419a877d1eba1922142c747050921163be88110ca63ee2421c0c315622b5456785ab07c520f63a38bf2906319642df45fb8cde185a093c6090e8e334c2fd8d21024d20ae07f864a903b136423d480b8cda19c403d480984ae3e7a403c1770d4e192a3f8c38107991fbe346864a8aaf0a0c31488470935050e189864b0aae050a3f4c17706251f8e121900c8fbf0db49588114833b0bdc0ce47cd893e1c223e2c73b10dd1efe28e86168a6b1acc29a80148f13185c8e880208ef737ac66491430c951dae30e8b988ed316c41954761955a1df455847538cae203c8ab46bb96663b3a314c77d09d11816196854a8987130c46c88dd0a0a09041f9456b8dca1f345b2454b908228b22a3c6010bea0cf472384790c9e40ea28fc6570b4a2f5226ec7090e1e1d1c4b844bf8b562faa224c10f0a0910f642991b485eb1b9c3f642ef8f7e016216ac11112e5091e1a0838f0c9202fc50441df8ad600bc2a38854839b1fe42a587fc815b077c33886da802f1a6c72e8ce2801728b41c789f7039a29ec2dc800b14e2005c25984bd1f9629d200bc00b14e2073453d8a2d071e27dc28f8da315c216e41be8247013a005c53a8605061602b453e8c291505005e1be8a2d0b722b846d1851f071e073453d800b14e2091c1758449002e2fac63d868d03720b541d18a82848f27dc5918a751aba29f400b8beb18f60bbc00a82470d322d443c44247837227dc17a885d009613dc21e8bc10e421ba41198247214e0bec96542ef820606e42b382f510ba012c27b84f508fa10f45e08bb10e421ba453c8233048e0dec17782fb0ff2209c3bc8a830fbe0cd4888443d8d1a1edc3e087ef150641ec41c86ba85eb040c440841102261f1405d872104660bd417d837b0792209c52d843d1505005e40085ab0e36030c3e08a82801728b41c789f71b4616e40e6837d002e002c25f8b2314e912fe311805104b20054314847d0ea612fc2528a731f0613742e147538bba29ec40085ab0e7e030c2528a8314f238345d846298bba167453d851b0e8e29e436e84bf0b561cfc33585d0897f29ec7618a78802f16e4516838f13ee188c6d181cd14f612cc7e58a75097e1d843a98e3f002e18a23b0c5ab0bbe314c3c44753897e129453c81cd0e2b3b0c53d44bf839a29ec2dc8da3145a0e3c4fb84b31f9629d425f862300a229cc2d187530dba1c543748a790e8e38fc28c847d0b2216fc2e187f7059a154401347538b7228b41c789f709663f2c39f46298c522a0a39fca75202229ca1aac80106a90136031804c875713641d540a18c06028235bc73b0ea5000e3be800281c31f8c070468ba59a1cfa327c0751e8518ae315868a803718ac00d417d8c5605f20bfc62b02fd14ee315853a8a6f18ac29b40218c9e0082325c64b004103fe07f80208403080401046438c860082297c52f004119ce33980208cef19dc01046458c8a00820b8c171004105de0bb80208ceb19d401045298a520082359c6b700411a9e35380208d471a8c01046a18d420082338c671004119be33780208cdb19b4010466b8cd60082299c533004114d635980208a5b14d401044378a5a0082030c6571a0d01360308436804b009402642d187063d52014c02905a1115e2108aec814b115c052475f8cae3442050c07d01411d4e196897887370f9c58441518c3a054216fc39b05bd135e5fc849a871718541c5439187222f62070c09d09ad009e01380e08217017c08547518f8248ca39fcf0718c91cde01488be8e530e9449e4719805221e2190c61d06411c4601489228dd7155448146d98c2a34e236ac74724f51b3e1d2881c8d8718546b846af8c32400208dc73b02350e7e21592d0851b0e7c146467d9ab62e9a328c6871bed035e3d080d68c9b3f2422046499e6e16b2316d1c508ed187e8df83ac8c3746ec1eb43059afa16b214acdcb1321) (ReplayFast.packedGroup 6 0x216c0f98c23091622c437182130dfd02b61c089cd03ea3ccc3d0921101520e041c1854b1482053c0fa8e3b0f8e1e7451f89cd1e661e7c49780c10ef2186c056860d146620443ac8ce10ca62ce451586c7117d184651f892f148220a43068a3306cb1a6c59c40ad81520e0c51f85b70a9616e44e681dd125e29041be82530b420d9420a8b49105228ac346883f0159094e0288b170e9626948ff84cd04a50d960548383147e16dc2dc89cd03ba0df42d088130eb20f7c05684630d4e0c9400a41f5870202a41c1854b1c72053e2db80a907020e0c1b2800d03ea186c4e680c10b720df4423861903c6152c5208a3f2542000c51c873b08720c9c17389151726118c128849f174a0724076814e86cb07d430d8381139a1ec479941f581520e041c1892f0b6e152c520877904ca07d4799879d0302156451f41f58c220e0405483830a9629042dc841b08420d943bc81f5146620947c18647108e22f407d87f9005a0b2c1f741f581520e041c1854b001a29044e687790b72078c30681f50fee20942c8868d108e4adc36d461181520e041c1854b001a3d7c52045198c22014428c859b02aa005405381a1113d0e06271849b01520f541c083cd01821de42db85b906fa078c49a8015064a02fc40985ad07be10ac231493589c6126c3bc8d050b7216dc05480c107aa0e041e688451ec6138c24d892303c60df48f889351e6601ec00692b70aba378c61c85ad0d1a201c36d8f970c1a110249ac4e309361de40b4c0a907aa0e041e685b903c602fc40885ad0ca605a440389a7120d248e5a487fb817e16b22cdc1210a3318443a542bb8aba1682060c5b91082030208cc051013a246426786110232146418b85910ff503067b185b70b720df406089cd03c6166c30c87b11e66003421c832705ce0aec23147b180ea48422cdc5b9015203041c18847147e1de430d859b001a20443ac865310ad15fe02887470b3a188c58b857f1aa5156640980730ab21fe22cdc61b015203041c185b90b6e211c51f89cd03c63d8c49782650eaa1eec95081f500f614f45fa86611a9e43642acc1390596216a0facf630f7616dc2dc837d064e0b9c64e40c183ea3d8c79989830b7202a41ea8381079a078c2db837d0ab201e419380c1104d1566799800d16fe16e405483d507020f340f18f6300f64adc2cd85590f621b6c30684411f2e185a3d8c68d187107d62dc80a91ec61de403b8075108e1ec4491844103ea0d947c4886e8347400c6ed86710d4614cc0d149238b72211c24d80a907aa0e041e6860d10de0d14483c7590c3507d6220807503e92206299861683eb3e1443741a38c2605c42d640c1882a106c23190610b5902a62dc81a303ea02a425480c1139a16dc7af8827105200343db87c10d1a294439d88490c9a1a44440490380f622fe0b8864a9103028c4ba880b0c2d212639d860d1f9a36bc128897683eb16e442384a914ae10540608a29139a16e42db837d03c607d405f8a43109247c42318841064a3d8c61c8825088e00343db87c711e606a40db801510de147c7c48a4910f3193430c834490df202c42bc533109b1a8c30b48498952295c06089cd0b720f7c83088130ef2447c315861b1ede030c21b8c571ec518ae30c82dc868b10e407a81aa85bb0fd41fb843883eb16e40d18a57145224b405f81bb0b6e09940fa8f0303e6109446188ae83eb208c4108a57145202fc52181bb0d1a12a44e685b903c61054054862d01820df43fc87fd0ef2447c2c988f305d60bec16e846307be418440a81f50ca6186c7b784fe85bb164452b8a29017e290c25489cd0b72078c054862d018216dc19382dd14a21c743908801097a193430686db12d2194c273861a85bb1cec16e80150fb6329c3b742dd867a0a7421a880b100d0a7630685f0818302a431684a9145227342dc837d0c3e0b744228f6303c618ac20a8463108e0c5c52b878d1e4a030441187f8836700f43f284de8183295c3c689330ffe165414e8447068a0d0c1f687630df60c040d981b710020304427462b8b72211c4228f6310521a34254861f14ae1e3442292c51ec62734514862b03521a6c3268f5d0c1a163c52185f9067622da315c8451ec628a4054862d0c3e295c79289330b6e099441387c9172a104445784590f1a07cc3ff85950606173e1f688128a37182c0f944ff886e185a271c8470b710b761ef861f0b72211c14ecd0314ad098e3dd87f8837b04840eb81c1037a1acc0e740a7938a029a126c5330edd02a625489cd0b7202a40d1c84114b102a6254851b0b3a16dc02885b90c462f4c1be88210152068c48c812114a20054192829c8347208405484a90b6e16e41be851b0b3e211c311805103c605545e9864d049a068c962874704a60a6c10e91fe834701443118bd303c635040e590e7020605543a082dd00f63e240d1864a849b16dc028862306fa16e40f1864d0952146c2cf8bd30206055425984ff05ba01ec07a8f830c3502a62db85b906fa12a428d88470b3a01443118bd303c6093400a81210152157c2718262815316dc02885b90c462f4c254851b0b3a0df40f18847049a00540908155019e173c3a082510a2e02a423e84970c3631842e145cf8b6e01442dc862317a612a428d859d06fa078c423824d002a04840aa80cf04c64b144e08e3f0c3631846f0424d80a2026412a824d1a82))) (q (q (ReplayFast.packedGroup 6 0x78c04f85b706fa1a3434884410c1a1b6c312855f2076186c2c685cf0b4a139c390458d87621cec2c64625814e189424d462b814e0f5424d8c690b5a0aec2dc809f0b6e0df4298862597ea003214bc0a701520f5424d8f63057616e404f85b706fa0a6a10ec21d04a20a5a2c6c3b1093631a42d685310676163441245898c1a00f42c4458d8d1a1a44220860d0b130a744bb429b98d216b413287f70aae1e341d685310272209434b86950535157e19383f5056248f2298c1e306c62d2428b83f523e1145e0f1880b093a10dc83080e900f5127690d80150d4e185a1b1c5330c9e21ba14dc7f70f2a022c45a831f0ff9021645888f7063e0214149c0890d390a065aa87208243256411287db169200540eb8121049b05dc0e742258ede0866296833c83671f24312414f8fb60932080c68d0c2d029e0548383029e28ac11280a707be16dc2a582bb0b720df40f182190c36186414d8463064a04040d9864c82030df42dc85b70576029c1ef82190c36078c05483830a9608940a78a2b02020a6c8f8903b08c60c94520803b100e00542ee8619013614c46a0829305021cbc2598eb10b12354430b429b948210545a487e5146620a434686910cd6209c30b85331c71086615d85b903c604040548383029e28ac2db854b09c628fc11280a7013e099410c864d0c1a0a6c3c6861f05431cec417429b8eb2204435086530bea185c36d84db161d0866520807314560f7c497802d023a004c2ac875905821edc71c880b01d207062c6876e820302a41c1814f145616dc2718a3f044a029c1ef82bb0b720df402887411232078c311895504a62c5c0e08d4121ce187c0e583dd0f1a247414d82510abe402c08085170da2125c483864a829f086430d80a701520e0c2718a3f07d20f9c2db854b148224bc15d82650b720a8432f880f0ab21f243e3885b029e1ffa0e0c0511232188c0e08d4084a7078c31182528543086430d80a701520e0c2718a3f07d20f9c2db854b1482106c112892f057620a4631868d0c3e01cc413813906061edc1c088490c99086605485b70706152c520841b044a029c1ef809f057616e44138d730f6e38e4346821914663e14335864b05421dc210cc61912321f9442485f50bf203ec26c8121116e0c9410c906720761dcc7768dc4844b02a41c1854b0b72089442392c0844b16dc05483830a96290471d8a39057616e4112836300f61274190862d104e0a4443c449d81520e0c2718a3f044a0d8c03d81810a96290471d8a39014e24bc30d80731bb620cc3fa801286c702a41c1854b148238ec51c83630c5600321b1c0a90706152c5208e3b147224bc69e8ddb0632209c515836308460cec38e8721171e10b437384b3098202cc24e852b08f508962db80a90706152c5208e3b014e0f7c04f85b9064e089417486d9001a0ac457f8a2a8db302a41c1854b148238ec51c862ba232173e1b188268b1b10dc03d44df9a82072c0e486d900f602948f840a781520e0c2dc8847147e029c681861e81f700f426f40a781f616dc05483830a962904053873b1c75029e05380fb01520e0c2db854b1482027c15d87cd19a603b471d87c520fd03ee05382bb0c3216e40f180a90706152c520837d15fe28ac4238a3f104a209c7df868d082a1b6c2c887fd1b920c5c30f862b08c5029e0548383014e138c51f40a781520e0c2a58a410c3624bc40a865f0cc2029c51985a31716204c09c8ce10f2a2592053c61b102a195c32982bb0b72078c30686a10db61644053861b102a198432f85b701520e0c2a58a41125e099440981390f1a1e5430f885b0e7638ec3fe40a78c36205433086570cbe194c15d85b901520e0c0f185b70a962904406892f06fa204c07d81390f2a0c0c1c0864d0c1a1a8405386db0c2e10dc78b43819eb2338422c40a783c6188c58b89550a96246405385190afe4b02173c6f90dfe1b8c1678718813f027c15dc0a9139a1fc41ea41f5964e1bfa056c6a92039027e2dc8847013e200405681f507aa187c3bc8b2d0935027e2c68845015a0e040fa83d50c3e16dc2dc837d03c61834423849b0b020aec1eb87e5013e0c9c173892308c50aee23b849b0b02330432986570d4217d436d84db05750d1e1a38e0e8b1b16e40fa88451ec602a4056861f07aa0e0422088470ef2126c01d8ce102722c9c4a087790dfe1044476849b08ee1de42c6848b0b9e018c331874a8b9f10445d385cf06011d2e3bc855c8c23033c79445b38f920c7a2aec8110935027e04f87b4870316e442085b703ea02b42dc837d108e0e042c041f5815a02a42dc85b706fa0e0c2a581f509c64b041c0c91900a2078c31189551a8207040e583810b6647c449443818e821b6c052859f23e21ed2074c1710676069c07482138a5a00820fac4e301520e0c49785b70a962904056861f0ef2099451f81f504261864631861b0cc21562109c37d0b7216dc05680a90706152c52081e303ea084c412882715fe1a3420a8a2b0db615743da906123e1084e2d98929104e10548f841f58c5a16dc05483830a9629043e48a3f125e02b430f877904ca2044409819301821ffc3bc80a90706152c5208a3f015a204c40886530f8e16e430f92bf029e0b04167807b1c1e1584482861a829f15242c881930ca6078c51f8a41125e0f0400988f1083635cc41f86630d1a184436d40c18596) (ReplayFast.packedGroup 6 0x124413e828f15060f646c4868d197a383213ecedf1db6125c23e9139067a311c79e8e49160102ee5418267057a02ec01f86150cfe09f42ea828f85fe06841fe8c05051d0bfe637833b00ea0a3a15ec03f0c2a19fc13385d1168e125c748864b0d1a0cf488140bb807e185413380911c9e0af2048c67f0ba22d1c74884e2807f0a0c33f803f065202ec24886010ba20244744879d1c8e129c0d0807b05b21dd460b85368123174413382ff0342024425591b919b10bfe2e8881f1f7611d441a40bb865200fc33f80bb1d122a0c1ef879d05fe311c1ec8f850f6e39ec53040bb865200fc05d8a8304fa0bfe82e8b1906660aec53a853d077a1d542d58fb71ff61edc17f81b3067623842378d310edd02ee133800d22de0ca401f867f101a31bc5418333188e06042da80bb0baa1b5c0d3815714ea16ac7db86911ff618f40d98e9d11de19a205dc181001a033c19d8b0708ca28b41a6834f059e29d42d58fb70d223e244018ffb036629e43718505060602ec74e4329807e0ca42ab83bb188e099c01f855709222a0c3008b011e7a1f943468056877719fc3008e4709910ca601f8267001a19fc15e84910c02033c2e8832908fa43cc40f835987be0d32194cce715ed0af62de8ac915ae2acc36f9046807f099c33f803f057a3a243ce83fb150636241ec868d0f6e192c3b8819905b2103215ec2670cfe0af41fd8a831b121a3432581d78c2e3a440eb42bd807e19fc63782bd15063624346864b032e185a15ec64902e23bb4156d0a50c9500fe13382ad06b2099c02a83bb0cfe207c15e8b7f0f52158c7488171007e176462386c7093e1c0438386170a720274194829f15063d7c78f45638c96138c852435984ce0d64156c3fb188e0ab21fdc67f057a41721acc2670ac619fc40f83fb188e0d622b1c67f09221a8425cce910c950fee15e87af05821de41de8a2d14f22a0c53a8a4514fa381c36f86fb04123e9c4a08359033b0674598435994fa3d7c57c4267865a099a15dcba3152a2acc25c868f1a91099e41c82670ac60aec1fd8359188e0ccc54142bb801e1a1c1fd84370f120aea25bc4b70ba9158e133856306b30d64248456384ce003c2ab835905771a1c15d453f8a6e1dda271c0211bd6192a25bc7890ef61742133c2670cfe0d7630a84e302b5099e33f8839065a0d74744881f18de03e4248877900ea060403b84b70682138c2ea85d9207a1b5c3638eed034e185c197815708fa311c0bf8099057245643db9213086a1fe43fb86ff13620da416486f904ce1c64400853f0a9218fa1aec83906b9156e2ad8b688aaf16f454145558a5e21321aec35d14f22a0c53e881f0dbe1de437c847d1e2229d479e928b1f2e1a343df4519966e01ea271c01f0d61137e0bc87d9014512de19688d706a10cfe0dd8ff8857b0aec74880210c96155485242bb8baa176436385550c2d0ace15980e4856301ec66e85d50342207a14dc7eb235109c624b82bc832f19d46378e89032e075e77685d88397032c1b441c98e72134c8204169a4e21e241af4119844e1e9a054c02123ee185a053c52d0edd02960eb859a801b029c00688451e29027e30e832112321d0402881e309be2552006c0a7057616dc15884e3104202942c089190882027c2ab800d093601442dc837d1f2e204432981e30c46158c4038d40814b029c04f89830aae003415d85b7056202a42dc837d04e21d1c36a8051014a11047cb81e30c46094c4058d410762376c40385ac814b078c08c8518813f029c271849b057616dc1588051013e16e41be80a50d1a05a432981c90e8e2ed430d86570a62078c311895521c2192a0e4c1690ca6029434680a709c6208415d85b7056216e42c0891908821a444aa90e70c9505a605384e30936163427182b1014e027c15d85b70b720df4129849b07aa0df41d88c690b5a1d1c5da86d500a2078c3118e790a6201ec801857f0a321102052c0a705620aec2db80a51232314c1d840a5814e138c24d8821057616dc15880510b720df40f1862312aa35040e481cb0536194c36d859f067e187c2c0878d0e8202948f8816900f50cfe15882bb0c46029c271849b013e02a42db85b906fa094c24183b10c36195c6ed85310b590a6e15882bb0c4616dc028837d0b72078c6a0809b014e138c24d83d5013e02a419f878d075a1d1c12983b11e5a1f042c8829a867f029c271855c856316e4423803a838f053c21b90370042185c0e3833e852f0ac48de8b490c8a48ba122c2b50fc21dc201dc845007502b669e80ad0dce1302056cd3d0e3a1c6c12284b68077029c24d80a907aa027c15d85b71ec60a5c3db89830f820ec4273861f0076183405687fb0c4b18344ac80fa8077126c3c68441007608947ae85ac89cf1cec3b787092306139c3e2903a89cf18642ea87c511550a5e14b80a709360f54273892d1ec6194c15d85b903c6029c24d8ba7013e02a42db837d027220944138aff0d1a10542d6862b0c4a16442e786db06061864330861a8c4b10543158ba704ca1894398462b83c614f432f906107ae47c44b446258cba1fdc298855689cf3d8c053849b01520f5430f878d0fee126c3c68477174e1654273881307da0c0c2e7c139104a1ccc41344e7925a126a14bc0a7093611dc14b84e70b1b318c30f44e79ec620940538f630c56164405483d5093631a42d682bb0b72)) (q (ReplayFast.packedGroup 6 0x3644e88a2c84571e7400f8a731cfe1c2410183b7044e002c6338a2c83b300a453882c903f2007c5398359079e20940dd8695148a10841e1888708b20fcc7db8a750d1a26042d2879d12761c4c19784b512b2002c51687db002a200c11585bf1b263b54329830313ee0b3430681d9236108ae378875508fa11fc73f88770406001c0f887de83f31e7400f88270f6e38343b78771230639fc16b81f90d0608ac74442c9803e29cc49d880d14f2123417f83c5188e296c70b841f062a209420284e3092e169434a8d9308220b242b844059c2e12342d1894118763edc4168d93082223bc333808d12b90c5620f801f14e6385c246893b0f8e208c0d98411080a29d406684970b4a20c448b8314880b168c7708e0118623c6c20243c594f20cd417f801f14e6123449d8a450842108c1e288250956125c2d286951b26104418082c9811a1fe41648e0e89571a341e843c5948a108c210801f14e624ec3db87c7104610447ce803714ea12ac19784970b4a28b46c98916806f168c01b42ff803e29cc246893b05fe209c5ca88290f9212e452d84c9078a138e0668a74899320a45ca801f14e6123449d84c9078b125c2d286971982364c2088631078a0c02264ca4514ea240415c8fa70a5a1ac451644b9904e0cd452282ff14ea007c539893b0f6e1f1c3e48f9d065e12ac51685a51f4e2cec8a28c3108b202d42f642ff803e29cc246893b0eaa168c4a08f851862364c41388291ff61f240d9868d082222a41e8808d05fe296a25bc52d019112d64ac833b218e0eac19e43cf8f3a1edc3b88f9d0d060f3c74444ab8d061a8415c864b086e05c403d40cd8d4219bc15c864b066e14b406643578fba1f6c25586a7002908ae63f8357045512b647587fc89571f743ed801502ee184c21b876720bd125e2d28de48923123466084f91b261654333440d8d36044470043fd830a18fa0e0cb0503810fee1b488031a76307413283a087a319bc2fd852d07770cec41543598f3a0d8c33782bd093a10dc82e4029805229f2199c5ed10050bfe7078bed0dde3a9c2f6402980522a0a15ec66f103d0ade0ae886880530af401482b714e21eec00f8a7314b63d7c41283d91c2e0bfc194cf3b062b0cb451643098b4a1a542b8865919450bfe0dd85dd1e0229ec3728f4f10aa0b8e2d283e2857b00a415b87bb104a16f41ec868d14b6459415e917d19523ac42fd42bd8f760cb41ec402980520a0a15cc6a10bf500a653e8a8305720cbc00f8a7314e230e434682bd00160cd45a68c390d2a16947af81bb0f761dfc5168a4505a20de46e68459085a10442608e1501b2319c32c834d00520b2c18042bd8cde0ac440f83d10c950ae6541801f077a0cbc581801980322a6c51886df04231bec108820903390ade581801f14e50ac645f8b7e833b30e47af87bb1fe206ec0ce42af948e294c60d8a48855b1cec9678c7e84fb1f643b8817909be3ac439d8e8712e207f473180c884cf160c863425f8406496a128c0d1020a04ea0ebc52d04e1065e78d840a82ff063c1a540ed8bea13648dc403584a21cba00fc839006a19fc00f86010ba203b45748475019103b600f867f0c0200d44eb801f006a180433f8469006a007c24886010d7e409c33f85d10ab61b6c346803d15063cf441287b722b248dc18490950191007e01a801f0cfe00fe30a8468803f0a0c00f80350cfe346c076803f1506007c33f85bd0e061e7474487b70ede1dc475882d91c561cd491b8823017500fe01a803f0cfe03b40eb852d20f900fe00f80350cfe099c83e849f0bb23a442b1401f803e186433f8267119a174407a8eed01da1e242ab8b0518de103416c82b0803f03b401f82670cfe065c00f8cd902fe176481e827d10362bba0bfc0cf04bd007e01f80ed032e19fc637807700ea097c06785d90baa40f436b801f034e05fc04c82b922b209f63db87031505097e54180ed14ea00fc0cb8d5121fe099c01a907d08ca29d42d58d510d223edc7c48b8b100629e42598a2d088e1edc3718b5b021646444f741978cfe099c0cb825f081a2c1416c82b10bb2429425c425f834206642ec8eed0041065e33f81d71dda065c15641d78f12420430b40ed866a00d205dcf8516da2aaa048c4ad146500fe133803f0aae024201fc5570cfe099c36381d70ac500d641c8035007e02ec12f867f1da63b6c24b80ed01ea194403d8619056e2c1415787750ee2305c29b86a1197a192c5c4912284bf19fc05d827d006902ee541803f04ce003405d825f0cfe233406780f506b231ba15bc76b1032417a12fc267145902ee01f86190cfe0af401a803f0c3219fc2e88497067900d601f86190cfe099c05d8ed31b8a03d412f8c6f160a00d466c840d05b20ac47ca8775182e14dc2d086a10db63dfc32542b19dda1dd212fca831fda19fc01f80bb1b8a186409a880d04be3cf434685f508ea46e2147c6a105c502ee8c7867f007e186405d82b7051e099c33f8e8919b21e747ca8619119a0ac407682af0ee21edc1ec42b79506099c00680bb007e186409a867f056e311c6c488270d1a0b8c7c286971496143453042e39dde185a15bc67f062a00d633f8c6f20ba186401a82b7096902ee01f86190cfe02ec541828f057b16f425b428f8ba20b8c253870120bd02ee541803f0c3219fc2de85d11dda452c30b403f807e1854133867f0176) (ReplayFast.packedGroup 6 0x106c23840ef96ae38d40778dd5201e14b4189448f9102192c0bb801483a32b0c54781d11e89121e5328a5f17da297223dc52d075611ea242cdd5062501be30b864b00de46ca23cd1b9081f136404042959da20a52202ca9d1d322db21f0c42d08b2130418186551c29094e1d7825287b30bec3a142e39b061a4455682e314c10f3e1e785c2838300140e08c6c87a3123461883cf922e036442743c59006116420885ed122e1bdc6334359953e3a647af4357909e0c0219cca310b4628ca199c5a510c50ca670b8949083635cc57f8dbb120206cc08785e106650c562069011027216ec370842d11b61304757810f1f050c2e0878f8885b30b641718d830d222ab2171c7bb05c5015e3f28601197a015a184d13918121eec90942e39bc610d216cca6f05af290c53091a51f110456282888308b2045472d4029803e2d3401442a993aa0aa440142bd8a221b0212fc0270a860d3a0cec8891261060e3ec817905f21dc40fe8e8708f21ac2007c839001d02e670a85a50b7e121c78d8509017105b64a4890081c7323407140b98b4a02e2014c0290dbe16ec42c40b98b82060c05c4127900a200a014c7850051033633e892e809b1e143c38dff0c1e0c02014c7870601007e2d286592485003e026819d001e0cb48ee40198c121ce419c400f833a013400780190052007c3a3832d02da1e74066925b024e097c93884cb099e336429b416d9e022a0c53d8ec70bba2db44128a7d03761b9438e885f057a05b2164ca9d14722fa4501419d80520064007804d033a49d43ce86091d161ce426985130fb6496c2f882b9094614dc938419d809a003c00c80291b0e0666304873908b90136007801900520674026832f05922e240cc83350d9506660cc879d0c120b5c74486830d0a083216bd05d09460cec3a7419d866a067215eca7314fa0b8c53d419d9506067400785dd0052139400f8ec7127629cc53e8a4514f62db4372842307c63dc42d3885f09861c6a12fc81f19be1c2a0cec029001e182400c80378e7220ba007c283006e003c196800a801f003c54141998f3a1d1c67b8524832f00bc475400f803200a40cb8199001e103c3ce87390a0e496c251849924e2329c29b400f833200640cb879d005219bc15e809d07be003c5168a5b22fa0d2c3a3825e833300640cb802906b20cbc16487b70e05065e01b8029003e065c5398a7d14ea296c2d183151a51065e19a8036813b167c2518196806f2a0c0ce8c47003200dc3ce802907b236243db868d0ede1dc40cc80bb0e72496c4328adf1bf6027429b41998f3a1dc43b7866f057a10dc16c807b0332192a0cec19d15050b263ce8f9d0ee21a0c26e8afb1d110ac680889d50dd213040878484833b00dc0268019081e0d62026c0190f3a00a42838499067900de00c8029003e29cc5418e0714fa29d42d18f9707b230e4337868d056234a415e8afb0a0d00661418029003200dc304801f009a29cc5418a79059204bc0ce8f7d14f50b2600583511aee24647068c5482f7284418589f4809b00a400c80370c12177400f893b14e62a0c53c817b06c204bc53d8e0d0dba2ecc5d6804d09660b2452d8e17246e209c42f868d083e17dc42a82110246019418489f685930ef41648ba3104e20940dd845082f729e4541801f14e600a400c8037148a05ec57f8a5b05922e8c2d28139104e20940dd84590e2a0b2400f8a7312760b5c1978a13145a083c1ab8b3a82f7291453c8a83003e29cc49d8029003200dc3db8e0d02f6134c1948a13179a07f452d8771065e1de45168fa7041e3d340d9835798ce17b215cc6a10be9067635082b90bf214b4831412f825e06743ee803c8653134c39a419d825e249471a412f89a63a540ce403795060a0c01b8029003e04bc53c8a5b07b20c5453d86dd0e7d0c5619680f122f904be0978a78838307c4124412f8f6e00dc00c802909ca007c5398a7514b638342d187c10f8e1f247fd81b307e6237418a866f06522914097800b1aee0d4462881c0865331f4194431594ea3544757873e825f29d449d8dbb025e1cfa0e0cb05038201e472f422b839a12b2108c45908220c0c046848f015500de00c801f14e629e453a80371f6e08ac53d86dd202100de00f8a730b4624ec1de8e0d0f8e1f2411586911f0a3fec01b88f2832f10dc2b240238bbe065a00cc029003e00640118a8282f7134c0bd819d807a2bf2011ca7914e6381c53e8d1714b613947af8e17083e0d5a00cca831a2e007c0148211065e0c541de801914fa333453c8ec714f628b401185a503390d5e3fb8c0916f6123c4d5431585ae4a0217fc6e1004d0b5e3048741105d0846197801f1a2e0ef4108419d9e361e1c0ce421195060b5c5568aa91c0a084451942d794e6380c53e401980322a7a014c02905050b2610c82b88427084c064422b8cde0f441ab86a70d46005415a82190eed00a60148a8283f316542a887fe83b31b7480284bd0d6900a6014801f127629cc53882c903f2076474b8c4714b608ac41282d7019a260417f83b7061627dc1968a2d06120f845f442ff9e020ca216bca5b083e385c1b0801f1d2e29c453a82d714f60edc13283a285af296c39d83288457296c3db8e0d1e0e0ca20ecc335005229c41648359003e29cc1e788250d2a07e40dd85a50f3a24ec5228421085a076453d80ad045611f42df85c30ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xfc20e7d00f039d06860c8819306a500fe0078713005216d451f892f146e290401f8a29042209940d08c630f1a097c40941a198c61e3440981931746196c16f8c630cb604e43c682cf05961e0c37d87f910021b844a481a1085a23842f688a30a4630741b4836d1046369a16fc3030026228420d8c6d1eaa26c41244211807e28a451b80290b6a003c51f8c63141a1e34409892f1482084412fc13903261e3405b86df0dc625240d0888b115222f4477866300ce0a9c1f7841b036236ea01fc00f148228dc51f80290b6a318c01f825f051b003c51f878d1026003c19a8a2b1c2e28fc1f3826503261e3449789210ffe03c40608a2e84bf003c4978a3f049f20fc2b1403f9482003c01485b5147e24bc51b8a0d0422318c3c68813032600fc51783a1049e019c75f87c7024d093e63181930f1a263c490854d03f2372437f826f0f6e3474279403f801e28fc6318653007d0846631878d1026064c5d1883f0cb6004c093c2cf063a1bfc3ff827909da234205bc1930df63554167850e805302dc014800d075a049c1ea41f590820a0a0d0c45903662dec6e44127801e126c8fa83350b5902de0078029075a126c1eb83d5174e01cc3c6881118663d044018ea5079d02962d282a88053003c0148aa3153628c40528383017e41e2052c00f154628c4539878d1286318c05f858b1e4a204c52f83ed0262210450b90ad154a25147a68ded0a1e0c0c18088010dc2213c5d1845911be02165ad8523007702dc34b8640805300a453c802900760214005825e810b003c0148a80807728b4014c841001e160c01480850076253c5638a8b15922b046018c53186602fc4968073104e0cac034836707820c0c0dd886111fa232c44a8f7b009a10943238733257202b427b84bb00960e0c128404d904e06ec0448f0305f61ff438e8721097a231c467403b801e0214014858306e6013401d883d071e048c4894085801e00a42c184e5014a01344a78ac715922b0405f8c33125a01cc6018b6d060620940dd88c502421094323873325720e0439087fd1b9e08fc042412181123c0c11540a5801e00a42c1800d107a0e3c489862303c60294127895500a227ac3828103019e168c35285c3096611f428a859d0b3e005416f807b0342265a026c25f001e13c46e88add159e023c4138bff104a1b7491a80b1037615cc10881271bfe23ca014c00f009a2b2456380290b062a2c619892d129e01cc18188931ef602fc53281f50bba0cd452781391f4e4ae40d98593174620943fe87f70d4202143bc8d6b045e048450041f5801e2b1c619892d129e02fc5328aa90b4614d409c80b9866a293a026c00f0052160c05c803b107a0cd40fa8129051a01320fac2ff017e3ffc6a281f485ff003c5498bbb235e0d1c61888031e361e3c3c882fe817300a42c18bc7092e0f4412f800f061a2b7452b80b906521a84536833d0a5a1fa42c743d1801e2f1c12f8a93177646bc05c8d9310060f4c03383d0892f0d8424b825f001e16ec1868a93177604a42a14497801e2f1c12f8bbb15ba46bc55885650b86200c7ac8ffb1c2e03645754029801e160c18a8029158e2b2424b8a4f1866003c563894f125a01cc09c8fa706060e0495c81b31552209434a81d0892f003c56380bf066a29921e2c5a31eb2065c6d98534862b0034078883c8053160c18a81d10052097c05cc00f169a007c24b85a515ba295c1e28ba305a23e9c6b980b90822200c75289168053003c0e8812f22661d640148ad4862b1394389859904be003c5a98add1562295c7ac83148b33097c0078add01e20cd48ba4583801e4b0451f892f146e29043c68583145e1234631865f0cc234bc5f68f451c1e204c37186e1059e0b9c18183010026099439e88a71c2e06b405b80b5054e28cc7008f830c8e0f222c1c00f09ca28dc51f878d125e318c32b865f0cc23d042c18a2903a228cc2c6c139102610347ac853508220b2c47385fc8b07003c51f8a370f1a3d04007892f147e3ed451d812f14663d647fd8b390ac70cd4515425f9e4a097c5e385628aff3fec479425f90021b8c370807104bd15960078a6d066a295a2abc3eb1025048e091875716450dce2b283730dba30cc27885571e36168c37e8a8686e72aac4a98a8d0b4630cc6608c310cbe0364401884f06e5159600791af1d862b3a2b1c5bb0aaf3c9461983ff10b20c022a8ce6b1051150e0078a25089e325c6f78e1d1f160d2c2a882d3004d14e623383548a6b3fec1884525814e0322290c6a10bf1127e296881c83a31a8457e404d809a35ac0e88a051aea27e20e8cd6b071e204c1f583ed03a20e540fb916f093e0c02026c00f12be2b54504838f009a0cd4536449f81be3e8430785c31d4a200a100ca81001f211c007404d8dbe16ec026880283f7210455941dd8b4a2fbc32c8655256227b416785a882ab0e9c0ee80f302a907562cc81fb03a9071624f820081df03bc3a084d30d660712289ccb30625142e5258aad1bc62982284c2970a66193a271ca8d148e376c52e44dd885a16c442a40a5824637c405287570a4113264fd838f1461130e094833701e20cd412b882510521edc20a873510123ac48168d8e89731e242ec44b58a1a2bfa256c535091d0f167d381390d2a125c00f85a5078912ae3588ee90a5a13641d0881d0a160202251cddb0bdd11c66ed8c6d1b76) (q (ReplayFast.packedGroup 6 0x2ae00780212581023e0028021005216d40478d6b199a3d34495858b1441023e6b58021148228e451d8a0d2032023c41282c7047a08e4055896d10262cbc41383bf119100160078021159e1b7456e8a25147e02c442f80051ba22db462480c5104900ee0bf834e804300ec010884114f100ee010854b018600a42da8bc700761e34631819d017e24b482586530b160c0441087131082296c0658335025f014452240cb841e3d346f7884f08fa2d6c2f180cf1e5227da01fce8723da08cc35e8b90807740d4010c00f0e2600a401f802115ba2b243c68c63017e24b44098a6f07da00ec2a4854d128a37243ff86ff05e6032c19a831f14b222bc1b4836d118606dc213403b801e2b7405f8a6f125a16d44b1858b18c6194c3c68713060200ec19a8a5900a3014426a87f880a30d9c486851110b615b43eb403b92c6083c6f78f4d08fa213c5ad85e305bd00860a8894f025e00a401d866b00420994028803f0b6a02fc4968a65100e0c843bc881110260fb419a8921149e1fdc0a787fe82a3003c01d812f00420994028803f005216d43c68c63029224b440980b707da263c490853d1b921ffc3db87c90f8e0c5c0f98995115e14b42998411109e06a47d380b3002a0cec3d9922108620f2a097c0290b6a00fc01d8051004204bc4a783b3001e44cc40887f70a9224b44c7912c825f003c899826518c602fc0a4892d225a263c2c585491b921ffc097814f8f921f1c0f989490c1500860078051005200ec01f85b50cd6053c0a8852d0aaa185c01086a7051600543b78777257e0ad45a741519e76054419e8a6482a324b479d878d18c63f14409898f128a0cf4508414f801e24b401485b5226644b40fb814907da263c490854d0fee3ec41d9408d801e36cc4af833514ae25247d4834f08b2063c18182f11df9014601d803f0052023402884e502a225040a74151801e19ac558862f051d053e0078a81001e177427282650cd62b1c04f895f0e26053c52b813912920ca40458459082229b4452885d023e1de44f4836d021a043c02585ed0df608246108504829f19ac04f8257024e053c34686170ece3ac439a414f801e209426187b70c320bfa093c14f08662024109852503860a2a04fc00f158e2b5487d8b9b251630e47af82f70ade09fc0dd844280a3003c0468029007616d454981d11562250404f8a81001e00a40eb874103a203c40289131067a473204fc00f158e2b5487d83f9251502360078029007619ac563895f007e16d4512844f22ea3a4c4038ad506421de47918def06960234400862f0c3218545ad8b8b14122a4c0c780d10916049c1ab408d801e289456380291bde11f47b08b5a807700fc0468167017e412c496819d00760e0c4a78a8b14ca0c0c04f8151155200a430088b104ca0cd41a981f3149e1edc1dac5cf0ff90e0e01d8265011a059c0ce803f125a412c05f8ba3005216d43c682111f8a162c05c8303116207cc3fc87b703663e9c1c18a5b066a29121c1c029025e0dcc300812906a6290a1b9ca61066a292a097ca69066a294a01dc167011a00fc01483a1007602341d08167033a00fc496904b174600a44a78a1d1516027c180815115521f943008585025e293c22b8949082105462d58691088e05420cec79316c1027e007894f158644cc1d9912d013e30e47af877f21b21a5c7818762807724b482580bf174616d43c68c6304223f1432d858b06060c04458803b017202140f98a190ff21f943008585036604bc7d38a0e810b237c7e2820f1e9a37b47c58801109e021420840b98d223b8405c403ba0963f1418088df14423ec41078f4d090237b4400884f0a464aec01d8b5a82cf003c540800f011a2a4c0ce8167158e2e8c014830d156218bc0948a57068e29b441783530fba1c8c21f4353801e00a45f190a501d90d1e20d88fb10510c36007895f0d223e147708f89082a02e408183bd101247320cec00f158e2b549458c390c6e3ed20b3c00f011a2a4c5638ba3007e00a41d08f3b089e45d47c5800f12be02e4558862f105d04be35f828b02cd02e62d586911f6e3e1478d833f088e3e240d9844911e5023601f80290b6a1394046821114f200a42da803f09ca023410880b90e8218540288a0101e2293c0978097155102360468200825f1f942698584811b003c0148ac7174602e43a082650c2a00fc3898051141203c452b81391f4e10b4208808d061a29b404b882f15610236007895f011a2fec06d83471f421bd42d888028173139401f80290b6a3cec0ce8211143a29944a7892d20962e8c27283530172204432d830311d2165c3fb81b31f4e1a5c5278829025e06dc7c48aa88173253c3c98301060623a42cb8db308223e9c05c4353801e253c5619133076630e47af809f02422bc2108c92d20962e8c3c68c631f8a196c1b38303065622d447488d30b2e33b46e487ff041e16ca0cec00f158e00fc512844f1e7600a430a83471e4637bc1a5880108fa2d6c067818f0bb6194c81d82c107e2084445d854103390d1e007895f0f1e0bc2190c14f07690c3620d8c6d172a26c456d41519ff62e2c95c411f844a256414586a7091d027e0078ac7209620443c582d11f4e196c95c86950fa22092028c029075e0c844aa8051013e242408f815100290bfe5f185d085bf184450542cb901e24c2108c00f031e257c1b388c1000a) (ReplayFast.packedGroup 6 0x10920a0c005028224bc2a58a39148216a45158e3b16da20fc4128415083e10741588a330d3221b459c8a310cd63ee451784bd178232ec39086e90206042c119910d06f50ac60a08a390a9629040018a3b1c7620944978a2b107e2db420e841f0b52177442a85671fe21de425b8c06828315740a080bf16be299c5088a610562290c11f91b50bce0afc1b642b186c2146a0a0c55d000a050430885fd033a02fc4ea886b125a2d7c5308a430fda0cac2d58a5d0562120c27b45fd86c2157428dc8410bf90506132855d0c16184406181410bfa21ac05f892d16be29bc72089490c3e1f0409c851b0399182e06183610c2217f605f892d16be298453789410f822db4412869b11e63c0c17d8721097a21ac115455d8c1602fc4968b5f14ce28442ae904b033a0c0c2fe8a43047e46d4420836d14de06dc6e7845708b117f60ce8303118a0d8430e823d8f822db44128697084a01b411e81211d6e13ac390455d817e299c50885dd018629bc3e08b6d104a06ec2ae8a43047e115c5a2455d8d42030c05f8a6f0aba17f4064460b84ca182c30d8611033a21ac05f892d16be290c30e861f8f8204e41da461b8c1618440ce80bf2096186c30ec84114dd186e5af892d060622c405f8265000a1bc400187c116da07cc4258825082a1ff40bd90ef0e66119412085da8c1709942ee860b0c220506061886b017e24b45af8a4314de04e48958fa70f8221540a083b48c17182c308c0bf14cd182e35080c3017e29bc0018b6d1096105487785fd8a5a185c189880b0ce22d3c5c489748bf7201c2f7c8570029155e3358fb9066a155a2f6c66b0bc70cec5e845e180ea1e8410644838c2a120a2abc6010a6319ac2ab43f7875e078c29887a11e66202c1fb80e88af71a6c20f8828873f1a840f1866b068a201c36d8617073e15ec00a45db86ce0cac44e85da8bbf0d9c1958303113a04242edc2150bc61302084c2431a7a0db408488f88b9713ac3fe45bd876e332a2ddc6571c2a02922dbcb711da516ce2358522876b0c0c42d83b48b5328e45148ddb1455169e25e8b14899f02fc53744cb8996133c21990ee845b2b2c4ab8aad14a62a3c1168a208b43195c5f7459f9f0a068227bc4f71461167605f8a608b37290c05f8a288b33070c1ab84308b27037c2e18c871895162e6638832828b0ef40988144872f299c530839714b91616325861702e225422c1ca2b1452106c7aa863a8b033e9c16889008adf1b942b6c8110eba194c3df4145942e051454f45658cda1426284880a8abb02fc5338a11028a29a22abc6a100dd0ade1bc82b689ef083c05f8a5e86a719dc03d421380be249a007c00f000a0a0a007c00507aa0eb413f8ba7005216d42b2800506a6110478a83d5075a09fc5d3802907661e342ab8213056a204c1f683350952003c32d83031f6e33840d942b58cd6201c42b8015056a1572109c00504fe0eb42b783d4824f19ac42b8433024e13dc4048ffd04250d4e00283d5075a09fc5d380290b6a0d4c2b2c58b09d10d4e014800507aa0eb413f8ba70aca155c1d9858106a6264419d88110ada1804329865b0cba0c047a6884f016617c44e783a086a700a4300842b105e00f43a085f50e460d4a2c0c3d504fe15be8fa85ac8adb180433586a1019607447774565800a0eb43c6827e8abb086485845558f8e146a215c2550fba10ac15a89a0801f003c2ae4543801e210a2a0c00f2051091e00782468a4b003c3b04515801e433a27bc00f257d079600781e489e7003c4c241ad801e06b226bc00f247513560078dd08987003c5f1449b801e244a0acc00f02b1105e0078416892f003c594448f801e172a245c00f167d12060078bba889f003c8d74449801e3f6a221c00f203d10fe0078bfe8863003c89843f9801e135a1f7c00f0d710f4e00792c487a3003c96043cf801e4a821e5c00f22750ece00785808707003c87d4357801e473218fc00f22ed0bfe00790e285ef003c7e342f3801e265216fc00f12bd08c60078230858f003c56a428f801e295a13fc00f093508e60078a3e8423003c504420f801e2a8a104c00f159d070e0078adc8353003c54941a1801e2ac20c7c00f158d05fe00787aa82cf003c5124151801e29b2002c00514f221040028a37004200a40078ac11592300c56388250d1a000c56180bf14ca05445549003029d05460078ac11592300c5b68ac7104a06ec3468003158602fc532892d0c02053c0ce904b17464ae417d8cb70e41053e10c80cb8cd6185a011c999175d001601080290b6a00142a590b309e2053c0078a81108200160078021005216d40028023258213c4065814f8dba3c943c68c631d862e344098d550412064c3b4898e8197003c2da84f10b1602fc8678f2504ca2b44565878d18c6204c0c980cb0a1e02dc490853d1b921ffc3db81f3132a22bc296884f067602ca065c00f18c61e34409819315a202fc8678f2509e209940ce8367060622d40f987f903663e9c19a92c4815702ac062c3e91f2502ae05786dd10be1e5c47185711f21008e0108029001e2b3c56e80230c023744047c8511765008e0078acf0dba2b74058895f156237445d98b6d104a06ec01140859b36208c616400581560014010808515a23e645134085805216d40108005011e1d5405584f11d7a3c9450f878d18c6083c4a281a10a1e0c045d180850421))) (q (q (ReplayFast.packedGroup 6 0xb340f987fc82f720f405f824710760e5a0a2c003017e05ec53440ad904202b2042c027001a0cd40618085099d05063508c42810b030c013800d0f820214056859d18a61a6c34c883d06c202fc123883b104e29742d388f2815b02fc8e54085801a1a846218246804f0504013892f0a9628e45208e3b00062db441281bb010a06745d1833514520c6469e8459085a16c447089b500120c0c624865d0dce205429183fc80130c6420888e7115e1164470842d1a7a16c40ce80030c3e07cc32e87fd102a165c0c280ad0c7e00242914085804e28e42a58a4116da38ec41281bb125e0504042869910da0cd451483191a7a116428285af021e1282042cb6d104a06ec0428a0d066a28a418c8b72810b2db40018a3b104a1a340a78a3100e606ec497800504ca0fdc4f8833514520c6442a8b7b10be0b344008cc70769009e01380850b89041e7708273021e1cda044c69302223692043cfa90e22204a042c0850112009c5558691104a009c044808502820ef404382c914a1021e3e387c9155616ac1b0857f0175021604480271556050400284fd06f629444358085143e264c22b894119c2374c3c98c3f10222a743298fb90b790216002802706f6294443584fd01122aac0a08085104a1a6c34c8139010e24b46e94087800a1e4c61f8a9d0cd63ee44ae8a8c810b13f45558ec70f921f1c1fb8a03010a24b44388ce10966374c61f8a9d067a01362968db4804f02240a083bd000a1bc4496804d033a412c083833516be0c04195814511be07ec2d5886d05520f8c4018087047a009c37988410869009e0038b5f078221fc1b3889d060623145078215004e176c087822d069d08f60038b5f078221fc1b3889d060623141de86f104ca085401385db069e04c405a8c7b045a291c14289f283f70ef408381fa845b0acc72d8426828b01340a08089000a1bc41de810703f60cd4825819d125a0c0c47c81451082296451381110e9105160a08005108205120afc459063608aa043c5ab010e1a4c0af8e9a828b1edc93588f90d2612fc28f8a95090604c2083d04b033a24b400187c116da400c5d188250376251c181830106ce0cac46284591112237c44e8139133e090417d823d0b621c7410a86e706960d3c29182ca809b02240a083bd018601340838a271566258c1bd8a590e92179c088827b2369041e026808902820ef400286f100061f045b688250d1a041c1b08b5f045a05142f38569152d08b6335814f1f7208b2083c003077a041c149839fa472251a149c86b0f8220940dd892d02420ac41818a970f2639044cf88f282431f0441281bb118a0a4c21282fb185e04820a2c92d142e24ac50c8c3300e621b401341078f8220940dd868d0bda19ac0a2814f1f72255c5568a8f140a4934720886d020e32ea026c0c3125a02240a080050de209940268ab312c60dec52c8cf5073e2a9403990110dce009a1cfc0c314b22acc1de866b06763ee45e88a9515f2282c9148291037609ea013c367113a40443748027073d0136132892d0f822db4026831919ea2d7c1da879300e6204449087f6809b1f0441281bb0006099449683bd0de205140988b53056222c446288f7052607cc2128699009a19e411541458f8220940dd868d0cd6053c7dc8aad151e493417d83a281130dec0a288410112294456882c9833a2e8c435892d02723e9c6e94089828221040a2837b0bba0ef40ce892d20960b241dd8a270e92258c52c823f06060da446288d9036e109c13d80891a9a3adc39085cb08c10eee825892d033a1f045d188250d2e0eec18c8b5f12c90eee4998a0f0606231411e42c9a09624b40ce8841000a1bc413282c912c6296419589d50bbe282c1dd85bb15490eee30682dd0b6a099437881350432210420a896314b20d9c1e0889d10fe0da41598243073f08541a742c984ca412c496819d077a1bc400187c116da2e8c412868d0d2e0e7c4998a5311e60b24181899f00da04840f1860d11ee1de42c8804d0db6157c81d8130873f24b427b42c9926627cc479824105f6176c373871c843318040f183af23e20d120a2c37b0bba050406186a1028a254c5288ad10592287c4c9845719ea3e9c1cf814f153a01cc1588dd30366173c2b387f70ef208646034297852e0eea1cfc0c315a22b2c7468543172d0b261bd814514a2030c56889530bba05040028265073e155c1648a9d07da0fac2c084230842156603982b10a3706cc1da439f84ca0dec0a28a5101862b444a98141000a0ebc30683f7073e3b1c5658a9d0a8630cc2ac41458d420504061837b077a001449681450aba258c5138a590e92146c11f91b519ea040c0db827b029e31247798721154a1b9c2598073056217dc18088930c1a12540ba8251141515762ee83bd0f822db441285690aba17b42ab456996da1f0441281bb125a01cc61984b708422d7c42a8ed70c3d15760dd925114922e3c2108854828b24b4350814101860dec00286f104ca05144b18a5919ea146c1fb855714162a94958807305620d9c08485688a37030c705916b0ade2b5a0a2c265125a17741de87c116da20940a28557026201cc61984b709ef2d7c30f44b792660ac414941458006099449683af0c1a0fdc1cf8a5312ae051467a80730c3d10762d285a086f70cd40a042bfa2d635fc56b42b1925a01cc6198302852706ec46288f70526) (ReplayFast.packedGroup 6 0x47a128c9f91622303c958424f93ea07a452e424b93f6285c542823580920854181822d8f261654408854d1be508560d984591b5a209207dca49056203ea0bec0cd04ca02fc0568131056230cc07d8fa70272036207dcc3311263dec47b80bf13e6037c09d81b7096e06e45ca869c815b290c52f8fa7027233d406c4075804e008403a80fb125e29040ce883f145602b451885a50cae1d647b78407106503ee013802100ea045c07d8963033a21ac05f892d14de01a41e088e5111e02b455285a50cae16fc5fa85c108d624c46848060815b1f9400d8b49015903ee013802101f605f479d819d174624b48258b5f042a085e09c8fa702f508568258b5f125a0f04447806911ca29242d286570b8216fc5fa821482fb05f410b822d026108be39d8919218a1622116c6570b4a2e8c01582b10459085e10b8657186606745d1881507ca0fac49b8303045b04e47d38458842f250c106c83f14bd05f648c83af0c1a29242d286570b822fd440880cf14a61de4125828b09cd03ee306802700421f941a280fb05820bac0be801b1e76290c49b886b129205ea0bec323075e1cec12a891480eb183409a8117004e00842ee82b90a42136426d88b701f6026403a8a41141a28a4229833b145501d60138075017e03b45374075822e009c0e880210c1a0ae426c8521116e136c07d809916be078c03a82eb02063cec0be80ed1f4e0db452e8a1123420ac40d98459104a173c6d6826b0ff905f619d8a4281330ebc39d8325043901d6350860d0cd637142ad86da803718340f190cd0fca0d1416e8d6d169203ec03a82ab01320f7400d817d1c5227720c2c73b1f9a0cf2076c6a10c1a03b208bc02700420d8478081fb022e24bc5208a0d049e06120d7c5a51ede162c3ac4185925e27c401086f10bba07441208a2f146201240c281af1b5a1a7442a88f70f9237b411a88991d7e085a0c2c447104a20a43e38e6b167223ca08bc027004207ec78083610bba08b4106822f083a2a944a18a17030a06745428049125a412c19583c1110a22547bd8391027e034408b86970aa108be4938a0b13f602fc5d185a50cae067440a881107da0fac3be8069078223944478f6d0b7e08562d98930841b08b4013802103f63c0486686010fca1afc219801505d6097405f892d20960854128916f045e05ec34b820c845f0cd4537420d833a0c0c300817b104a20a461c81b70f6e39ac067872d00923cd40d585d70e022844510868107ea0832116c027004207ec78081d1017e08b48b7825104c230cc15888931b1a07a606f81e9045d06de4498f7b104a20a409d81b70365098601380211e0207ec12083352341094619a8a5c84831a8433580571e6908b60fd8215866a27d20fdcf0112c100ce288803283bb068438984e5219a083c2a08eaf2021062e303834702a20cec8dc80ed0b6e190c17041859d1632ac7784051818616ac410871304ca0ab43bc833d00a211941bc886882f72e8c0ce896481b324b42ac4091847e179c40187c305aa0db2042c2f5208d009e4208091004e03640b382090472021410882df09aa070c4128827037607ec1c7823f12162e3c214836c8123009c04880d99082009c042821102f6068406c820904720e3c16f84d50386056441281bb066a0a3c08682d11a7a33ec38b840a82f703641328027041208e40428211071e001416f85dd108213540e18825104e06ec19a828f05a234f40bd85571b9e275422c84110a0a22441288e4303163dea0bdc28f104e08e4108838f104a06ec00286f105be083c20b89ed03ba0b3c42a821516f6226c459818481b321040138239010a08441c7820902a22fec13280050de213540e18825104e2bfc3ea81bb06ae03640d08941028a10440d488af11ce120c0c2820f03be165a06cc82703761a3413280d9035205ec208808b112222bc4528f7b030a098464a417b85be2dec7f885730ad613bc166854f0f35036630484cb0be9021642080d9004e08e4042883d02ce082416f84d503862094346817b0342179c0fdc335051d05ee3068335051e08fc140836c81b3009c042809190820c7a042c84101220214013820905be13540e180d9034205ec1478b6d104a06ec21086990d2210b41fb886d1a7a130416385af07c505ee19a808481b3009c0e184d50122021409a820904720b7c2ee8123001a0a3c5b68825082a06ec2108d3d015a083c0bd89d51746007c08a83e101b2319c167834c82f70fdc42a8573089102b630682dd0431024600280ad010b009c042802702a205ec04881a1041207ec1ab8b6c83f709941b0883b028a06a20bdc027012206844208209031e1b7426a81c30283200c8bd843e8123009c1048123051e376c042c8410385009e013800d066a02143088a38810b009c05680850a960f4452080031476009c5158141146607ec14a81e302f60244116423d8eb618f40b18494845b18642a583d1148219ac1168857145e0edc3d28b430ea105ee519892f02f628c2116c66b1ce107ee519892f001a0d841328145145e20ec24184c902f739041b28c52828b005c3ea83a2828302142a58a41125e20fc2ee80850a9629040018a3b1c76009c0068141052a314c41387d5082a107c87788550a5a159c7f88779180d02160428027015b0cd40064085810a02fc30e4085810a009c1c7838d001a02b40a2817a830b)) (q (ReplayFast.packedGroup 6 0xcd44968a5919ea03ec54a811308262a940668c890562119c22c88f71cb6353411d869f020d044e67a80bf14de258c2da86190cd60ad42ea85d122d6033c23e8811069e143c0fc854913b103ee0278a2719ea24b405f8a6f006e2acc4b18027004213948668aa50562119c06684590a22057a066c0371566104c01385671f4615d45a481030ef245ac19086a7049902b60f1804f004e008401b8f3b015a03344968b5f01f63e9c09c8cf50262044c0bbd1732342443c29a413181f633d409c8fa716be24b479d80270042186433585d50ba22f44067847d069e0cec8b98a1114ba250422c83030f2616544ec87fe81f72d7c4968f3b004e00845258a471486283c09d8c61149232247fd82b1186614d40d983011e06209c02c80fb082a1de41b183210a2e05dc03c8986819b02b40f1804f004e008401b84e5219a24b45af80b51f4e04e406681138226250422c82b110d60c0c29e879320c2204432985490fee1edc6c8811f844a03a4799411382723e9c54b82b10366173c22c88250fee159c34687790a4a145c8de80790a5a0a5a066c05d22e502d65258a0f00b62922056c04f1e7604d40138021006e0d8419a9173142224dc496805d14ba021c8d0910f056230cc7fd8883036614d44138f0300da0bec13b84ed09d6170c2f580b50225021e3358d1a80bb3cec508892d126e008427290cd2342016e61983c4809f00dc043805b125e290451989f11282013c7c28691107e17a404b81ea809f28cc4f88941004e008439d82650e2602b4514813919c204348a9808b07e628ac45288e5009e28bc7298b1d06da08cc1248d2503e207bc412901117fa1a34518814f1475013e09c894119c21044448885d021a1394866804f146204fc33c8f7a80b7021c01380210e7600dc02e8a0b12c62acc05f892d14de0cd410f8a5915f22a54086887106da396c119805b019a17a40ce82bb12c9016e5598413154a322419f8fa300b6247a066c9630b6a0ad48b58ad71022143c2a4877f0a9a1edc68784ee80bb021c0138021006e01740d7836104ae046c7cf8103017e3e241b9405d804e008439d8265015a0174066811f039a04e408b82b502fa04c41588380822f04e47d3892d019a33d40f981170f2616543fb85550ffd045e181811683e704e4547844b0efa2fd420c83b4839b009c13280210e7602b402e811f125a03345258a4713e604ec0988c61056201cc6198bf10a6a045c32982eb0bf504ee2da82b5223e294c40888130f761dfc4c7411f925a02fc066859b13ea29848d28f55129230b44a0887106da022c22c8233116a0c0c69281f3039901760138021015a099427290cd019a24b408f8131056201cc619889300ba3dec95689f3027627f208fc0bf0b36297c8d2910f04d102b639d825701e2046c6548d671f3e3ac4679902b0d4e0c4a043c027004200dc0f182530192021c4978a41146628a44a0813919c20fcc47280ad033a20fc7cb8f85061611ba056c087004e00dc01081e304a603245148a41145e28cc09c894119c20f0c447842d114624bc13280dd08e20ce45188a2b191219e41fb8e39023d021e01380370042078c12980c904ca02b44b18a59156621ac05f892d14de092c2d5819d0576411c043830300d20c044728889011211642888e5b1a9a043c3fc90d902ca203c75c863e8497094c54a8ab312c603741fb841302622b5c644821d88ce0ada056c027006e00840f18253019202b40d7c0cd02f506b619d8bd120761e843e2417b842e067452585ab125a412c21a8ffb060606ca056c0270042078c12980c904ca037405f80cd015a04c449682b118660fdc0398116827704e41c04117916207cc07d8fa70272146a07dd11f04c6294a06ec3af0e7619ac5e8821d064e25a2064c73b066a095c783811b195233546b38c0d08ea0a2c00a84f305fe265a01bc027006e0df40068075107a0a54520833503f606b45154075804e3c040918257005218043f286bf002a032419b832509b2413c2fa90510d9a265a01bc0270042045c03a80dd01f624bc5208a2913e206bc506883f145604e401b8a2f0092060409d817b0cba092a01bc609006d06be4f8892f004e008441f819d1456093c0d78130849f009c39d8601105d03ee06e8075022e009c01080fb1416087c4b18a9514b21074552819d10d618044968303112605d41288a270092093a128c11700ea037407d8a0b083a2a943008027004202fc1508a6e81f7009c01080fb042e24cc4f98a0f083a29240ce90cd0c02291c496904b00920c0c4498f7b049f2f6c09f80cf0206328479a40fb804e03ec10bc86b125a2d7c10b40fb80421cec4f9841d14921804417859a81bb01d408b802703a2090406680fb148228a451789f1146204e403980dd141a012409d821503020c0c330824b88b620520c0c795063a204c1678d9482773de44de40dd804e008403a82410bba03ec08b8a4113e2160c518807314520334132813b023e060433080dd2356171c799847d08f60cf209dc0270f6e38e49668225095a1e84405411f827226d41da40fb804e01d412081d1022e033435085dd017e03ec5058a59154a29bc06f8cf50562224c0ba813b020617fc26c833c81f724b405f80cd004e00840be80fb1f4e04e467a824b0562036444981b308b23dec41285cf1fe21ff43bc877d049e09440f48a050aca) (ReplayFast.packedGroup 6 0x19ac15a82c709ae20940ae877f0f021a34181864b0076055c10285050b5e043c06a401f806e01840b381c304720b7c036828f1f4e04e4043820f01322e8c2d2808d0422105c76a820b040a007c23583e0811b00dc0308167038601b4147813904723e9c04c8ba308b2021c10785a51e760c7c013802105be078c30684af035235b44c0801f06060c74105808d069e09e41398591019e13b4119814d0b7e17cc80d4099806e021c107806102ce070c036828f027208e47d38f3b063e009c0e880ed0352084420b804913da082c10a845b117a0fc2043c03700c2070c036828f063e009c0108601010e006e00d8478810f062c120406d806e018419a831e80c3009c0108037038608e416f871304ca013c1478061034201b41079011081a3d6409c84590116238445281c102a2021c163809904a60fdc0d48f85015b0c2c4c0846e8133105c1fc81ed0491021e0ae86ed0a0a092494d406d806e068401381c3009e0a3c03680971f0a3e5c1088357035a0b1a036c0370342009c86681a90386250411c804f051e3e9c09c808b114a1164470873b04ca1c4c06e82110b320fe4218810d056a08cc1248d251ca60b1c0f88f5280c300dc11c802703860084027828f05be06640d48fa702720184107806d1746007c59d898108b21044181885d010e084420b82cf17d1021e10781990352177439d826505be04d4306822f053a40cc0258099228212cc27a80b3058e11fc376811480db00dc0138021033206a403081c3009e0a3c09c82391f4e177439d890106ae03b420b8203030a1edc412885516f63fc42b98c8509dd018601b80270042070c027828f0e7618042f8834723720542027c73b1e02095c783811b195203c40d08c0d0f6e202475891551726040c7c488251016040201bc04f001a00dc5208335099d00de027800d006e01844978a3300da0a540438029146201cc06687591ede20fc08e4087852a24bc00680ad066a28ac41f8086815b0a5430c85b503c624bc013800d06fa28dc3c680ad1ada0e8412c815302060dd4631865310263e241ef80b71eea38f418385ee815b0a540068563001a18644d6865308d101b6519802700da00a4518811b19522024259914c80db009c12b8335146601b439d811b195203c460688091d6245545c9810320763e2425c406d8b6a009c19a8a2b125e28dc41f828d18c50186027800d006e009c18a883d066a091c0f180c90052018403681270b5602b45c580bf14ca24dc05c40ad866a02fc52e406d817e44b45328a6906863202030c361017e0dca02dc41f1f21013e01b802700421bc4027806100b6290450589631566289c05f8a6f125a01b45528f0b083a0ac45c28c3300e6194c449806903d2235454a8493043e119420483370d1a20aa036c05b148200dc5598061141624b40278a27017e29bc4b180270042433454a822d00da0aec82585e90606224c22c81d306362f6c6ca80d10e6e04dc823406d8b6a258c15a833522d629644088cf50a1d016e030804f004e008401b805b125e28cc4f88a0d00ba28bc8668739146219e41e28ebf0e8a1edc5e2405d83020124056845b102a06340c8839080b7016c0138037009e018402e8335020d016e0138037009e018402e80210de203ec8b7892d066a039405a83db01b6016c036867919ea292205ac941125a45bc2728739016a3e9c09c845908220ac444889fb142e13ec5bc8c2d10e208cc7bd8d25027e09ac11540e5a2de00844fe8a4b14322a5c7d3813919ea03d415880df256201cc39c8459036e15dc2c987791fe101b68b780ad13f6168c61f85351ff60c043e484471e0601b441380590d1a43642c882fb0ef2281413b832109da076c80d8c3a815b2504024822d015a0c0c072405b80b62a1206dc9ef142e3c644018b85187e30cc2368c4b03da176a02ed17300ba036a07dc061009e009c0108037219a45bc06d8335056a24b407a894101f6044c7d3813919ea11641818793102215243fb844b045a0a22089c13b148d03ee08b8a0e81eb24b48b789fd14962a1c50c891b027233d411a40dba2de3cec8b98a1113ea29744968941009202b411680e506060fb406d8815031a0e42072c1b308b2209c78183d8815b1a6c2a84061809e009c0108037015a01844978a41146616ac3488825107e1edc71c8a2b0676147c51880f517a228a4329854480c302b401b80fb12c62acc2d580bf033a24b482580690782239444780e5154a195c7b68bf5187624c423585230d1e0182072c0fb12c6013c513892d015a067482583c1111e0cac43e8303060202fc5378037156616ac09a8027004216d486682bb066a2964401808908b2144472d8d4d04760164087827302ca1cdc0728473069a203c31f40fb815a00dc07d8107842e24cc0bd40fb809e02b401b80f5125a0cd48258f3b22e624dc348844702ed03d61ce81e3004e008486686191ada054c08183351f1245ca056c1e3009e009c0108037015a24bc5208a33141a25040668a290272338420880f5067228c433c87650a6a28ac16087951d7e202c40987b71c720f7c08f40f5815a290401b8a331282009c01080cd1452338409c84591152222c30c866b0baa2f4407a81e708720b0419d8a291456106c6f185271b7503364a0892f066a28ac2bd8b39010e28c2056c1e3009e009c01b80ad12c62acc51380bf14de)))) (q (q (ReplayFast.packedGroup 6 0x27da00ec00d001602fc52d892d10d624ec002800f003e067403483010606243c00d8a45042e2a0c00e8a750b5602240288a13004229f43be82ee8043001400790cd0e261d5413e877900b215d428887d6803b003c006801d067a0cec53e80e105c22fd429d86531f2a115200dc00d0035007e0068011818608c2007c00d0506003400885b9001e152c061820114f624ec0ce886b125a0cac00f85bb14e5007e006820114f6004452285b9001e152c05f892d127621ac061819d0602229c0108a7d14b6001400e801e80431ee43be85030f9e34f4152401f801e152c0068201002216e453d892d148a21ac06189d5033a24ec00286f114ea16ac042809114e2284c2ef828513ed0076355854680230034008800e803702fc313400f84620036007800d066a0092007c841003e3c5413f801d00361104348800f07ae3e5c274804f1049003e00e801f1e2a006c2208fb7001e007c00e8f150036110434885ab004a1edc4c183350952379c81d85e30069006e00f8027004a0074007802107aa015c00d83d704fe3c544c88ba7006e12a422b88250d2a1a5c01d4057803e3c54010800f003a009401383d5174e09fc4c1801b07ae013c34b82b10365013e3db851e806f09fc00d83d70cae16940fd8bef0799006e19a8601003500be304845c804f009400e800f0042007c78a83d5066a12a40138441005e3edc13f87b7130600dc2738779035a00b201bc4410d2216ac01ac16b079900be13f90cd04a60f5c2e983cc804f007c1ea8021004a0074007827f005e18a4013802d8eb20f5a013c01f1e2a0084007801d004a0f5401784e918721a3401683350c021f94013805705ba17e45a481ab1baa0b6c3e2402f8e7609fc215833b007a16242a383cd083a0f5a016c73b0f6e3f343958c79259a136c846803d1692076c0b981ce803b007c78a83d5003a13a40168441005e264401a83d71282013c22b8c390d3600da027c01f1e2a00b42208941003a260c01283bd09d209fc3148c390d363d7c4cd88f2806b007c010800f1e2a007401284e9219a19ac61c868d0c96185c80980351d223b2c2ec403583c6186436d402f803e00b42208021001e3c5400e802509d20f5419a84a9005e00d41eb4037974e00ec13f403598721a6c34c8ba7009e09fa017c73b003e4334335802f0d1a185c2c28eb10b0e14bc01a882a805f30e4274402d8042003c00f8f15003a0094274827f0c521774016899100ce115c61c8f5f08462e5a016c6a10e760cd4016809b1a2a329c2c780ff062500b639d924b09b2050c19d80fe803b003c0108025056a01b400e83210a12201a00ec06d20c21e84799880b03c205c40d380e90039008600f8f15076200dc2209003003e0f5478a8021006e01842d6844107620ecc0328477005e110423b84bd0f8200b44c88335095208fc390406d8cda01b2016c44118a61a341fb802d07b6202c036833500f612a40f081a3210501b63cf843706c61272032c01f00420f5c01b806509d2110489f83b080cb139400f83d51e2a00841eb803700c216b422083b10f820ecc5d3827f00ca264419a84a9047e30cc1b484231d7e0ac44a0815e80cb0fdc016880b00ca418403d81e102e2069c00ec33b003a031a032c79f0139018605f827e806f007c01083d71e2a0ec41d983d5004a01844c88065006e019e19a84a880cb007c3e0827f0d420194350806700f2193c3d0852d0a660a5a01bcf15174e09fc11f845706d2108c01b869500750186012801f00420f5c78a83b10f820ecc1ea827f00c201b431484e90dca1d64350856c80db0f5c1e680df04fe00b47b680678d42202c27f890280c3009400f802107ae3c541d887c107660f5413f81230952018435083f700cb18a42b784e880c309fc78a8ba7006e1a5434b804f827200ee1588458806f314c78a40298a5a185a010c01f1e2a0ec43e083b307aa00a42208021006e00ec274843b0dca2f0423b403b803e008478a83b10f82400c412868d029d00de00f83b10882400c2f6402f9aba13a2014c01f07660ec478a827f0c02009416e802f132200ec2ab80370c020cd401484a9207608fc4bf85e08077007c1d8802f13220ecc300802505ba3c5419a8345095208fc1b484150bc23094274402f804a007c1d98f1507621f0413f80270aae00bc01bc4e9127e34d2017c029207600b63d0855e80531804723833c804f180416e8c9b0431009600f802187aa1fec13f401f9082009c01b82390386007c1be800d062a20f419a80750352013c0d08029031e25041868127013d007e01b81c30472009c010806102ce3cec00f81a1128201b41478fa702721164470803b041e113c012802d1f0a3e5c0564025834240444a08fa7027210b446d871303523abc6008024805b00b445e806500ce0dbc017848907e21ffc27c826f1f51019601688ef05be0c0c333831d041630ec178827909da1ffa012c1a1005a25047d38139085a236c22c88bd08220b7c38984e503ba0094033836f03be0fc43fb87ff1f52208c0e5402d805a37f2012c025063a0c0a01dc037038601840b3801f0342250411c806d051e3e9c09c845911c221ec2168f3b004e008416f85b5219a06a401d8691012e3e147cb830b1dc211bc26080651d0100ee01b8027004243340d481c300c2059c00f81a1128208e4036828f1f4e04e422c831f05be) (q (ReplayFast.packedGroup 6 0x11e002860116ea0b0c21c807916d2011c7678653037e0792023c19b0009007e002805700ce00d400480c305320edc6b68a71008e29d42d58a7b003e31ec53e81030d5e30aa023c005006a0a6402b90bf008e194c7674067806a015c2528fb9000a194c81d88371d9d00d600480c300ae3fdc32e865b0ca613c40338a5b1df60c0453d89f7018600d453c878d161a1d344e18a74806b180401a8a7880cf117c002405790820022026c93714be01cc02b402396663fda00fc00901861b948238a748027002c53287990025002611880090412070c5b6800d06ad0026011800915a2258c537801f033a3bec026875500ce2a9432b85a5010f1d9471388df0656275440180a50dd2058c11e8d0920dd019e0268ad112c60094513800d14b2011c55985ab0121011e0028601058630ac0338047076d0136568916b15ae20446bf86e50c66200a00fc00914de258c56880231df6003452c801f154a389c039876506060134559846700ef23e4439404d801229bc5688023001a007c5528e2712c63bec039832b06061d9452c86f1009a2a5403a8a27097610f203ac6a112c62b4413280750cda13fc8b58ad71c161fe43e7885a80eb00148cf86b100ea147429682be80eb1a843c483130ce203f47fe8f56809b0014469896309ca26dc50581090c1e200c373849301a6130200fc0050f9619ac22f801f009a45a200ec00503c60e9c36240098012007403a800d04b6106c05d4067894e01e43cf838b00cd01d60118075013619b403b808680eb0014004801d001a008c047807501360264338919f011a1ac203ac051073e009c03a409b801200342f24099800a008c03d822900120074006808f1e6637d4895868d0132460c603809b0a250266002807b045237d424c86b0811f1f2c0268ec700a22bfc2718a511786294a046c52d0f110226002852d02d1021e0378437010e3ccc603408781361a8c4dc861280cf0014172870f044e0eda032c99d0009017e002866b03c2100c07c81a70bb20cc40e2404d800a19ac42b86b109c2013200ec5dd00120074032805b001a44ac34a825b15fe3d546dd806719f2104402f876480eb065454e4065800a00742ee8009009e00348958065126629240018b6d1df601cc3b28e2714a615c42b3885f1fe21b9c3748779092a301c2968331016501be03c8f33086e40da033c41b096900760048023003a01d48b7883e808f00142528edf00ce154a00ec02300ea007400fc6010d42007c0374025800a0e94113868901f23ccc08c40098016008c0048a61004a297c61f80470eb204747b7404794c200948878a5f1ff619e461f893714ce2db40348311060604e4090402594c2299c720900314c2299c3e58a5d097a005c3e08b6d052211443904009926e002452f80250cae3dbc3ac85a505a6015c2a785be804b001401185dd14ce1f045b688250376009452e800d14860c6442a8b7b171e12ec6d687fd0466284402383171969009600285dd001a290c18c89d310aa3b5c5084009800a24dc53380230c020b0c21c82c1065a290c0438dcf004a44ac3e080030d2e00245348265076e30aa012c0250009021e0028601065a01d43e5853080df19ac0374075800a181c64840698f8226d200ec005094a3b7c2a9801d00cf1f9c4d74025894a120c41b837680470094011818f0412070c36e81a109aa0502011c00d00462b045648a651bb6293a011c00b001a00940338ad112c62acc52c86dd10061e64011824310ce225c80a8b8c80cf0034012806700ea01a4033c00d00ce254c533832914a1019e033800d004a1b7427887990162217c03680510af6238c1f48e27102a006e00d8a4880db2984521910f14be103433c831080cf0034012806700da01d65338a510f462aaa036c06700d313c4055851480cf001400680250cd6117c033917914cd019e002866b08be009400686dd09e21e6442f8515066200ec028857b11c60fa440a8191030e063467589f3148e12f41c8871f05fa07bc1e34051809e292a01dc0050c2a056a013c5a31681009601d800d0bba00945608ac914ca253c5278027009f106c0288d72804b00940338ad1154a258c0274067801a177475e895314ce20fc032ca6714a2106c0b780519eaa2e54028406194923a640b6405780163dbc3d68f6c80a3252442a404f8f1a1b741ff88110cae1b743cc88111026263c7a08802804b00940c786010386082426a808e803f1804335801f0ba900ee10481c3031e1b740a882df0bba1f5442f800d051e35cc63689491006090c26e4037800a088c10d903b0a310096300802515a22b2401acc630f1a194c1cc402589e2145441f8024804f016c0558dcf149e484c20d8c6d0a1a275413a40258c0219ac2ea8515003e180433585d108fa00945688cc309890096300866b0ba211f40128d6b199a365c37c910115fd009600286a10196008629686b0803f1a8435f91230c9500763398df68037061c675400f800a03dc85f86770ce61b3a006c32d0009002e1a08005801a0a0c0068a2d001a0804006800f0016001405f8a5b003a006c522801f0916085c4088bf515061de453e8179048a1f6414389c904ce10ba00fc00d00362914005893b003a29cc1588893017e296c4358005001e030c54181391f4e0e0406c81b308b229d413285cf0ace14043fb8a710ef21df40f48a7d0c4a) (ReplayFast.packedGroup 6 0x2441f38a7914260cac3c182070b623ed2048ca5b011f210400940358c660a8a009c00f1ad6204401a801300a7195c00f4013801e00d400c8fe9002635ac0a48053001a02ca042c00b1ad638246c880910895014e0028fe90bba013c1968037855e0c3a01ac005001e35ac4088653006e00d422f832d001e014a01ac00f1ad620440068034806f16d4007912d00260f9c6b581491022263c2a69139001a0c3c1948d96802b16d400a4035800a194c00c8009066242fc300840f06fd005636f80b6802735ac0a481f71026064c5348a650dbe3554009400f800a00dc01a80090fb2006400783a10e5a028c26f897502660bda007c009002a00d401f8821001e3fdc32d865d0eaa1c4c132800d010a29e43c68efb025d021600a8a5a806f00d400487d9002a00647fb8653001e29e43c6866509863c4201ac0150461007e4a18034802b210400a8019003e003c01b8d2a803f21040028015001e003401f801f1022194c042845f01490216002803f003e2044329845f015500fe5b58148806f0e7c41f8084802b00140048015003202c200ac00900320994094801500662104007809f0311005600280090252005435884d9007e244200ac0190012003c00a865318c620444a7801e802b001430082c3006e1f941d290bf0ba201542ad8727002a09548514085954a051c4df8ab28023001419687710d6207f484a400f801e0042019cfff0171003e0618019001e023c3bc8149102620440c980bb0066003405080b307ce2b2455281471566296403980b48067001405d80c30032023c3bc881307be20440a485b503aa003401983e7131e021454a8a27045a282a042c0050032023c3bc8811001e02ec40983df03aa002400685b5029200cc1f3898f0a9a14f40c989210742194c3fb87b709860bcc2ec852d1d62033c049872f03ce08cc0424033818600cc53740bb800a002c0618019011e1de4408881303260524007800904ca01ac00680b901662b24552814700e60b9a05cc00b1022204c0c98a5d14be2994048c073091a0b9a047c00f01860064006808f073e024405080b315922a940a38ab314b23bec039878d1c4e02d629c86f8816701442bd894116722a6c1948a48814300641cf8a6f14ba297c7ff8a4314c229942438a11129201cc33c8d6906a9024600280c3001e003404780190142194c33686711022110c3678fff019e024461a8050814300141d28089800a1ac42968089080602a2047c00d018616d404787b72426318c3c68dc9136a05243e98812801f001400c8009001e1de4408865301420014035800d217e12aa007c0050012006400780b187423ba2040c005074e18340f190e10039003e0048019001e0204056c6b100090206061847b0dd612c2007c005074a0034061800f010e41c435884d908f602242e4808081434a9404ec49f0d6102460a3812c811f0014017c0a70d6100660048019011e433401780c30d76001406187390fb2035c43290210e5638ac26884cd0a7d023e01780c30032008c00280191fee019e329835c80af2464077402f846200664208005001200bc3bc808f0122433400c808300ad00660048091219a023c017877900320e7c0334091800a023c0178779001a020c0488057902245bc02b4091800a0034041808f005e1de400488110ca61c340a480ab0149023e0028009011e0014050802f0ef200340418813102245bc0c9809d01220f9c04c8ab308262a945058a590aea197c086830308ce396c22c40a1800a00bc00490cd011a05fa042c81302922044019805118da25044f98a0f149e1ffc70b80b70dfe1b84137810b027900ce0058a4304be2992017c009010a00bc019916f014200d42d2865703ee16fc23e850681430014019802f010a0024006808f22de0c3c04e809101322acc56b8db9154902760e8800881371eec61c8f5f077e1112019c02f010a00248668033001a00ec029c2d9014900ee0508004806700bc00490cd1ad60214019803b0c2a19ac2e8847d227245441848a05155a454c529403b800a180c0958c7502b500ce0178009219a35ac19b88110ca600ea017c08500120034019805322de00bc04d8333013a141c23e80ab1f1e2a92055c83f05ad02768b78091107e029204dc0050012134c04d87390e1608840e4409b831200246958bcd04b500be002800913a600bc048801f107e25ac408402f8e8200ba029c033001a021400490cd0136014c04e80a505ae096c41f82131b7502964b18a6f15662b245058a590b56318c0ce810d18d617ac32e8e5b06d63bec31a409f84b620fc0cf8dba813b001430a84d3197a2d747d586c3007a1ab4161838b24ba14dc3ee8d9e8137001400487410c2a1ac4161838b099a09c4395803708020c9c3b682e8806700140048033011f1ce44e98ef880670214004808f22de003427281d1012202645598ac908262a945058a590f1a01c477d8575198e065c18180330af90266028857b12822ce4524915313f502462728a6f14be3ffc5218a61221e30fc33c858c811f0014004808d83ae1ac2043c0790ce6071a042c005065a00e2033c81100af195c01ac20d1549007e7ff878d107e2b22004c009206a015c00480c3033a007c32b85a51ede00ac5fa8a7b10220b4c0438a5a803f015c53980090186015c01a8067001a007c0238a7b22de29c4522808514e9))) (q (q (ReplayFast.packedGroup 6 0x8dc100800b0206177416f8713003a08440248105191e131c28287f308fe3bdc03180a0801f0a3c0e180130342250470b857b1ebe31b46dd83c30116223c456800e8027001414781c321822f32008c001000e070c0a882df0012063c70b800d051e0d5c6f18d7315fe31b46dd8949172a1edc1e1808b085a223c45288ad001e0fec31c85b103de0f22007c1b103de0a9c16280632509001e0008009038605440068201000a0a3c041821122a606842698bcc8003002c000800f0032002400980c3002219943bc86050126001a008c02f0026030c000800f003200244088653002200a453e8021005645bc01a402b80560012010c005217e011a008c005001a004c004800f003200a40088f330f4203e401040359022196c32e8a5b142629d44fb8efb0b5617a418182ef060100be00580050012004c000800f00321de430282f900224672015c33117a100a6002899d19050086002903b173d004e118800190820002003c0050016030c3bc879322da0be43a9881505a60fa43be8a8f12ae288454f875b065616947b68e1311be21f440185bf0ebe080c23f80128003019400387791022014c000401fa066089c03f400180ca003400f8029004200044b18943170e24cc72c80bc804300640328007001a1de440886530012003c00f83cf102600ac6b6802907ce064c01a809b144e2a545528a590eca01cc1e08303112a05d40108a0b005e00c60f186a10c1a00c201acad7153e294c09c8035009d00c604086db2026184a015c73b07de02a2014c0070ef20194534881317ea064c051401f800e00343bc8065001e00640048f3300c20e7c00d8d6d003e017404c8aa514b2282c2098ab30eca3cfc2ba846711ea1a7a00fc0050ce2055435886c70051006e0028f3308061cec0218620800f0194003801f0cae3dbc40882d3009a1df4002800b0032003c00482f91c4e195c4088f6f05a6169401587930eb620fc46f832b144e2a5443e85bf1eda384c23f88030ebe080c009c06f0981001e0068065000e204c40881930026028c00d896312ae378c499401b800a019400c800f00120be400680071022204c0c9801301460f9c00d8a27152a2b5c5528a590cbe1d941e08303112a05d40108a0b006200be209821d15650086024888d027e3bd43de8ae68037019400680071022204c0c9801301460f9c70b8359013600d40278a5280270014003800d001e002417c80650e261d54030839f0026006c5138aa514b2104c55987650aea119c02c401b800a0064007800905f2001c409801307ce01940068061073e20440c980511c2e008401a8301150a285c74c8a49124215340fc8f0506d1004e002800d0012018403689b50f6e00ba003c00d00ca001c8b5916d223e360c57f804f19c21a646c892391671001e006800900ca1d543c987950036203c00983e900c20e7c002800b00ca0064007800905f21bc4389875b065621f40108a27152a2a9420985bf0b82200c709847f10ea080c003806f83e2038a010c065001a385c010803500a1018600286a1218200c435885ff0a5a121201ac5a30a6900c600290c10c1a0ae2010ce171d322924030803105d9004e002880f00ca002449b8a5f006a004c23e809c803700140068019001e002417c8d6d00ca20543298021073e01b400d8a27152a2a9452c8ab31c4e119c1e0889503a601bc7368a0a80df00140108ab3154a0e9c0f1806f0296040c87387ef1c0101be00280cf01e604b423e867b106e01bc03d401b9c2e01442bd894108222ce400d830080db01941cf800d14de290c09c806c8043001435080210c2d026e0c9809a8147002c5378a5f14d20e543dd89b5226d024e0c1800480cb210400280930ef2003c0488009003239dc8b780651022204c32e865b001a027c02e80ab05760f9c052409f800a18040b04059857a0162049c841000a006400780091cee024404f881300ca204432d865d0ca6024c8b780a31e6a0cb402e83e705c60aec052c30314162acc52c88531639028e00280911cee033c05285cd065a058405140a58ba2003430080a385c6289c54a8a0b13522aca049c093001d02860ba80e6813f2104007809122de0194049916b107e45b2049c005133a001433d87090e1e20dc81d85d90ba2024c4d7852b13c902461a4800480cb001400c800f001239dc2da80c30cd6017c22f916f00ca1de479988111026064c048832d0ac20282048c0050186006400780091cee01943bc88111026064c02f8f330cd6117c8b785b50ba21804196805d07ce263c49080a280bb00648b78a6f14ba28444fa805d14c10196002866b08be003c00480191cee030c8b7805f0b6a0b9404f808f00ca024433d88111026129c0c98337014301ec160898f12420284051c0a30fee0a240528a27045a2a52052d153009d028e50789f3045a291a050ca6f248e29a204fcb9f000902460028009001e017c17280c30cd6117c047916b00ca0cdc88f916d15fe36ec027810d05110196002866b012601947318e47135e14a44f2408f810e0194047401182f21f643b8801103fa3ac4743408f800a20dc4d783530bb100d60058a5f023a2982009c00b102a1eb42e3400f8016003c6b580130186023c8968811032629f432d809f04ca02441f38a7923261b7c38c80351e35027e04780130186003c6b588110cba196c0a4881314fa) (ReplayFast.packedGroup 6 0x106c1418025004100260038001006e16b4004800107ae0494000801d075a00c413280731c4e002c409400980020a0c01180090086006401a8055010e0044056807b001e029c19380130e4a0a7a01bc0011e2a001c000802301e212a402b85ad005e2bfc000844107ae1f1c019c01d003e338459c4031803a008c00087790f1a005c1d6402380020a0c42080228057016c59c4027800e16b2011c00107623c5400680070002008c25440158c121a8400a40239bb616b2010cf850881007e0008ba6803b000413f400b80160b9a002cee9000900660358004802f0be400240159a260012009cf2b0009004607c8004801f0d6c0024009874a0012003c32f0009000e002866b08bd0006002832f000a00040038003065a0d42001c001000e000c0068d768007001c100800500120a64113800f000a000c061865700020df440a83df179e0d7a007c00714e5002600280090002001c1968d768013001c1008009000a03dc30c800f20fe17542eb86b1034a0ea2007c005000e08046b580f70c3241fc2ea83a90ca6205a004c0070006008c06140079082000e1188001000e000c0068d98800700140078009000e00041be800d060a3bac00c80390006005c00a8efb1c4e01cc70b8011073e0c0c00e83870025007650783811431004600281e31ada18340188155037a19b400840179af2285a00ac01904b620fc1c3892a80230014838807b04520ee486086a9007a481c191846305d23ccc14d4003800a001c00680391ada000400c8eeb060a003c004837d00060edc0088059070e29244998a47149629444a080171671004600281e301ae0cc4306815501d63ccc6a3400f800a001c000800f000a001c0048001026a00341828eeb003200e4008802b070e29244998013804e292a008c005000e003401c83a11dd200140048007000214541e58011001a26dc775801907a6125c1c3805080230f2c91c85a30022070c5688a271592389c0ec8b8d0dba39cc3c6826d16b2065c3ff40118b46011c0c78ec304110026002800700020024007c32d1b310026003800106fa00246b6800503c623fa004c07d0009001e00082650022003400a801f06e2004c0078009000e441400e878d18c6139440986610cbe0f9c0a48e1710b60c0c3fc87ff11d21f1c2cb401d8016003c00991050f1a318c40986610cbe0b9c246801d0089007e0028015001a004413281350082078c01b801f006605440e1828f06ae063c10781a9089e06844148f590d221a6c57f8139036610b447788610096124200fc00500820044006801503c600dc00f82df02a2070c1478357031e083c24081a910520e0c09c8b950042169402d89811982364c208863106020f241628cea806f0014020873b05f2320c113807f0036123c2b0868b1fa61ca2019c00b000200cc0158ab31592104c5528a95028e19e43c68c8900a500ae005839f1df6385c41f802b00e6389c1b3830311720e4c20d8d73070224045438aa9036a12343c682e719d500ae005883f1c2e3bec2218a8515361e3440983e9018224843ff401f800a010400a80110c1a00ac39d801e805700140058041002a09940158a6f15922a940a3878d1026318c1f4865f05cd00ae0028041002a00340088265006600fc41f802106b200dc8968e27010a2bfa010c6a1004100a60578811018a196c1814021800a0104015866d09fd0056002800b001a0044132800106fa16d403586b7009a0dc4009910500121e340108c631026194c1f483e71f8a385c41f801512421ffc0608089151d0096002804d0c02103c3584021800a0004006804d0026004435b91050f1a0014033881080230994000800d004a008401483710022003c89580091c4e1f5425187c100d201cc49988270606216c39987fc801300240004029801a0094014804904ca013c1cf805915a229bc52c8ab308262a9454a867917be32243b28efb0606044403b4059873e016402e8aab153a2944031c7651c2e33844a0841080bb01642718ddb028a292a02cca6714c2290c52e87c10522209a027c00d004a00a4027800314de2964552916b15ae204c5fa83e907ce195c32f8074800710148958b0100e6473c001877d1a9e254c5338ff10735013e002822703c6013c03c879f1a861c3a027c005044e41c449c86b11e6601ec39483ab23c60254226404993a60012014c005004a003413280010a2a0f4c01483cb0082013c010804900a1008601081c280a313c4713805900a22c7a02cc00b158201cc246878d00a70b9c4094051801620fc57f8d730836389c3ea8c0312021b743cb81b90fc6259a027c49715290096006826500020df40268371002200a4241802500aa3b1c02786c915fe138c0a2850a809f0014113868901f2180421c84011e561ac40ff8e4724061b4c8f8404d96c60012024c00b0b4619e40238ad115922e3436e80710f323c6c38c404789e2009a021c00501ee00d6002806b010e1b3c33b8088805f0234002402b8962127c056402987a60e2424d402184120d5c0ac401d8712291a00cc167070e0a3a009c28f07120842008ca0307122942007ca49071227ea004c9f50712290a003c0050e761882000c001206a00040a880090386001c008800d051e0d5c007859f03862e5470b805b07e623741e1889510fe209c3db8459035231b46dd8bcd046612cc6d781671ada)) (q (ReplayFast.packedGroup 3 0x23a001c00103ea001c0008003001e3c540028441001a00042d6894107ae00cc2544005804600241d08004801f000400e800307ae0eb43c687590002000c1eb85ad1e2a0054220800d0952002e00e801f00c5000e00080031e2a002c22089410002110478a8f850002007400f85ad1e2a0eb43c680290af1002e004800b0742003a001c001001616b478a800100120e840078441001a12a420d899100060f34086838506d5003e01180090009002e000800b0b5a3c5400684a9083600ec010400b805e008a004c00103ea00040118009002e006c1414009800e000400e8009006200b401180010b5a002478a800d0952) (ReplayFast.packedGroup 2 0x20a0c4208001004e0004001800d0952378c78a4003800600042744003800e0004141884100020a0c0008f150b5a0034254841b000a000c1eb801d003e2e5401540038002008c0018091079a025c04f8440800b008c000800d09523c542d680610882001400583d6800b008c001805f1e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474796 : (runProg 6 (evenMask 217) (s2474796,get4 s2474796 0) p2474796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h89 h105 h112 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u64 := (R u128 Z3264 128)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474796 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u89 (R u65 Z835 65) 89),Z4025,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1518,(R u112 Z2250 112)⟩,⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,(R Z4100 u32 32),Z983,Z983⟩,Z1696,(R u112 Z2368 112)⟩,⟨⟨Z472,Z3769,Z472,Z472⟩,(R u71 Z1139 71),Z1832,Z2579⟩,⟨⟨Z633,Z3952,Z633,Z633⟩,Z1378,(R u71 Z1994 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3211,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4043,Z880,Z880⟩,Z1552,(R u112 Z2266 112)⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨Z1004,Z4120,Z1004,Z1004⟩,Z1730,(R u112 Z2409 112)⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,Z1190,(R Z1874 u5 5),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R Z2060 u120 120),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u112 Z3300 112) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4062,Z911,Z911⟩,Z1576,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R (R Z391 u25 25) u137 137),Z3603,(R (R Z391 u25 25) u137 137),(R (R Z391 u25 25) u137 137)⟩,⟨Z1057,Z4147,Z1057,Z1057⟩,Z1763,Z2434⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3916,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1269,(R u6 Z1912 6),Z2683⟩,⟨⟨(R u71 Z720 71),Z3988,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3353,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z948,Z4080,Z948,Z948⟩,(R u128 Z1633 128),Z2348⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,(R u70 Z1099 70),Z1797,(R u57 Z2496 57)⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,Z1322,(R u70 Z1950 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u112 Z781 112),Z4006,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1486,Z2183,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3096 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4030,Z854,Z854⟩,Z1525,(R u112 Z2254 112)⟩,⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z4104,Z987,Z987⟩,Z1704,Z2374⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,(R u71 Z1148 71),Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3956,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u71 Z2002 71),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4048,Z889,Z889⟩,Z1561,Z2273⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1028 u5 5),Z4125,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1741,(R u112 Z2413 112)⟩,⟨⟨Z519,Z3904,Z519,Z519⟩,(R Z1213 u120 120),Z1883,Z2639⟩,⟨⟨Z686,Z3976,Z686,Z686⟩,Z1415,(R u57 Z2074 57),Z2797⟩⟩,⟨⟨⟨Z161,(R u128 (R u112 Z3309 112) 128),Z161,Z161⟩,⟨Z921,Z4066,Z921,Z921⟩,Z1584,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1773,(R u112 Z2468 112)⟩,⟨⟨Z568,Z3920,Z568,Z568⟩,Z1286,(R u6 Z1920 6),Z2693⟩,⟨⟨(R u71 Z729 71),Z3992,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),Z2154,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4085,Z954,Z954⟩,(R u1 Z1647 1),(R Z2355 u48 48)⟩,⟨⟨Z448,Z3690,Z448,Z448⟩,Z1105,Z1803,(R u57 Z2503 57)⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u7 Z1965 7),Z2730⟩,⟨⟨(R u1 Z795 1),Z4012,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z4034,Z863,Z863⟩,Z1530,Z2258⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z4110,Z993,Z993⟩,Z1715,Z2394⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,(R u71 Z1155 71),Z1845,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3960,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2011,(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3246 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4052,Z896,Z896⟩,Z1565,Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1745,(R u112 Z2418 112)⟩,⟨⟨Z525,Z3908,Z525,Z525⟩,(R u121 (R u89 Z1251 89) 121),Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3980,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u57 Z2081 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z928,Z4071,Z928,Z928⟩,(R u128 Z1620 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4157,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z577,Z3926,Z577,Z577⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u6 Z1925 6),(R Z2698 u120 120)⟩,⟨⟨Z739,Z3996,Z739,Z739⟩,(R u89 Z1460 89),(R (R Z2164 u105 105) u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z965,(R Z4090 u32 32),Z965,Z965⟩,(R u1 Z1656 1),(R u112 Z2359 112)⟩,⟨⟨Z457,Z3746,Z457,Z457⟩,(R u7 Z1118 7),(R (R Z1821 u44 44) u164 164),Z2541⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u7 Z1974 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4016,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u32 32),Z2205,(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3198 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4038,Z872,Z872⟩,Z1546,(R u112 Z2262 112)⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,Z1722,Z2399⟩,⟨⟨Z501,Z3896,Z501,Z501⟩,(R u56 Z1167 56),Z1850,Z2613⟩,⟨⟨(R u70 Z667 70),Z3966,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,Z2038,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u112 Z3293 112) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4057,Z902,Z902⟩,Z1570,Z2289⟩,⟨⟨(R u1 Z377 1),Z3586,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,Z2422⟩,⟨⟨Z530,Z3912,Z530,Z530⟩,(R u121 (R u89 Z1258 89) 121),(R Z1901 u69 69),Z2676⟩,⟨⟨(R u7 Z704 7),Z3984,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,Z2124,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4076,Z937,Z937⟩,(R u128 Z1628 128),Z2336⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4165,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z586,Z3930,Z586,Z586⟩,(R u89 Z1301 89),(R u70 Z1941 70),Z2712⟩,⟨⟨(R u112 Z772 112),Z4002,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1468,(R (R Z2168 u105 105) u122 122),Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4095 u32 32),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z466,Z3754,Z466,Z466⟩,(R u7 Z1126 7),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z625,Z3948,Z625,Z625⟩,Z1365,(R Z1979 u167 167),Z2753⟩,⟨⟨(R u65 Z824 65),Z4020,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R (R Z2219 u105 105) u123 123),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z4026,Z845,Z845⟩,Z1519,Z2251⟩,⟨⟨(R u7 Z292 7),Z3424,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,(R Z4101 u32 32),Z984,Z984⟩,Z1698,(R u112 Z2369 112)⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R u71 Z1142 71),Z1833,Z2580⟩,⟨⟨(R u6 Z638 6),(R Z3953 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u71 Z1997 71),Z2758⟩⟩,⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨Z882,Z4045,Z882,Z882⟩,Z1553,(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1731,(R u112 Z2410 112)⟩,⟨⟨Z510,Z3901,Z510,Z510⟩,Z1191,(R Z1875 u5 5),Z2626⟩,⟨⟨(R u70 Z677 70),Z3973,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R u57 Z2067 57),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u112 Z3302 112) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4063,Z913,Z913⟩,Z1578,Z2304⟩,⟨⟨(R u65 Z396 65),Z3606,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z4148,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z554,Z3917,Z554,Z554⟩,Z1280,(R u6 Z1914 6),Z2687⟩,⟨⟨(R u71 Z723 71),(R Z3989 u32 32),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z4081,Z950,Z950⟩,Z1634,(R Z2351 u48 48)⟩,⟨⟨Z442,Z3668,Z442,Z442⟩,(R u70 Z1100 70),Z1798,(R u57 Z2497 57)⟩,⟨⟨Z599,Z3937,Z599,Z599⟩,Z1327,(R u70 Z1951 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u112 Z784 112),Z4009,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1487,Z2185,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3102 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4031,Z856,Z856⟩,Z1526,(R u112 Z2255 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z4106,Z989,Z989⟩,Z1705,Z2380⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u71 Z1150 71),Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3957,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R u71 Z2003 71),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z4049,Z892,Z892⟩,Z1562,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3521,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z4126,Z1032,Z1032⟩,Z1742,(R u112 Z2414 112)⟩,⟨⟨Z521,Z3905,Z521,Z521⟩,(R Z1214 u120 120),Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3977,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R u57 Z2076 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z162,(R u128 (R Z3312 u120 120) 128),Z162,Z162⟩,⟨Z924,Z4067,Z924,Z924⟩,Z1585,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3611,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1774,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u6 Z1921 6),(R Z2694 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3993,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u89 Z1455 89),Z2156,Z2817⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4087,Z957,Z957⟩,(R u1 Z1649 1),(R u112 Z2356 112)⟩,⟨⟨Z450,Z3696,Z450,Z450⟩,Z1110,Z1806,(R u57 Z2505 57)⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u7 Z1967 7),Z2736⟩,⟨⟨(R u1 Z798 1),Z4013,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,(R Z4035 u32 32),Z866,Z866⟩,Z1532,Z2259⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z996,Z4111,Z996,Z996⟩,Z1716,Z2395⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,(R u71 Z1156 71),Z1846,Z2594⟩,⟨⟨(R u6 Z653 6),Z3961,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1396 u32 32),(R u56 Z2017 56),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3247 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4053,Z898,Z898⟩,Z1566,Z2281⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,⟨Z1043,Z4131,Z1043,Z1043⟩,Z1746,Z2419⟩,⟨⟨Z526,Z3909,Z526,Z526⟩,(R u121 (R u89 Z1252 89) 121),Z1892,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3981,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u57 Z2083 57),Z2804⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨Z929,Z4072,Z929,Z929⟩,(R u128 Z1622 128),Z2329⟩,⟨⟨Z425,Z3635,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1780,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z578,Z3927,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),(R Z2699 u120 120)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3997,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1462,(R Z2165 u105 105),Z2823⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4091 u32 32),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z459,Z3749,Z459,Z459⟩,(R u7 Z1120 7),(R (R Z1822 u52 52) u164 164),Z2547⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,(R u89 Z1351 89),(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z811 1),Z4017,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,Z2214,(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3199 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4039,Z873,Z873⟩,Z1547,Z2263⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4116,Z1001,Z1001⟩,Z1724,Z2401⟩,⟨⟨Z503,Z3897,Z503,Z503⟩,(R u56 Z1170 56),Z1851,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3967,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,(R u112 Z2039 112),Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3294 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4058,Z903,Z903⟩,Z1572,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2424⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z3913 u32 32),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 (R u89 Z1260 89) 121),(R Z1902 u69 69),Z2677⟩,⟨⟨(R u7 Z706 7),Z3985,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1424,Z2126,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,(R Z4077 u32 32),Z939,Z939⟩,(R u128 Z1629 128),Z2337⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,(R u112 Z2483 112)⟩,⟨⟨Z590,Z3933,Z590,Z590⟩,(R u89 Z1303 89),(R u70 Z1944 70),Z2713⟩,⟨⟨(R u112 Z775 112),Z4003,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u89 Z1471 89),(R Z2169 u122 122),Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,(R Z4096 u32 32),Z978,Z978⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,(R u7 Z1127 7),Z1826,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3949,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u71 Z1988 71),(R u56 Z2754 56)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4021,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1514,(R (R Z2220 u105 105) u123 123),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3052,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4027,Z847,Z847⟩,Z1522,Z2252⟩,⟨⟨(R u7 Z295 7),Z3425,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z4102,Z985,Z985⟩,Z1699,(R u112 Z2371 112)⟩,⟨⟨Z477,Z3774,Z477,Z477⟩,(R u71 Z1144 71),Z1835,Z2583⟩,⟨⟨(R u6 Z641 6),(R Z3954 u32 32),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u71 Z1999 71),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4046,Z884,Z884⟩,(R Z1555 u32 32),(R u112 Z2268 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1733,(R u112 Z2411 112)⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1194,Z1880,Z2627⟩,⟨⟨(R u70 Z679 70),Z3974,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u57 Z2070 57),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3303 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,(R Z4064 u32 32),Z916,Z916⟩,Z1579,Z2311⟩,⟨⟨(R u65 Z399 65),Z3608,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z4150,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,(R u112 Z2465 112)⟩,⟨⟨Z556,Z3918,Z556,Z556⟩,Z1281,(R u6 Z1915 6),Z2688⟩,⟨⟨(R u71 Z726 71),(R Z3990 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R (R Z2142 u58 58) u170 170),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4083,Z951,Z951⟩,Z1640,(R Z2352 u48 48)⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,(R u70 Z1102 70),Z1799,(R u57 Z2499 57)⟩,⟨⟨(R Z601 u5 5),Z3938,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1328,Z1952,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z786,Z4010,Z786,Z786⟩,Z1488,Z2188,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z4032,Z858,Z858⟩,Z1528,(R u112 Z2256 112)⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4107,Z990,Z990⟩,Z1707,Z2382⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,(R u71 Z1152 71),Z1841,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3958,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u71 Z2004 71),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,(R Z4050 u32 32),Z894,Z894⟩,Z1563,Z2277⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4127,Z1034,Z1034⟩,Z1743,(R u112 Z2415 112)⟩,⟨⟨Z522,Z3906,Z522,Z522⟩,(R u121 (R u89 Z1246 89) 121),Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3978,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u57 Z2078 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z925,Z4068,Z925,Z925⟩,Z1586,(R Z2326 u125 125)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3613,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u6 Z1073 6),Z4155,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z575,Z3922,Z575,Z575⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u6 Z1923 6),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z732 71),Z3994,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2158,Z2818⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z4088,Z962,Z962⟩,(R u1 Z1650 1),(R u112 Z2357 112)⟩,⟨⟨Z451,Z3742,Z451,Z451⟩,(R u7 Z1113 7),Z1812,(R u57 Z2506 57)⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1968 7),Z2742⟩,⟨⟨(R u1 Z802 1),Z4014,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z4036,Z868,Z868⟩,Z1534,(R u112 Z2260 112)⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4112,Z998,Z998⟩,Z1720,Z2396⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,Z1158,Z1847,Z2606⟩,⟨⟨(R u70 Z661 70),Z3962,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1402,(R u56 Z2023 56),(R u56 Z2768 56)⟩⟩,⟨⟨⟨Z88,Z3257,Z88,Z88⟩,⟨Z899,Z4054,Z899,Z899⟩,Z1567,Z2283⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,Z1748,Z2420⟩,⟨⟨Z527,Z3910,Z527,Z527⟩,(R u121 (R u89 Z1255 89) 121),Z1895,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3982,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2117,(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨Z931,Z4074,Z931,Z931⟩,(R u128 Z1623 128),Z2334⟩,⟨⟨Z427,Z3641,Z427,Z427⟩,⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z579,Z3928,Z579,Z579⟩,(R u89 Z1298 89),(R u70 Z1938 70),Z2700⟩,⟨⟨Z768,Z3998,Z768,Z768⟩,(R u89 Z1465 89),(R (R Z2166 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4092 u32 32),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z460,Z3750,Z460,Z460⟩,(R u7 Z1122 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R u89 Z1360 89),(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u145 145),Z4018,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,Z1509,(R (R Z2217 u105 105) u123 123),(R u56 Z2875 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3200 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4041,Z875,Z875⟩,Z1549,Z2264⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4117,Z1002,Z1002⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨Z504,Z3898,Z504,Z504⟩,(R u56 Z1176 56),Z1852,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R u112 Z2042 112),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u112 Z3296 112) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4060,Z905,Z905⟩,Z1573,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3599,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z4138,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1754,Z2425⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3914 u32 32),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 (R u89 Z1261 89) 121),Z1905,Z2681⟩,⟨⟨(R u71 Z714 71),Z3986,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2135,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3351,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4078,Z942,Z942⟩,(R u128 Z1631 128),Z2339⟩,⟨⟨Z434,Z3651,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4167,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,(R u57 Z2490 57)⟩,⟨⟨Z592,Z3934,Z592,Z592⟩,Z1312,(R u70 Z1947 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z777,Z4004,Z777,Z777⟩,(R Z1478 u125 125),Z2170,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,(R Z4097 u32 32),Z979,Z979⟩,Z1693,(R u112 Z2366 112)⟩,⟨⟨Z469,Z3757,Z469,Z469⟩,(R u7 Z1129 7),Z1828,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3950,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u71 Z1991 71),(R u56 Z2755 56)⟩,⟨⟨(R u65 Z830 65),Z4022,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2221 u123 123),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3095 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4029,Z849,Z849⟩,Z1523,Z2253⟩,⟨⟨(R u7 Z296 7),Z3427,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z4103,Z986,Z986⟩,Z1701,Z2372⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R u71 Z1146 71),Z1837,Z2586⟩,⟨⟨(R u6 Z642 6),Z3955,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u71 Z2000 71),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4047,Z886,Z886⟩,(R Z1558 u32 32),Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,(R u112 Z2412 112)⟩,⟨⟨Z516,Z3903,Z516,Z516⟩,Z1200,Z1881,Z2630⟩,⟨⟨Z682,Z3975,Z682,Z682⟩,Z1413,(R u57 Z2072 57),Z2796⟩⟩,⟨⟨⟨Z141,(R u128 (R u112 Z3306 112) 128),Z141,Z141⟩,⟨Z919,Z4065,Z919,Z919⟩,Z1581,Z2317⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3609,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1772,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z564,Z3919,Z564,Z564⟩,Z1283,(R u6 Z1918 6),Z2689⟩,⟨⟨(R u71 Z727 71),Z3991,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4084,Z952,Z952⟩,(R u1 Z1644 1),(R Z2353 u48 48)⟩,⟨⟨Z446,Z3689,Z446,Z446⟩,(R u70 Z1103 70),Z1800,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3939,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1339,Z1958,Z2729⟩,⟨⟨Z792,Z4011,Z792,Z792⟩,Z1490,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z4033,Z860,Z860⟩,Z1529,Z2257⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4108,Z992,Z992⟩,Z1710,Z2393⟩,⟨⟨Z490,Z3825,Z490,Z490⟩,(R u71 Z1153 71),Z1844,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3959,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2005,(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z4051,Z895,Z895⟩,Z1564,Z2278⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1744,(R u112 Z2416 112)⟩,⟨⟨Z524,Z3907,Z524,Z524⟩,(R u121 (R u89 Z1249 89) 121),Z1889,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z695 7),Z3979,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u57 Z2080 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z926,Z4070,Z926,Z926⟩,(R u128 Z1617 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4156,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1777,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z576,Z3925,Z576,Z576⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u6 Z1924 6),(R Z2696 u120 120)⟩,⟨⟨Z735,Z3995,Z735,Z735⟩,(R u89 Z1459 89),Z2161,Z2819⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4089,Z963,Z963⟩,(R u1 Z1653 1),(R u112 Z2358 112)⟩,⟨⟨Z454,Z3743,Z454,Z454⟩,(R u7 Z1116 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2511⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2201,(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z4037,Z870,Z870⟩,Z1545,(R u112 Z2261 112)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z4113,Z999,Z999⟩,Z1721,Z2398⟩,⟨⟨Z500,Z3895,Z500,Z500⟩,Z1163,Z1849,Z2610⟩,⟨⟨(R u70 Z664 70),Z3965,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R Z2033 u48 48),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z4056,Z900,Z900⟩,Z1569,Z2287⟩,⟨⟨(R u1 Z373 1),Z3551,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,Z1749,Z2421⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,(R u121 (R u89 Z1257 89) 121),(R Z1900 u69 69),Z2675⟩,⟨⟨(R u7 Z703 7),Z3983,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2122,Z2806⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨Z933,Z4075,Z933,Z933⟩,(R u128 Z1626 128),Z2335⟩,⟨⟨Z428,Z3642,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4161,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨Z580,Z3929,Z580,Z580⟩,(R u89 Z1300 89),(R u70 Z1940 70),Z2707⟩,⟨⟨Z771,Z4001,Z771,Z771⟩,(R u89 Z1466 89),(R (R Z2167 u105 105) u122 122),Z2832⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z4093 u32 32),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z463,Z3752,Z463,Z463⟩,(R u7 Z1124 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨Z622,Z3947,Z622,Z622⟩,(R u89 Z1362 89),(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4019 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R Z2218 u105 105),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3209 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z4042,Z878,Z878⟩,Z1550,Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4118,Z1003,Z1003⟩,Z1727,(R Z2406 u48 48)⟩,⟨⟨Z506,Z3899,Z506,Z506⟩,(R Z1184 u32 32),Z1863,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3969,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u112 Z2048 112),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3297 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4061,Z907,Z907⟩,Z1575,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z4139,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2427⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3915,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u89 Z1263 89),(R u6 Z1909 6),Z2682⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3352,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z4079,Z945,Z945⟩,(R u128 Z1632 128),Z2346⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,(R u70 Z1097 70),Z1795,(R u57 Z2493 57)⟩,⟨⟨Z593,Z3935,Z593,Z593⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u112 Z778 112),Z4005,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1481,Z2181,Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,(R Z4099 u32 32),Z981,Z981⟩,Z1695,(R u112 Z2367 112)⟩,⟨⟨Z471,Z3767,Z471,Z471⟩,(R u7 Z1130 7),Z1831,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3951,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,(R u71 Z1993 71),(R u56 Z2756 56)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4023,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1517,(R (R Z2222 u105 105) u123 123),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474796 ok2474796)
