import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2441914 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304224653533) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 14227767303) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557105825) (lf 14966988961)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 12080021544) (lf 4228243495) (lf 4228243495)) (lf 50032947060803) (lf 128108608413863)) (node (node (lf 819742003734659206) (lf 3211601) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579666835849238) (lf 15435874376) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62127843434569) (lf 62129722712109)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 52233044189211) (lf 62129856946257))) (node (node (node (lf 873787397950718084) (lf 17249050865) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 16912449543) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 7181492323)) (node (node (lf 1812127763) (lf 3522861) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 12886376500) (lf 62125695672361) (lf 62125695672361)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 15704342614) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 132507057873101)) (node (node (lf 2617548835) (lf 1105925) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 122610245066955) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 14227767313) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 1876069)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 119858981978166) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 1117024664621465828)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (node (lf 136902151184567) (lf 131956831289446) (lf 136902151184567) (lf 136902151184567)) (lf 12544200348022960848916) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 1089608) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 12839352759550854397980) (lf 811091))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 1062977070778040484)) (node (node (lf 7822230220957885309060) (lf 3227973) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363464596172608782356) (lf 136351925076026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 5839167561) (lf 7449927727)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 139103053717661) (lf 206716307046456)))) (node (node (node (node (lf 548883) (lf 140754468831420) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 14630469639) (lf 31338833174565) (lf 31338833174565)) (lf 7121298999747529801888) (lf 17248788641)) (node (node (lf 927837191354318982) (lf 3227943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 589864) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 9076843046387410583718)) (node (node (lf 1677893641) (lf 3408215) (lf 1677893641) (lf 1677893641)) (node (lf 135802505339063) (lf 16912449608) (lf 135802505339063) (lf 135802505339063)) (lf 132505178595533) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 52232909905947) (lf 13577312605488510992464))) (node (node (node (lf 303109) (lf 141303956250817) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 327697) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 7181459491)) (node (node (lf 10403094675) (lf 3326257) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 119858847760436) (lf 106114751783085) (lf 106114751783085)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772715033) (lf 125358956118106) (lf 31339772715033) (lf 31339772715033)) (lf 14295916691) (lf 130307900350637)) (node (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 139100906021037) (lf 999920078253867210) (lf 132507057856689))) (node (node (node (lf 79174032212100) (lf 3178761) (lf 79174032212100) (lf 79174032212100)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 954875284410613892) (lf 13134550210374361710628)) (node (node (lf 117108257235091) (lf 3440955) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 131953610063926) (lf 12148170915) (lf 12148170915)) (lf 15906513101) (lf 136355549880550)) (node (node (lf 2214830101) (lf 3359083) (lf 2214830101) (lf 2214830101)) (node (lf 136901614280857) (lf 136355146301546) (lf 136901614280857) (lf 136901614280857)) (lf 120960574963908) (lf 1957999)) (node (node (lf 55528357437477) (lf 1089622) (lf 55528357437477) (lf 55528357437477)) (lf 4228341815) (lf 14832853149) (lf 2023651))) (node (node (node (lf 385041) (lf 3195157) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 113263053914246) (lf 1892455)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 1572950) (lf 101716973625493) (lf 101716973625493)) (lf 14027448523) (lf 130307900137643)) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (lf 105016045559987) (lf 5839069209) (lf 132507192090799)) (node (node (lf 56628003282983) (lf 10200743943) (lf 56628003282983) (lf 56628003282983)) (lf 864796144030826654) (lf 6376087631) (lf 141303956185273)))) (node (node (node (node (lf 1335429) (lf 7449862207) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 15435874311) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933327044768) (lf 1153043565163184288)) (node (node (lf 663569) (lf 3424553) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 15301640232) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 720660063086346376) (lf 3178841) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505322647) (lf 126458065109076) (lf 135802505322647) (lf 135802505322647)) (lf 1728595) (lf 68727060930637)) (node (node (lf 10805829785) (lf 3539325) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 12765561280206010400794) (lf 13577312605488242360368))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 12214255633) (lf 129204227498147) (lf 129204227498147)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 14161207443) (lf 3473717) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 131953475846196) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 120409073885339) (lf 3260771) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 1744981) (lf 132507057823949)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 139101174472885) (lf 999919527894007962) (lf 141303419314353))) (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 1026937276964839556) (lf 128108474425509)) (node (node (lf 99516339658901) (lf 3277117) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 12482838586) (lf 12282388627) (lf 12282388627)) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 85837127663781805736280084) (lf 3309933) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116994424628740248) (lf 138555109113976) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 120960574849172) (lf 62129856897071)) (node (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 139103053766861) (lf 1859763))) (node (node (node (lf 385055) (lf 3227927) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 10201251864) (lf 1433647) (lf 1433647)) (lf 5436416071) (lf 13208364209916567371814)) (node (node (lf 84022336846697872777953286) (lf 3195211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846776247694688404) (lf 15705047146) (lf 846776247694688404) (lf 846776247694688404)) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 3539315) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 8120868889) (lf 131407411994799)) (node (node (lf 56628540203047) (lf 12080701492) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 12913148743045081579550) (lf 136905708339384)))) (node (node (node (node (lf 1597575) (lf 210014103650366) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 16107044871) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5570601027) (lf 6913040483)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 16643981352) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 828750302635262088) (lf 3391835) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 12953329821) (lf 3441023) (lf 12953329821) (lf 12953329821)) (lf 11658900734477227884572) (lf 122610379350171) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1572881) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 15504007331)) (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 12886392886) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 131956697071716) (lf 106115288719541) (lf 106115288719541)) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 15235080355) (lf 12483338298) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 68725718605901) (lf 8892402629997261095088))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (node (lf 90673421238059478307651620) (lf 16107315312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 3309887) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 5839052823) (lf 61030076833839)) (node (node (lf 810742502000967812) (lf 15704563818) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405471) (lf 14832803997) (lf 16712130743))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 128653061865496) (lf 7449485359) (lf 7449485359)) (lf 4899512329) (lf 135805726957799)) (node (node (lf 100615985504407) (lf 3457357) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930791) (lf 14227767368) (lf 34638441930791) (lf 34638441930791)) (lf 16040714439) (lf 1941613)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 1549304248285069336) (lf 1080995317645164718)) (node (node (lf 127005338427555) (lf 1572871) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 14967087313) (lf 208915598770268))))) (node (node (node (node (node (lf 548869) (lf 141304224653501) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 14228185172) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 141300197728417) (lf 17248805025)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 12214255656) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 9076870068535266394310)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 15704342600) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 51133398278219) (lf 62129856946225))) (node (node (node (lf 1089541) (lf 141304224686273) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 6913024067)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 12080185396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 16107044950) (lf 31339772813353) (lf 31339772813353)) (lf 6107586579) (lf 132507057873069)) (node (node (lf 2885984291) (lf 1089543) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 122610245066907) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3277113) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (lf 15906480331) (lf 1117024664621465828)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 121510330785989) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 14227767301) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 14832853205) (lf 811059))) (node (node (node (lf 1679533) (lf 3490067) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 10200875032) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 138550948364346) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 8120885333) (lf 110620845065368920025317422)) (node (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299327662) (lf 9298154428528259072156) (lf 141303956300009)))) (node (node (node (node (lf 548899) (lf 140754468700348) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 14630838362) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545776) (lf 140752388325584)) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 14227767336) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 9076870068535266164902)) (node (node (lf 3825410069) (lf 3424599) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 14227783764) (lf 101717107859607) (lf 101717107859607)) (lf 16174948559) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 12765570287955625001034) (lf 13577312605488510992432))) (node (node (node (lf 565253) (lf 17249018049) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 1187880) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 106993846205060452603936802)) (node (node (lf 12013707411) (lf 3375413) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 125356405981236) (lf 132503030849709) (lf 132503030849709)) (lf 6241755211) (lf 66527500738633)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 126458467762266) (lf 66524279136297) (lf 66524279136297)) (lf 14698569923) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021021) (lf 999920078253867162) (lf 141303419347153))) (node (node (node (lf 237585) (lf 3178765) (lf 237585) (lf 237585)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 1026932878448541828) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3506491) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 136351656640566) (lf 12148170899) (lf 12148170899)) (lf 14832738501) (lf 136355549880548)) (node (node (lf 4093878293) (lf 3391851) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184537) (lf 138554169589866) (lf 136902151184537) (lf 136902151184537)) (lf 120960574963860) (lf 62129856929895)) (node (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 121510733455565) (lf 2023635))) (node (node (node (lf 647185) (lf 3227925) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 12886147096) (lf 15906218149) (lf 15906218149)) (lf 126457193447558) (lf 61029808365607)) (node (node (lf 47832447000599) (lf 3424585) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571364) (lf 14631305306) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448519) (lf 131407411962027)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 8120885273) (lf 132507192058063)) (node (node (lf 56628540153895) (lf 10201653272) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 6376087583) (lf 140754200477928)))) (node (node (node (node (lf 1597573) (lf 25636487262) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 15436144742) (lf 57728186064937) (lf 57728186064937)) (lf 9445602263833815416992) (lf 140752388227232)) (node (node (lf 1187977) (lf 3457321) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 15435874344) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 828750302635278484) (lf 3293529) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135801968320663) (lf 128657088397396) (lf 135801968320663) (lf 135801968320663)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 12953329823) (lf 3359103) (lf 12953329823) (lf 12953329823)) (lf 68723570810925) (lf 12765570287405265141786) (lf 13577312604388730732592))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 12215001142) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 15369789603)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 136351522422836) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 3375461) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (lf 6241820755) (lf 132507057823917)) (node (node (lf 15235063971) (lf 12080685108) (lf 15235063971) (lf 15235063971)) (lf 139101174472877) (lf 1810525) (lf 132506789224625))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 130307497681093)) (node (node (lf 117108525703317) (lf 3309885) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (lf 1695823) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (lf 1116998273120780440) (lf 6376054867) (lf 7584211023)) (node (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 11732412989545260630046) (lf 139103053766813) (lf 1728691))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 44535120453641) (lf 13208337187768711561254)) (node (node (lf 84023517438318590189256710) (lf 3244363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 16107700336) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 8120770585) (lf 1080995317913796814)) (node (node (lf 88858040197222780681601030) (lf 12214255623) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 14967070927) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 141304224751857) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 16107233392) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644342851) (lf 7181475939)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 16912449576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 14630469718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6107619411) (lf 110016824881924623630434348)) (node (node (lf 12953329817) (lf 3473791) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 121510733439179) (lf 132507192107185))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1573009) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 15772442819)) (node (node (lf 29139004465171) (lf 3424567) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 12214403126) (lf 3691421747) (lf 3691421747)) (lf 100344827939109294114947140) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107974297) (lf 136354743648356) (lf 101717107974297) (lf 101717107974297)) (lf 6241820741) (lf 139104127590573)) (node (node (lf 12013887651) (lf 1572869) (lf 12013887651) (lf 12013887651)) (lf 7084401006900703232156) (lf 68725718605853) (lf 9445818464107209818288))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661834789) (lf 126456320278586) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3375473) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 52232641470535) (lf 7449960527)) (node (node (lf 1026915284114751620) (lf 16107044869) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691372719) (lf 16980353229) (lf 16577781943))) (node (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 131951596797976) (lf 3154468903) (lf 3154468903)) (lf 5436416009) (lf 131407277777095)) (node (node (lf 711652314142883974) (lf 3359055) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437260579666835947558) (lf 704584) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040845519) (lf 62129722712165)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 1549304248150851608) (lf 1076488969238724782)) (node (node (lf 127005875298467) (lf 1572999) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171377) (lf 17248805085) (lf 208915598770236))))) (node (node (node (node (node (lf 286727) (lf 139104127525053) (lf 286727) (lf 286727)) (node (lf 1035927981531652230) (lf 704519) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115288670369) (lf 17248788689)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 12482723880) (lf 7449600047) (lf 7449600047)) (lf 50033081278531) (lf 9076870068535266394278)) (node (node (lf 13745439023113) (lf 3424597) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 16107044936) (lf 101717107957927) (lf 101717107957927)) (lf 12396576851988690042896) (lf 59930565189709)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 51133398278171) (lf 62129722695761))) (node (node (node (lf 73733) (lf 17249050817) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 10200743953) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 6913024035)) (node (node (lf 82814444134824463330082835) (lf 3211569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813337) (lf 16643981398) (lf 31339772813337) (lf 31339772813337)) (lf 14698586323) (lf 139104127639781)) (node (node (lf 6644080675) (lf 1187845) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 122610245001371) (lf 141303419347177))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064422562) (lf 704529) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 126456051843126) (lf 12282405043) (lf 12282405043)) (lf 14027432133) (lf 131957033582820)) (node (node (lf 4093878299) (lf 3506535) (lf 4093878299) (lf 4093878299)) (node (lf 106115288703129) (lf 138553901154406) (lf 106115288703129) (lf 106115288703129)) (lf 121510330785941) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 14832853197) (lf 679987))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 1062975421309026468)) (node (node (lf 30238247673875) (lf 3162439) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464594523139899412) (lf 1572936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 14832607389) (lf 3539313) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 5839167513) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 864796144299327646) (lf 1826911) (lf 141303956299961)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104060407996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061861) (lf 15301640199) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545760) (lf 122060556337312)) (node (node (lf 139273) (lf 3375401) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 704552) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 9076870067985174806694)) (node (node (lf 101715631349911) (lf 3490135) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (lf 16174948557) (lf 68727060930661)) (node (node (lf 88521357631641) (lf 3473789) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 12765570287955625000986) (lf 111225344864161882050265136))) (node (node (node (lf 1122437) (lf 17248952513) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 15504023779)) (node (node (lf 14161191059) (lf 3391797) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 126455917625396) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 3162467) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136281) (lf 128657491050586) (lf 66524279136281) (lf 66524279136281)) (lf 14698569875) (lf 139104127639725)) (node (node (lf 11208532131) (lf 327685) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 999920078253801626) (lf 132507057660081))) (node (node (node (lf 368657) (lf 3195149) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 1026937276495052932) (lf 130307766132963)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (lf 15906480325) (lf 1925227)) (node (node (lf 6241361941) (lf 3441003) (lf 6241361941) (lf 6241361941)) (node (lf 864792845495992472) (lf 136355548954736) (lf 864792845495992472) (lf 864792845495992472)) (lf 117112082825364) (lf 7584211051)) (node (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 139103053766869) (lf 2023603))) (node (node (node (lf 385031) (lf 3277077) (lf 385031) (lf 385031)) (node (lf 15906349229) (lf 10201137176) (lf 15906349229) (lf 15906349229)) (lf 126457663250566) (lf 56631493189671)) (node (node (lf 47832446984211) (lf 3490121) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163571348) (lf 15302393956) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966989007) (lf 129207851638955)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 8120868937) (lf 132507192058031)) (node (node (lf 56628003266595) (lf 327687) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421881) (lf 6376054863) (lf 1153058410315186360)))) (node (node (node (node (lf 1204359) (lf 25636487230) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 15704342535) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 140752254009504)) (node (node (lf 1319057) (lf 3506473) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 15704342568) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 828746454143238280) (lf 3342681) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 3383707) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 122610379350227) (lf 132507192107241))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 15772475619)) (node (node (lf 7748434236364146507923) (lf 3522869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880016) (lf 138550545711156) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279021593) (lf 126459138850916) (lf 66524279021593) (lf 66524279021593)) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 11476983971) (lf 12214255621) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 51133398294605) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 43435608825923) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3211583) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 12482953274) (lf 12550824083) (lf 12550824083)) (lf 5436465223) (lf 59930565173291)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 6376054855) (lf 7584210991)) (node (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 14832804045) (lf 135255098540210))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 125354526933016) (lf 3288719399) (lf 3288719399)) (lf 5436416069) (lf 13208364209916567142438)) (node (node (lf 87421443301523) (lf 3293515) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 16644571256) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 1549304248285167688) (lf 1080995317913796782)) (node (node (lf 88859811120685952352403462) (lf 12214919222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691389089) (lf 14967070879) (lf 2072701)))) (node (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 16643981319) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033746499) (lf 6778806339)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 62129454243881)) (node (node (lf 32437673631771) (lf 3490139) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 15301640278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5839151171) (lf 132507057873125)) (node (node (lf 7084274890716363292816) (lf 3506559) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 121510733439131) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 589841) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 46732801122323) (lf 3473719) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297269) (lf 138553766936676) (lf 136901614297269) (lf 136901614297269)) (lf 6241820693) (lf 9298240007368016167116)) (node (node (lf 15235113123) (lf 1572997) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401697964) (lf 68725718556749) (lf 9445818464106941382832))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 128655343566906) (lf 29140480991253) (lf 29140480991253)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3408241) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 52232641470487) (lf 7449960495)) (node (node (lf 1026919682161262724) (lf 16107217008) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691372703) (lf 16980353181) (lf 136356019617974))) (node (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 99135754491495030974873608) (lf 131407277777063)) (node (node (lf 819738705199775878) (lf 3457359) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437260579666835947542) (lf 14630469704) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8781650092566125297862) (lf 68727060930667)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1794139) (lf 1974385)) (node (node (lf 127005875364007) (lf 589831) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171361) (lf 14967087265) (lf 208915598639164))))) (node (node (node (node (node (lf 286739) (lf 140754468831452) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 1106006) (lf 26940786663461) (lf 26940786663461)) (lf 141300197695649) (lf 14832771233)) (node (node (lf 1695919) (lf 3211559) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1572904) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 8781695141208057757862)) (node (node (lf 1677910037) (lf 3359063) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 16643981384) (lf 105015777091751) (lf 105015777091751)) (lf 14027448525) (lf 59930565189677)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 52232909905995) (lf 62129722499121))) (node (node (node (lf 172037) (lf 17249018097) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 10201735192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 7181459523)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 12080300084) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1679437) (lf 62129454227529)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 16912449622) (lf 66524279136309) (lf 66524279136309)) (lf 14295916739) (lf 130307900350669)) (node (node (lf 2886000675) (lf 1089553) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 120410684874907) (lf 132507057856721))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1187926) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3391803) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 128655075131446) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 136355080093924)) (node (node (lf 6241361947) (lf 3539303) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184565) (lf 131957099724906) (lf 136902151184565) (lf 136902151184565)) (lf 121510330671253) (lf 9298240007367613317292)) (node (node (lf 29140078370853) (lf 704517) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 16980353243) (lf 203416228479026))) (node (node (node (lf 253969) (lf 3178773) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 100065759117336) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 47830433718291) (lf 3211591) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608667668) (lf 14228652116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 131407546245291)) (node (node (lf 8117414157133615939732) (lf 3359091) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 8120885321) (lf 132507192090831)) (node (node (lf 30239724216359) (lf 1105937) (lf 30239724216359) (lf 30239724216359)) (lf 864796144299262110) (lf 6376087639) (lf 136905775456441)))) (node (node (node (node (lf 1204357) (lf 1153060608667254972) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 15301927012) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595480224) (lf 140752388325536)) (node (node (lf 401425) (lf 3408169) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 14630469672) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 1908841)) (node (node (lf 101715631349909) (lf 3539287) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 125358553464916) (lf 135802505322663) (lf 135802505322663)) (lf 1080978823360118928) (lf 62129722662989)) (node (node (lf 10805829789) (lf 3506557) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 12765570287955624935450) (lf 13577312605488510795824))) (node (node (node (lf 1220741) (lf 1157563659344281792) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 12080783412) (lf 102815948431523) (lf 102815948431523)) (lf 14161633475) (lf 15772459235)) (node (node (lf 10403111059) (lf 3424565) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 3195235) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 981901281160872082) (lf 139104396091621)) (node (node (lf 11476967587) (lf 1089576) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 990912328639266970) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3244301) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 3178813) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 12886425658) (lf 12282388643) (lf 12282388643)) (lf 15906611405) (lf 61030211084387)) (node (node (lf 6241624093) (lf 3457387) (lf 6241624093) (lf 6241624093)) (node (lf 1116998273120780468) (lf 138554572243056) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 990909030104334484) (lf 7584211047)) (node (node (lf 88255274378863047984037892) (lf 15301640197) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228309039) (lf 121510733455517) (lf 1859795))) (node (node (node (lf 647175) (lf 3211543) (lf 647175) (lf 647175)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 13208364209916567371846)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 15436611686) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 6375596059) (lf 3506547) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 5704851481) (lf 131407411994831)) (node (node (lf 56628540137507) (lf 1105960) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421857) (lf 6376054815) (lf 140754200477880)))) (node (node (node (node (lf 1335431) (lf 25636356158) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 15704580202) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 1859683)) (node (node (lf 1450129) (lf 3522857) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 16107044904) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 828750302635278472) (lf 3359067) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925158) (lf 136353669906516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 10805813401) (lf 3408255) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 122610379350219) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 12483436602) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 15504007363)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863632) (lf 102266795671606) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289750265880) (lf 128658162139236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 12013854883) (lf 12214902838) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 68725718605909) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3277119) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 119859250413626) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 6376054807) (lf 7449960551)) (node (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 16980353237) (lf 16712130791))) (node (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 126454038577176) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 128108608643239)) (node (node (lf 100615582834835) (lf 3342667) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796951) (lf 16913006716) (lf 31339772796951) (lf 31339772796951)) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 1549285556453179416) (lf 1080995317913600174)) (node (node (lf 100617059360931) (lf 12483354682) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 122610177917086) (lf 68726792364093)))) (node (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 6778806307)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 15435874390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5839151123) (lf 139104396091627)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 121510733373595) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 1187912) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 8634112179769926238370)) (node (node (lf 29139004497941) (lf 3522871) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187619) (lf 12214517814) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 128658296356966) (lf 106115288719513) (lf 106115288719513)) (lf 51132995510293) (lf 9298240007368016167084)) (node (node (lf 8338730055520019054755) (lf 589829) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697948) (lf 68725718556701) (lf 9445818463007429755056))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 1062977070778040516)) (node (node (lf 7822230220957683957892) (lf 3195205) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608782372) (lf 131953878499386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 14832378013) (lf 3441009) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 12617996332616565440534) (lf 7449927759)) (node (node (lf 1026919682631049348) (lf 16643981317) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 105015911309487) (lf 139103053717709) (lf 2039929))) (node (node (node (lf 1433735) (lf 3457315) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 135805324288167)) (node (node (lf 819742003801809030) (lf 3178833) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437233557518980268054) (lf 15301640264) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1712209) (lf 62129722712141)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 52233044189259) (lf 62129856946281)) (node (node (lf 819750800901554310) (lf 1105992) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197728441) (lf 17248805073) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2441914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ee223dc47b0f25337631a86ee99b70e1c3fe4cd99486291c2b08a3e985f1f646174cd7920e25d266aca5919a71d344094cd18a5a04ea62ec61b0df61d3462e8646999f0d045194ccd9726191a665c1fb0d1933262e3880a998f12942d84be988be2fa2662cb5f197d081e103878a96bf2d7c49b4a37878e0f2420783a1146d330e21c8644998320844074cbf8e061fea65ec2fb1977308c45d4cb99332205265bc61b0df61a943224835930620d242cc85900ed32d605f82e099671d5c338484b9096015a5b0c1cb177125e65b08978996310ec3224833878e0df2418c833106132be06082e0995b19145b0893692af01dc3b1885f124e255a477c98111dd0efe21384bf089d0ef61df805f07790c2e0d6830b05dd32ae29285aa981f208c6548bf30e6a303a654c80b101217846134ca78ffa2614423c84713262da2620c50d18812fce1da8bf2994b1324262865e99471db40fc8684993f327c650c5db0e72201a64fcc13193532760cc85dd0c1d326e40388090bba2fca64ccb990945325e26780650bba1d1264ac4cb0891324e265844e99033204648cc9115121aa457f4c918d6a1a9c5484c8f963a1a4458f4c8199022ce2643cc830e721cec6434c8d8d1e00c401989c10d461abc4ea89d1191718b43314c8999061cdc39a8c8796fe0194642c3b51015320e403880907662dfa640cb050d5e2a5a63fcc7d16021abc5494c7d8d2a1a5c5444b7f8ba62dfa4a4c8471292259c36d85870f8d31de63b82e298f725f43f048b58e92204a422c8b5108a1f8263cc1e10d1931c61348064986f0d243f749a586921fb241ec9df107a31c41908c790fb226d44d289b1064626b24d2c9c7186e26944d44c7986421fba639cbbb0ff131be19087f097772f944c248ad93862eec4e3483d93be31c463789b10052009c63c87d90fae26d44e982bb05c622b441e888f137e31cc4d64c79986e26a463c87ee98e331c44ef4c79869626ea63bc2bb136931d64ca893298e700a401281eb0d460862485c97b121531be4e38c37135231c46374907932a241a638c82b137531be1a487ef134b26944e18bbb8ac226fa4d2c7cd134a008c06a8bbb05da09a41774c6d977a24ca635c9d317be273a46bc07707a621744aa88d698d3141c2684c6788be19ba632c62f0fa9136626b84d8908b21144bf4c63858e0e6c1754861925220ee03b883b10c131863ec87ee98bf0e341b14c5d9896204a62dc7d10de1316615d82e298af0cf43f84c37986e271a62ac1390709314e398806498a30ec44054897908a225a627c75f102522464bd8890989b205c625cbe51265312661f87fc988f22ac1714c459326211c499864898871be43fd4bdf805600a45ef4c418e621efa613c735184d30fe5af88ae987b1d3c30c866e987718643394c398c321d3c348867098370f5460d4c378ad226fa61ac935111d30ce14a808898631af43f54c2f867a1fba26cc4d9102530b6467839898570d1c3f74c29931222b249ac9891269309e39b8064984b2db44464bcd96b61d3c5e64c2397a62052610c83f12f121ce4c08872983f205c272881490eb260c43a4c1d8ea6204a60dc2cd063130664be89430ce1305e223806491271f64162833d063121064208892982b1f1c455899512cd304e39d8064982322ac42389931025303e2ef8806981b1ff4605c977181326244c34c0790561faa602cbe51155300e1a387ec980320f449f4bff858a0ce418c4bdd97ba224a5fdc52517f52ff625085b097f7170c2d54bf985c62fde42288b497eb179440c4bf3876601925f8c977131222b41714bef903a1fba5f6c93911612fae3108be98eae19ba5f3c97517cb26544c94be3977a25d25f0c97912f6257a5efc6190c912f764b1897c911325cc4444bdb86821fb25ecc361118b211c4624bd78052009c171489586821fba421c843112923b635d87ea9087210c4764bd58e4a20225e9c97b13312f461a388290fd92f3e31087c697932f244ba4bcd92ea2f2e423899310292e465c888ac9793211c4c98816978f0b143ec833d06352f1635e8bc3904e1faa5e0c2bd071a0b7a5dfc2bb064607ac171867311562ef64ca893c97771f343e5854b0a9a0bb40b284cb00c92ee621d8648976f18643234bb5875a01925d9c5150f8d2e662608b989763198c33084cd0e6601925d7c6630cc213342244ba189f22e825d6c23b0ded2eae30d86fb0db92ea63b286f6974f1f5c3ea4ba58c361c0c36d4ba3932a25225d0c29901112e7e261826100c92e7626185ae973726544464b998986201a5cbc7d306e216aa5cac6330fa92e4e49a8b91931225da5c6c0ef01da2e325c7c8bd1287258c4a14b8d83de07c45b2cb6500192e2e1bf81890b552e2609c85aa9273210449c4b8781d60bf25c2c1eb05f52e0e41e88ad05c120de41b80bd106a00325c0c1d90cc92dfe2e8806496fb0eac3954b7b8de21bdc13684c300c9216642c8b7980ae213641b884c96ef1d2c3384b75906602f4418c83100192dce31d84a10de92dc60068057106226044254b6f85f625d45b6c995116d1cae396872b00c92dae163839b06fd2da61e4881496cf126c2184b6580ee20d44c1885896c7216403b4b618ff22d7e41f898a96bb10a421386ee96b71a643f04b598d4a1f825abcabb0ace2afa5aacab9064e2a825a9c02f0152055409d807900c9) (ReplayFast.packedGroup 6 0x236c4544077924e01da489c927122523d649388f490c72554431485192aa214241cc955107100364b9800c910725cc441487192e621c2435c97310d518ae4c1862a91e3260c478489b9306226a434c98310d121964c088649133260444c487f92f621fa486c9891ac923f64c48918918f2624463487d932a21f242fc99510bd21764ca885c91bb265448b425991ba0962052c8dd0149233646e88cc82a324ac0a848559256215247dc92b123923e6495890c89cf258c27344bb92c612ea0d5c96303551f1e4b887c6914325bc3e3487f92d61f1a43ec9670f8d21ee4b687c68c5724bc3154865925a18aa431c9310c55139e47e84e690bf23ec27344bb91f212ea12cc8a104b106ae43f81aa90bb21f40d5415190f60542052c8650149215643180a480ef217c03b485190ba01da02bc85500ad213e42780569073214402b400d907200325d6c63d175930f63488c3c9767186c5d94cdf8d5e337a6a8c6191aa134ce34d8d32998f14b46634c8990463222185c2cf0615359e1678d7a9a6f0cfc6b34ca38fb634da63ac69718e9327631c8ca29753209464e40f3806e03ca152c08f0549141631a8ba8854f023c15340c5804e0312151c08f0545073e01481ce81e300dc07841f3807207ca0fac03903e9119601d8464887f00ac21f404781221412012c025008d367640f8d9c992b0d1c6314c9380663252287c033192511a6021846888d7010c235446d808611b2226c0330899012601e80488567026428740d9805e036206ec02f01b9036e01780da81bf00bc06f4097812e0aca158c09705610ad604b82b4856f025c15b419d812a06725d0c043174103ee01f80fa81ff00fc07f40fd807e03f2102c041040907fe02081fe820300fc080444980661122070c02f01c1077e01881de84070104101420180820802227c033089d112e019844a88a300cc22841db8062076a0eec03103b9076601881d89b3300bc6cc4d53897e354a1dfc033077d375603183c49ba7127c2d44dd1833618525e7c993102925a64c48969179d373e38f88089b9b1edc27787be88df11bc3c44dcb893e18d43b786ee9b930c945c3494f92c6253a6e3c3cf102937165f28cd2915f25ec4574dc38bce2c324a5c989129537060a9840c9b7f08ac14d4dbd8fae1fc26ddc50d0c2136e6390872300c936de39588089b6b08cc1be485790ae01da6d9c261047d36c6265866499fb117c67e4daf872a1ff26d6c28505060bea05fc0bf072a0b826d5c14d05c1214e02b892710a536a637e87fa9b4f1edc26487bc9b4b334c5dd8d189b4706642074835906a0032426c2a300ae21344524c5b98b60df2470c97311c1368613b827505f5367e1c3837c91bf260c46f4d9d874220226cdc6fb16253666054815501bd365e0db81b506f936564c9878a9b272eec3fd4987870e26244c387fa9b2309741be41ef83de18943384d8f8eae204a6c6c23b06f9362e0c981370315344638687fa927b344449e4d899616361e2b38af89b0b146c5864d838f161fec604895c98a70e141be815716f51cfe3998c528e7b1cf4031873e91cb26044724d818c8e192c30e843e9aff0b0c1e483629afb2da455c4d7b83f60c7a6bcc06100be1d021f2c5250b9a202c65583e38b5209b40ab8b9900c90c761f2808307c50c5618e87cd062935de1e885ef102d35d66898b68984719d44a0cc23128135ce5c882de9ae317842ef80649adf176c2ee80649adb0ffc1f883169ad7018403183ba9ad30bbc175816101b5359e1ee80f906312ebe5d780330cc535964b487c6986701046194d63805e00cc2a64d618d7e199a6afc2bd05762ada5d9c43b1766191449c896c9aab072c6aa8c749abb16ac2d6842f0949356e30c861b167d35660ab85ae9aaf30d410c48579302215a6aacbed05bd354e21384a49aa319bc63686449a9f00bc0b08c269a9b00bc019854e9a970af416f4d498e061fe2482c97b1209351e1bd87d4926f25ec49b4d3f9a7e266a6a2c1cb177d350e4148c30987b1c3461e8d150ff123ae4bd88ea9a8318843ab8ce8917f237445f4d3f928619ba69ec6ed070934ee1e482fc9a7302cc09d4d378c5a34d616287d49a6718643868cb09a630b343ea4d2f8e921bc2696c1cb05c52f9e5f388129a57349440b4ccf85ae1f5251bc097012a0f1c51b8ccf082130c63eb8c30946f025c04a8a3697a71f1c4098bd312d534a62f3855e9a4f0b1c6324b9b948e01e404c80950c2628ec4158b9b14b934965f387e09a47266c3c8896192c62582690c2cb0fa9347e37d8d1c8a5f006c00f852e9a3b186c3234b8d85fa2e3417d485b90b601da68dc6b90cbd346637e87f8998f007409c8cc699b30e343fe4b9b8ace28fa03dc7c704322e6c4b3407999b201ec03c85c30bed25e65ac870d12f1345e67186749a2b2ef44c24d138f12264e4c98d11932a256a687c7790ddd3436163837e9a17035408c4d09902e341e5dd87fc9a0b1fe4681cbbb102534064bc87e099ff1d2c67ec6210cdd33ee15d82de99f30b341be4cf5816e33d267bc0cf05e10d4e1a780d506a533d6219854c98eb072c5db48b798ea22da679c6eb070920fe4a0883f19e326644094cef8d761de2676c6f90c8933ae06082e299d307ac3384c0183d61f1c3388c0112d1339e17d8ce5933222ee4bd88ba99c72664670c97b1281337e0e582df17da)) (q (ReplayFast.packedGroup 6 0x298a75fc2bd0716030c1704ebb82fa103a75cc019002a0102371c6dd095a1b8a739c6630cbe06b47394e4990ea226c1148365013a049a530c62d0e3a39224f2c74913ca334c3ab8a61169e2d14066862d0d721f6c342866303f611140204a6194c227946698757169e2d1439f8e8d8c5a392635c86608e0b186c38286dc9c73072c30c8c750ec23a3266ac61b0eba392252ace390b9a202c1c388070a4a35341aa8eb91d763af475f8c870e4a1cbc66a8a549d7f14942e68d4d149e38d46448b3719a62ce275ec1cb0d5a21164228d4a9d7714942e68d4d14ba39146448cd316993ae62e6880b100e09b429283bb1d6f05842a54eb58396192a71cc5cd10160e1c40385251a9a0af41aa8a2b15320f8c71c89991d663894756c3b517e62e6426685af1d5a153a71cc5cd0a4a353451583e30bca2a1c71a8c891c722a52759c8af05c23ac605b854a9ab32d3c3a78b4487c7202c40383e30b55326e71785d10ba6326a1f2c5cd1016201c13685251a9a0f946ac87250e7201940ab81610b5e153c757c4f31aa53a9675283629ab31734405880704da14946a683e51ab205840328b990b5e3ab60548df69ab309b429285cd1a9a153c266844b00ca109c6ac4eab8eca1a0a754c74d16d13a9e40a8ea5919a267a751c3311ce30af47384ea185c614e63e085390c913a7e3a78b689d3b145c28c88309d371abc5dc4e998fd61fbc71f8e97069629d453386bb1cc629da74bce951cc62ae274acaed0d762bba749c0c114c53a46740890d1d1f148c0064e8d8c922d8c25b8b789d1726f451d8af11012202c2f0872a8e371c6c02b89529d132944508885899eb072c67a4e878d6e2bfa67ac9351852192467a82e29d0b02dc2a64e8392ee06ac4be4e818c4e39fe290890c8357250c15e8621121a148c2908e7d0ce21d6442d800d044a070c0d54e7d83d207945b24e7b8d6e1f8273cc75717cf2f9c3f04e778fc21adc5844e758cc6197c739c26b03b139c61c481c705bd068610e821b034207d264cc725193235c44034e6f8a4614840908b649cdb2b941a08aba99331cec317880904d2097c33286f10dea111427a8c989cd71234734c8ef1095399e3168abd15ce2c543ed872f0f6e1a1433082af03f60762732c01f035a2eba731cded07920c8c0f58ce599ca3882730c6bf0cc1397e1e48b849cbb38fc55f4e5b86961fca72cc7d90fd52f6e3ec8bda97a718843ab8bd29caf265c4094e5589f211a2729cae51ca32c0c4e08a3f1c69393e31686bb0fae1a0a726c527088a10c2725c62d0cbd39263238b630e0a2de2723c3cd07962162722c9e114ba38d45a44e438d7a1fb2720c2c31c5538fe3ec87ef06820d0c5354e3d8fb20d0c3f74e3b82462dc271cccd3152d38de435884e9c6b38bc2f085df19371cac64d4e33857a2432718c34b0fdd38a671481249c5f201c40583b50e5521c6438885a9c5b37b4715c90d132d389e30e8e269c5321d45b14e278c3e2d92712ca8706622a82711ce2306560cc454e4e2395020c9c5414e2185860bea70fc22d0de5387654386a915e5386e11d8c529c33035c1d782ec9c2f385c541833514cd385e196832b14c5385656387031585384e0c1813c9c230cd4022821c9c1f1cfc0328e0d888e1992705c293052e06fa704c1f90d19381e11d8db90de138166dc86ee9c07021c27986f7132a08f2659c621196538066fe8ace9bff0f2455c4dfd9bda2ae26fdcded1592334c5634df98e961b6a6fbc183027537d66ad8df38e0619126f8c963125637be30d86449baf375c5a38703167137b61e488169bd700c401782ee9bd318f416487d49bcf1e743d286ee9bcb149c31d87d49bc7061c07d4de1830e04026efc6370d05377616487d503660baa6edc2ed05e60b240ed4093812601226ecc0490231375e37e870d166d35ee4f08a5d00c92d4e292862f088a12842a786ef132a16bc3938b529acf2a645708ab3142e2cea6b2cac313e22a726aaca7301d62b02507c033088a283a64fc54d02c61522511c2cb0a521f5250fc09704ce096c3784a1b884e11044ff49ef80360b2c4f74a17871a1c344f88a13987e1fea507c2d7007e010418a4a0b80c204ea503c031005e0bca501c04300821a324ffc6ef132a1d1a4fdc665131306bc4c449f78d661f824fac62f0de219840dd898893e3072c5e049ef819e27ae17782ed04d2076a4f3c525094212642cb844b0a9126862508430932b1bbc13086f6931309740ec498396ba18bc22384a30ddd07260e48bb693031a5c6aa497b904a327a010c9dd004125ce4e4897292e327144b8496f937a25ba4b6c9b712d925ae4f2896a92cf27844b3496393b2258a4aac9c112a924c64d98930925f26ac497492d93aa24b2495c9d11255249e4d78926923b26e448e4919939a246248bc7db1acd236e4d38916807b00b401e40898046236a024c02d0091009604680350049006600c8088802f005c0444015802a0222010ca1b004125ce503802092e3280c010496f93f600824b6c9f5004125ae511802092cf287c0104963942e00824aac9ff004124c64f88020925f27ac010492d94260082495ca0f0041249e4f78020923b27dc01049199416008248bc9e7004101fe03f802080fb01f4010404380860082020c041004100f601e802091b7268401040818102008201fc03f0041015e46d80569153) (q (ReplayFast.packedGroup 6 0x30a44208be5102e204c3a98d871f4e01e47d78fb11c6b14c47d68e349f633a8c19882bd17ae1acc5858ebf1f62072c21e8283140a391a7d8c56d15fd3ebe7d1862f0e4a00c401986649f4f0cc44fb897517ca334c5904e518ae629e26c3c33113ee25d45f28cd31ca2158c6c34e518ace394203cc0791f4d3eb60178033138a175c2a84079812a026403c86149f57159c5814b758c3a187c5ba4fa996462c142b38b4c876738bc6db83b31add3e9e04a80990c253bae2eb880a90931d3440a47019dd62922012c8490049096610e821904ea0a92110c389038e0a84110870104b13c3615e838b1e192dd615e8e711d7e0b8c5ba884a887b10f43878eb49f4b265c6694fa397aa3e861da897a9f3f1bec3224a4f966e27445278e349f3b277452c85130a362c547568b2e9f2b3e547cdcaf51f332b947cbc56715d13e564128f8a9f272c9c7c8c56716113e3e29285c30b52183424f8f8d89320aca7c5cb271612159c5a84f8986622bd27c3c1a70451348e3aa829f1a453e161c78f838e261fea103cc390e1a081c5db4251854a09441c787fa9a47348c40a4f818d7619827bfc1eb1c413df631281e50ce13dee2138f79897e112a6d8c62f1b6218bc33286610f3a2d742244f778c4e00327bac62d0d913dce13b821a9ee314942e6854a9edf21e444f862f16e61bd424c8f5f03820b9405e8537024e21fc0388f1f83523c7a7b6c3cd0796215c47f85bd0b7e391c7b2871305421ad4023878e9e23072c7888ef49e7716f42df8e470a7a2d4a795c853113e0e3415e8f2a9e270e344558bf717ca26444098cd90ff61d4c2de85bf0e26391a507c62f0a4a152c2a487d501920b3c507445587960f341c682bd065e32d405f8bc105c2389c48f884f038602e4280800d08aa3d42779cb630e9a3cea428c2bd130a23141b0827f06c6262c4578f6300ee21445b1889f10f23c4c28c8ef3024e070c7864f5f8892199261fcc3f19b132be1978cae9e572f047958f5e9a7f1d7c22e8d3f189d3dae003809d16a608a27b4c20d0f213d9e2928abf16422c743ec862f0faa0b441678973141e27ec5b94f6585421c4c3c54f63804e00a41724f618d1e1a747ae87f09dcb1ad43c441499216157a0a0c21f0e921d54114889f10a6294c7728a5080a3014415e814902820b947afc365038608a27aec7d70fb22b1265ac32f196a39c45bc4b53857a0e245a94f439e8616a27adc71d0cbd302e6058cd89eb3262437a4f57931219827aac52d05a21f527a9c6b90c5a1cbc3304f5196f2212c5b188310ea612142734f4f9692186c59d4f4d816e34b237fc5030dfe1e227a5c2cf1e9318f43ea4b95859e2e527a3c58d0956164a7a2c48d0b2533563ad8cd493cb02dc17181c10396279459e4f43830616ba7a0c1550152036279fc1550a9d36ae15e8daa99ab072c3568cd49b570e2c6d54f3d96c63cee44d82289e73070c1714cb5857a0e2c65a4f3786ca087c3784f35871e1fec12683609c4f0f341e58b629a770b0c69d4b6f8d4207ac5b787e086bb262c4c288dd0b1a162c091835d09be389c43f4a2f945e005400c8017126127d64fa87d49e6712042c54f3192ee25d44638be506c6160440b4f2f918e3ca2050c16b0142049a796c6190d2e1922795c16d1e293ca604e809f06ca243413e8f1e92470af41c68cd90ff612e45ec891f028e05341b182e1115e232248fc5c110722482431c4b9057a0e342e0891f1246248443980571ce2093438588ab17ee0d944bf81270fc2001c00480a30d42218c43e4f27802e249a792c01712cd2f6615e8bd89c6f38dc0624f238d7e2f6a36bc8510dae21b400380c49e431d5c5a14b53838e0b92118cb170a4a29744f08b3b1e3618bc5a980d3019215243788967088e08c40324f1f8daa08a278ec9f913e627a43ec8e308daf21445b1886d1c92031404f809d10fe1b5c1b24f1b962e14942a54f199a9639c45b8c1c316e13c5e22285489e2b0af473882e11072027443c81269e270af44c58985115e21fc462836306c206a436b822900a2071c0938f11817a0b92785c2bd071a3c3c60f8999132e22bc60488c71d7e39c466c83630b7a3c2c439884a9e1f0af41c6885110ae21e47878cd90ff616f42df884b17b339c41268bd911553c3e15e898b130a22bc4628f0b06c53c3606182e49e170af475f82e11e1302f40934f07928621ea782ce3f14cd3c0e19882bd071a25dc4ba8c091852231c66c87fb1d46352c75f82e10972070c05e85371096213c006887d10e6226431381271e0308a41b24ead8b9a201c40585251d5a0f8a77fc7d70d193bf6558874f15593bee557874d15613be640588090e762dfa77bc62d0cc13bd630f861d10693bce28b851910693bc6317866099cb1d3c0f58ce510293bbe0da823c982b0b8c30d8c149ddb21f4499864685070234047821c84f309e414182149dd7269c0458c87149921c64f08a5d190e2cea079c2fd1b5a21c40794ee99d9208a2773cecd136d3b9631a86f09dc710ec3254ee1937a309c3958ed69dbf1d3c5774edd95da3a5435f874f15e53b6e4e887250e5e27643a689dc9db32ce43a68b369daf2bc43a68af29dab186c5904ed383c232ca768c5d319093b3e71f8ab89d9b1f6444a420f8f12083c3c74ecb958626dc6434ec98a2e3b1e313887e9d8b18f411886f09d871f5c3f64ec181d6) (ReplayFast.packedGroup 6 0x2d8c7138d228e03179c59985ed0bde20ac3808b3d13c6297c51085e5057a3b3456683c9064629644558b6d17ca0bf47db8b2c94b31aa40e589e314be288415e82e3016e252458c851301823ab453f8fbf16c5252629285c30a951c0676688ed159a2d141e4832319c9157652c882b057a3b343808949064620ac76687010fbe157474b8999126e39b458e8ecb8d5228da74bc2bd10563b343ef8701129215745b4874d1cdb20ac03c8b2113920eca430c8610be1252603c85e5136e2b0c73683b30d522b1c3a6861b0df628dc4a489328abb01e42f282bd0bde17b42f38e6d079220f47658999115e22ec17e8e21006e157407681e703c621fc74b861b0c4e29345b24e979d2e27340e583871a953b2e1e485e70bda17bc15e8fb716d21d3474b81cb0d5227341c38d4b116222ac4208b6d05063f1c17e8b2d96c615740768ef510f927364e68cc9165927361d9880b0b8e273274bc9d107662cda736c079136e2b042e38c831016182c2648bf28e0320ac76680790c821c0419783231cba179c7364701905623b47668079057a3a5c4cc88af11762f5c3808d87079238840f58b1e9b0f20ac7668abe8e0322ec32085ef0bda179c3808d871cda0f2417e8e21006e157407681e703c6216c7bb887e9d2f3f244158ecd00f23a5c2f38b210e9a2da455f4e978c82361c3a68b691cdb3b2c5604a599056277452c83b3168e0af41aa8ecd15920f241918e6d1672072c30d8e970fae2d0459187571f3a38ac40a4e9790560af41aa87ef069629ec74b88ab10fa3e745914e97857a0b8c6a580c1070e3bac58a4e6d9056277452c8c871a3f2cbc22dc5e7164506ae04a81ab08b62bda5bac42b09e211a222dcaf3137a20741aa807908b62bb40e586a916ea38fc7008ab913320c8c49b88af146e352c57883871b6e32362ee880a96eb2bcc22d8aed0d52072c40e82bd06aa0cbc5ba8999126e22bc51b8d4b05c60e1c0608e8b15cd2dd619786a9039620744098cd315ca01145ba8ae7018210ec17188b11272210475a878304392dd603c85d71d16201c6b58ee102ba2256307861509da0aca22dc81d0c82116c55c8e971cc61fac3eb8aee88b7207421ec2f50fb21fbc71f8e6d0ad22ba20d5c095112a06ac41582bd1d9a2b341e483231bda398c4cc8b4511761f5c17e87ef069629fc0758b268443175422541ab83563204110843d133224dc45d82211056116c5908a371639116e76682bd08b628dc7d18ac30fae0f2419182fd01d63a6251bc1cb1a3d116e76682bd1f8a2b1c3eb83c906460bf43f780eb069629e221ec82b1d9a37ea110c82b0442266421e8079076510f64e089d10396269c4d18023115e24dc4158ecd1f5a26dc21e8bb906462dd2110c82b102e37b451b8ee7076506ae4158fc91f9601e44cd8961133222bc41582bd06aa06ac2be85c7190e0f946c3880b100e32344e2874d070e1be46578789135613fc6e841ab933233844cf899b132e3f244158fcd08b6258446382bd1d9a3f143a68221163e398c34e8bd30c4232cc7be89f3157626d45188ac11a7e3a440f486ff0356213c73783cd07160d8a22dc999132e266c7e68ce111763f2441587df1d9a0af47e2874d1f9e0f241918e6305fa388441e8b0114a2284459580ed01de116a7e7cabb158a1ad467e4fcd905623b222dc1e703c63a0422d8b649f9737ec7cd86bb17b53f264158faf0e4a2e6c4034fc5967e398c5634fa3966a398c5614f9b9026334c3a78b3e912b2d3c591882b13ba29641d98b47057a0d547ce8f9b1672186c5e9890d1682265c3eb88951bf53e6e1aa882b1f3a277452c8fa3168e2f4c5a088ed8fae23b204ac0951f2b2a3454c8567151138be2b18a8a876738bc2ee83b290e332dc243cc4b19a502567cd8f951f523e2c15e8355090e025458386b510e22c927e0c35710293efe691819b09fe184a756c1cb057a39c475f82e316f202f421e8ef5149724e443d487194ba27842f285e71662171c4388ead162e144c30584ff1c5e2d243a6861b0df621ec4b08788812b0cc44fb897517ca292c04a8fbf0e9a205458e833113ee25dc4a58ebd06ae2eaa7dfc3310d6627dc4be8841012a3ef44bb8fbf1f823f127e3c035007228340e582189f8b0af46148bd7126a27f457f8af9039610f4171853916ea24327dfc3310bae293c75e838710150256523833113ee25d45f2897718523a8c4be89610d6602543a688151f7e3f0457d4fc38122023c3c84fc18ada2c2a7dfc5311f5a1d3452382bd17ae321c5228a0515f62c6c37f85e91c8e04fc4bd40958bca02547d78099960615b458940958bae3efc04a80990c213efe7d78b209f6f0f2c7d9c7551029304e39c8c1294973ecc2f285e71496159c7db4fbd8506072c5264fbb94de3ee60cd833f08193ede2f3835515fa3ab47dac56315f13ece2b389c09f63159c57e4a4b812a026452585c70c21361e7d78b2d13b2321a243cd87090e2c9262ec56f14f91b660ad8614890f361c58386b5090e2cec0e58c5d0db13e9e49b86468db3361c5838e450ac22c5a243c6b514b6287452e89e113be0af47d18c8716922cc4669874d0a3626644cb899b133e21fc46388fd1d02258411086290dfe116c36c8e47109620c4091848706cd1b6615e838b023e0d94243c6d90b25116e280845b090e139a6c3c33113ee25dc4be8975126a)))) (q (q (ReplayFast.packedGroup 6 0xcc415e838d05c202dc4a48d1e834315cc58240f1809203c47c48af310862bd451c89f712ea2f9440b81a1102503c6024838d057a3ea40788231102e26644cb8891115e308460488c719b21fec7c2836106c61be438886fd08aa051c15e838d1ec60d545e082e113ee07040e18a5b1ace2d245bc884b107218bc480889910da1984114868f00e201d414f8d2304f63c54023821b0b6e01145964231846211561988b24846308c44cc8c2113ee2c92118c8431026291459281a18ea61d3c73882bd17ae0f2c1e4838d0d6627dc4bb897d1812210466c87fb1b561c443c1884f1c8e00d64448035034103c60248fa9071a0af422a8331065e0c8c4ef8a1d14b629f40cd8231102e26644cb890b1812231c66c87fb1f0a0d841b186f90e221c3437e821f028e2de44258b3b169221bc43988990c5e03c448f80a10de2144c2af86f509ea21fc21081a910ca08a433482710ef103c6485851b0242048c43f80f10352157c210883084631154198832f14fa296c50e89df071a0d5431588ab17ee3c4c5f289911026334c66c87fb1f0a1d243a98b490b661be4386888704622cc2315c3cb08aa0cc41978a7d14b6287452e89df06420e3415e8781162e144c3158999132e266c4858c09118e258466c87fb1f0a2d4c2df85bd0dfa1d4c41c885310f2227c29e85b705ca0af410881c3041a08a43c8836509aa02842af462b8a26204c669874f0ea6302c3154b5399b23e14465462b9c4e0e3415e8b5305ca070c0e588cb19b2262c482887f0a82106c31548cb8b7e16f47234781878e1154198832f14fa296c50e8a5d13be0c841c682bd06aa14c43c08b311196265c4cd8c09118e258466c87fb1f0a16e42dd8887109620e43a9889910da335c17280c5000e3ca266bc211041a1e442808b069197146c4098cd30e9e1d4c4658c0b816e3762465ce27071a0af45a982e50386072c4438cd91316261443f88dd0c56108c2c548878b7216ec72347818a620cc41918acb065e29f419089490a4a170c05b80d30192152417281c103962cec222844712ce35ec3198781132e30243fd86f90dfa19845a486c90fb6283a3c0cb3b1026334c3a48b490e5208c222ac38d057a210c17084550f02205c4cc8997184230244fb8cd90a7a2c5a3c0c8cb110e146c60587811332265c6108c0913ee33642db8b169817296c52089f70b6e302a3c0c8130ea62f040e18e71057a0e341708bd7142e389c3c089f7162e3afc05e85b71c8e20d466c84811307261446e858a8f03204c3a98e2711361d3c66983cb079a0af41c682e117ae25dc4be8c09121a33643fd862b084236ac2dc87811e5e3d42443c3cb1ce20af45eb838d110e26644cb8c211812231c4fb8cd90ff6296c58b85bf0b7a1bf4795488787960f241e688cb1026334c4c1874f110d232e50e85631401221e5e081c31ce2296c7bb89f703ea25dc46588869307204c3a98cd307960f345e081c31ce20af41c682e117ae389c465897713ee2c5c75f8f3b1c923364466899091970af41c682e11812231c66c8dab1c91210e1c682bd06aa22ac5fb88c517ca26444bf88171026334c66c87fb1f0a27dc3a4875316921be438889df143a296c6b3862f1c8e051c79b4455871a0af41aa8bd705c202dc4a48455102e26644cb8c211812231c4fb8cd90ff60d841b18a1d14b6359c59885b31b5616e437c86fd043e048c2c2854b0aa22d2478c887f0f9e149c22386230dea1bc45a1876f0945115615e838d05c22f040e18e7117ae14c44218999132e266c6108c0913ee33643fd8a1d14b62cc46d585b9109620e444c886d160e3cbc22a80c490870f2c1e48bc1038639c415e838d05c214c450b881319a61d3c3a988431306146c465888703ea3ddc713803b006e28742af8cd713ed3dde046808f14b63b9e35989f717ba086a465c869113608a459683651192232c43f88fb0c56108c2c94b2d8246047c06249839782070c73882bd071a0b845988b2d13ee36ac605484390261d4c66983cb079a2f040e18e71057a0e341708bd7017e02e4596851b1086262c4c28c2111ba27dc50e8a5b10b6391c00685b91e65210e15e80bf0ea61d3c3a483cb079a0e3417080b71ce22f5c50b8cd90ff616cc2dc86f90efe1e0c3c0854b0aa23a243e787cb0a52149c0198a03108628345268e46908710cc73883cb079a0af45eb8e8902060f241e38983196a391c443803b006a27f40d0884308f9260e5298a311306245c04280fa965b0f2c1e68b31141229244fb8e2712ee231c7244095812a2c8a515cbf712fe1f840d5c6b7160902562b38b04809302540d58a9b152e01242f2881d06aa28ac5968a8f1dc3179c5464a2b8bca20744d78a2b057a0ecc7668a9515061d341e48815133222ec77082fd064a298c0cd8a8d0c1e179c2e38a8e9dc320747668a83151a17942f380eb151e298c2e38ead8336183a024ca9700922a1a74bc81d0bae154430a860f09da13141594049903a0af41aa8ecd15060f24546881d1d9a2a0c4d78a2b07662a5466989991176012417e83210fde1f5c5498bd30a26146c54583e5151d012640e8ecd150628ac07180eb14c6066c1a58049022d15762898a8a835702540d5855d15ee20742f28355165a3392736c32f06463972672cae90bce2baa596c5c70c1e201c405815d0e0309b41dd455d8aba2d3c3808b2694b3) (q (ReplayFast.packedGroup 6 0x1624763406d94ae276c22d8922806b0e3415e88cd006a205c4cc8997133622bc6708c09118e25847b18cd90ff63e141b083630df21c4438686fd028e084441c885316f2212c0368879113e2404191877f024616dc1ae848504523a74038875504f621fc093800910ca1a7433a8a5908e2011a242c8af038606a4172853710fd0d7603980751ed6049a091c3230efe051c108884b19c20af4242891f0d3a1d3c7be81228423019c034806b14721084526882b1cc623b4744406d915e0af41c682e1013a2f040e181c1028e3d8c45d88911072214c5bc886d113e2404114807100da01d43aa829f04f63c5478c8e210b6e1614596887f0c2e188c7ae82110d1e1e4410d8045008d084633087eb10562bb201ac3c9084200d2104c70d0f2500d646683c90efe0824108898517ca204c3a982bd071a262c4578f63126e0f2c1e68b63006a072c354870d1e22191a01ac209130a2f94409874f006a0f242424211930a2f9440987530e9e334c4c68961006a0cbc1e583c9079a0e3424286a90e1a13541088091011e1e4a108c98b126e1aa40e586470c3a1f0475a88af057a0b947b1898511ba23144c6896116c6084443488f106ba2cb425a8f4489ab27e44158f1c842324dc35481cb0c8e187430f8eb5115e0af41728f6311222d8c42d88df1dea222405d81f50dae0154150843f0f2611dc10b4209806a0c841e583c9071a0af466c87fb1f0a1c4438686fd0efe1e0c21082090b76221c429884b0ea6227c4098f61090a26644cb8ce1118e3df411483650247048c2c288310c4621fa104c3c9071a1fec38684210f061dfc37e87111f0a336401a83cb079a08442df88cb1e2620e44298879113e1d4c409899b12c2265c463899919c20c8415e8f61090a3df41148365024e02f41728209041a19d426a8790842310843c1877f06420af448f814d028e3d84242874f102626644cb88af19c2231c1728f7d06ca084479e44859eba0cbc19084851d31084610681c304220cbc3ef82bd0ea6204c4cb899b118e25841b287910452140444f89130af512163f8882b1d2900d61e583c9079a0e3415e877f0f06108401a898b130a22bc46288dd17ca2f041708e711026334c0e1875316c6226c1148365028602745bc8e49106a16e47378f32884328e4084c231146100d61c687fb0dfa1c4466c8f8507921e0c3bf83cb057a00d47238839109e214c3a9886d1112227c4098999132e266c44888af118e2f041708f2b03863cbc2db800d018a1484242887f0842188c27381f50f0a1e1c084821a8f0726d411889ba8eff27e411889f2806b0f2c1e483cd057a36ac0a388b1115621044628be506ca204c3a787530f061dfc5158229113e227401a80769457070c4cfc1a7042923361c682bd1432276c52b886f102e26644cb8c09118e33643fd8f3506c20d8c4668837864620da466c1470972214c4a8884f115e0e3415e89f117820b8438c81c3013a1b540068e911d92247a437c3c9106f2b24579823190563b320a0c265012d03c602480f10462050441b886f181608c40a08a5b143a17941c682bd16622c942f785ed119a26144628be506c6205408d885117f62c5a466cb311f120cbc53e819b14b628744ef838d057a33643fd8f850b661c4437e860d169213fc51585bf10722de443c8b6314b23edc1088999132e22bc46382e51e120d8a437c8370462050452d8a1d13be0e3415e886f0bd217ac2c0898b130a22bc4628be5178239c41b08fb7102a070c77945818bd617a41c682bd19b23e142c085b90b760d8c5bc88cd16c6267c7db486f8462050452d8a1d13be0e3415e8b3110de262c4c288af10860b8458b80b7129121be118814114b628744ef838d19b21fec49187110b7e210c455886f0bde2c92437c38d057a3c2c78a8ea51f6d210e1c682bd118a2f941b18fb7183e05bc7874837846205044378843131622bc59285e7046205041978a7d10862614462898d12c2262c57a819b1022296c50e89df0bca0e3415e8b31164a17b46918cd70a2621f441b82130e221c4c6bdce471e1a08447b448378a26287452d8e27166224141e583cd13be0af427f860d0b9217146bd82471ace12bc02985411d9218a441b4d6787960f3442b88ff0ac2011a029c875057a014c2578541017a392409381a906c9084e3c482130f1d335e58b85c319ad348e57a8a5b143a277c2d98f6d19af183427f8cd69a3f1c343c44cd794562d2458386fd1dc9210e52d8a1d13be0e34421486f8462050452d8a1d13be0e344378bf71322210e66c87fb1f0a1bf44218b310bd2221a421cb490b662bd452d8a1d13be17945158843119528ae58b8f1b19563d040cd8f8e90df05041c68bc1038621bc4c28a2b1817179c5924a2b918a0af417080b71ce20f2c1e68a5b143a277c5988949162e3afc05e8b250bda144c713887d1c92189c41a486f9ce2296c50e89df071a33643fd8dab0e22391c421c5ed164905061c682bd06621acc4fb897712fa25d46048c29118e25845f28cd90ff63e147b182df1f6e36ac37c87110dfa070c4218361102a1d3c0a048439b560af41c68f6310223f0c4258f2b11321604780478186c21b4440a462b92ee302466c838d0ff612e461483311b56231c75e83cd0796391c2f48f0310c508c61188b4c88ab0af41c6853d05c108c61988a2b04622c542b18b228463) (ReplayFast.packedGroup 6 0x5464108079139a3a2a078c0c312922ccc410880a8187175c2e18b3280db3ac417140498092001454b80c313da28a41c682bd01e201b454c81a9102e3edc40a8c1f0e921d343a78a951526083c4c58985115e23141b0836302de0542107c635071a1fec37c870d15221bc435d8f56835314c44d68a29071a0af44cc8997115e30244638cd90ff63e141b083630b6e16f42df86f90e1a1bf410f8a8f1072214c5488f6f152905465b18875113606941728f0d017a3b84093412397220b82036c06d01e327b44d68a29071a0af45458035153203c40a889971f6e205460f87490e9a1d3c54a8a930fae048c4c58985115e23141b0836302de01dc44f81a517820c843f7882b150d06960d182490451048e3eb863513da26b4514838d0ff6160437c870d151e2a4429286bb13e903c64d68a29071a0af440b8999132e22bc60488c719b21fec7c2836106c6051c388870d123e20e4429858510da221443f81a9039e2f04172810b1659030e1e48a83150e08c47ca406d8ac62a32028c1a5039d00d654485671519001602480f1006a01b4028800480a72f2c4c24005800a0c8c3c18421000a0c84197832300a60e3415e80c303961aa438687fb1316261449b88af118a2f94325864706c63edc60f843b02de27f47888b6281870014190832f0646014c3ef838d057a1dfc061898b131a26144488961118a2f941b083631f6e205460f816f0e9a1d3c4288b6310ae216c2f3851511362444444887f035208a40fa81c70e260a842bc86b508f6085a061c00506461dfc190832f00a60e3415e8cd90ff63e142c085bd0b7e1bf441c805716f2212c43c8903090217bc2f6851316c61d5414f8fb71332265c4cd8ce110fe231c4b0836106c6121413d81270012219434e87910cea117c02340538246014c0618a39144a3d7436b4123937626a409189b480a713541c682bd02a2265c7db8815183e014c0e586a90e1a1fec4c58985126e22bc462864705ca0d841b181a90c3a05bc04e8b6480a7014c2bd4151871a0af460488c719b21fec7c2858106c61c44039c147123d014e3a78f5d0dae3b743f84005841e014c109838d057a01cc0a8805304260014455841a800b33642df8f850b7a214c44f838d0ff61bf42db82bd118a2f9442183611f6e0014114441b80a6115466c407380e601bc03a85e91e15014e109820f00a5084e3ef883c841f285c52680c314a223b4106c82b1471030e34e874f179e3f0a029c38d057a014c06181519316261445788bb118a2f945e08e7106c20d8c7db8815038605bc3a68229113e01dc01b82fd0efd030e49185e7140a1602029c5e9183e2eec4914051806a01b420d82bd071a116c4c588af1ec626145f288c5131a25844c7820f065e0f2c1e487df0efe10842bd820d0e221c4c37e821300a617a47138e471136030c028811f02a1014e3ef820f08b6262c4c68961130a23145f283c90efe108410687130e220af41c688af1ec60cbc40885530bda014c6bd455387921202109c3c908421dfc40885e50b663db42f684bb15d1083615e838d115e3d8c197881107960f3410984d91c4e215c47f891100a6179c2a980470d6a360c7b2820d1e1a2de22a9c5030af1014e1e683cb107624a442d82bd071a22bc7b188111eda389c48285f10a2621fc6b384af00a615047648629017a0032029c05500a5083e40883cb07921f7c1c682bd0f061dfc210845b131626344c288af12c223145f28caf1d7e2f041708e71038602f42a9820f0e221bf472385e91e55154e1e583cd09b2389c42b8e47106a24442818ec90af2179c724445b879210843bf878316a617b46c38ae888370f24036803508360cbc22d8a39144a048c518445b87920cbc26a8811071a0af422d81cb0d521c343fd8d83131626344c282a1126e22bc4b08be50c8e3ad47b182e5042613642578e2716f202ec77a445b87920cbc26a8321102217941c682bd0af6139c7b085531316263445789610902179c3c089490b8602dc172820d1b061e4437e84ff08b615d6415860a8aa70f2427387830bca0e3466c87fb1f0a16cc38886fd06ba16ec3c0845b097720ac756445b878e0d545768dff15e21f64507441b806a0f2c1e483cd00da1f7c1c682bd142e1e0c3bf842109ce116c4c5898d115e25845e082e1038602dc4a485530f0217a42f38e2710ae24442408cb50e22106a240cae91056397220dc0b9106a1204290887f0aea106c28184ba8f032bac1188ac08aa739c45e088111b560d7438884b1041d116e1e484e708421dfc3c183cb071a0af466c87fb1f0a1be438886fd06ba16ec6d58147115623141b2845b0bda389c44d82290352154c43e46d7905638c22bdca6b10563c12273cae704622af222dc3c9078e0d545748b1b157e0d047b3435d923e17a4723406d806a21bc52b89db143201b441b838d057a0d744c58985115e23145f28bc105c239c41b08363102a307c0e180bd02de09fc42d8077001a227c774435d871a0af466c87fb0b7a16fc5ec885316f225441ae871913e222ac4628be506c20d8c40a8c1f02de09fc5b1435d857a08444578ec905c202f478c4211919226643c0406d906e01b2091c82b1c7901b658a8a5713b628641c682bd00da262c4c288af118a2f945e082e11ce20d841b18815183e070c05b809d02de09fc42d8077001a252444f8b2f0452))) (q (ReplayFast.packedGroup 6 0x262c4578c2105c239ec05b8abb083629b2315c19b023116d61de8abd14de139e19f819b0822046413285b486b30e343fd86f906620d543fa83bd07920d645fb897f1cf62aec53684e7067e066c746811904d216d60b083c286b333641c687fb09721be42d98331105a0af47b18bc11ce20b846d581c1016e3a342a587cf0a52198434787e112ea2f941ac85b50336183c08c8111067e37822c7c5e9189d030e06183c9078e0124315858f15ea20b4382458f87920f1c024856d15ca20b42c7462b818615c42b78b068aa729f453a838986623af21aec7650d090d6651e89fd1602391c1ae8c4e818701b41c683cd00921df40618f89147227e457a89bb1d7a2bb45728e7b0d6e25dc4ba8c091852231c5f28cd90ff62f047388dab10c6221c37c8553038218ac69f835881870124416806d071a0f241e380c304a20e243678ebd0e090946024806d07961df4389832f071a0af445888ab17ee2104462899112fe33643fd84b90efe277c52d8b07167601140e58cbf0d5e1c5c10c821d04a2228c452889916f2051c7c383648eff0e3475e8e7b15fd1c4e19789f1167615ee2b98afe81870124416806d07920f1c1af857b0b1e1b3c3828e7b12ee30246148cd90b66030a382cacb1f7229f2367c321066210340cd8a7c81870af41c683c70b02030c4168bc105c2070405b854b0f9e19842da819b081e1ecc30a45b594fa159c538458f95763ee45364581805e00cc2a8457b9f762af22a9c4b910a60d744a888130d9e1c621afc35f08b715cc22d44e7960e2c0435087e088b715a4592435f960e03c62b58afa818720b403c873f0bb2030a036c04900da03c441383c9159a3b3457b40f186be03c422d8387104e0f2415e8fad1862139c2a98dff15de1f6471f87eb065e1afc57689810df2201a2bccf2d0aef10cc2a44553904e01e460740f1879203c41afc827057a30c41af8dff15de1f6471f87eb065e030435f8aed15ca072c21d84d585c62fb4796435f904e30c403c83c9057a3b344db89f3136a28c45628c8907661e0456385150c421d5c5e9887d10fe17a42f388ab123625347138e6d1ce23afc5bc85b509061b8c1af859081e303c42734485888e346a240c5e91025116e2eb85db173627145f98ae680db0f241e38049057a01b40d489e114ba2d4457a882108b60e1c5f985db0a1a1cd430586150bca10040cd87bb14fa1d246088cae88b72b2c4108fb914fa03041978a5d13c232241d98b311692145422d8b3b0396305223dc87d188d116e52e89e110422b2c397880f1ade2c1c157840b067e317222ac19b067e104413283c302c23762210c50d0c29106e0cd833f02310e265768ac31f7229d21acce8d15dd06a62b6856315f5030e416873f0332030a045cb290bce2c72036c04900da278452e8b51162e303c57a406d80920cc403685e501162c6452189c515ce2ea461381a91d7a25ec58742138a1a182a0d4cb1906620e1c1c5838906ae06a458786ad0fc225dc4a5882115ce271452189c3140229044088c8907662c3458985e90e0a391a0d4c82115ce271452189c31402290419883cd078e3ebc6438b13161a203c2f48d6f055e103c30387bf0d1e1ae43f08e831621022e198808b1d7a0d6473b8331057a25dc61482e1016e252459985e7164d022e1e483c7070e03c40d4821280db012403689a70116297c5208c0f1471083e4bb87e080db0cc41e3804900da3af41078b19148627145738b0f0e5e3e84410880f1ade0abc20786070f761efc3a4868f17cd083e1988ebd07920f1c0248355041e0d645668af7105a06a453f819b067e104413283c30bb2034c30a860f1292044c28580f90bed0d6641085d71f5a01e44038c0f0e5e2bb2107c3c9078e083c0788213959a2bdc53f882d1f71083e1988ebd0ae6083a0d4c5731611054615787ba80db0cc415e838702a206a40368c210fc21adc3568af9041f2c2441085d7101e1cbc57f41a98662278c4e18bd71042175c5fb880f12fe1cbc3f086ad139d05465108a0101e3208477540c3881e1eb430a406d9332204c48d835907120e2c1c3833107960f241e683c70352084c03687e10d6e1ab4210841b1c8e20ec7a389150a3615da036c3c707920e1c0d482131332204c48d835907120e2c19882bd12ee30a4061806d1c4e391c4348f470a4614840628f39106901b6198875b09be164c2c785110a3616cc07881cb00d903c659388211d16203c3978a4e818725dc6148935078e0f241c381a904262664409838907160cc41e682bd0186054422a8cd501e2083c4f28acc88ab0e1c22a4213963229bc55e8ae710423ee20a8c389079a0e2c4bb89351332204c1c383310186054466a8567042505460a88f9088ab2c2c0a88b26835326644098749129a246c1ab835907120e2c1c3833107960f241e6877d03521f842b585730d1e1a84356845b08f6106c723883b1e8e25643e0845488371d6c20d447b8efa2c645888b0f1042399a22dcb0b0843030c10941a99332204c4a6891b06ae0d641c4838b07960f343be82bd12ea06a42108e271c8e20ec4ac8f470f82148c29088350386217473e84558ec6120c37084b90b1d10864cc88130eb615cc57c841b9612208472941a9870e15ac58581a91616030c4bb8c29070e0cc415e82e3039615cc109cb09041f20844078a550e5e2ca20d4c0b701e1) (q (ReplayFast.packedGroup 6 0x1ab419382bb06aa269c01187e112ee25f44ba897f126a3024614884117ca2db423782e305be0e5460a8b791096213c452887311c205cc25780c10172049405287c114aa19243868419087e38446d082a482e70f4417e8173102d305638a8eb5181712d43fc44af864e072c15d86ad0fc225dc61482df072a0b8c1aa8873181612bc5c1c09d024912be19387e112ee30242378023057630a416f8395134e1fe438a884f10d60b8c5c189a7006600bc00980110046003c4b880c5013e12bc48c85c311a1302e19381cb05761ab43f089771852335417140a58576268c011890d082a187441880e5017202925dac3931f0503a61e880e905f92d4e35889a71346008c40988150f1205d41e785010a062162525c6670e8618bc33148d18a4a153a0b5c3991072234204dc09b02d6004c008800f12ce25ac0098011001e305c4aa416b801e0044009809b02d625aa4dcc92f0aaf15bc4aa416b9f5a0044007801301e6292c49740f38696333204dc9b9136e026c4d980f318162782079c9b7013626cc60a80f2820f16f43fc40f38066004c008800f006203cc4ba87e10d1e041c3e789270cc61ab44e84107931e00bc0098011001e00c41778d63068a2d4c4e240f387920b0c0098011001e2f945b68ded05fa155c4b9409b87920b0c4d389a300460e345da809b05c222ac4578be516da23144c588151bda307c17e8dad06c63cd466c87fb02e6215c25c81471095026e1c683c90586269c4d18cd519b2329c4c5898511762f9446282fd1bda307c1b1809b020e05ac2ab80f299ab004c008800f0b6614f42c08970999b00bc016862a976b00bc0168321064a2ed265ac2ef07da0bc220bc417091531c645f82fe98bb0fd43074c478a4a35321cbc83911a20e5a61ecc8b13a930e62d48918906f1aa441b4c0b931e00bc0188c0a983307ac1958c1913ed305e2b68fac982b263c19083271bd626ca605c34705dd2fb63c484710cdd2f663a5862118012f3e146809697970dbc11e4bbb904a202a5dbc02f005a106a4e6c033006227325dac62b13552ea61e78dad10292e6e11c86f0972317947004b838ada2702527c6ab12a9263e0098011001e1f4c4c78a4e96ef066c2084b538ae224ba4c7c0130022003c4c78b2d92ce29662b6895494ab1ab40e58ccd0fc1293e6b1897094571a0c344876d03fd284e30e861f1061279641589bc931f004c008800f1392263c4e289e5145527d650982e093cb27941a589bc93cb0044007801313ca24c43e6802f005a1fbc08c8115104e064408082cd009226e24f2c9f5005e00b452789ab13ca0d243154a4f931e2714525c5651391290e4158c2a946f003c0088013064a25b4118896e941f117c67f49f5941e1f4c6a689f5139128ae2b2892e941f004c008800f12aa175c4e28a078ac227224fac9c50ac227024f9c4690d19279e103802093cb016c02c82c706920f0450349cd8df21c3433289d0935321f44c2499189e616ba4c7c7d31ac525460e68d1c927b1ca4393806492530d24491c0d505d92456030805f0e89244e230846316c924461db83b900c9239e40488070cc2059463848df87520eac6b88065099a201a1f2c3e50b9a202c40383a90756133403248cd826216ba465c98b0ff522c648688b8913724fc3384875970622e2437c7cd06fe0e1412f83c490c70dfc12f838490bb1e245f087e090a305dc30648439a1a0e0c1488db28aef185c3e785770c8920de30d8a4b146d204649b88af101f191c3e182de8f0f14944a485c31e8216ac4f385ae8da7175c403880b04da1b4c03284c90c1618541fe878582fa0672369c15d02c23a5a348c33d0fb22f1c18b80a707c203ea2aaca4b0c8912be47e890d0b1a164421186d30bd212b473544758c6a3aaa237c3930e2e1fea20ac61f057e2432103c70d0c321a443a78207082a19bc6a88c3d127e338401584b5126a30244af8bb70ff63f0c3c4814f04a6015c26c890308ea011a20ac74f040e204c34886190e1a11bc27084af12be257449b8c090c8a1fe420a878511ce15542324785896a237c29d843e8f030cf418b477f80761e02257c74f040e204c270846f007620543bf81750d2218643868fc30f12215c47f84af0c8a24e44c687f90f0712c402344af89c212bc02342078e9e1a4430c870d1332265c4cd893719c230244b08bb70c8a2f7c61c82070ff21fec7e1878b04a612d413a814f109911be3a786910c321c343c188131332266c49b896108de19123c1c45f148a1d3c348870d0f0611c43c4478380761d3c34886190e1a257c4ae895b126e30245f28bb70c8a2f7c3fc87fb102a094c21c814f0efe1e065bc86ce8eff1d3c348870d050209dc61c893d0f151c4e1a28c628e0b18dc31c89628d9f13842dac17516c5154e05c82c105c1139e4148f2288ab152c2a68165182d0d7e70c8bb486b318845bb42518d5a1f82061c017003200fa036c04906aa01b43fa80c3077a20b41c683c9078e01e41ac835f07120944565435f86b201241aa806d0fea030c1de882d00f20e341e483c71586094612884550aa50946128835980920d5403687f501860ef4416807907920f1c1af83591596115453e435986be01241aa806d0fea030c1de882d07920f1c1ac80930ada2aec2738a6c86b30cc41af804906aa01b43fa80c3077a20b41c683c9078e0af404985b506b2) (ReplayFast.packedGroup 6 0x212a6bdc7cd06fe0e140b2825f00c9267647d899c99631bec6584d738c6619926b8c52d0a5625b26b7c4cf02ca01926b4c5211d1d359e16389229ac7054c09e4d4d9a4617746138bb70752202269fc5930b1605b40a38e289a47202c40383ab176d330e38a8cc2946728cc00b8015003225b268ec6310c6625b24a9c02b0052192a38cc05712a61c625accb59172632da63cc3c916d20bec3a48c7899af033c06b813c932314944c88caa99ab02c46f14a27944e005c00c8015125d33363e987cb062e0c6c0c280fa995302b406e4c9b87ca0bec17e81eb01d629da1f2cb1f1efe2b52007c00f07c9237e00788de86bf003c1af4911801e2442061c00f0185304e0078c12927b003c49e4c99801e36da473c00f11cd115600784548da7003c36943e3801e0f8a64bc00f1df132260078c9a9907003c6414c87801e3ae2629c00f1c1d311e0078c98987f003c7034c3d801e386a03fc00f00fd30e60078e0480fb003c03e403f801e00fa040c00f0101010600780408087003c0214a03801e280a618c00f1ae11cfe007873e984f003c6b74c17801e314a607c00f1b712fce0078d6897df003c6544bcb801e325a5dbc00f184d2ec60078c0e973f003c643497b801e25ea5cdc00f17e52e060078c8896ff003c5bf4b7d801e2e7a5bdc00f17612dc60078b8080cb003c0324b2d801e2dea395c00f0e5528de0078b7c940f05940ac838093cb133422549e18bce204a4eec4bf0945275612f8bca93a3055c09d49c58bae26f641088069373097411e43b3801e0eca4d9c737101126be0ad840e9357056409e49a7864e0aec6b987e08b6b135c2da456b92ce12be4ea897287671d243a78a03125900c60ed82f08027003c009402d83d209e433840238ec219c2009c825076500460e282bf05c5003e01180130022003c01689b300620cf419d805d934e259a018c05d005b004c008800f00620c8425789e1135e26ac016856a935f12bc51b89e08ad715ac4e244af866226ba018c0130022003c01884af165915ae5038954895f15ac25745818ac225ca2b5c0310046004c008800f068626e2018c023006227842578341137912be01187d913ca1fba018c00f0022004c4b88b7112d616042d9803113a215ac25787f89393159c4b9456b806227440078011002625c45b8896b0e1a27744e489bd0046004c008800f105a3b344b3856b176e26aa257c98b184212bc3f04b718bae16025a9cc3f1781292e31a8771173527660bf80fa9383179c66949b78f3218424c7c5ed189d2006400820080bb01744d94801852e20024c3c757102910d621a861d0c91182628587b4805f179c40b402d804600bc0168e3d023218242c0405d931e37aa02dc5a909f61bba018c9d913c200c4009800f0022008c4e0805b068624bc2b78fac80b727644f0803100461f645f74033852a0802018c011001e004c4ec89e116a624c401187d9131e016c019805d006225ac5b88021149626dc34786bb124e24b43a78005123a25bc1a083d5062e07841008087052e0a3c4c386650e86319437b83850b4e128a4c3c6170ce20df44c3893e96e327644f0802309ce26f25a9c023131e00bc018833d05dd292e02d803300ba00c45254a4f867e066c20449d98026004400789c913ab159c4aa49cd832618324dbc0130022003c37e870d139a258c31789d0934f24bc2b58972934716dc3fe497f904e30c248cc2390709233e44181ce913713843374801851e1bc23bfc29907d1199e0e38b70895f004c008800f149d008e01189bc88ef05e4080421d869a1fba079c81d1015008e01189e10026004400780f3125e27242b489c0813707ac44d40598f921faa011c09b131e00bc018802313660e6c178405583fe1a32011c09b136e004c008800f124e01544e88059004625aa052c75b10ad008e19382bb134e268c01980130022008c0078031014a1f844bb897d12ea30244b08be516da05cc10e89d5191618b435c86651382008437c8bb50ff21fec2d9839516a61d4c6d68b6316f216e42de8919188e25c210ec327014a1f844ba8b6d17ca25f44a1897718120aec4d3803300260044011800f006207ac17d8cb3079e258c31786650df21c743fc87fb00420e541c9874f10ba204c33a84b10efd02960198031014901660098011001e249c02a89d1006600c402c80a58d1e1a8461e405985760c9c0098011001e249c02a805913a20e843ef87e112ee25d45f280a50df211dc40440a5929627441d080a5043a11de4118476843b252c10e890c88ef00cc01886671eea199210ec51113a2004c008800f0e4a3b6c40089d90db6204c23f85870bca30e2052c9d1131e2f5440489d91db61b7440a821f106501664e883a1131e016c02c80330026004400780310c2e199439787251db600844fb897517ca20541e3837d06fe08fc4128cc9010604f202ac3550026004400780a512d60e8425788ff119e003c008801312d6072c356832705761f844bb897d12ea24d4614896110822f9417182df02960e6402a824f04ae087475a895112c6004c008800f104a373c010879309b211dc02344af801e0044009896b03961ab419382bb1346008c3f0897718520b8c16f84af14aa187c30e8831017a3eb2387c4df0b2512be0a5800f0022004c4b589a700461be412b839911a6214c38789dd0833208c40440a58396))))) (q (q (q (ReplayFast.packedGroup 6 0x359e190832d15d229c41cd8d6692af205460f89569fdf08bc1be4fed8ece1da400a4feb9fd618ec31e89269fd71bbc37a82930ece3c9a7f4cfe915221a8459a4fe98d261ab45494d6f967a1ab454d407980f235ba6bdc0791af5376603c8dd89bd701e46f54d4d80f23532691c0791a45378603c8de0802701e4009400f80f2003a46fc07911bd0d7e03c835e922301e44884c1380f2304a49ec0791279326603c8c989c6b01e471a48e780f2239a22ac07908a91b4e03c86d287c701e41f14c9780f2325a641c0791905314e03c8c52988f01e46234c3f80f230fa61ec079187930e603c8c38802f01e400b401580f2005200cc079003130c603c8c308e7f01e439f4c2780f2309a60bc079182d303e03c8c0e9a9f01e46a74bef80f22fba5e5c07917952ede03c8bb6976301e45d84b9f80f22e7a4bdc07912f52e6e03c8b9a970301e45c04b7f80f22dfa5bec07916f92dee03c8b7a974301e45d0406580f20192596c07916591cae03c872a946f01e451b4fe784ae0e5a4d5c38306fa06044d54fe580f2321c00a8019002e010c3434fe38c321a4c3224fe180f2173c2e580649fbf03540ae815f12461f4c2a5411d909e047442d4ea58c363a927eec0791222202413582f09e4b01e400c8f249fb71f3c26684cf0a9d3f663078613098e0aca6f1c0791bc53f5e136826b05e5376e06883451bb53f5603c872b0de126de3cb89b69e4f01e400c8f269c9301e43ed831b0d1239243424fd382b2330a6abc3c915ee32545714c2d9aae3cb2016c32303d61a5c30c81cb0c9224cc49d8bbd16da225c5fb8a5d0ce60bec17f802d042a0b7c17184e302e2093c0a5885718593f4614b81fe9f9f01e42ea85d900c93f2e168801b178e0cf405389ea9f93172c2d74fc78dea1bbc149823c9f8b01e400b8015003224727dfc6ef0de618f47ddc2910479322603c881f19113ee641587f29f6707ac35186729f5f13c421584a29f5b007c24e823e9f4701e424c80650b9204ac2d54f51803a03ea661c17f1ea11eae30787ab0c19248635c86848b83186c65f87031a921d743238cc3029e094c41c8b7912422d8c2f585c09f4304c41c14f9d84661bc27cac57315453e465598f8f954e159c5514b838336184a2c8c899109505be2c8858b02de2e0a7c3c18501690c0e1e482c3060503d607a807c9f070acc3054f7f8326183a7bcc20715613dde03c86010332303c3dd4f6188763d827bac1fd0d093dbe486899710313db66818d489ed71d5c5574f698bde205c0b8855e9aa3117c3ab8d5089bf2f9446e88171026162c14284df12ad37ce30d8df29ecf117c3818d509ec710ec22f8f618d2a35427abca9f05862a724d4c9a90ff135966b28a829ea302bc09d4d3395622a945568d331545030e03c801501853d1e7838cfe9e8b05841e24f1f870a06d4100487590ea2e1a744c079002e006400a896a9c9306145d04df5852e321e03c8c8698f30b0c63c406d85b201b25ecc69d17b1254631d8e488eeb1b346fa47078e0e2542345c07902aa0192343c68b0d0d1dce3b980870ee930663508c18922700ec489404985b201226d8c71d1b6139f601c8e7c9c93123c7244691859a1a4252ac33114a9286e2148a1a9c37274c74447318c36386a242c7310909072634b81c89c0713ec7014e118d6e3842777c69b141d32c630d8cb08b6b02442da46cf80761b3a704c6391c11381631e8e049d07093478f4e4d8c6239324eac28f1ddd194e3298e82837706ec4ea49b9835e26e2382c6350e093cf603c8017002a00644964f3b80f2005c00a801912dd276605789d89e7301e400a8019002e280a619c0791865321e00b8c869e6f007c0ec4f338742202a797c3c91c412fce00d81d517e53cae16987d49477368451d4f29803a04ea5e8c6bf17a127d61c689f49e47030419282e09e3b0e343fd4f1984a6093c10a4f15836e07fa638cc71128d3c4e35d8dbc9e2320a472d4f0f835e076a785c3a710193c2611d86f098f724e463d480f926a30a44074f0585760bfa781c8571e031d8440a828114b9309617f8c250431372615d8dc89df338c461580d89de7112c774c01d01b13b96289887c94bb18643384a47858a1e0251fc71f100d28ee3aa879080f328fc03c8a3b105629742b38a469dc316ec2dc8b789437111450d4edd8ef21bc276dc5bf0ff93b261a187f09d8f162c3fc847f0df21bba75fc6bb0fd93af61f481b507093ae629587d49b8f1d546e34b898a5a2e22272c0db05e1135e26b84e50f113ac625085a89d5704e41c14ea58e06191a74cc5b90ff132b63868cac9d2f16dc3fc4e918852113a658c6a719613a3e09c85ae9d1710a42254e838852279273bc2c31e0d39c64868e6f91722e1a736c51b1c5600ba735c5271e2d399e08c8117014e0402345c7c90d15398e3ed87d49cbb03542a54e538c921f0c1714e498e4e110c37784f9086138a61ea8e2902aa2daa714c33905d9386e37d86da9c1f2d747bc4e07956e350456e4033863600cc18c4e0584761bd26ecc2ef05d605846ec4deb858e0bac6f1c3a3074a01926f0c2c90c660bbc17586610cc605842668dd984da01926dccdb90b5216ac24f81371466373e11c837d05321bc26dccdb7047236e42d2849f06fe06245194db98dde16bc27d8137146536de1c185a50de9368613b8fb29b0f1fe43fe87110722) (ReplayFast.packedGroup 6 0xaf47988cd89ac725dc604831706722a34553838d057a33640368f3097771f7c40a8b69078e2afc18b8339151a01b455349bd937a3fe43f0435b9332265c4a5887f06b61b724dec845157e2ba418583db0a52149c4b983dd002e0f1c190854316461f4c4de898517ca205c2f2882d0a16182c309854503360fbc53882ed06663e524dec845157e2ba418583db0a52149c4b983dd002e150c59183b9164e170456a89bd154e0ccc66c8a710b6620b42858dd0937b211455f8ae906160f6c294852712e60f7400b83210a862c8c1dc8b270fa61f2c4438ccd12460e1c6b683ef06be1ff428485b30c29221e19085290a4e25cc3e981ad05de2a3406a833514e10c2e4228abf064214a429389730fa61f2c185454387722c9c2e08ad50a4a2c6c5228a05138e400424085430fc112064bb897518122f947db89bd110e1d4c2404887879a3e1444388571b0d26f64ba8be51f6e25dc6048f85102e307c2f5885716c63b846c345438efa170456a8321108a2afc2a18cfb0f961f4c18b8529199a1df41dc8b270fbe149c4b987cf01aa0bbc0ea8b1d040e2c7c3658e488a870c842e08ad50a52149c4b987d3035a2a3402483350a862a9a185c31706322a341988335154e29c406a830a908b0cac5464237846e005a1dcc7d3108a2ba41dc83b105e215145dd43b9954e3fd42e08ad515d226f41dc8b1d0a222a9c15e8b230d4a1f844bb890d0c36004c5904cfb80922a9a422cae90bae33ec1dc89bd1646170456a8d6317762a9c0e08b1d0d4a0e1c4224d639fee33ee294852712e607446188ae9104a31424decbb115d11b3e3e981d1076e0bc22a1c2ef01aa29c21dcc5c115aa14a429389730772074c6188543100e1b3c4108b228d9f170456a85290a4e25cc1dc81d5154e2a3419881c103a630c42a1880d070e352c614897713ed150e0ea8aa70e5e01221dcc6cf0a861cbc1dc8aa70b822b540028a8c8a871f3c40685430cc91b3e2e08ad507722a9c367816500921cbc4de46cf87722a9c2e08ad50f9e304c3328543100e208402443b98d9e0edc1dc8e0c8d9f1f4c17890030a8a304c40645c18a4a2c6c5228a05138e1f3c7f8897712ea30245f285c1163a358c80283870d9e0f1c1b58815183e205c6a687490bd62c9c3fd87fd0df212e42dd86f116421c2c3ae88588d9f3fc44bb897517ca170458e8d63200a0e1c4be8943181214a42938973148a271c3e987cf19f604fc1d58157164e0e143fd87fd047606bc37c84b916421984746870b0d1e2c7c5bc8a8d0eae32cc5f58987102607a43674cfb9fe225dc614897517ca170458e8d63200a0e1c2928c091ace14a429389730fa61f2c80383851a9a04f47098b2702fe05dc3fe85b3201607040d681d5063e2a9c67d8abea0171f3c5bd90098c1a1ebc30750078f9e4022802c5290a4e25cc29287d30f961f3c803900506fa40260d7822f18a540161e388150e9240141c181810279401e294852712e61f4c3e587cf00be401c1e38815102e1d242f28fcf200a0e0c0c081532012005c1eb8ae8a00b08ec0da8b21130e4012803c5290a4e25cc3e987cb0f9e0df41bf8d97046a08ec0ac812902a62c8400b900909f6401a804c50b0c19401e2f284f710261a343ab8b1ea00b248458f50038fa6035c1784fff873e0e740324ffb87563c661d480649ac72c8c2e08b1d1fe225d45f2897712963024294852712e6149458d8d631642334c3a688151e32087c0d7822f1ffe3fec59350018d622bea7ffcd190dfa15fc36f4ffb9f9e38341d5880b104a2ba2706c7cf00ca304c7064f19878e1f4c1be8385070e055c6d48b2712f62ba26b1c52516362c8c2e08b1d1fe225d45f2897d108225dc6048d670a52149c4b98a45140a271c3e987cb0f9e08ec6b183c7102a307c40b87490e9e1d542f58bad0de22c7c42b86f9127a1c94393813f164e3ebc3fd87f90d1a16e40f08ff910963c645464d6392e608ec1be8385182e0e1c0ab813d127a0214041817f1c0a1de44ee89170cca197c55f81c103aa1a3c4d38aa68b833fc44ba8be512ee302432085c11ac62c8c7fd838715d20e846888b269ffb1f3c5d686f1146e09b426187469ff72c8c29285290a4e25cc3e987cb0f9e0e0c1be8181078e04f440a806100be1d243a6874f16422c7c5d686f11f5e1d1c3468e09002607ec1f44d638a4a2c6c2e08ff112ea2f944be894312ee252c6048a45140a271c29487d30f9e35345938f03070e26ac1c1837d03020f1c09e8d63102a307c40b813f0e9217942f58ffb1642186c3818d490eba16e42bf88570dc2092c4254ffb8f9e1eac3784f03948a28144e38cbf0ff61ff459086f90e2e1c542dd86f110961d243b2881510262c7c0ba85e90d263c0a1a9c2eb06a60bc22e0c5290a4e25cc11d8b211fe225d45f289771296302449a8ffd0e9a2c8c7fd87cf0e9214a42938973036a1f2c11d8b210eae2c7c346868508d2021457d8a8d0d1e1d6c29281af148a28144e387d30a623a9465f85c103960e1c40b8aa7078e343466b82f09ffb14a4293897304762c8430d821f17561b7459187031ff72c9c6a6c8211a993fc67f88ff9951a1adc57d4e558d0a39543444ff18fc2359e7f88abf064e359c5534ff19fe23fde5538ff586622a327f9c3d5062d3fc619085290a4e25cc3e987cb1fe20c5c1ea8ae89fe30c840d68c6315d1)) (q (ReplayFast.packedGroup 6 0x42b6292801b0a960c3c81150ab8106288400f801b0896018409d9022a15311a470450a39bae428c59e504f8c7a427a510c241003e288482786330cb6429c00b8137031216b46a984990891429e1698295214b08d40df50a396961bec5a7432d865a1f82850ca91166a2cdc561898719c63502510c2411441427e14c82910de1427640b89991842426e83b909995322b840028ab2a12b20b43dd4a21803e113422486330cb6018425f8a21208f06240c085ac9443006c00b8c3302760a442d787d3037d0c3e0aa813a8483288482390950cb617cc2928dd30a4a021404383eb0c66425c167801b13221f5409d87d900be09041875097859e398a84ac0851442411c00f801b0896018409d8990a12720a43f74c5f857a317a82dcaad154e2abc7778aa2a08f007c82d90469b071d2c37e8d82a123045408b815b01bd423e3108670a11b2c542898b22a1172c4c3108b10a1132b44843cad50ad229a2842cb8d06720baa831cad50a262b4a82bc13b00c21122823c0851442007c00d844900c204ec2f985ac9443021c1699057208e26442928379144218cc32d86b920c5420e01690811332205a840c93719c241fc83e4be9933224dc670907d20fe2c245938b4b17d22d1283fcd5b20f141f659b8b1d166a2bfc83dc45f17d541e63248775155e072c54a4a218be6288283bce230fc141d65a48b3b1be62d42839c3f707e61eea833c3451245288651090469e433c845a4505d966e1d5c59a50478be6415c827801f08921314823879d0c150c3e3ea81bf061e1f7282cc087010a0bac17880db0e260cec1f4505785a6021c82b905d132214941bc906f20b218cc32d90670fa941662f99058a0e307ac2e05059a0ba2886292801f20b216a2016cb3d1442297c5a28a9b159a2ad415d802ca0df18e45d3506d968217045a3506b96122c9c2b48a7ea0d32d0422f8b04a0cf1f64832c205037d356e6ad8b370c422cd2831c1bf040a0c3c3ea5061969617045a2505785a6415c319865b20ba264429283790faa06fc33f86c8a0bb17cc82e505f964e2c642b28a7ea0bb415c32d863305a6007c2249047097e38142d6877306f219f40df505b8922112282bc01f20ae4166248844aa0af413c29290558be616a2829cbe51f35414640b8c4b0c89413e00f844ca09b1f743ea504b8cfe1f52824cb0f16262c544388b16996f2c9458e8b23196e2c82823c65b0c660b4c00f8449097e13142d684fd06f211ac34081be8e0b131422443b387661d3c3a68705125941161908327063628ca4e4c08113923c92281c78b0f121fec3fc8503029e410e127891ea08312c448f46df843e15f446d8089010201fc6d9823f12c6091c031825f0e9a129440685a91d12179437e8813132e30244a586df0ff61fe40a784ab123d40fe09881610705279e4f3892aa07b019424c8c389f43378c7d0503b830a05fc1c25039852a0fa281bc17f015e040281ac6fb2067186c2aa5031968a16dc595502f80c2018c1e1502d812604625c1c82d17052f8e3498a5d17c61f82815c2d507093ac62958eb0a0531b74646c94b127d25ee4128c8d12f51d660f487590ce110864168420a04f131426586149e8f18847a3502587b610424d9c3b71365408e29289911aa616ba810c5cd0a4a325c40387251826055c0b089910b5e354c2a7501f8f9230e46078e0ea03b1f5416482cb0085406e3168054a0331a34343862d0d9538ee08f8e3aa02f010418f5015867e0c52809c5710ada29b2808c0930221403e6fa8688a01b0f541bf500b85661852803c28b0f75401627d81890532005a800c3dd18660b1419c83db01860c6a7fcc7710ede030a7fbc883109d3fd600c8015002e25ca7f8c065088e15227d1c06102b63e56159860c9e072bfc5848cbf16053b8613180969c9313ac2344e139f9e152a706c1d505dd36d604981169b5b075c6ec86649adb024c08a4d678bea3e8a6b1c19b02253336267881f199a103c0af806504c20e041be817705aa171c09e4ccd899e099c0328159140e0dfc14382d3012e1c7c11f40a58eba02925ddc0d105d91e963d887a504dd2e361d783ad00c926964d285aa937b149465589a58b5204c424c806492af22ec43f86231719221e3e786f7132a2752422c52b0a5a24b241fc6c513491e161d48db4865b29ac1968ab88e6b18543c2860a87732fbc1dc8809100e177c488466b87621f34175880918a209ac26787408b831d5c41f8cb28a8b207c71a45439016201c1dcc73512210c2e41587ee8427149458d85c115aa0ee459389bd042621141858ae9157e0f1c6668d67110e2a9a109c9bd12ea2f944be894312ee30242a18b2307722c9c2e08ad50fbe14a429389730a4a2c6c3e987cf15d219ac0da81ad04260f2455f8a8d00da2a9c19c82eb1c320e1c1d68f0318a62c72109c5290a4e25cc2928b1b0b822b541dc8b27137a25d45f28ae90cd606b40f08b6d0a862c8c3e988171ace38842f28aa7157e20b419c82eb05de0d7c2a282128cd726f44ba8b6d17ca25dc2a18b230b822b545228a050fa61f2c28887cf17761d246668abf05860f240b982fb1b5a24343358b1f12ae1a1430d86b9163933364de897517ca150c59183b9164e149458d85c115aa1f7c294852712e61f4c3e58d63078e0f6c1ee8817002e1794285882d1ace2a9c19c8b831999359e4bb8c09071a) (q (ReplayFast.packedGroup 6 0x1afc35d91071a5643bc884852b003217cc875510992da258c0108927125a2d54878cce3130d43be16683d50fb21f54295896e94b30904196865b0e0a433c62590ef218632dc52c50ef971243ac2958a58a1d72e2487085a8a19f021c148828b217e354c69585af00fe0db4098844321dd430e00a84f31a553a3e166852b08861f541848dea9a5714b47474a5992ce29644b847059896434c3824cf7971a0b2c67b435f858a0ce41af82ea996b261c56d82bd071a084478e4705a1d6312c196865b04821c141f58087217e354c69586bf0d76430c3e68cb50b5d430e8278c4b07d6021c6a990bf068e442c1f88c2aa15b423428990f0a13b2d2c5668b451a822a6a65ac30f196a413e84e904f154d42766af804915ba418c55b8adb150a2f6456f504f95622a7c54e8aaf154a2a048618aac9a57312c38283eb010e354c12090bf21d60cb432d83c70d1e34ac3e685a90b5e17941878cb5209e4272695c705065a09041e391091a56413c2f2868f2139413e2f2868f0d72311485688169a57090419687052212312c1f58087052a0a6486786c918961c141f580871aa6090485f90eb065a196c1e3868f209e34ac885510f960e2c942b48a7ca2170bcc18785aea19f193c867510998960fac85f864f0165381e56d8e0715091c168758c4b04820f1c34783db0e0a1f2c3ec87db221e441c2d44705a1d608c487583db18960cb43278241078e1a3c88487052216443e874910d8be6006400a8ff50ac625c2885c5f320e71ddc79c4705865a43ac884824107b61ae410087050a5614b42b54705a20e0f6c625870505a216bc09d8061196e1122382c3db0be600643829072a21343ac12091090fa614ac296896712e2010401f831b0ae20cfc4975109865a193c12080b298bb06a46c443f787ee3172883c4bf084e11221f2cabf07ca2a32882cb8d05e143ae625832d0cb6193c120831d07ce021c85f8d5321d620342d78157061e04ec00e82d10faa0c2486f8f711ad61122880ce250fc143ce5708ab3057a0d8a875cc4b07ce090485f828b05220cb432d90eb088a111c03f854b019e03341de90ef84de0192875cc4b07ce021c6a98241217e0c74196865b078e43ac3ec87db061216bc18790df21da3112875d0eb0bca312c1f38295063a0cb432d83c721de1afc35d90f32201440e5718049156944065738cfb21ff15845724cfb99f62b52879cbc7067a0b1407182eb070e43cc87ecb1921f72c9c87cc561161143ce57388171332265c4858c090ffa1fec29990f30dfa43de58190f58ac22c82879cb2320d2157a878c6fd164143be62583e7052a0a64043832d0c9e0f1c34790cd0d1a43a4876c1a915cd34ae19085e51a5643a2875cc4b07ce021c6a98241217e16a2874cb49160e2c945a1898708be439e6718beaa1cb2c2c871caf921b315a4537505195d22b945778eef15e5312e0428d53208d311658b8ae116922c945a18ab3057a144c3108e2b130d02ce3ea85ab0b5202cc870432d84820f1c347832d0a4a42c486c902302720db440690e10b5231141eb85e508664142622c32d0a4a43641209023027243842d485e506da2034098837921620f1c219868f21c60fa43bf9039051601fc2128441085201941378c4b1dfe07043478c44a1431d5c40c4c459ab6205c62290a09897179434781c118960772871c5e5078e10cc1ef90518be6006482850e19aa6109c04050df858a0bba86ec93719c2191483e50d58a4a43527b5cf6b1559354659d8b4916a22c1c5928b430e063542828ce891256258c30d870320a1436e4148ecca1b30cb485890d38a4a434c81150d7861e252286ac5ad21a70c3c2a550cf8d1a43362128468a1932d2c3ab8b44a0eb2bfc7cfcb1d0ad229d2698c1dd04dd32de2f9801880ab1f5c02a4c4d8fb234c2196c32d077e411c86483bf219a16a25aac1eb06b10cb686783bf208e09041e38299052a0f5c14583df217e16bc2d4813906da0ddc03f880d065928865aa8af4865b10a48418a2108661794347832d189a3bfc3624c4da0923e7c40b8999126e32dc2b18f4e865b179434787bb21a2180c62683210126399c1968af4989b313440b899918421f8483a50d18fc61f52867c3bf208e429c1df85af219b14ac22650cb8a5614b40404a0b80320054505844ea0e7030c3bd9073063543262f990c780321132862c8230f753e7e40b8999126e32dc2b18b3b16923e7c5a6430f81520c3a861c2c32183144c5ec50bf8a5614b403f50bd8fde0fd430a50bb967a2d2c7cf8b4ea173375c3fd50ab9686081c5a650a7889a114400e8a0aa1071314228504f85160a645c683f11f1713143dd4ddd8ac62c4a1e0c06100c60f02510c425089909061208a212162005c8558f8b209e37727c5c6330cb6429a6eed0ab04822884858801720460db440685251aa616a42f282d306aa0f7c1458299078e10cc7c5906f1bba1a3c84150b7926e19126eed06f003e377436290b58f7613142254ddd8fd21f8c6ee4f8b9f161b1a856c999184241da7c5d0ab0482288485880170c72429c811836d101a14946a985a907be0f5c00f844b00c607042f28525078e1a3c0ef8c4b8a9603547c58c4b065b2f241964c4b96762d2440b8c4b1d4942ae1208a212162005c1488299215618cc37890aca167159c59350b18312060465550aba09e42aa857c19900c9) (ReplayFast.packedGroup 6 0x279e00a8e891e7a005c4f3515581061de4762515381061de209ac13500f9143e3868f1c889f372c31a844f1ef6112c67786ef1f9201843b881830659113e31a8dcb0a1e113c1df80630dea3d0c11b8fc6a2a316b430681770275453e5618207159145361038af2a297144c2aa5149962a081c58850d5a1aa3a421ffc2ef05e20f041ff83fd0c29451e7bd8f42a28b0e341b24b6f87922dba8a1c63d046e1bc28a0d1390a953b1609581351d8a019289fc17f026a0c7c0da807c99bb3374120513d9c4a2f9a5c9cb931e5944ee032823d019a01fa89cc5a9202616ba66ecf7b0d8e1d9466e4ec59d8a01f27abc30f05e1357e6af8f5684830904898c5250899447618c8317007e07dc06150ef87922af2809c183061d0906809824121aa113286bca710ace29b286ac5f31aa617d486b85aea1230f245654df395c60f2456649efa1220f246f94477823227bc23b8114a1872b8c5a28b4b159a1d5c5b44df39be62b62848d091158537ce6f98adca1232b1c70a8deea02709047bd844b089a13142d6860d02ee4352677cf7b0896132c2d4470583962ad21b4c2ad0f750cb600a813a8483170c28741138d1e0f1c12084cb065a044c877801d0a56109c2128429218633bc382865b0d7e1aec626877322460da400c83e9073a17cc2d884fd06f213fc137829d202541665828b230ad229ea809cd09102a338c8094d099a121d3c3a68b3ea02720544cd89610f222d045828b2319fa2d1a684cb410eae2d1a1b4c093189a16cc1e3828b17920da41c3836d07521f542d887e70bca17f408081171a1241aa803c34705d93a3e2f984fc86230b1c89843098d7e112a089d0ef0e0a111432d832d0a56430c67784270482132c34790070226446400e81010b92019429583c70d1e024c1888bc900320fa42f985b106f20ddc137905907e642441844bc985220a2c1374311878e0db46f185b120ee17945e44309a0ee25d45f288150132404c88e4113884e1094214852b19de11142e4801d078e0f7c16691371d1e00643ea877321d2037c2f98309062213f430381131b13404c6c451258dfa2bca803c7050cb60cb4877852b218633bc21284270482132c2e48065224a14ac2d8837906da09bc3d99006a18710a4213852b0dea427c5ae83790b62062486149bd96762d2430d89bca26f0b34731513584661bd2803c7a504de401c3d0913389fa0062677c18919dd3b5676a8b1ca2630b4c0ee512f964e2ad45668dc914fd383e1638e0ea25b427c119912b8de21bd424f877886d30dd41b4826ea253165c37784fb0ef1449e5708cd9156516563ea8de9059601f2196c7050cb60904265832d031243bc22285950d7e17cc2e485fb00320194148828b04de44846178b8d06392e7e40f8b9e8b2b43bc19682410b2a1b240c491258be617ec2fc90070031165638290ef088a0904196865b09961ae489081890b2a328c18e83eb171a0a44145826f22471724032432d848243bc00e852b084e0cb2890d11519f60124552911f8ac22a8a88ec74d1629446e17882eb0676036a88ccb17164a445e2b08b06a22b2b4c568856115a9444e0b1816505e143be12085c321dd3a9e0428ea6a2232d2c5848b27168a3bbc5a750ef99260902842c2c52109433e0df807ea18f2b4c0248aa4a18b0cec86f50c389f60062858c38d154142ae05a807c9f7f132c7df8450a00f0a648034fbf8a4a3dec7df844a8e0b09042e187049f7f00741964fbb90520542753c08707d5374e16782d101010cb619685b099df02140c08d530b6126f659d8b51195a2d32382c2410db3132c22843f5855e43121f3c61307ea1fba1afcb19164e158c5a8432d82b2060409d424184820cb41af87050c9e196c84f83e7088a14948588447137a430c040895518961afc35d82b30ef21bc4119837500ca434436c854a937b149484f8b89137a32ac040823306da0ddc378826f18ca1e8433c877887cf0f9c0c4835f065a1c14327909f218609048838dd309f600644aa8cef18950f9e196835f220e0f9a707cde305e11c16382835f1c1e3a9c19682410d1e42c486185e50a4a0f1c7bd8dd30b5e1d2427d837900321bd44aa86170c6a3cf440c899919c2319c7fa4ea786be0cb414c8f7b1ba5383e748870586be0cb412083bf208e34ac1f387051ba613ec8634dd38dde1bcc3e783790b5d1c1614c8b5d00fd0f9e2d485ad0f9e0de437a435f8e0a374c222824121620cb4327909f0cb6111c1af8e03002a25541f383eb0462312e00a89c886bf149484f83c7195616a4625811b0276127c48e805f02ae3eec40686f112d61d241f383eb06be28bc7538c5e99df1afc6774dd3865a1c14327909f0482374c0c48e030032282a6e9c32d0e0a193c1208eb11415312e2968dd3002929660c0807d0a5a16aa505d10714b21122382c70504820cb450590b11d22383c00e801509f6312a707c241065a282c85885251ef616bc09d806100be3a2c7e34c4b9c1e312c2254e918a4a3dec2d44705865a0a6470787049c3f2cec8558b5094170efc82387051416432c2d48e0309f63a44625c0631f7d282e1df8a0b003216bc22787cf14b3018c7e347058532387c7df432d84820cb432d8705219e312c32783c70d1e29642228525204604e41bb89550faa272435f86bb0fb2442252cc241065a196c38290cf1896193c1e3868f14b2)))) (q (q (ReplayFast.packedGroup 6 0x427467190c2889f149422780f11cba41dc4bb897d12ea3084604894317ca381c84e8987167e2b1455683c91969261e5b7898707922d5a5bbc0eb1a752dbe56e8a9516de2b1a2cac68f00e609040d486b907fe16545708b4915322d0c58b8acb164a0b0c6a086210a263c1a2cac68f03520ffc22484c50b2a044c876882d0c1617942f98d25055a42543a48be706422ddc70b43ff8b2a01cc86983fe99731ecc20840f1a1ae116c07843ff848206a422484c5220e1ae42ca80730cb6193c089868f07fe40bc65c882d0c1617942f98dd315c22a648748de780da2aca6e9c82d1a4a0ab484a840b0e9245e2692c017095f00542574cb9a20e1a3c57a8e25197217945f38407880e2bc265cc5ad20ae14b42d443ff87fe0c3c2d685f318f20b1419c8cb9055a42546fa8e0b014e0c5265ccc8701860c5263cd0ed15e9101e3ab8aee87ff0b141ff41a98b2a01cc12084070351247637e878a8167442c19087e112ea2f9470085e50b5a02cc7ab41a9a1a606a2059c7cd059202ca0d4d1190d1e15f463c85e5045a265c4cd8c0912c206a404c8a4113862c6448e8b14845b37ec1168adc98f3196c22484c500c2441c2d6830f1a720ffc8904b919a122f9a505cadd19662b6a4e6cadf00922ac248ec6fd1b5234643a6878b0f12053c258904290a32b740248aae880f0904089864f0cb601cc2ca84070a4a1b2448e8850815f02bc01f48518a4a1f6c42890731ba61f5248ed097014e152a203ca0b0892131403091070d921f6c4e687db10a224745ff907322da17cc18c84070c19282e4178449098a018488386c90fb624744e6ccc30b5a17cc866907303fa40648af85ae923b1f6c42890730be6182a428c9170fb607f403f82d1063d1b0686390990ac633ea2cac073010a354c2ca85251e8516560428d53089213142ca467b8f963d0a2cac5f510a216b21a9c18706a5113e570909121d10d4e0bf85ac865b2f9411ed159102508b66698ade80e7090432d864f022601cc35c83530a4a111c02d832d0b2a08f433d86f1228608b4655882d089d19ee3b48fed1466005c79e8fc51e4e2dbc4b3423d8b2a09043278353047a01ca196c2410c9e0d4c22380730cb6044c2ca852500b608f44169085065a1bc48a1822d1956113e227815104be0abc300840e865b1d243b48fed002e3f147448f27145e259c15e8331071a01b47598cb8847b149402d867b2286152c89d801518962552116c23d18a608b4196467b8ed23cea2cac24106a6111c03985f519563b140bb879d0f3e18421a9c24100e6193c883844914161bbc37a8de7098a1d9c8c1823680e7090432d864f00e641343648dcb2262111c2ca86c10d1e372c15983530a4a1f3448e909b213225d47118be516da19ec79c913b0a9519ee3b8867b146631e47e2491d8f9a33dc6f4901d1c1224744b3892712da1d241958d2516d11b063478dcb05660d4c29287d50cf21bc48a189cd213625d45f28b91195617948bd86c11f8945ee0248ded15392e4611e806522aa0cb24e6ccf7230127264e489548b2b1a3c120864f0cb601cc82686c91b9644c422382b306a6372c15989cc86a714941a9909b12ea2f945c8917a86a716541a95131a20e112489884c5139a20bc8c1c5f50b5a05dc308518192aa01fc4e4517d81a6384a8bdc82f0c15016e24f805aa2d7388c8ba5155845a44fe154826e96df0b0c1958b6ea19f08dc867504d8d92090432781130fb641342928ca322e141363ed8dcb220e282c89886f5059e245c89f81870b593b7e76f8af29f23455418740738482193c347916b209a01cc6e5917b0a4a111c5c682b3213625d45f2917d195617947c8854aa2ff09941e1517d9b96055c1e1825f0de21dc44e6832ca2f7112489884c5139901ce826916b0482193c347915b088e01ca7c8c1610786097c45a86f085af00e433a4073971a14948b787dd0faa01cc055854a80e745cc65585e50a4a415429883870afa0b5c8a187491f22277c52d8ae1160e2d445a68acb10260f2465389971336302446389611f0a140c87984b900e545e61908be69f23357c1c3854b016e2d5c7c88327024545de6d5891ea2b7441c2248a0b0dde1bd466e80610036456c0428778a2eb1d245f3517382ae34e2826c2410c9e0f041de904d1b96112429291750b2b1f3416482cb0b2a45ca8bac5250faa19e4378825f00ca035c709504d877a0f048b582410c9e1124292904d0f9a0b241658595010245ca826c525209945ce03f8f3aa2d70904327811322d61b243ed9173171a0b1419c84bf062e19f43775173a05e11242929171a2da1f528b7d0550bea45542d5516d859e0b4448e80491261415624f9054a19f1bc46fa90cf0ef127362fa89cca2d709041e083bd0d92328c2928448a2d30d840b68126a2c31f4c3e5831f190e45840204d899b122c9458b856514f9459e1b2836304fa08a28b2c45f0ce937060ab8dc0a2c7117c7d951618fa61f2c0fb831ea2bf1f4c70590be935f05844d7423d80be04bc03f823ca263441c5058cdd002d382679c8e091405048e09187e0814f029c01f4241a26209028aec5f522a1456e09d823709f616b28a4cb0f22922c6289dccdd0932450c378822d2275337637782930de91b0631a877122861bc4116844fa276152a120c24119ba113c3605159a2ae1d3c5648ded15bd455e56d8ded1589) (q (ReplayFast.packedGroup 6 0x1a3c2b585e5214a12fc2d290e10f9a0dfc1c2825f00ca0e7c0b08f3b030e42aa870cc6505aa259c0108e2307662f9a852cd2b0dde45ac4b3456b9f222e242b5467f8aea19fc7c88cef1ef63d0c347805d1a564294225806303be0b4c2f98680a1af0c8c02280eb184942962198967126224ac4b189270c36072c1988c7b0c913656669874d1b293d1e27b84fb0d1924be16986818c7242940fc80168cff15d47c8805d0c9e196c35c892f2046111c09b81390262019442287d50cfe1a0466ac22f037d1a06422808121d61794340492f9f2215d432786b90cb601748838d2b1e8633542d44557925e155c4b84cd5908a17942f98680908b1f341698d908d0344dc34787d50cfe42944b3802112c6388c3a68be68aeb149422685250d02426c29687cf1f221afc88390910d023c9c3e786810a4a196c7af84c500c6018484d846b220e1afc7c8805d02261a3c42287730fa61f3c66a8e8f002e429411a8d97070a0f142d18574908b14b43e987cb0a2224c40208955007e21144b9802112c60c7c22f8d7105763d1a84dc6bb08991a06292868108991c163828a9a9b2301fc040807d20e5312e416860a8d0314b429285811b221a042928449098a441c35c852d0fa63e447028cd51896426c2f9860d213b066c6c446818a4a14b42c08f91101a149422484c5220e1ae432d852d0fa61f3c7028cd5213617cc2d68373037e1a0433e8e8e9b23196c29685251b2242742c0c9710b02255284ecf910a4a441c66a8449098a018c030846b0fa61f3c02e81130d9242741e2882d0c1617cc84b509d99aa1f4c3e7837f1b2e168c852860b0f3a3a3a785c94b0db936467c88d4d0d910efe11d838480bb3e4408982c7077e017426585471fc2378c6c88e0e80bb3e441df852500ba0b1c4a480cf1e161f5c8378a4312dd3c2e1df805d1292033c06b81130a4a39747c8909d1e163dec2258cef1e86018c26285f321ae407441381db192a1cd286bc2c7002e08d41be839b0e6a209c362509d858e193c32d84470faa1f9c6f546df95da1c0c578405d877e14942a580cf01ae39747c881130dbe435c8708f7b089633bc7a184c500ba17cc84e80170f620ab439a50e182263e441df85250a961b7c36550d78a4a152c36386df819e035c2928531058e1a3c32d84471bd6378c032832106fa3434119822f026e259c4b190eb0bca1b7c5f380210eae1ae449643bf99260efa861c7cb0b510efe1df844ca13b0b1c31c801703f208d414d83850cf2168c3ea4cc5998a1dd284bc017214a382c14487ba9aaf005c0fb90a499ab04dc2fa85ac877f3e4408983bf1a560b1c320864f0cb6425c35f86bb1ebe018403184c51d660e1c64a8d2b1e160b1c8488cd5189a16bc1b9909c99ab11ac3b98e8f070e325469582c7218617d42d18cd5070a355c0f090a521a742fc11f50c3992a0e1c3e5846b0ee63a3c69582c70b5a182c09b83730fd2447484ecd5703c206fc4b74d578d1e3424578909d218220545798d571b523a544c58ce106b143064cc899719c230248888cb31b522d0284ecac515922b341ac8d151b51426e32d864f219a4272625c65b1d1a20bc3278f911a56182c8c185f3219a426c84e87d50cfe42944aa807f189542968528016a13b1f2c704915f20e5426e66e8f3aa12f3e4408983bf0cb611240308d2b09ca31e2389cb010ace2c7a272c2c707361c4c27250919c0a020482bc6ef19ba1de21dfc2c7097e0efc6f1865b06fa343470781390d1608cc11790e09f233e440398f7b0896132c829c5252281407603f808100fa279a55bc7cd0fce2adc13482ec9fdb012455540a783fa0c5a019c0a700653e46039844c8b2b414c4c2407380e616547c8881d20413e462ca807319263c9e40e88068b2b3c9c2e1859499cf01245588aad1502299454e81eb0e9e0ca41e48ce716d12ade3e687e705dd1656793844700e61aec35f865b0c9e3fb42ca8ab70a4a410c2a54ab78a4a40742a5852500b63e4465585e5016e0acc415916f0c2a06640cd806501b2005489d91550e920e1c6af8cfb10262664457904f00920b845428323156d413e551904d8ad229922cacfed00e61afc2ca50438a4a44e48118d53010a0c3a80ec7d922e13fb6793844700e6196c7f68347171a0bac80cc7cd14853fb6793852500e61aec35f864f1fda343c2928f4321a5343e66e805b1a1d3fb6039864f0d7e3c9c2238fed1aa602148694fed8a4a127c1598fed0fc6152c72e80d70e693fb65118de912dd3c9e03986bb0d7e196c32781131ebe324c8ad8f269e732d145a78a9b16962c9c58c90c115993c9e2628061220e324c35d86bf0cb6193c69c8f271e72441c69c865b068e0bbc89c87cb14853c9e0308d390d761afc1e08f271e733ce43ea87d9209d3ce669c86bf0d761dcc296846b1d1e413c8a8915d19ab1f2c88e916106863352793cd391d660bc429691389d8b0b1419e90df0faa06cc4f54eb385e20bac1a480da9a731f4c2d78f431a7138be6598b4899ef33dc88282c912cd01ce0398e018b86324a6fdc33117cd374e8588ace9a4b2dbc8884cb581f2030a5b7c7f9224a2bc2120ce2f151901ce1208cb50d7201cc403880d104a2dbc63c4cb580e6201c41086c896df111c4888595959e113e0248aa087ff2b442b38ad483533b7c409407384821a3c03981a90d720ffc2278594930f) (ReplayFast.packedGroup 6 0x196c22185f300ca006411587a4837b0174213842900b614ac2d781311e861094089868f037a140c1b482c70b2a0e1c6f183a30736131431f876d0f760a2434687db15ea1a0455c832b150d1a063f0897718123e5c781463f80320ac42ba459588520df42ca83b3850e0eca2cac01f0b2a08fa1b4c50300ba109c29585af1e8610a402d81bd0262044c31f85f300321db43408063098a0da41e246818a06017429584271e8616bc098842900b606f4089863f0be600643b6837306e201941328679a0960a6a31fc01f03ba10a4212863f00ca131489b86790eda1eec143828906fa1f343464679803e006411f81ff06fa1f347a3463f8852165415583b304dd165600c857504b60df43e682cd1e2a3d1a2bac4ed09f61eea281c05d084e14ac2d78f430852016c0de86c6876708ac1498f8b00c906f6098852b02261a3c32d84450d72110c03285f3003208ac155826f1bc60dc41ce80890fba024c2f280d90e921eec14d8601061a0c4c08b8d8881b344f44098b49160e2d0c59289990c423384633405b8a563d0c02d8cdd003101761d985751f2219e40de805d0b5216ac8758e79172e354c1b9906f04d2021c677864f0a0501761d98f2700b9022632787d480bb3e442ba83b3037a19e475785af06e2044c1c3808920de0dcc2f284330d1e017406c8d5b1a12204c4cc8997126e302485c90ba81b317941c3868f0c9e196c35d90d10faa06fc28187e703c20a24836906101b23ffc20884470336439418485951b510c26590856514f103668368f9b21822bc202ec6791f2201742ba83b3037a022475785af06e204c47a18d2b0d7e0c242268063098a0f140ef85f301b1140e626906481b320a484b87c91c6203642a540899d5e179431f8088837b19e41d985751f220174089880d037a43ac73c82d31fdd06f67578f43037a0224169910481133abc69585e508661a3c2be89630112236c4b580210e9a1bf4340901d1be2426c49c893512aa14c44c6895d0a051a06695868f0c9e1aec34041bd9d5e17941aa84330d1e1afc35e844d0c7e0b4c1be81bd189a00b42a580b70d862a4c5568b3521c22b140e5893b05760c8c5fc46c38d862aac5518aaf154e3dac7b346c3a1021b0c4cc8d8f15291b0e6ad90811332204c82e875703962c0c5638b2108be2efa31fc6bd0d7e34ac347863f12c61a064968927189a41c44b64679876615d47c889310d862e242d485ab134a19e45cb813706e609a425f8309093e3e44437863d0d02433a437c4bf0612127c03f8d8d0de2193c6a346c387663c9c0898f91139222d449881131f2227242ba86c310de34ac5c98d478c6a4072437cf7b0d87044c7c889c9076615d402e864f0d76016c5c991070d8612fc2d2838518ca3ffc119886f02c21152498c3b30aea3e44089844b126220346a38b890b52269403f80810466316c6c6c7790d763dea6a3c93102263e4422583b30aea36347bd8d2b0b5e40743eb86351a8e1bd26c6c93102263e4422583b30aea193c35d805b1a1e441c25f85a506fe0e0416a8233047201f403280971e76252441589ae9263044c7c8844b116b0ecc35f8f911ef634ac49589270d7a24b4219805d1262072c796893b112e24cc5f2808100fe00fc020857519de17947a1830900c60184089868f116a204c3e487d10e920c7c4b68f3b03d60c8c4148215053a42d269ecd2b2039272670285a5077d259e3e885a51a7922d645a903c88970b4c6c643b388960ecc36346c385aa0dbc33fc07f1db90ece32d864f0d8619fc2ba8f9100ba044c347910b0766259c169823b1b2e06fa4b3c5e512ce16941bf838105aa08e403e89c892cf34ac7a186ef1fd6259c49887491bf50ece33f910b0aea193c02d86c30bca112c7c8805d02261a3c82b85a506fe0efc3e683b2a217193c361867f0aea3e4402e81130d1e2e4c25f85a5220e0efc2f2910b05aa0b341b789671c4645d4378510b972616941c282331d6f3adc0324b938b5e0dcc37a43bf85a60efa361d10b00ba19fc7c88575134a08cc2d581370b52127c225811308661a3c3618b9306fa316c18887a104dd2e4e5c48b97073a09a45c9863d187a382c00b4b9392ce24c4495892d124e44040e58b92a2173e4433f8575134a08cc32786f10cb616a424f844b221609bc3d0828d0ef1442e33f8f910aea16a424f85ab026e2694119864f0de237d432d8b89172e0e7466a896ea20b0df411a85f3002d19fe33f844b0d8d43a68808977126a356c57690790e0a1922870cb4520fe2cd2855cd091025355e5a48b51198a2cea33fc44b0c9e196c33f8f910aea0b4c3ea805d02261a3c8558eaf1e860b4c3ee85f31aad42ae1698e79045e33541be81e1073a42ac57a4fab9f562c82855caf11c4a1f844be894319661c4a73cc5a90b5612fc09880648cff112c2ba8f9100ba044c34790eb0bca3abc6958967126224b44b18e79007e01041908327062a25b2225cf91022619fc6e58a4b08960b4c11d8017208b04dc1c246798aea3e444d2856b87522032225c67f0ad63e4452586351b9615d402e868f089a3dec2258cef1f9234ac7a186ef0dea17944b38931008200fc3a4867906f641145f343b38766429616a87d48767259c4988021124e0ecc6fd456b8cfe18d42ba8f91022615ac1698c3d0cf231922b5c5750cfe3e445258635226e1ae46e5805d0226))) (q (ReplayFast.packedGroup 6 0x2ba45058b430ac62c42505ca0b128625f48809117162d282e5058cfd1f6a2c1a505cddd16910aae02e84cb011214ac2d8815900ca04dc21285b302261a3c15589d1003208ac14d826f03c20e1c3fe898b19c230848808e2f168527462858e8e85571ecc1559132937b132c032882d055e3ffc84e840e8d87383c163825d0d8521c630c8c6690df08ac89945fb855e3ffc13745f98d7611422cac6bf08a10da67ff8380856f207c641408980ba171c04440b3881e1fa42044089811202cc02e408981121aec32782b700ba165c2f284cb0b66044c2e185c90be617d42fd85fd0892019482b8019003e1dcc8558999132e33846048d2505523b34207820304be0a6a15bc05d01121afc059c4cb0b861142044c05d0b8e0ecc15b85e500ba16cc219868f0166022482489bd0ac62c8459188711639022602e83b30166132c2e480650bfa17ec0448d8d022644641b4912121da0aa45c6840e86d3017405982b70766022488c84cb0b9201946c685f50b321794089868f10c608ac1c08bf9074616541668a21172103663ee8cce81670ecc02e84cb08a202246c6805d0bf617e426585c900ca0aac3dd876d05260adc2fe83b30bca16cc089868f0cb609bc06c80b306be0da44c28cda81b3017426585c900ca02246c682ab0bf617e43dd82930cb609bc3b68749056e17943478bf9074603621d9c5c300b90ade044842900ba165c66e8d8c8113380402ec05d003a14ac213842901120ecc15b85a88767203440385af1e8643441b889d0856f21bc1d9805d084e10a402d8089022636fc6c684270a560adc0418be88887356c86e42b79b1a10a4213852b003e0074221808705661a3c35d8dc50bca42ac4cc8ce10ee616bc6fb805f04860adc14d81e1040641b450587d91a6a012482d4dc58b5e20ac6fb81530c29291e3ec8a469b7f14ac22290d49b1f13ec3bb4d8d8be617d400c4d6d858e1f526abd05115e133c658a8b230aca29ea662c2c707360d1c662486f80ba14ac2138f430be60064214805b022602242d78131076621bc29584271e8617cc00c85af0262179421484330d1e33c42f28d470fae1f5416386791aa3428c4cc893715da33be6778def155d351e5778aed229a2bda678c429003e1a3c35d8443189a1dcc10180650cf23424115899913360a6c6708961053a4444579878b0dfa2bc2622c28d05123bfa437c86f188933be6f78eb5152933161be8287081531162148bf9214617943478c450fae1f5415c8451105610cc813819b0d8232dc30d8def0aaa24cc6e2908c996f2c844988b12988b1b145fcc65b08860dce7ff837300c921be415801d0882152c437822b00c92e4e156840e87670224413880700ba02241d985f50d7e109c2958b9317d3429c2d74b93884e414a4e4c8db126315842b28a6c91b72bec45ac56f14e11b0657f8b0f0ade29d21d9c05d0bea17cc00c8089104e109c29585af02620ecc089842919ba1af435f85e5003e10cc34786c10c0222d4228806303b624c446d82c706fa0e1c5768ae715d215845818cc51611236e1e288db06f924c66ad8827055a32543dd874917d2204a46dc3551ab60ae4166802d15da41e45738ae91dca24ca45ac355104e10a400e84330882152c6268065055608ac3dd874910de067472e802d210233c2437cfff1df21b2e3e6837c8d83109c29585af026217d42f98019104e1afc36090830c291b0641386bd0852007c2208c4d0c2a019410187b30f3e36fa203cb8d080e0bc4175812b068a036a31fcc2905bd101e4e88f568113022402e84270a5616a21b4cbe5060902ce41685f30bea006415685e5016610445c6832106d22f9c04c87570e250da65708c451bce2a620dec5f320150226089805d037a14ac213842900b616bc00e8df70112018486a8450816720b42f9840f055a0062044c01d084e14ac2d78f4313a210a4347865b088a022436483691e861b0465180b315e90da689c86c105e60c361a28d888113111400f801d084e14ac2d78df700be090c0a98f4313a217cc00c808918f10c16203881281131ae4156840f08121e7414d8203061a0c1404441bd837a0174213852b0b5e04c41b4863f0d951ec655281cb151518fe6a681bc86d3110c78c880c837b0174213842900b614ac2d78f43037a18fc1b446c39bc60df2188c31106f918fe09886cb0b2b10a429581130d1e196c2228443226e01942ca82c71bc618fc1be45958b2a2bd41ce8373196d16562f2907712ea2f9433c85950d030e741b9467995e2334c5794595803e44321b9c22b227d0da60de86c886271f7404441bd80ba109c214805b0a563d0c2d78113037a0c4c1b487b10f3a109c29585af06e60dc47a184290be619e400c436986261ae43d88131003e007408984330d1e0da4163837d0d02018c22081db05d613941908af50fc225dc49a8aed15e237bc3818f9286d310a42958369088244dc049882d0c060d3c7338d8886d3007c0ee80650c7e09ba189c7b10f3a04c42f2811308661a3c1b4838706e20dcc1898d570b2a378c22085f30032026414d868d03c2331483045958d1e10cc1c386c30b2a3ffa361d0e91aad0c4e3d8879d0a56007c00e8445088602242f98de30032037c14d8203061a0c4c6b68d888d1b2bfc2b38b1c8d03019431fc22b196d1656220882d21da35421b4c3690d8d140e0e58a9886d3) (q (ReplayFast.packedGroup 6 0x10ec161914aa2b70c8c5595159858645567838fb29fa716a47e985b0a2a30ca417f4b8791762e1a8a1c4f50949450658e8b230e6244fe58f874b16453d9e25a8f66a27b13e427a8431010144ee43785aaa22f18bc88b86f09bf318846fc4995893e2652899c49f13fd44c60bd8185022d446e846911115913a46748911aa25701842678cd0861f05dc1875125898216c2891cad3137a388455e48d1995623440c0830ea23732ac18788d0a22f26e43324fbf9f7e3a4236ccc0f0db14446161890ca21b0cc44f8510b95f22bec551851320f144165888b0b10e22be229fc53f0c9144060cc861080b718ec250805aa1db1bc43e88384934314ac4d050e98e56174c51b880aa1cf3d0481150e18466343272bce331cad43762e88806a1ab12647fd50cf81a62522860cd7d159d42ee395880ca16b08ec0df50a782b60574176509d962a081c58c50979646081c593508f813e03120d9c1db036606bc7d44cd585a63352841c2d307053ed63d38fb5176d3aee0c48eba9d430aec30c81cb06463504750893ea1030a441bf5079857a21f26ddc39d1ffe21bc6dd506d892241b42684f77855a1da47bb4cd18b5233442d6506d8f2a13f2832c5cd17de28fc4038bb71a9e055c82dd02311a141462898abca0973ffc1eb840e9d4324d46148ea11219094e59089c7148a1d5c409825321cd01ce039830ca0933ffc7ab503d98ba4462787c50d1e1d38be717848a9ca33944581501b8102129280ac86f0c154036237884a9fdf005c3b491429fd71c8c6078df1826221bc6f88fb582ba18427c3c4991c0931e616a8c791f0e00527d4cf9b09321bd27d0c1310b613e6e1638fa100c9166e3e7859b226930f631e82d318793e5e702844b09323ffa7c8c2d518f1118e3af84630cdd0ef61de86c69f170b1c6f18f569ee724444064f6d989e391c40b4f5786fe0df40988f5684ef09e440a827705020852787c72100ba3c3a4d0c63b134129760f4876114b93d9e25c86449eaf08cc0324f0f8e42126476dc5c509a1302e60489350e2a302c7f14ced872a3b6a039c68f086633b40394e6984ba3c3a20bc4dd082d094e4098997129630244cc89371eda3a943ba8cbf174a12d4129814f09b639a420b4e398ebe38e25fcc1cb1d490d6e4cb835b17f136b60318dac9e732b6c3ab8adc9e4b14942e685489e3302142fa8d5c9e07253c4cd4ee58b7e16f442543bd877a2c1c7008ee51649333e31784a1199e3ac42d8815912790e3e604894b071e36a277cc0f7007d21865228a0510c100ce162866505de1f24318863300653b7632c87271bb135c6311866e89af135c270895f19c22faa0fbc8011dba07dc895496d9ae234844b64ee58ac20c3458b4edd836a2002755c38d057a0d82371c331066a29921c8c1e91ee50e3e1c7839106ae1b8c72343bd9c020ef273cca9515121d5c67e8a8c9c5f23c47134e018cae01ca6fdc331006937de7ff8dc49be326942d687d30dd20e0a6f7c39d04c20df26f3c7a5133137765f286789b8b0b348064dbf9fc232aa6d8cb0908be2c9a6c4c3a916fd34961f083df002d343616a8eaa99b714ac667c4a108621bbc27c905698e731cc40a4ca38a5616ac2d48131092a019263cc1391712218c4374bf9981236a25f4c39d1b2e33525c9c60b0806183206cc98901b20762505c0151e4912be00b8019095d261e3e9838490df171489146d9893e1d9c37745f99e820e12272c3d52029101e1eb8b92877b3174186c52506190ece42b88a305490d7e292805d061b170c2a442b589360062155cd0d07060a4411f424582a20192089c269078903661348380811318c4319803e80bb01cc044805d0996170c2fc40998a56006409b85b0811301742e383b301121b6402e408980ba170c03986b90cb6193c044805d099616cc089868f220e112400e801f0a5610942d8815900ca026409d8085010605dc06c8b7304be096c63c8409061a448206cc7772242446465190ed20361f34203409980ca14ac00e9137226a0d7c88c90ed09ca41dc4bb8c09013234647d4407387660174265845100ba171c02e84cb01120ecc32d82ab00e614ac21380d90b2a007c00e864f0b661a3c2d88159198604ec0328085010605dc82b8201048a0ad44158fd8856b0ad413783bd178e21bc4c346c98fc63f621b9ca8d163e2c8455f81eb211d036636482ab00e6109c29580890b62007402e8159027605dc1d9801f0cb6193c08980d91b622d743cf861281b316c40ac813b02ee020c2658065048a31e441682af082209bc5c680d9067e3622189c7d30b3a218a155c2ab0cb6193c1d9808900ba132c08983131ebe441c00e852b084a31342d88159026e019489a8a210b8e056400e80df0ee6019404985b30d1e40dc5058fff06e6006427e84ff0c0e04440599059053a417c5f48d090f212fa64ae8c091a322c0c5c8cb2116df15845894a219bc60b1c7594a0b8ee6007c101801d0b66037c50584fd003208ac14d826506fa0ae44378f389417024c2d986070222417c437cb6f0f5f262c3d2cce11aad0c4e36482ab8d7e196c1d9808900ba132c8838449003a14ac21285b102b204dc032831305560ea464b87af0f3a21bc3d243138cb6378c163911b062526f654581eb15790aae1d9864f220e01742658089089214ac2d8815900ca44d432d81130d1e0d7c4de82ab0e92) (ReplayFast.packedGroup 6 0x22ec1618d7f10fe0d840508e8303e20c0a3f1ccdf16de31f43f14cdfa29231f6753832118fa40b41a08347069641fc6af90d9213a18644988afb154e337c54650d9963e435e2b28a76a13b2b54843c56514d141fe58e856514e941a622f8afea05b3a9c57490ff18fb2c445878ae706820d1c1a58d5f15f231f47448b0a9d4f209c7534fbf9f7e2a327ebc32514d53f4e84e8b0e9f8309a40324fb78152055406d4fb58fb2315a783c7d91d913b4e572856f14d53b4634b8ea09d4f026c3f94cdf871a337a748c3470fe539de3518a909c032a94667d11f154d026e1de809b199e20742e38cc90e72201c3928c131a67055c0ae8d5d0b5a13a43084ce3992e1ce44884ccf877a026c667881d0b8e33244038fb504da33446b583bb0e82336e0ab815d0b5a184424f82b299a333242e38ed117362e64264918319a1333e04d83bd107f20742e38cc9100e244426184c9230644aa335c1f7056e207c1a38ed1076231443358b7f107e09ac7eb8ccf05d507de40d89b316fe150a04dc1f70135333e05580da972332c4580409b81362c7c04d916e96df45b458f49ef86460cbc53348f38aba2a24546896d1529026e4798e01061a026a187c82b03360d2c7ec80851ccd026e187809b224125b631089579e0e319a27ec46b09f923ce7e985250b860c348a38e909127425c103909d160a41a47b047e39d4e081c4f747818e9e2d3a328c08522a51936415840a8a3334cc555435b899e1d1a18ac2a90535026e04d81f7862a380418640338ca21934019409ba1fa07dc1de8fd31c020c3c347857d06b6146404d8afb1606188473b409b8136290c56745198f921f2c3e687e70fc636b443785178b52182c1c7c4e9097a0aca04dcd090136145c1c78b2106e6338c5b7438f92ae0e3a28bc6fd071f290c578409b95be2d1c310809a86b70b143ec8d091d4e145c4df89fd147a2be45688afb1606144c31086fd06b620544c783c7071e1e0449f8ed28a2f3a9c684889312da2b544e38a0516162a34590862116de26644cb899b06b633844a589610a32145c5f58f7d1bf21bfc006845d11e6122a5b7c813102a3edc26b83cd10c125b64b6856115a525b65b789578c423bbc49f89431812252c4cd8da91f821b72449c6fd17210d665e3889303c20f1c878835883ef0c3c7e983bd03ee333c7008cdb127a40b482c874f0e5221bc75886f90c5e1a3c4ab8ad1157635d457284ff033218324abd02d210e1d3c816868f12da0f241618d7516d2024427f8501133218340cc8ae9150e2b9c4dd89f914d6144c194895692db2ae44b6907b868e2fce1648bf2a05b0d2406881972059333e1de81f70c5e024c70087cb0f9a1f9c6678dad1dba19940ea8fc7093e126483d8065010601fc85380cb025e399c690c0ff0169336e317866519b6075c0ea8fc7093e41ec85f8d2100fd41ee3bc911683ef18bc70087d9067a0b1469a8edd0a5a14ac33281f703aa00fc5e34fd3a1fa3f4c4f75009963a40062b08afe9fa70c3c1038ea796462c543d3c56116090c5618786c481372a5c564911b01350c3e18783150a7f2c045888561163d0c56187853f16320ef435f8b3d0c322c2457183150d1e3c3c59385131d4e1e9c57b4ea7956a1c1415e8ea68a7f0c3c29f447781aa0d2423b4fc58ad2298a29fc3bd0d7e14fc4f7caff161e158458e453f862a14fc45acae515d21584573453fa22a18641de8f0f0d1e1e9c45a8a8915f2442c5518933130a22ac15e838d0396336429f82e4916b27bc65c88b49d132a2c55e89bd154a1ec486b8a6e9973209c049834b0336045c3098e67030a32e24f7c6191d1227bc5468b0b14e22a9c15e838d1f7f0cbc66f4ea790fa24cc5dc4e898682024c0cd81170232402407b8a2f8b92037a3d3c619104e024c1a38b8d0f4e250445a8a6d15122be457d8abb01d6144c16181eb11620c0a45ac9ef116a2c2a4f7c56121b125060cd81171cce061420647a78fb2290a3bac1ad008115762ae8a8c862b0ef441383150a4a170c30585490f4e017218ac31515de0ef435f83150d1e2b9c87d8ae515da2b9c87a8ae908761dd44998bbd20f5234621d907e862b0ef435f868f11a20c3c4a08b1f15f62c9c5908b0b163a45c4381843b0eea110c499894d177a2e941b98cb308fe1f641a081e1062a0c5c3e98fd2928325048b7430f8a4a170c5fd9009061e152a4a0c941145e1f646ad89ef15122c0c57c8ad115fe144c75382bd1d113a9e38187d910fa24cc63a8e8994862a8a4f7cd5b13de319c49f89350ac21f645898b0f1d4a290c3d849ef8ac245724a0cd5b1282456473b8df318ce24fc4a1893513de24ac289843b22ea21ea495d0ef15a5234634783bd0d7e2344753892a945f43e458c492b9ab624ac58f8afb164e2c845858b1d22e21c0c21d864512662ef41b983db07ba3fd2495c3c71ab624ac4a0914a92571f641ed83dd20023f147448017002a0064517897112aa24ac4b182bd0a2610ec381855491a31afc2e18fbf11a125066ad9159128239de5448b0315f22b4455d85131cee35028bacac305862b628acd15d22d63ce43ab851308be2a548ac8ac6a2e31d5c590516f962245b62b08b00928325046334ea7877a08c4753516b8eae2c0a8aec7571625452e6ad8adb167e452c5a250dd84c609a420747398e7243728a5cb3516222c7c5808ac50e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5624f8fa10db119ae1a3882b0cd5094e09d85f50be608c42de83471056179412989e70d2a2c4458f8b35168a2d043869157132e30242b287fb14ee0e1c0cd84130516103234ac5bd0d2a1e9e84b8b1c8d2b180c7e9851314a22e1a301d14f1599094e09d85f50be608c41a3882b0bca094c5888b1f1e7a144c3018d5b0f4d094e09d823119a204ec2f985bd068e20ac2fa85e50afa2e445938b1d1fea2bec34a82530c070ab43b4860308262e347878da6972304ec2f28b910c324002668c231161e2be458585e5157a117c34a8ded133233844de8c3a996318645764c8fa29a2bb25c8c51319a22e1e1618e2c970318bc7ad47a795b62b1472091568cd71afc3f945bd973e3224335453f927e3eca20fcd9d083e44542f985f50b7a14fc16c86190c423a7c3d3804894a3186480447a785b203dc80486bf1d4e0c222decaef15ce0b6430c86210092402435f8ea721ed107e6ce85f30bea179420f8b11163e2b6c28982bd10fa24cc57785bd168a2e7c6448b81166a2cfc5c88b408b7b2c4458f851305b216f407b90d68b7b2b6c1c682bd10fa2614719899714a2274c5088b411e3a395c3fe8ced176a205c25c87531c8d107e88a8d9d0bca15f415e85bd0b8e2074403880b0df222d45cf8c8917022e6c25384c9170e1e9c5228a0515f62c8c58e8c8f22e22c84658843b1ec224cc2aa841f08ba2f945d188191c5e45023d3c5130f4e15845818aff180b20dc5444b87961645741188615157a24ac0cd881914de26641928b86937f1fac3f987d9069916f66ce85f30bea0b6445a8e9f21f617d42f985e500920e3416c88b51d3e03dc2de8931057a29c458e84e7157e37b46028f2281ef20ac0cd834b0126399c08c811701ee030c06f82ad07b626ba2dec38d057a16f45388fbf15f516f615e85130ac221f44868985132e3364676846f0b7a28f44df89fd1ed93a7e6ed90c7055a20ac872819b0696104404983db1ccd376e00a80191bb538e600a8019002e25526edc01712e133462b08aba990733446414d9d827644626c3c6971c71336e7c28d8699971f6476246d3903a1b4a2dfc2bb0b7d00ce3278032908b0b544224805900a36721d7c3af1bb521c634a887096ab1a745aa4ca18fb6332a623c3a519b526ce8108c46904320844d98c270a8525ee412897b19422e6a744c6951d1131e609c8c789b03254c6c04df180be37c2616c697185900ce3168032997332e40f84dbb905a36ea1d9c08f076521163e8884485570b1c1554be985a62fa24f3c01913cd396611d8ffc999b058c7d14805900a3332714c0631fb9376e02f8dda90871a4c7804625858e210a002c2d9000907b631281ec8c07180c7bb4cc587ae331252ec69714b917ee03185fa8d87018c3614e0d8a8e410a6f0c531215929660c48a588eb318843ac49f5857a27d2053c7db014d0fd639b83f49abb0af48a24ccb8c72332a699c5251f91336e1628e28987f18f461f44178952105a65dc7cf22bd03c63ef80f0947f0b2470649dd810e3eb2242c62d090920fe1b891728ea3109c4ee407984da01e20f6c75103da19c20fbc09d22cd04ee09d81f7147e322440e85c7107e33244038d6b19b61caa63ecc7d0cc1329e6ad890c98071f3c2958bae947f28fc40e813a96d3130c3a04a3f82760eee2e3883f1992201c1368cd11ad634cc1dd41f78276206c0fb85c7147d07de09d8b8103ee206c2e38cc9100e35ac5db815d02ae18442858d5c90eb43fc57447e3971e19d2181c3030d461a6c54b4303960a1a74544413b8fc6026c09d8303068e20ac0f88c030f921f2c3e68875171a17142d491070986197a43ac2eb05da075c7db913a87cb07546f043038276026c18187d906821fc2181c13b0fc6026c0f8905f013607c46af830307ca2c7c5858ad516462afc5538a71071a030419282e111562f9474f43e58606026c0f883e5210e026c0f88d5f19cd0f965888aa5157a2c544958a6f0e9e32ec6e44303813607c46af8ea706062c2c56a8abf154e29c41e4838d01820c9417088ab16da0f92181c09b03e23d6404d81f11abe0c0c43a8aad158a29dc1c683c90b7d21d604d81f10606357c72c809b03e221d42b28a6690eb0e34289809b03e20f242df8a790c4225a449f8a6d08be3ecc53145bf81820c9443a43039abe2c444e18a4114022a9455e892b16264574537838d1b920c9445c88bb1852231c4b489990aa62f04755851d1032068c11185ed0bde2d92050c74f079220544cb88c7181226641c68ca70b7e16f4050413b95ee026c09d8fb5159e04ec84e8aef15e62ba455c8edf16d2266445d8ce1150e1a740f583030ab219d284ec09b104e35f4816cae914d615a45724d7d86921fca09dc09b1afa3c1c574813b1eb329a42b28ad28277026c6be8f0715d204ec0248aa51cb315945324d7d82762b3c2be90b115de2bcc57389bb14722ba455c8aa11dbe144c6ff8d7d194e26644cb85bf0b7a302446380a1976a3c7442588731132028209dc7e30136209c72c813a9d4f18bc38e865f0cc2441c7ac413b81362ba45e187c90f963a9c6cc903702762b9c2b28a6a8277024c088819703221cfc09d865f003a441c64985a89d4f1f2c3e485ab0b6221bc88387330cbd396e5bd873f04c61efa4b2c89712c9337e0ea8bae98fb441c4dcccdd13721bd23f1c7e321f907c64158e5a8143) (ReplayFast.packedGroup 6 0x1f9c33045178f96145a18ad0470cbe130c03240898696358a010c507033a362404980210b66171404483c707aa0c3c029810d868e2fcc7ad40538f5e2e44684805302190226010886f0b9217142d9819d0606024c6c485071f220c4c51080890f5e0c3c5c887c10aba342401f810d1316338467483730a262c42086d08d0ff234646f08b12807f414455f4021833a0c0c0498507171200841e383d907aa0f5c187803f0a22255483d8b90807f2e2479585a9056a4422010cb89033a0c0c28387731b1200fc0868f2b0b520c5423f86170c6234744b1896b004224b4493874b0dfa350464686da821b2e24049830f01fa362c28887d312aa04347db8b91068e28fa5c8cb4b11e62c7c4988b1091e734241818b71057623cc585908b12ae2be25b8caa312db29942b48aa691e70aec4798b7116462d1c4b68b0496e30aec5ec830896972afc55d89738ad2299a3d7cacd156a0aec3d749558a56160218acb891e561f542d585a921d6080c163813702620dec4aa806520360c5415a495580c6130c5b847af968a2d3c5a590c90c421eba01fcb89059a0d04044803f1d3e306c295807d036a40ea283c19d1b12141c4b9914921f616cc2e2886f1ffe43845c883d907ae279c64787cf0c7a2552647c3c7225a44cc37c874918e52e4643790e108960c4c4aa49739b12141c8a490fb033a20ac5c48eb1203a25cc1ec83d713ce127c5d684ef0c22066c3d285650f4f1e9c58f497397123ac480e82d320923e5c22584c917251e9653b8a7b040e29d2283c19d10562e741a98507093e3e0a283ceb1171218bc8488f790b590d4e5ce862f0b9221bc49e8233225a44d42cf8368833b36247bb8d8906a606743e487cb0f9a1f644b985070b5211fc57b8d0915de2bcc57886210dfa1b6c3d2894c8a0f16cc2834a2183ae28824b9c97307d2427c3948a1590de26924b9cb9d1f223d5c7c5897312de0efc098893d02263d7a4b9c4a11d6221bc03c913492ab407431d84a11d62171422889ff134244f4236419d9b1206747bb459b991e2bba0cec19d0b66166c6c485068fd33bbc55d47af964e2c6458485130d36255a283c30315ee2bbc2838ae90cff117c572450795de2bcc5788a151a3106762cd819d078e34246f38814833b0674295846b0fa62e242cd877306a636244b7810d0262169c33f837d045e08d403280170a0e3a3a33fc38715ee2bcc57887af1b5104362d68863070a441c11a81af002e35cc2488742807f14ac23587d31712043409885a7007e19fc747850700ca112411781d306fa09b46b9467f8fa644748b0834313b100fe29590cb007d04363e98b890b5a218c1c290d3046a06d400b8b911d3e13a407d810d0c1906765c4859b1e56067462680890c620f1c4b18955004224b44b9845f0d3640220cec59b1e5643ac2d581310b522e241a9810112de18c424d849519461f541599047058e18346cc8093033a04543f4860a81133cac1668c4d0c62022480b459b8c5e19fc2e4886f127a166c89a8233225a3cac24f859f094243b47c8807f0ef119fe3178b891d6219fc87481310b4e24f484850e98cfe1f4c5ce8eb108922e2431783530b5a127c1598d7b21ae0fa484f9081127a057430650d78c5e0efc7c58863070a42c63748b709af735ec692896e9af70efc01fc03f22c119fe7588b890c5e41542d589a51e5631941bd87290cfd0d4e6c48085026e0d4c3e487cb0f9a16ac2d885b30b8a21bc6bd910702f61b24823914921f642c485187af0ff142c6896823300f20e0a823c66304d6197a1a9cd8906a63dda7c6c17b010a411c7c6860c9eef21d48a44f198c062b126cecccd026e3e441df807c999b020c0428d9c86a740b404281912162024c1a99131030a0d240888ccd01be2e242e28cc686a702140c88fd9026e3e440c58f7721ae1f4c431886f06a6183425e8f18a1af024c2d585b10faa3cac2e49107058e037c73a87e9023142c604280830ef204dc3178b9d056618342e4886f127a08cc89690ec9b1320742e38cc91b123fec264860a865b0cb43fc5061868e1fc2196c32d13093456030805f0e8d294e5a28a9b159a07ac8304a159a2a2faa4ebc9d7142a294c42c50ad939e2834526885899d70c946754805903e2014799509d83d62a1a795c6331e5542068408382a12f1efc3da828d0561421e3518d40805b2c6459e8b09087600b2838c703155d3d261698f4898db31b465950439a762b3a181c30316822a4c35a8b00a0432bbc2e08af0a01343c45f54ffd9ffa2ae2800c16101c13ff65778a8720e22bc27eec3df07c2279a7e9c26903bd3f2613581de9a0f341c0d443c584da0f121adc26d06b53efe8748d889f5b18bc6878f790b5d3e8e3e587ec9f4320a45ed4f59893e432c2d74b9d973a3d627bcc13112793d66317872709323d648659056973b1c9c7c341db9cd2076c1348d0c86b71d1c1ad8b9c9eef18cc318896e9edb018402f87429eb70b1c6f18deb05da075c7db82aa9e470d247914f598c5e1c9c24c8cdd20ae343c89489510b6204e48484f23858e378c6f582ed03ae03440324ec58cca01743304eb990c608fa74fc7d91c830b3418b4d7188c235c2717c6bf17011ce639c8ffa9b13201c6c488089c5b2ab45558f7915693676250809899a3128437b4b918fb20b3478f831e970f205c40983c70e9230f236cc63b1d71)) (q (ReplayFast.packedGroup 6 0x417c11887af05361d243b4831106e731fc4968afe8623356c3a5864d21b223444998bbd18ce0dca14dc021116a0ad40298087010603dc6a682310f5e417c23682ad104e0fac347845106221be465b869508a617ec0f0821f05351a563ab90d888a71d2c6ad84530c9a436463688d08c9b2c742898b1d166a2aac4798ac288a72cfc5908f63166d0c4615690950a1a3ffc82581990c02181c032820306210fae15688271b4e1ef47ff904b0c02181c3f582030d95014e15688270d7e014c62082931ffe0faa15ac0211a9a22d41aa8827056a1d242298093130e00b44d087ad0c9a17f428584f50ece1a5434787950f42017476d8fff016606640328cb70622087c2fd87af957a2a9415d8a1e8bf7356c3d7874b129a245436e4311862217ea48acd5b1c2a1c0c58e8b351556144c479c2bb12ad1a560108d4d056a22d42298827130e024c4d087ad0c9a17f43b38d5b09ea142c1aa802d0e9210146e686f90d2a32dc479894d0dba087c1f5c3eb06f923ce6ad8ce10ee631fc88287af9ab633843b98c7f11e61d2a3b9cb1d15fe2cd4561916315211d2e4f38aa28d2b209c6dd83fd00f2430c3f64453904e1afc753877b0a1617cc27a8405188237347ff8da30e7d101641382af10de18442d484051f450ad60108d4d116a209c029809312d61a3c4c3869513421eb47c880fd1b1617f423586f9122a1ebc3b98fff06fa0ae41698081056a274470084530e96287e5858b1115f23a24587474b9ab6279c50f8b1d166a41743a54a1fa1b232dc3ab8f6093cf2c0455d8b0315fe3a84544477380c617143b9446b8a16209c7dd805d10de328c308846b033241b403249a1997217d42cb469581263c3c7ff904909761f443e987ad0d2a36742fe49878fb20b341a08e3d18360c5c4ec8f1e92d7014c6a6882703e22f6c3d68f9112d603f46c585fd0a161ef43da82af10de1d143b9cca309221dca4b5c7ad1b3a17f42858feb0f691eb62f985f50bf9014e41386bf12d614347ff87ad0f6e014c157898903b20b4c1be47ad8a1a3ffc399873f0f5a21bc0cc8131135e059a029c6bf1ac2014c330496b8f7a1ed4157873f10de258e0cc861492ab110c4cc83049283378c1b68079098616b2496ce771669249e1c388939b26205a2cac7cd0f9208e460b445184723c3c228859521da04e444944518e42303c22881312056224a479c93719c2234483e4893987a268403f47af9b662df400f80170ee711ac4e8474b8a26255a326c0851b3a1dea2fecff51262376a2dec86f1945146610189870b55145e55f89311579141e00f8e7487d71f343f5435385760aa65328565154d080e5c482350456328c03f413b8d7e209c4df405388521122010c7df0042107c45a8e010462014c12985bd15b22b6c56f820715c5014e3ef841f116a38041a3882b027617d42f985e5173e1ce45f9830321ca014c684874b20d6080c154829d06a61932154c93116462c84121c6fd1b29080e8728d090ee60c0c1018387075a090c154829d05360d4e1e3850710310aa64988b1f1646360c59040538c5e014c15483530516427c209819912790d4e317840d081606641468287127a1bc2154c3eb0ef2287c20540538c5e2e341d684990e4e3f1a010c0210be617d4029882b0462145c2fe85c50b8e172443782a913ce00547fa8ddb1e7a28cc1a987391442144c47942a98552412a28bc05310563ccc28b914921f61e9c28c85650f49146636281f08a2f014c01085f50462179428c87390a2d141e4cc8ce10a0d1d2e2fa85f31fea38e42b48a268e730d2c0cd80931ccd165e1a5819b1ccd1466029882b173a3ffc28c82c7192a0d1c66281d71dc20bb4032815b0825146602980210a322e747ff862f0bea17cc3e587cd1f5a412488385a507ae0e0c00b8233216114660298b9d1ffe18bc0108231012612ec28c85a109421f5479582d50aad14665ce8fff0c5e17cc6958fad20ae03742d1893d0332059a25dc82b06962502029c0210bea17cc2f280530b6616642e3886f0976279c8a490fb0b2e341c28c8387058e42022cbc2cd1fba218a25dc05310de00842e485970bca12ec086c62f046624f437a405380421794086805306063ff2086c053021a00842fa85f30bca06744f39149047243ec3d38519058e15943d283490e961f2439c8de31f3637ac1358db68e730b1c03184991f521bdc37c877f1b3e1ce23a5c0210bca0434029819d229243ec28c87a70aca1e941a486c50fe1146678c914903521e9c4cc8513126e146415d887f14a22bba029c0210bca12ec16687d9021a00842f986d9033a3f7402989670c7a34f20cec81d1f7d043601085e5097604343ec87cd0f961f240ce80210bea17945ce8fad220e169486b83e9213e420437c83870e7306a44cb8c090ff643f228bd0e51a1242ac4cc8ce10606141e4988372821b00842f2810d0977379c182419d903a1ce4405410d804217d43178053021a31947a48fad05aa12844b7410d8a5614b42d185a112de2eb43bf83be80a700842fa85f3059a31347aa86d90b4635ea010cd89033a141c0109149214643ec68480530b661fe44c58ce106061b1483e81f111264362029cd89004245240ce84bb12621e9a010c507033a20ac6c480210fb2145c2e2886f01260c3c08685b30fb21d2c1e380528e973ffc3e687c91bde0df412d89890c9a) (q (ReplayFast.packedGroup 6 0x6ce01080890c6a18e431b87cf036626944b741b39b12008404486350c5a18e431b87cf010a021c04081391f2216c41e383e909ea13c456f868f0cee3f2c34a4089804202240d986bd104e1dac28587bd0f6a099c80a41b38042022410180851b1215f41d1801f0b7a22d41f986bb21361cf40498313078e0f542cb844d0e4606cc64a81af03a23e6a0d9c73d2146417c67881b30e9a32da0d9cfff0d1e31cc40a8999132e266c49b88bb1812258485c87890f163f0c0a784ff09620a74127860d03320194117826f038206cc275c4eb155506ce4a981b3123d13ae58e8ac31b9229d2226c2d30b8a21bc2ce8fff13cd0c4e18987231ffe16fa189c31310dd0fce41582d3003e00843eb846d0fda06b40da8c03089a1cf427583ed07e609bc1c1886f02621c8c03244eb88da06b425d8be910de13aa391c49118d11a565738ed7102a2bb4335cd5108762b922dfc2d306fa0dfc11781310b4e31a403245bd94a20e8e01080892196080c6c487d707461aec39e805d0f4221143ea43a38042022486580870fae11b462681fe840728cc24f876f132a432c43785a8811300843eb8bc50111026611987230de1022601080890132007c101882b0b7a1aec23485bf002e24bc6628fd3074516fe169801f0036020c1ec87770c9916f63eb88f284070264169801f011200842348203074624bc04181370eee0e0c0da8efe87470b4c0d681af0b7a3bfa101c099003e00841d184690112362435d82d300360e1c101892f01061ddc32683c715ee3b5c5014203870e026400f8021074611a46c480890d761cf4851868f003606b41348eff10de1d2448a820309fe2bdc3fd898d12c21e2457945bd922a0df21d1c0210fae026400f808911e506ce75287388133022401087d7130e3624044802101321aec39e87d70f2a26940ee8d91036616f40318681073a41cc09b8df70b7d06ce6c480210fae02244d28d9101321aec3ca81dd0e7a428c34783a3083e0b3457b85bf026e0dec839866b0b6621bc137829d15e61fe44c68961131624dc3c58ed919de2b9c21d81b28cd7328c2d4826f085631122dfc7d7134a364435d879503ba362439e85b10b5610ac437866b04562f241c043a39b1200843ca80890d76428c3478387083e0dc45cb85b10b6611fc57b87fd1316263449b894f07462bb45d28af0883f2e9c01040998112362401087d712d614644d280430f4a1094215886f013216c42df90471b121cf401087d70d0a0a34437822b12d61e5469880210fae020c20f45bf8456020c3ca87d7051239d439e81dd04de107e41f87d487473b646778ae708762c140d9c74d1605022601087d70112006c00f84690366005c3b88e088367008404486950e961aec6c4841f1a4a08ec169801b026e0f641c183871cb21d2433e85bf037e25041d181b28d2b00846c48089083e08ec16987d712ae0f841ec813707060e1c34a8749134228544a08f871bc5285601087d712ae006c2df4a0395da20544cb8af3181234422dfc17b030a0f1c04985bf1f1a28bc08845bfa0be20544cb8af318121fec3868b0f163a2aac56185bf14e926864d080208d2b1f5c00f858188d21a0a20fcd9d0d950226044852b0a5a160207bc5970bf9022601086950d7636243eb841f142a1e54159805f01ee2dfc06f8a0316fa1dc47fc80890bf92dfe5c490e1002a01e45254b7d94061dc479d4a03940612844ff40f7999a03dc03e817b05aa434430946959b1200843eb896b083e28545be89571f221a540208729094200643b889fe96fb00843eb896b199a429403e49a5827226945c44b6780c2375256fc7d70d0e0c1c3f84a33893e28ca528c2d320de0082519c76f1759288627a84f11941287e16985d116fe3fec4f3c22f070527462338430934b449466349a18fae007c00d846a930f14ac2968d9092d714ac296804092af13e46198ba10d0924b68408c78922b0a643bb48f388d21462468c6db1e0620523d7c52d2149010602080430d111e962d485ab026e13e421580428f43119c5b34795858e2e9a275c46d1b2e3ffc26884ef09d61a0a3bac81f1e651d2e169906e8e733b8c58146959f2236745258019002e010c34a45198d121a0c14b8776840700843eb88451b2211343ea864d0eee14641018cbb0262169c1be84d11f811b2e61e8771002d1a568078e088cd71ddc02a464d8fae3bfc70481b5208917ee7698ae689f31a246fa868288d718b4234846b175d12ee27a84f10d0511b634284f90d1111ae3ba868888a73ffc2064451a2d62c0220fc0630b8a2692202c7a514fd0fe631086dc87d707ac65e4311a1023434169807e8613453457742b5857638aa14dd0012101094e7b683c481ef17d46ce405385aa3152016c74f197900863ef8021005a107c45a8e010cd6094c88a402d8042209c45a802d058e32541cd834705da014c1ea80f705363edc73483828537024c25d40f7904e0d1c02983d507b20e6c64a8bd10e7207540eb87cb1f6e21bc15585af220e38ba029c39b16d610340cd8fb6805b22d40108d4d06aa209c02983d907aa0f5c14d8093005a26842fe87ad0f5e142c15a87671fd611ac07b42b586e60c4434a83088537209c35f87390bfa142c2f980f709ea10146e687330e7e21bc0cc89b681ef142c2f987bd055e0fe4437861080a700846a688b5056a021c04180f700a6) (ReplayFast.packedGroup 6 0x2fce06981970221282e2eb854a895f12bc5054bf183e220ac7488f4097b3159c4d04bd18e523e72313c51d0c4e24325e4c1650bc52f163eb862d1c9e3f443444847908e256a20cc3b10e5e1062364c7d903e2066c65c8597010a1b225d0cc0d0fc12e7629384450a9e01e43324b978a92201c40584cd1735125624a830c9723061c08b4b5f8ff22d7c75a4b7f8dae07c4465c7d70d89204640888ca8b030eec27884bb0b0113c631c84f10bfa02047f24a2b8c6e10945154b7d87060df40c0877e943f0f1c1be8ade8e0f287c3838b0a95bf37fc5674a519c2a2b32519cd55163528be2db8c72943f1c1c6c24a15993e0192507caf7140716dc57349f58fae2f0a4f9c9f5159d27ae4318f4506fd155e2eb8556828b1fe43fe84ad028a3f9a14dc52905351cb6405872d184d279e0f58f04934b075c032493b835a395222cc45908ba2d92082c2bb126624ec5b6889717ee3c1410c810505c526861098548930f20744b8c809100e0ea461344a589761292218c7d10fa610c24b7c207165d1c1e28a851316350b6e49a8ea5038a1c1c604861b1a9232fc7b382db072a24344278d69123d255e40384c90c29250627784fb0c25248606b833d18ae437c176865b02ca154248ac3471c3123ce06b83491fbe046246fc81d1012201c2ed89108d971f5c31686bb08da1b2a422c7d31e2d06de0db87cd0fa61f4423686850ee21b947a18016907f130403248058e121c2c42741078e22041a3dec047054622a448147afa2263aca3d2c7330f711e867c28ee519b51e560da81fe8e73049c1b247238c7227aa12ec1d512d508fe12e823e8d631ac43598a888e0318b449046cb8c5a27ca1e1c40b08223ffc5c6826d02ba0f0a355c6ab16691a5670e8aec8d273b2c5764577901615dc403468196162c5457c8a0f162119ae15787b68ca73fa43f0464d91723c12300ca2d1f7a28a22ffcbf10fc117f631b863900fd15ae2e6872d0ad516fe3508a888b7b18cc0e986608b4b1a4c34f8afe8b47304c032880d04d219822cecb3f16422c0c8b18a948b3310348bf84108aef35e4380455791be202a27ccb3d156a295454d44f18c6e18e403e44d19c4a048a24ac65700b9010631684451e561f5416a8040889b2d2459d870316a1112635586ad1511107e7ff837c877710ac6ef43a38c6e1f521adc2cf20dd0c4e33b831a862324d460485770b663522187c6a919590a6e064854c851b3dec3798f7b0ca61bda127c65300b9003e0078f24846b117c0f5832901d631c47d9420385962e9a0edc46909f106ce5d78e7503b2018c22440f7903a0eea061c4bb085613e202acad320c62b4456c8add087640ca029c7710ded010e0108089008618dc31c863500a604dc0c4805480a700844bf80530042010c31686390fa21f3c04485f30462024c2cb80ff018604e40ed8015016a325414d40c38c7218dc2ab4053811217cc01080430fa2014c09c80152102022401080430c5a18d42f283870186428c10140c3903a171c7fd8b991a55014e31c863712dd010e01080431a86014a02ac08300fa0b541874053811217d4021808900a6168c296852b0fa600842f98231046a42fc01e80f680a7010c0298089004232243eb85f300aa1aec1888093190e030c2fe84e50b2d01562f9895709f21b2c2f983a30625014e021808900421f5c02988050eea0f541eb859920e6363c50f84f700a9014e04480210fae014c3e9852b0a5a168c6c885f30469014e010874b004206cc35d879503ba1cf402180890fae17cc83983d70d02093c6c88469089a014a127c86f008600843eb80890be641cc1eb882b03661aec39e805d2146024c34785e5049e10ac2d7813100ca1344300841f059a20fc2cb840f19e20a746ca8cb6849f0f5c22684310b4a12541b441b380421f5c6038043811200843eb80430d7a06740d98c9d0bea005a0d9c021008602242fa87d70d7a06744ab81b3008200540e8805283671f5c35e819d00321db41468827049e1ef20cec4f709f61a0a021c08900421f5c0d987af0086007c169906f0b4608d40418189077e1ddc234864c808700843eb80430f5e0d6c295819d1b210d6e02180890bea067401087d70f5e1f546c8881d0b8e33247fd883f092a16ba021c1b3011200843eb80430fa614ac2d1835b046a020c0c48385077e06d43bb89f2846b1f5c00b8235070a0a64854435b808606cc04490bf0b39010e010874b0042010c35d81b3011213c42ce831194961dc411c86f70b4a12841ad83108b3b17d479d44f18112008402186bb0d1e1e542f28aed15ce19ac33c420395ee080c3fd444d851e0a4c77f43f38ff21c34576430f9d720e12021c0210f2a06cc04487d70bea13e44ab83130746074418780530086109473a43a38ee208e437b80530942010a189c5f51b1a0054020430f80421f5c0d980890bea255c27c879520e607440298043084a10ac14681dd0e7a428c04485e500421f5c1018af70ff242e42d983870b5e09bc0988065049e1342146c28d05121a12127c5ff0fd5080e6ee898483a30a3c14986848367022401087d7010e3d1c0d987d5189a3c520d9c087010a1f4c86585a303f63af2044c0210fae2f1401080890c6a18b431c86370fa21f3c0d981d1134a01fc03e89711fea158471c41d1810a020409c8f911712076c1ea85c9192a024c18780e11a41)))) (q (q (ReplayFast.packedGroup 6 0x26f430c832f008a0aec03d44dd89aa137414b86bd11622ab456284170bb522c64588b4a979725cc55f48b191622ee65448fc5151922c64e486191abe13540f58bb915f62a8c53680eb064622c417f4bb9939218646af8bb914ca08d611a8aa697730a5c4e486191abe135426e868f0396176c1918bb914e6179c5384bb983d6011403d49c980b241d247ac8f5139124464888a8891eb23d443a8b8f81260d2c2cb8cb9030e355247ac8f510e92d862b78a76922315bc53144d589ba135438348f590363b32473cb2b0a2a2c423b9ca8f0a2a2a2a26ac81b11ce30bc40d88e71c7a1f6426e82970d7a01643f783210ee61f142888b1d151a2c7c26a8aa691cf024c02c8bb111ce150e23b854291cf2ec426e82970d7a2ba43dfc7c50f82146c57e8a8f14e62b0411a8b2a8f5f2afc28d8ac08ee7146c38fcafd0ad229ca2edc54317620a5c35e82bb0bb6150c34780591a9a004c6ad8ca710f624fc4cb89391c0e16741fd8b0115262d8458845db8a8601645558ac300b20a5c34786bd166a2a440f583231a9a004c56c8b37079238845c78cb28a872b9402c8aed15d20a5c35e8aef1572137445a84c70a86117c30c8fb3150d150e2a1851b15d5150e4a186191abe21ea26ec2970d7a206c83280208997282c49890e4898f206c5dc8bee876b0214041877a852f206c3f58297176e206c263880b1a9e0ed42a18d230e3e1be402c87cb0a961f646af87d71ab600842658707121a21ec49f893906e62b943b986470ac21ec205ac0b500f9132e5538b0b151a2c7458f8abf1da22c82263c2970e6e016438f8bca87f70f2485042979036201c2ed82970fb21f5c40d88071012059402c806512222e6c7fd826515be357c3db87490bae171c38383fb1332206404584170c32243449f8ae510e22ba220bcb1f0bce2caa1fdcd5f0f5e2bba14bc81b0fd5016640d86bf0e5e016414b87c90fda201c404816504ca0fec03284c7212d0a5e39786bf1036132a02cc72f0d7e206c3df82970d7e206c02c4297994a239a144c29705121eda113c4dd044e227c47a80770bd6105a6b1cfa712bd35867ec806102be3e0a3a2c19b105a104a20cc4cf04d6303c39f8744875f10641d78bb688132a543818a9084b70b342048d6104b60df26b0c2cd012e0a1c1be4d55833636d26a8c2ad20490e9e1d38a6e9983175c6604d3d8c6a398a695c74d1ae9346e19483ea99bf007c3198cde933b26742c542b184c60ac268cc62d1a352f1616482cb00f9032e065807c836718b473a8bc50366119c8664d118bce20625ddc425178926e61a48bba936f18bc38e8e6093071034209828b012d0c5635d831485ab0b5403e479d8c5e197c33089b913121d4427a86f08d1318bc7a48c651cea0b54222807c8083010473a450788da1a2472a90cd0a0d05f63cf879d0c2a05f430547698ece1da400a48b79ace3d0a3cdc81d1c791e5e4c187f88c4b021431244af8fae390a18ec71d0e3e1be43a487690dce1d9c3b287970f3600540c0817b1a2234644db8b3d168a0c7457b8ab5159a2d1459e817b078e104c1908a9b057631d445b8b84863b18645668d21063a2b8c54d869719d2250c2098347117a12bc5a84d21858e0e0a4dbc7690ece26dc00a4d1d858622c47104d1987ba2bdc4dbc17b03121d2437c83c718e616cc4db4d1182f6062403c89b69a1b1f3c37884f50de9341e37886f70986128a48cc3df12312ee67fd881b0bbe348a08ac34901aa045216ec937120a21fc5dc82dd0a8133ae1c1837d03020fa266dc74f13c13336651854b1e2e331e066807c998b0e841be4cbb857633aa5c4ceb1171201f25fec52b17f932de11d9082996320b48804cad8c4639fa0d0c1a114f503c6078910e99473f3c7f84c9d8cc2197c0eb844700c9323e06b8c8d8bb2152a643cff90dde292c249801498ff254c4e74c7987b20df2638c76f0ee20052636c3d9002931a6296852b00f9319e3e882c90596364262ac74d169931163e98548988313342a74c1781ae153a606cfff07b2103a5eacb170b6e2cc23b6c76d0ed600521aec63506b9282e5388afb0ade2c2a4b8c25b012d17760d681fe80230714003801105be052c71b428590260a1440b44d58396175c5058549016e10cc26a43ab92e2304c2ee83ab10152ade4f08abe944f0d1c7dc49ab8f9635f472e80d5156e3f3a265c8070cbe132c47349139016177464c47af996221fa39dc4cd0a91189604383e8874f10ec53642ab8cba1542040c5490a961334345407f903a0e9c405808100fe06be2e6804281030e9c404880b099e0aac163801b010232640328625015238a2040c05f02c600c203fc3a71012202c26782ab058e26ac1308c3100ca1ebc0b181af006101f6040807f00fa0052155c2c7074e20244058bd518261cec0ac911303aa0aaa459c3470bf5215672a842d0d110ede1db88088e5b2bfc37d8b028d43366c58744e18d5a2fe20b5c2e305be052c12b816a895f0cac0f58f2e82e307ac01ecc4f0ebe138433a40238f860afc160800d1cfa008c42d402592ea2db40f5832b12fa250c35086710f860bfc17d81710c4619d47be88410ace03ac0768913106200941c8401992e228dc396401790aa22ca00ace39095e006400b8015007a30343ec8ff50ad2289c2cb8f3a981b30342578e391fea15a45138e311e753036257882b1e75) (q (ReplayFast.packedGroup 6 0x378c49e871d068e32548538236805b24f4393802d01ae059448a8347171a1f4c179865d193d063e196828a82cb00b40b280c3127a1c940c782c51241063e56f80d70df217642a88c8f15ee197480183870ff626145f28aeb005e2ba2016c72501861c7437c802d058a0f9456f8af7031e280c57543e58e4e2e341a381650e5224f438e90610cb20bcc0ad882b130500b60b2872501861c7437c802d1dba1fc2145cae3168a2a6c53f8df3159a0b0c3c08d1a805b0c841a3833d15be2bdc0c781f9005a16dc575402d937a00b20fcd0311621063e76f8c7282cb1c94061893d0e3a1be43e587cd0fb205942d9807902c6444c176865d068e2b7c64f81b715ee063c639874f082d05963e687cb018624f439387250e3a1be40b28dd90cba305c3e690a703f22e3411bc82b08260a2c20641f98fb22b7c57b818f0bca105c30684ff036e1d3c860899b12c21e2434e8a86836f0b2c678418f8f9a224c1c389b90bf505963ec87cb0e4a030c49e871d0df218bc1908349068e1f9c3f28adf191e33c457b816509fe182c30a8cdf1c06063c2fb416595de1d3c8608999132e266c45d8c0912c2448c3c48e970d3a2a3a066c07d019a152a061c93d0112030c86780f0825f21bc45b412b825e01f2065c3e501960bb2016cad3162a24ac55e8b11058600b2061d03d01131ca4437893d0c5e022400d801d0a5a04bc2d59055199a17d401087d70d76076a044c72910de18bc044807d0a563ac42508d8d199a00843eb86bb03a2014a044c93d0112030c095802101ae2522095c1d5059218bc5d386bb0a4a300a044c72910de022449e87270c5e1a2c095894900421f5c35d81b70faa169c0b2876f110e11b2061c72910de18bc06187cb0a4a008435d81f90b5a1b942c041f98bea17cc2d08165802a08dc02940c38e5221bc49e85af0b5641546b386e50bca00540b281f90042433c061894883f3007c0fc86ca818724f40ad80b70e5221bc82a80890e4e1c9438e86f901ba0c3415990cd0c2a393c41580c3154105963ec8b94818708f456f80c3133227cc45d912e811302240b28042811302242fa85f3127a04c4394886f002a129425082d5047240fc39285e508d62d44593856312922c62252c477217e16ba23bc3bf200a2eb2235c6f909421ba416a838507060f8e1e3892682cb24f409887290a4a3f842d784a10dd20b541c1903f08a9022649e813107c632dc0b285ad093e1c9438e87291b7e02243938fff105e0acc6f843e3927a04c45fe82d50e522e241f1807d00f2058c296892c87c72e24865849f0b62056409c806512a201f216ac2d305a906ae0d58a9685170a2c77043bb812618aa165c2cb15e50ea622f851b0c4225a429f42cb8dae0ea414dc093022b0d2c0cd859717221b22080c0d50692024c4798d0b022a05e414d810108ee0b2c22389231f820bba14dc1150692342c0bc829b02010ea671e882b15e50e8e06a90c4829305244cc43139ef6286c4f286ee856f0aec30c83230d2e33d201ec69703d6223c45c893f132e08540b98a5d007a0eca14bc12110b1097612e83a9146e30c4403425d9016178464c42038a36186c0d9c2bb03963bb20cec4f3175903de0d98e650a0d03ce3eb8ebe81b7312416f40c3852e2ae202ac949061a170c873403f8b8e016436980210fae010c01f881d11da1fbc61b834b0aed00fe40e803f01861b4c01087d700aa1aec3168ce30fda3d541a6405580b21b4c01087d70186007401f80430aee319c2968807101609b45b49139040622cc391403f818614b402c86d300421f5c0218b9f056e207c37c8d79101631441f1838717362e642d78d390236330c3ea85e51902036c6af803f00a9036e3eb834106262f6a01fc61701b62f6c640803e81b7185c3eb868f0cee00fc1a0831a807f036c01f855d079235fc46488c7126e22ec4cb84eb1032191c0e58efa81b721fc4648d7f0a2d030e02c86d300421f5c02180c301e6036c5cf82b7103e35e44058c511a723f4c3ea852b00fa1f542958c830f5a17cc70590a881b71b4c01080f301861f5c02180db0d7603dc6098d390b46203433087d504ba35aa07bc6d30042036c35d80f30fae010c1d1819d01ed0e8e06186d30042036c1d1801f0d761f5c23543a38d7603cc3eb896b0b5e055c40e8c9681b70164369804301b620742bb40f38c6e18e403e40db80b2036c0308d791ee5036e06186d300421f5c0218d3901b601f429583a281b71b4c06d80210186010c69c906f0d9e019446f881d09921cd2061cf2700b21b4c01087d70986030c35d874104da03ca061c0c3077613c425240c389ea1ddc8a180830bfa030a369c5db1e4a38347b8424f849e1fc22edc81d0a87003c0214295903a0eaa102c295040913762b78a7889ab40bc1fe8bc92015131e532804914d10a5e7eb8aa080f7016436987ee80b3206c02c8ecd15ca2ba440d80590ad238fa02cc05900f6016447a8ae680b3131c47a84d5052e1af402c8bb1161e2be45458abd1616186422f8fb3127e353400988211abe329a263c8f5052e1af45888bb111ea0a5c35e8b1100f701ec04980590a8501ee14b86bd00f60ee65808a770ad22c7a03dc07b10360ee403d807f11ea135402c8b0f15162af45378ad3137a1864194892b1a3901ee47a84d5052e1af434789c909ba131c57c8a8b16222af45378aa50f62) (ReplayFast.packedGroup 6 0x2c7c5468abf0c4244fc37e902916a913160328fcf0c1613142a445a7870e0e341be84c6846b2a745518a65046a2a02087c10f12ad16968888aba8b472c445898af90d361a022d0c9ef14ca0ca454e458f898e08c422745818c6a0b346268a4b01ba381411d8a211a4a005481d89168aef264c4f0440988122d2a268c8270fe510262bb8b8f15710cee19d892286731b7c19ac5810fea0cd422685a71bae20a47668a510812168c304858f0b4a16846ad845f0ad23ecc19c893f1c6213442f646098b46375c3fa8335089a169c2c086090ad20ce2304c8291c7a04022d3c7f5066a113430487030b4e43d42d146c98576072c01e890d0a220ada32cc5bb1b5d16962d08658866b0cd419c85730b450cd66eb882d03361b242d386cf0d563ab415785b30b42168c2d287df1bae1be43fa83350d8e2e843db866d070e0a6420746cf8df2375c2d0882d03363fa42f286c90b4e1f7c3fa833517ce1d24367861502a23f3a367c82d0a1a142c36380930f6e0abc1568065002a1b2e0c38bf28d9315b42d146ab9f9e3ab233bc193105a1e8c2868c0c8b4316043fa85a30b4225fc6eb45a58b4a1aaa336c7b71b9a1dea32ccb350e062cfa304c5ed067216042b485a28bdb1f7c3fa844d0bda17f61a58aec8bdb1fd42268dd70bda1f64413829b15d917b66eb88270fdd1786416876d0c121db400a82ad0f6d165e385870321590cd62cb85810b2e0cd422685670b451606590870316390cd62f08581066a428c414809321b6045461b45e18b2e160485184090b1e0cc4226882906420c8c6308a508b4f2c4c3818b0e8b472c0c3818afe8b2f160419090a31536165c55a83230662294422687d92125165e54d83350b2e2944195844d020243f21eec3db07ba00522d0c5670899165e85183350b02165c58490b30899165e4148e3c8b031b7c57b4577904e38f219ac5810dbe15dc52885810672102419a844d21b6428a2c7d071155516062bb8a5121462a6c53f832f066a2ad457b844d105230ba2bbc57715360ca453f457788120ca419cca790e0629d211fc2af00c905fe1cd82c7188e0ce41ea8c1b062e02bc1c0828f036a08fc63140af815e05fc00d40af815e05fc09e45658f9615222aecc4f0ebe226a296c327057605ca174c2e903ae19741e0cfcf0aa106a63308c9d03ae07540d443a3867a0b1471e83a31252024c13488f31a160194201881d078114ae19e82c50fae07ec295435b858a1f5c1ad87d50c6e01f2295c317178e14a60c280fa8a4f37a403e44ff884e1522278c7d70dad13562f68c1c898f131c26a44eb8d7e2f0a26acacf2112024c08a86d685370a6c71844d18f960ada263c231159d130e40e85d70f962e5a252c7c30cda0bfa235c19b067e10421f5cc0b108621621f2c54b1cd603221e1cdf90afe1fe2196c0dd0fa90416194810485af0b6426842d181ba3332164c7df00d90a2e00f8a2a83530374145419d98d243aa0b2c2c902c9063e166891882bb322401f40dd8a4e0572067c2cf01b901f6067807c825b04b403e4133826601f2063c0c700f90326064807c827304e403e40ab815601f2056c0ad00f90576294807c815302a403e40dd85a201f2058c0b100f9007600e80dc81bf007406f413d803a04f207ec01d01f9006e00d813c81f7006c07d40c394de29cc4d18a7e81672a3c2db8a8a812f283c575407785aa3192016c0b30e4a2bdc317871d0e4e24f4061809700ee0574059802d0df233ec0c785e71552012456b418f9ba6364c0d4415d8bb21f641668c4d1bca14a403e815302ba183415984e909de2eb20aec23b059a05740ab812906fa17dc802819c82bb0efc23b84f31a49054e0ae8153196d02ce118809680ef025c392802d0e5224f4393871d00ee440c0598af680ef025c39280c3005a1c9c38e86f900ee2ac45548aad1dfa2a0455285b71d2e31cc34e898d078e25843c58aa1053a0d0441583c280ef025c0168729127a1c9c38e8077218e2b9c059c341105606647ff898280ef1c74181809701861be4059818f0b6e3a5c4c5898d130a33844b08be516de06543a7807713c22a320cac2cb14f501de3a782f51f861e2c14f807704622bba03bc58f009231cc409817507a6236403b803b05ad063e1188aea8167025c2b7823115c9025e04b83e50e4a030c0168729127a1c9c38e86f9016611ac0cc882b032a01240c78b1116022b6c7ff898306962d820cacaa91dfa28bc552418f816611ac0c7874f036d063e4158c730b660faa059cab5168a2b3454d87810659025e0598195094a0f1c1f2802d127a1c74415819909861ca4393871d0c5e3ffc225840f1cea025c5e78287220e1bda059c195094a0f1c1f2802d01861ca449e87270e4a1c7437c818f1ffe06640598097050e20ac50383ea831f0f1c41584c7033202cc04b80870566358430a85e50b66063a263c82b17920574263841109aa1854276860e898f025c043900a832b024c1e383e5127a06541a5882b081a058431544c39256131c2b28cfa894b1c74393893d07ca11ae41585d907d7066444a43e58e3a030c1818af315de2bac3a78a8715722b940f58ae913c2117c68b432d85760c8c1f542ab95d61454573428b8bb233320b2c1d5037d035e5118de500f900b60b2802d0e4e3c8c49e80d70bf508de2f38ae881af035c2ec82ab1c1d059601682c70e4e))) (q (ReplayFast.packedGroup 6 0x357417d81a3119e227205ec02918123c74386838d0ffa12e45da8da91232231c15e883910a603cc43c8885113e24340e782fb0146068c8b440a1981233b41c687fd1e3a231c15e8537017a2434093816d0141139e604838d0ffa3c7425c8bb51b5224644638c29057a352c1728333004e053441c885310f221b444f8007079714dc05e890d01420f2c1e68e830e7102867558c5f01423a0a155cc09071a025c3be87fd1e3a12e45da8da91232231c61482bd0afa268c2dd8bd51386280441c8853109e21b444f80050492352c1728333000d0926604838d0ffa16ec78e84b91232231c15e8249055506960d28eaa85f70e3415e83631aba09f40d242ab81e624320a1c91918120e3478e87fd0b76201425c8919118e0e3415e8143049224320a1c6290e16050a14bcb0f0b6e2ca213dca1d13be2d92132c09713be287448c88c71d56317c111811f052d050e4638e810daa050a124c5851ad2068c6ae41439c760d92079c2551fee0142060cb8503d61f8a04bc049012e30a41c682bd104e03040798aed0d7e1fcc1908bc105c2070405b81f881e703044138c29150e27c419783231d9d030604b897f104e24644638c29071a0af416c8231053602cc5e082e1038202dc4a480c113e207e45948143141a35946bf83c901e63aaa0fcc6bf09d61f243e58c8d16f5050e6568e81166a26dc59f40f3985208c4413829b01660b8404e8143038602dc0e08bd71812199c00685b9113a1ffc37c8709034a09ec13f82fb1176266440c8589121a185c730894901150306614838d057a02cc1708bc117ae24644638c091506298c4f68a93151e35fc1e480b9195a3aac12481a31c7620c42dc88810ffe1c540e740b385b21684541832514c502860388126812f028404b80210fae0b6441580b301822c3c35d862d17b603da060c0b30142025c0108c291812143c58a86bd03e229bc155832f151502ce050809700423024060850f185202cc41582bd071a3b0c35e8195195e2a5a060c0a11056025c0108c29016603cc16c80c10d7a3fb2060c82b01e60e3415e81f114ea32bc54840b3871a0af4190834b06822f0417082ab038203042738a748143025c0108c29181202842878af30d7a209c3f9832113e22a1a050c0210cd230241c6835515da3a54316897f15e63c746d486f915e231f4391409798121fd4050809719b102860508c29071a07e427880b306420d045e081c105560994273c6bb0c5a322c5d7801f17750aae1c682bd05c22f0416c89f11d261ec2059cc09014207e4415838d01e6099428784af18120e3458a80b313b628642db82aa84cb30244d18b0e83f320ac6148c0903f20d2c0f880f30d7a2ca42878b2e83f32c341c682bd09cd028648c8c29071a0af40fc8265161a2ca45958aeb0142139e5398caf151d028641589cb161a38f40f88ac10d7e1c1c0508b2e84cb07e461482bd05b20d541328ae7161e2c4486386bf09ce2af40f88a6f0e0e0c944b48bc1162607044db426598120e344d141f998120e343fa826513a62c445088b2b03f2239c155c7ff0e061c5438b8919118e30a41c682bd1c66105430e86431c76459c786859084cb0e3415e82070c32243415580b3161a1dcc614893503961a5c29c82e48167302428a8b1519b220a428a88c718520e343fa82bd05b20d542c28363078e1ec405982651a960cbc53744bb885612ec23449218c6a1b3a48cca39122e296c614804912322f0451481cb149a1afc7888a3d148a15a45124919905208c4518829b064a289248bca3d122b159c52248f58ac62912028c64300a123ce25b84b50ffd23b64128e348bc7018c02f85e281c3292c00a40df81c2037c77c80cf0631237e634819d1d5e16ba46cc6b9077922de1c5916691672f843c940a78fb6029c65a83189163170c09b85f51955226e064854c912b007c31e8780910f09a40b0806490b331a409c85af21aa1552417cce5102510de04584170bce25bc599430f8b1a1c343fc898517ca262c4828813102e0a143a9816d16c623c418784a9086e1232187c30f0a82027477a481f962a3694589481b9b862c2a406c2d50fa9202e0e980648fdb111403b41f781aa07da3f2c2b7127d1f7e064854a8ef71f6462682cd1bca037411d87811a1a1dea3d6c19318190eee0c0801a81af0b1c06b823b165a32da132c34b03361044206902f04ca01940b083ba8f031bc437a84f509451dee5b383e08aef15dc3c8400f801e00821f0c37d07c20f7c00a47778092131a398c44f098d1cb603184cf212d18e63988d090fae301c76b45578dbe252431b863900f9043e40e87ef0bae155c775807b0aa2043c7fd4203960a2bf45818a8915fe2bec3968abb04062a8a39ac51b064a0aec73847319a121aec39887350eee2dfc53c4777960615a459047358e9a1152398c4550e9a2bc21adc35b19951b663ec82cd0db214943ec8c4d1e962e2409c818f0b5e264400a8a5912cd006640e80188e4b2b245638cff15891c8e35d8e4a8d9f1d9437845558aaa42042d585af09e600522aac137171514ee3a687308a6714ec299855488ab0654582856916450bb67a089ea83ef07dc0eb84550a9a0bb42228bc483ef0bbc36782f2800f031400381f68dbf010c3eb85250fa91b4e3a985e917cd1b3e3e88b9d17891a061548aa48c1316ec42745839296160c6fc45ed9642) (q (ReplayFast.packedGroup 6 0x68c52f81a5011e02447e187930e921be43788f2704be309a0e1c7491f85069640e89128347023c048820882db030c06a8a25028715cc51e413581aa2902093c7d701e5040e1d88a3881e7245c52d40c5947a1aec48a8a5a818723d452040bf9b420a8a05ec1350bea16aa051c0070662083a04fc63b0942016c89a886e80e3128416a406f8e7e1ccc8be405188661542003c09f012e2bd404b8051013e28740378007005224644638c09071a3c743fe82550972028c05e8eab034601c40e587190daa001c0148c091e3a0e343fe84b904aa246442582bd0286243474e891e80e3302478e838d0ffa12e40038255005224644278097143a0af4079824900e2243205ec0070052302478e838d0ffa12e412a891900de027c0518839118621b404b810318520af41e4806d01e60cdc170890d0a6e423a051c09700a22d344638c29071a1fd415e82d906aa04fc0a38dab06c60c84416819b078e1662038c00718123c7412a838d0ffa12e448c802910a6227c4278883107221e446382bd039e32fc8b380a3024e01c40b681a480df014404b806f169a286453d8005018615c46048f1d071a1ff425c800704aa00a448c8c29057a0ccc05f891e80df025c037809f14fa031404b838d1812001c0e081cb167630a415e8caf065e0b8405b8553017e014448c81c3038e2cc42dc87ff0df21c2405e41c7962e170c78d41c383962cec0e38a1d0052070460486670386247c3ff8b250c4e1c620e1ccad1d022d0c5308b48818b025c04f8a98817b3bc45a4409f806a001c6048f1d04aa0e343fe84b90052014448c88c718520af488682c90662317c1708dab0e320aac29b809e80df001c0148051123230a4604838d057a1a3c05e8f1d0ffa12e412a806f221a0b241988dab0fc21c64610821080df01bc53140c3800e302478e8255071a1ff425c802912320924304406f800e302478e8255071a1ff425c8029123230a415e83330ae202fc126891f109e01bc12440bd817a025c53e8a99012e001c0628b310d1e24646148c09071a0af40e5832f167602fc2a986b901862c1c5a188f30b7201143ff84b3095a070c22e85e90ebe217c474847c8387025c00380c518520af41c681cb167630245988919065e02fc2a980c30b721ffc37c81c10e122d2431786650ea2071c0148a1d03861ae45a18cad001a22744639167024220d458380450d1e20b47138e7d04f63aac13882730ec2087c00a821b0de6064c446879f17ca20642f28612818b23642818b3a8187287401481cb0cce2cec35c8cad168502f605e80c3012e287426980070052014448c8c09071a3c743fe84b904aa031459885bb1c8e0994281871881871a3c26980070052014404b891918120e3478e87fd0972095406280c30a6209344f48a73028616ec38c884f03960922126c00718123c7412a838d0ffa12e43478029012e246461482bd066602fc3f0891f1e6201b44f68e468187001c6048f1d04aa0e343fe84b90052246461487f5057a030c1998571017e1f845008b0d1c8e3cc2062c6f911b20ef46e58338817b142c4168c09071a3c743fe86f90b661ed427d860a81430374709409f8b0a247a003cc29057a0e3417280271a96014448c88c718123c743fe84b9029a001c320809f018a20e438c887910da02f4199890d0daa0d841b2816d013a028409340bd92320144604838d0ffa3c7425c8c29057a0b9401380070c8205340628719013e025c46380bd159624341e4824c817b025c1c68c291a960bec05e8a7c85f7040c17a8c09071a1ff478e84b918520af41728027029a24640628b791182014400386410e32027c6a583370557302478e8097118e0af4486806d049b1b5475540c598520af41c682e518121ff429e8c29071a352c6fd80c4821720b423540c598520af41c682e5118e302478e824d06ca027479a87fd029a352c04b83c90216031443488c100da0cda085c09718520e346a580bd865e2a6204fcc29057a0e341728c090ffa05342d98f1d016e352c04b8919118e14dc04f80bd049a3cd41b2816d0b0a049c43b886b018a0ccc78d8b30817b027c29b8511029a16cc25c80b7004e20e443680c50666152c58b400798520af41c682e518121ff40a680271a96001c29b809f017a042c06240bd98120e343fe8f1d0972246446382bd10ce21b44398839049a3cd41b283cd0b0a049a003cc29057a0e341728c090ffa053478e84b9004e352c04b8919121a001c19980b9143a2cec509900c800f0af46048f1d06721b34614838d05ca352c04b80071bf62cea050c9a30189001e604838d0ffa053478e84b9004e246446382bd08de105441c885310f221b444f800722ce16dc05040519232231c6148c09071a0af478e87fd1b522ed425c80bd0a620aac2dd80511a960b94013883910a621b444f810b000d014615588c718120e343be8da9176a1ff478e84b9123216ec0148853113e0bec2c28885057a24340028050855702f42988c09071a1ff478e84b9176a246461482ab09ce00a4278833122ed13c615584e718123c74386838d0ffa2ed46d488c709e10f2e3178ec485570d5416c80970efa426205ecc091232025c28789df0efa2c5c3d0889910e633b4155838d0ffa3c744638c29057a001405e83cb05c9143e1558c090efa3c743868bb5071a36a43fe88c709ce0014278c0bd028e) (ReplayFast.packedGroup 6 0x275c359816d03a225ec52f412781a228b4081804d00d6013c034804b00ce03144eb81271a86295c7e6816c824f1a3c0d288291f4228f43578a4d00b2297c06880c30f9a1f4428381bb1ce63c5432e8288821320a425740d181861f3406881a314b5034651c8109068a06b406182c514620b1c51a804d00d6013c034804b00ce03144eb80d114be0f240a140d1835a042406280c302060ae4026806b009e01a4025806713ae07440e387e114ae07044bb89351812034474690ad0b2e049c30d8645197e24341c38535026a0bca068c7e112ee3024035806900ce013c025804d0df234043fd838705e603540688a410e7e42b430d853282870b1451882c7146a02441d8814310121be41d78d2b14ad050e4118a570e9a21244c98fc2821304240a18a5f103a03c20a1c0c3058a28c41638a35009a01ac02780690096019c06289d7011e02440a1897f14ae18e437e88470f1d04260848143944a050c52d41099472030c3e68c2a8207030c0848a2d1472040c80c8a5a8213030c081810914b5040e198832b145a0b1451840c381e60314026804f00ce01a4035804b018642b408181c103aa0824026806b009e01a4025806713ae023c0488283111e224449a895f1d4a297c02c8a570c721bec3c641d5809a01ac02780690096019c06289d7018642b430d81030382023c04881d50d1e1af452b86390df6358c3c641d5864236f2061c1030382031451e80c314b61f5c35d81d514ae18e435a820f18de0a0a0eac0c314b61aec4fa40c3947a1adc081862d0382071c198832b145a28c40ea87db1a6a0374061420f92ca3f0a0efc33103961ab42708c350505074604780910d661bf40ef4103820603ca0e1c331009a01ac02780690096019c7a990ad03961ab40e3416d80d601a4033804f009601348568fbd186a3b2a081c10314be016452b80c5007e2924026806b009e01a4025806713ae05b44ad8be513822912081c103037728b4026806b009e01a40258067018a275c0dd8a390fae023c048897f14ae18e43c7895f126e3b2c52686bb180d042651c8323021106ee035806900ce013c02586f90b2e18b47c041038206296c3eb81a282db0134035804f00d2012c03389d70efa18e404780910f1e3f0c37c86fb0d1e3bdc526410382060c840b682ee820705b40814127809a01ac02780690096019c09390ac820706b406281bb14be040c17841bb809a01ac02780690096019c4eb87e112ee30241788387197e1fec6d48a4d0df23a3452b412786721ab468040c5818a049c51c81bb14b628f4049856d0ae6290451283450336342a0ddc7d720c106b635b8a3c834b074452b4127824e297c047806b00d2019c027804b012201340dd8a57035a42b438686a90f26049c52f8a2d0376295c026804f00ce01a4035804b035a42b40e581a514b61f5c35480c50c6a023c046895f12ba224448c8fbd042e28e451a832106460784518846d07ba39020d6c1c30376295c0d68a2d018a18d404780910fae198452d86f906621acc0efc8b313ed070e0dd8a57145a031431a820f14b60cc435989f703be25f40f0896103861a12107c0c5180e28e20efc08f011a0cc477341d18d6a28f20ddc1ad0376298452641bb8376077c516864103a21f5c52d86ad066208445ee860083a3031431a835d03a206d40ff8a39024e297c062835d03c2083c4478919146a0b34420897d0c6a0f546e2821114b61b7c1a08829183608366e080ae8377077c0d68a2d018a18d4035806900ce013c025804d070e2984856820d049207440dd424984be0e1c0628635041a0d740e889d5036a07fc062812714be0e1c106835d03c2083c420897d111e302431a821114b61b7c52487fb13461be42c08a4084230cc4128420d839609320efc765145a049c52f80c50c6a01ac0348067009e012c026820d215a072c10881df070e092410781e106ba09363eb87db14b628c435689a68493223c48c8a35165a0e7c51c4211809a013c033806900d6012c062820d215a049c52f87cd08ea0d74282842b03c20b541078a35000e223a0efc04d009e019c034806b009608348568765145a049c52f863503be0784107888f11fa246451a83830a0a046c23f86f1181e04c45248a450a36179c2c9420f8396023c046821704131abc51e41df809a013c033806900d6012c062820d215a1d940d6812714be28b431a835d0d0e06fc3e587d70fb61bc42828a5b1c461be43908c0f1f5e10ac3568d010256028c2d98555146906b6516863500d601a4033804f009601340e08989041242b40ee81df1fa606c40d6826b041e1b3c52b420f824e297c0628635011e024438686a9034a296c3eb868508da1d243b8878d002a257404b8a3918f228d2104c2091471083638e89208413262451680c5041208345c08a56841b28b44c482090382049c52f80c50c6a023c04881a514b61f5c73a87231ce606c437c868508da1d243b880150f1e257460480970ff628d41c38c788413070432e892114ae069452d87d70c6a08345b986f5041214948834209901a0822106c6350de21bd43b787508413012451a41a586621acc0d289f6838f1f840d2cbdd0505049e0098a38818b03cc0628321024e08343f740c5824e245c52d80c50347290c51c40c5922e296c35e8a57009a013c033806900d6012c06290ad0d1e18d4300889112be))))) (q (q (q (ReplayFast.packedGroup 6 0xeca10bc037009638ea108c0371425029601b804b0149083e02580370901047602580370239082601b804b09bd081601b804b1a7d07c601b8d6883bf00dc2da41dd806e3bd20eac04b006e361a0e8c04b006e391a0e3c04b123d003601b800c838700dc41841bf806e012c5b141bb806e012c42d41b1809600dc42b41af806e012c41d41ad809620e20c3c04b10a5015e025805682db012c427415580962de205ec04b109502260258e7c801f1f5c01087d90f9a1f2c3e481b112920c3404490231c1a04dc00786f9010209b4135826106fa02f424a8e6b17e202a481c81be817b0c34219820519aa04e40ce8d8d0bca0dcc1eb8954801f1f5c010830d0362022481184331292003c3ec87cb06be2fc405e8f7b06e616a42f2830514a6266419c8442817b05543e58e6b194616f405440898fae008418681b10f961f2405e808902da3dec687416d811202f43eb81b10f964154010830d001e1f34266874704da05b43bc86e505323d5c829416d817a1f5c007808900420c343e48312811302f43eb81b10f964154010830d12921f643e687c90112125422383cb0352024c4c488870de21de46e784c71abe01246738115154102f63eb8021061a06c43e4816d011212547358447136e06a44c480bc82db1f5c010830d030e433c0b6901e830f1f5c010830d03621f2c3e487871ef6323c33d87691871057e3ec87d7030e2b3400787d9157e2b042f3815f1eba061c566805915921d3c3eb823d1332338440e8abb08be1a6c43885610e4a2b0c4d98abc82bf1f640c38acd02be018402f8059130e006414a874082bf1f640c38acd00321f640c38acd02be16cc3ba8f5d00b22b243a78abf007e2b1c417899919c21fa20afc7d9030e2b3402c8ac9157e3d740af81ad1582336c4cc8ce1035e1fa456341af8fb2061c00c8acc835b01643eb87cb0f9200fc0d7872b1a1d057e3ec8187159a01645648f5d0fae11fc0af8021007e12642b5806482bf2afc56087af0bce267466d412f8f92197c2238445017a198441387d70f9a1f2c1da812f1f9e328c2a5903f02b6057a097c7d90fae1f34134826316fa0df41eb866c817b1f5c3e587c90f021bc40d88769017a16f409741878fb2061c2048ac882db1f643eb816d0ed1068e35f873f1939061e0c387d9157e2aec0d18a9d020225ca0d1c1870fb23d743fa877d0c061d3c3eb87cd0f960b640d18ac10362252418684951cd6111c0d68815102617942d58bf101521a2c0aa8adf045e16f41e28a1e835b1f643fa8f5d0efa180c0c38abf1576068c560830d088e25243eb81b10d36117c3e687cb0f9226644cb8ce1012e1c9426380890796221c6dc41a3830e1f6455f8f5d0fea1df43018abb0d36117c3eb87c90afa179c28d8cdb0ad226644cb8a6719c223f404b804f0e4a131c0318729226a08cc23f87810b1616cc73541878fb22aec3ec8abf0ac22af20afc9410bee183a060c8270d7e26fc0b6815f128217dc060415f8f92181c0af872d1cb60192060c8270d7e26fc0b687f300b21f244a08613002a1e64149865f0cc203042f18f37192503060e085b315ca0c843a487cd1f9e09a45be8a1f1abe131c0c38a9b159a2d146d886a30181061e1908b53154105b60498115104e01643a487c9010a0ed40c881a302da1f9c0c386130c1e1e640d881ad136e197c4c487510de906c62e18020835b2bb45748ae50e922bbc4388943133620ba0d2c6191542351454341878fba024c08a81910f9a17942fa8189030e060c08889eb15be20644cc8ce115d22b940d2802d0f390696577887115d905b60c88827022e05b43f941a38322209c1a48d7d022e05b63cf81870c2505262248e871521050e70284c1112904d618d8529062d049e37b84f31a0d032e1d8898301960eda081c28712e103ce0798a8d13ee2c8a079c5630fc22a2c3598b1481a3012c01b85b70a2a1c343cb87f9130a2f9446e8cd3061d032e2098267130503165e280ca806f27f401b8a1d0ace281201bc9fd140a00dc50887d70ad227a436b89f8806f00dc5024073888a033a01dc8270c5e00b471787b50a161d4437740398292336a01bc037018a287201bc0370071003e40e800e806f00dc0f889f8807327a42b489fc806f19a401c803b0d1e03cc5068619187624fc49a89fd0ac2280401b8073141100de01d80390d1e03cc5068c3b128a23e401b80d081e7031450e89fd0d7e28643478039006e00ec3a78675128a23e42b08a01092a2824068c51b1a5103162b389fc81871f3c3198631113502463ab9009083a2342047c23b046604cc094849700c9012e0258a28811b1cbc5cd8cc080d7175421040698f9e2152033c12d00c9013e3e58e1301a6328a025c04b01e501361668ff2809729140628a5700ce01a4026806b0096013c0618e1b0d3a28f40338069009a01ac025804f1c36117c047808d01221d3c7e1857712be29244758021061a10cc23e40c59472436c51e8a45105215a414d8a24818728e40688a2d01860134035804f00d2012c03380c513ae049c52d813514ae040c85681df14be070c0d881dc8207049c52d81ad026a295c35c80d1145a049c52d810301861f343e987d102861cbc52f80a3038e28d40e0913705aa0a2c6454143826a295c0938a5b02063a340e081c6826b0344516812714b6040c026806b009e01a40258067018a) (ReplayFast.packedGroup 6 0x1d3c4b089430f1609d465942878e9e25f44ba896117ca36843c5427b8272237a0fcc63903f109ce2bd8a74846b053c0e3421b9a06086619c87f883f331545a441ef8a4a111403b902283470f1c65e415f8e161c2405e41459e16257209dce231532456c565412f8a4a1552060caa70a362aa201dc3030511003e0078093007624c4049803b0181045615588da820b2c7c591874f01d100ee01d87d9022903ae48d898b133216342c58ded0289003e007803b0fb2024c08a90e481cb070c05e40c1801e282a04bc1b1017900ee45a800f801e1f643eb87cb0f92039441381050d7e068c01d809700de013c32f86610b7a111413180c90f6e03042a540978076068c072813b020900ee0d180e5104e1f6414d8b7102be003c08281ef0fb20394413829b00b241ac0758bb90d7e134419087d705762e1445c88bd1176025c4a18999098e00ec0978afb15fa114468840eb8fae057c00781a303de1f64072882705360f24263803b03f203ac4a3812f15f62c0c3df86210f8d04be0978a8d210e2c820fcc2bb16e103ae072815f0792131c01d87d9104e0a6c0f781a301d62abc310823481d722fc44b80e50fb2209c14d81ef020a1afc268832102be07e457d8a6d151203ac4f341f981ca057c1e484c700760f1c3ec8827053607bc08286bf09a20c8400787d70f9204bc5388a8d008a07ac35182190436070414e81f9135e2dea097c7bf08be3f142b491550c4229e201dc1a301ca041435f800f0fae00ec01689b7131204ba0f7c0e5104e1f643eb8b1f16022bbc14d81ee8347041407287cb0f92323c0d141058fae03940828273104e26ac1dc427381ca041441389ab001e057c3ec87d70f9a09ec51383470d1e0a2c0f58287200e0bac0e08e69056e2bec57f8a6d0f7e18641948273042a0a742058413078e05ec68e8cd70706131a139cafb02be1f643e6888f111a16945b684c7106609ca15bc0e5020a1f3413d8347050e0bac73481c102be0a2c0f58a270d1e209c4d587cb191e01643e482b7163a2c9c5388619008a0ca410c8c2d111e22342198935177a15947528671083234bc59042878f96323c0728827001e2e341d6806b098a0a1c0c984010aea17da15bc15f03d60d1c00787d90fae1efc22f856914e629d42f386191876455449f8945128e0b0c49a88f9112e131c2af8c6305ee0704796847904310a2e0728105104e26ac5dc427b81ca209c08289ab205906962b48a6a820b039441387d90fae041414d8aed15d22b945778aa108be057c54386190f960adc29f41058fae0ee40828fcf048e03940af87d9034a09ec28d904f057602cc1458a6d14ea298c22f861922a90a2e15d80eb051618643e388bf05fe15a40f58a88851715a457f41a5963a2a9c538815f064a18643be803715190416072882702be1f643eb87cb0a9210cc0d28b1f163a2ba4553829b14e22a340f581cb0d2e041479641a58fae1f640af80e50f96152c05b882705160a6c5778aed06e60694572428b8f96152c7a0800f01ca152405b827b104e0a2c827851b0fae0b8416d8a7685c31f64059815f05760b840758a6314ea072c30c847a85c3057c15d82e1121e1f1c2af861920d10b860af82bb0f9a2fdc45f82e105fa34ec1c383c706fe131a13dc0e5104e003c0af87d90fae1f2c5948b2b15d62aa414d80b314662a3c0f5827a851717942f3860f0c162bac0cd81990a1a3bca143c7cb1f9e1cec03240e581ca2ba43eb830301ca003c0af8aef050e0b2c3a7882f1332338484e867f0ce90a1e3eb8303001e2ee4155828a81cb1f5c26180e506421f9c1a3834b050e0ee4172874f08a90b963eb800f1772057c0f583030f9a41ac07482ab15f629c467d8aa7008a0aec65e83c705ca07044c482190b4e18fc44742e58fae1f343e486630cc2111c0168def0e850a1e26187d7050e2a4c5488a97040e2a6a143c0e509860d1c3eb8e2d0642057c3d3834b080a03ac14382db8ad22c02143c15f0576003c3e581eb05fe22e445d82b713322ca466d8b3881cb039441588cb0fe503963ec87d7012604541dc8bb90fae003c261882b0fe61a3c3ec82870126045483587cd0f961f2414580e505563db432b8b230bda328c2a6821f1b5a09b47a0838319f50a1e41587f30fae1b14143882b0fb21f5c0168093022a03941dc41ef8ad229da072c7f30d1e003c0af87c903d60a2c15589c716362c8c57d8a710bd61d3c194804505ca0b6c33881ef0f8632f41e383cf0792098426380e5094a309445e81c11082199410d8447053a3ffc20542db82be1f244a38943112e22fc4cd821904363cbc40a81c1053a131c1e382da85cb057c0f587c90cea308c4a383c70792225c26382190436070414e82db8cca102c2238ffe8557179c38f428b82be0a26074874f20b103a60f58813133222ec670867103de19d43e18289138e2bec5388329197a03a425283cf01ca0982144c1eb08be29b42ac9150850f1f645468093151215a408a8a62850710dc3d3427b856e1932139c0eb06520c020d2c45f0349012e025827a84e3012c8204037806e1b2201ec037007909a601b804b11ad0996025803707d5089e01b804b044d0046025801084c300dc0258458804b00dc02580248047012c01b8022828b012c0a2425f809600dc16d416b809605aa12ac04b10990936025871a8493012c1cb423d806e)) (q (ReplayFast.packedGroup 6 0x5ce3fa8018820b0abc60640d987ea309a01bcaef01b2041401b87f51a8e012426382d902ba0b145788af3056e355c097c94319c2266c09790aa81b300dc413843c806f2bbc0828ab9150e0c8c06c877d04ea2bb430c82f3072600da06ccab9150e0c8c57781eb0576041416c800f0fea351c76f8049197a131c1e3815d056e05cc016862f032a03741968077108a11142ec8fcf0cca08cc06c86f10ca204f20cac23b08962d9c44a417395e23b7c5798aef046e1bf48558bd31a0a160c4cb415d801e170c186852503de39ac7958138820b008457340f980424392011c43500450086010800f148621d2068c19101f2045a010c02101a208c476940d1804238f441382cb04623c1c08286c5032a163a010c00f02ba20ac7188021020a14c41548049098e010c0684021804216840598a808043008415b81050a6205cc4c581b70a2a14c443f83530a2d05ce0828021056e145474b89a304ae07744bf82a90a6233b483f8517057621fc43e887b0f8e26644998943117e05cc488837321b22f7c0ea8ce883bb14c408281b792fe436430c86c0804314c44bf802082bb06dc3be8ccf020a14c44bf802106e62bbc57682b70c3214542db815d0ffa2b944c5843b05b906de082853115e606dc021821b056d06de3bb8cce822b003c413821c820b003c2758105001e1fac4158874820b07740db800f0d1e1aec082856112621b5c5724105801e2a34574882b1c622afc08a810483bb08c443a41b78a62008435d8fcd036e3c1c76941b78a62008407bc62d0d76003c07b40d1856e16dc29881b701a2262c3fc870d20fd03462db8515120a22bc0ee907f01a2179c5388a8d157e072c65d40d181a224420cac2cd0a62010c15b85b70a2a1fd41f9898517ca237457485e7005e27840ca858b0b1a0f1c3a4863508fe046c377837f1a2a0f1210dc5b70a2a0fcc4c5890503ba2ba457685e701a22a1a106c00f06820f541068319062e0e7c05783bf031e08020eec02b004e15020dec11b1b89065631c821a82bb18641c98ab9150e0aec19181cb121a00f200cc301037a2074007815d021e00642fd85430742083200cc00f021e01fc0de851700320aec3404019903a150c007810f0e0e20742a182b7130e1be400c800f021e0a5403f8059032a07745588aa3155e2aac3538bb283bb01fc14a800f021e00640ca881d0a860adc4c386f900b20cc40ee8b05180a2c0a0eec1bd00b232040ee4331852a06f483f41dd976613720cacb0f15ce0cc4552415d8602077403d81bd12f641d203dc00f148606f440e800f00f619040ae82b700b2004c31c84c7032a2c545528b1315f21a8435382bd0c3608c449587b10c8e24cc5f2832b10310cc60098b1300b22c5441b8a8a832b057415b8013037a016428a833114ca29e453d83a7032a0af481a433182ba0adc28a8059002615bc5828aa316060af460241dda05a06f640e8059001e30dc3cd82cb0fde0c841a58333066206f415b89bb15722a1c5508ae90576072c28d85e7106e2bc44898019070e131c56f8d4b11562f945b6887d1032410c3aa875301de03b40ee41bd903a003c3f7834b186e01642e3803f0bb633247938d6b0e56065c0de860e8667207400787ef0696016461b83ab0e610cc640e800f0bfa1fba195cba310fa161c29d413382660dfa0f3c75503ce32f20eec1dd037d0c9621f86488637011c02b890286030c04835430f8c321f9467443058c4a341a180c00f0dae2bda17fc4a30de50a3e14787948283050420640418e96003c31686bb008104be37e894d13160f0a038c5250b9a42ec09888cd00e204ba139c27303422d647284051816e014217cc33105f10bee3e7854a85f31ab40e585fe85ef003c36b42f383960aec19182df130230a438b803c85df4254285850d0f5a0052175c063055e08cc44a8d30841b003c1a08c1b07aa08346e242e5801e290a170c3a302010b6e3a981be856f0adc4158aea859f30f406e42c58c5e00b43bd42b795d6003c7188a7315fa15a458d411188620b5207ac19101ea0442155c62d127619820ebc33d03ae378c175429b904e30ba09ac2cf02690a2e00782c704760cb206ac34901a90a26144848c83ef0b1419d407d80fa152a06ac0d503ee28fc06e41db86b614ac06e4087810e020c0ed4225844a085a0caca6d0d4e0652144c8f1037d09f63ed80dd03f601a213ac00f09d5092e57d86a3163d082e02f87a504c62dea0f9c7db0d0906ee4d29084828b033c3ea409181a6059a001c699028a18843a780910376334c001894d129633844ae8bec83771a644cc899b19c225845f641458c421d3c26b88131332265c670894b0cde136c6fc40918d321d3c048827d19a6000c4a7894b131a25743fc87830f11000e34c814504ea05d40dd8889035e23dc0df874f1bf20fe4001898b131a3384610896119661f843c582f9034e082c0f940038ff61fe40a7824b095615fc0aa8003091509f634c8997133630244a589610ff237e43c484ab008d024634c81450e9e23fc48180911152204c5f385c11b2a265c1058c0912960a8c3fd824b07f109d634c81450c421d3c40a8c7320122f344688999132e266c25584db19c230244a5896119661fec1fc878b0f12092c10584710f79024631088e5036205d42f79009012211920a2c6210e9e09d44cd88491b4209f40a2891c84eb) (q (ReplayFast.packedGroup 6 0x1bca01fc031015e281c61e80dd007e15147ff837d18b60b54607805a815f00c461e80dd001e153c3f6828c807f00c461e80dd001e019401f880d1faa026402dca1b0a9900fe01880650d8630f401987d10c7618d43178785015900c6019800f00620ddc1bc81811bca00fc06e8139015204b4632805b0efe0304057872b0bbe189417f40af8066016c31280ae81830a342a740af80b600cc0188379001e0ddc6f2803f01ba04e4054812d03021dfc196863518ca0db405786f31fb6019413582f1015902be25187510982153a02dc00f00620ddc01f832d0c6a185c6f28139043a0374632812d01520de41b683c7006601c42a2825d200e016c0578c0f051a0bac379883f0a9d02be71682dd0f4d016e2a2821d078e1d243b382830f4e38b440c851b056900fe007803106ee37941bc8f490c7a14941dd80610f0200fc2a2825d00b60c743b7802d1a29016e0078f49007e149401883bb06ee09740ac81530c7a37941bc8bad024e13a4306403f80620de40078f490a4a0ddc6f2863d030200cc3bf83048063003c01f805b1e9218f411d8cb7010a00c444a8e05058a427c68684bd200a00540bd860c806300fc02d8cb7010a08ec31e8031073e0fc47ff83ef165a132480286108063016c65b8a3700620f140a98b67007e021411d863d003e00cc31284a31a0e11dc18e8f94810b08ec03c814280b7003c087800f015e37941ba863b00b603741e380330602030437b86f50e921dfc37c831d010a05ec0c48c730b6615242208f9481830c0400780af1bca18ec02d80dd006200fc1e38427188a327c2d9847f043a035c55380c10bce267401740d788fe00dc4bf831515da2bcc574870d0a36179c3cb40af815e02d6007810e815f016c019800f01ba203431a8077006202b618080dd006e38b408a80b10442226a02dc00f015a016c1f883ed0fdd02b612e800f1bca18ec24e83750dee09d4277882b07cd016e0198071007e15141ec825d01ba00c400782d500ee20341c186170c6a08cc37686eb00b602d417b80fe80b708741e38cc70192019402d84ed1f9e003c41590bc80b7016c71684050e6a1e9a02dc50909f900c600782c71bca00c41cd9007196e02b42934031807e01fc00783c7006600c43e780dd051632dc1c38de3074a035c3a490050efe05ec40a89971812016c0a18e05097a183202dcc43060100c600782c71bca00cc7a48d6d1a4e149c05a818500b61dfc057823306d600c2057cd210de63f6c6f1405b8dda34846f184c1097e153a01fc033001e14944588f4900b60fa401f82911a42378c24c8d3280b7149412e8f59093e172c7f085b11ffe08cc13a83830fa2265201fc00f0a4a3d2402d83010066170c2d784a100ee20340588635006e04547164033815e00cc01f85c30db100fe01980af059a00fc06f833d06820d0c08482ed0226218c7f0905a822700cc01f82cd015e003c29287d501be0d041a1833d02120bb44ec831f037204e4214854c8213037c19e8033068602bc45883df002a04247a089488213170c4c840df815e00cc166800f0a4a1f54007824f061903561e28194816303743ef40338032087411880b100662bb405782310fea25fc00786bb0c5a3c4c7648fb504fa1a2428381fd03f60c1c739844501aa152c2d9806315e503567a080df198e035433040df9b66094c1c040d59312044c1c0406395e22ba42f38da4806708c401b80df154202bc00784eb04620c0c10e833d01aa315c019810900c63f3c1688a3f0d2204d40f085e7204104d609a8b2280c70b3403181d6826b02bc06a833d059a003c1968135163e2c840da8359207603ea084c0af059a003c016828b065a07740b240df84622bb4058c231043a04244138af306123874057870d0c8208c41668ae90bce02c43e780dd03f6037c55081db148e0f8c19d40df83f62a1c32080af05b2037c57885811f92086a084c641015e08c43fa821d001e1fbc61787eb06422a843478a87006e072c4bf8af315d21c342f38811070e02c406e80df15e216042258cb71a2a0eea06fc48717f102c638682cd226e34f457883111f4902be007804302fe0c640b9830100420b345738341009a306c0588ef90c7602bc1068801105200b48a440af801e010c0bf831902e60c040108ae70682306c0588ef9059a18ec3ea842d085e34dc1ea80af02123fe40498e4f0dde345406f862a8163003c0b9830100422b9c1a08c1b009a0f54021817f06320b344ec818f070a080469e81090162040c7a88179105610420bfc04302e60c04010881b043a003c1998297154a05fc5074297808608740b983010042206c1998b0b16262a2c1988b151382266449b8ce11d960a5c5078fcd0b450cc60b9830100420cc2199c0211616207c198c8271c7a438a18cc52f1e950b7615d8e6c85a7131c57040e58912120c07242c58c7a3c2215bc2c100190aa60e58276852b05dc207418388960efc0c181570035029e19f82cd014d09d614c818909f60052047c2bb1751019e11c8233011e005424989dd00cd09761eb8c6c84af1c540aa40af97fe311c0578b6a846f066c0498d0a843b0adc5988fb11635086e16990b483df1db438041dd8dea1bc432884f51be901f606e807c83ab032407a405b84ba173402d82d510b106de34f8cfc80e32aec0db8bca80b71734038880300b506de00786d71571) (ReplayFast.packedGroup 6 0xdc555801b0eed00de00c8fcd004100660168021003220ac010401980322a9c019c2f72099006600d84c70032001c45c82bd0042003c71882310fde01c419083c919362ee2016cafb0042006c263800f003208c441586d7148601c43f78a6d1abe2a8c1e48321000e39ba010c01900422b9c00d84c7001e00b44bf88270fd61fbc190803305360d2456f8037117626646fe85e50136339201bc01b098e01c41618c9b1a763b045744033805a00644bf8037154100b600d84c715d22b9422782e10349006e021804105b2006c02c8055001e00b400c8041006e301c3478033003601c410e803b163e2a4c28d803f1ab60ce40d98b34807f00b401d8417001e00640208037180e010c00d803300e21afc31c803e80770874007802d0032010401b8059180e1a3c00d803300e200ec288851b16422a348b8830f1a822c7435f812f164500ee007802d0032010401b8c070d1e00cc03882bb003600ec6ad887b128616746a08e7880770874007802d0032010401b8c070d1e010c01980710576006c35f8639177200ec60085e70c422c8202cc04301f20062021c041003200b417b8036808300cc00c802100822a845738101205a010600c8021005a006c0198071001e0bdc1728aa7155e2ab45528c070d1e2a040f585c10bca179c10e89491e822fea01fcbb907720c0c074403184962a32016c033001e00b401f80310df2010435d8723088a18b41558507010e07fa020c03100360ce400c4031808218b4018404180820874019801b005a25fc007810f003200fc01886bb1f9a3c4c1a682cb0a0e018c1478e730b66111416a80b1010e0aac1298cea8063010400d802d12fe18e400c803f006601c4021868f04060164018805b0b422a0202cc00f00861a3c36b805880b702cc018c96d043a0aec02d881313c2022c76a8b21151a2c8c0188eca80b70aec2988999132e24dc4578c0918fe1fe42d98f9f19de097c2198a951e9a154202cc041003600b44bf8639003200fc298882f154226ec5788aed04be265a021c0410066006c4bf8639007e003c3f88c07069a20bc1658999126e2a84543869315e10106016897f001e043c00d85250b860c340ae874b033a09ec39e85f30c6e109402e8518807f00b400d807f058e0c04020803f0aae0872020c6f9067218b435d81a8807f00b40078a4300fe25fc00d863906020b641aa803f0cf2265c6048d050b7216ec020862d0d763c4c0d482e90cc6111c3a187fb048e26ec124404186aa006c16c807f060225fc0078a430c7200fc33c89971812266c4b08d050b7216ec5788aed197e2a1c4dd8af30d2a3d94124403f8bce003c5218ae8805b00b40108018805b00b45734031865624ca016c00f14862be4019807100861c1c545801b16262a9415d80f7161e186c357883703662c5419a80590601006e00c802100362b9c00c802105ee439200dc031005a03741df85250896055c00d8177010a060c007810f0c1a183c415803f1bc6132425e8e04807f0efc225815701a900b601680310066003c7a48061007e0b5403b880d015218d4375837d0082043c7e7839d0d8602b2020c00f1e92018401f805b101900fe0308031001e379431d837b007e1bd42138041140e3cfa020c061001e37941bd863b007e1bd421382c7013e153201fc061001e37941b8837b005a1d2401886f9007e281c267872b00ca099c020807d129220ac14a813c80fb0c042d9894919ca3412020c03100c2003c6f2837b007e281c163802d0e9202dc774854705ee0c34050403f8a92003c6f282c7088a00fc3958c0f0a9602dc77486d7060200b43a48ae9008222c482a80150ee2166a01fc06106f600c401f4061801e00b4018808100c21b9c1c0826d00f215242208eb680c3003c018802d0102379403080af0a9a110403e8064815f003c018802d010201846f282c7013f02dc774800f1bca00b43a4809f0dae02865748041843a179c608800f0dae006416382b9006601c4550803700822a1c57683231a5901860078031005a02046f282c700660184646816102c6034c0ad83810472028400a80af05661854415902c815f003c0be8c070229028627d84ef0c19020616a8cf3101901f63e882d5084e44d201fc05f140e0202016c03f00fa0b543e88031187a08cc06e802d0dde2d7424b8a14805b01f416a802d084a00c461e80dd01821522016c03f047200b400a86e9015e01f41bd836f05aa0b1c3e8823300663934218844100ca02d41898fcf022a0634048402d805a00fc0188c3d04660282016c00f021e00fc37480af00fa0b5416380330602035c50d811108ce00b42cd40d78fa230e40698114815f00fc03e82d5058e00c461e823301ba15140078fcf180e20ac36b85490a963ba450d8b5d0f5226ba03ec00f006230f406e8de5065a3194057837f018201f42a48e8b016a2d9c06b882b204d035e00783fd08061fba060c03f04663f3a057c03f04663f3c0078031187a0cb46f2805b81520bea01fc031187a003c01f805b0fa2334416a405b9bca04e41c2403f806230f4007803f00b63794054838480b7016c0188c3d01ba1f4416a84ff0ded016e01f821d0062003c2d98a070a8e016c03280af04da1cac1be838106021f441638f410dee1b5c06b8aa0815f30f462d86f11bc63fec7ff87d10c7602a44f5403f815e00fc02dc4cf0982)))) (q (q (ReplayFast.packedGroup 6 0x9860978179027304e409b876884b718b489b42539f3202020fbcc7b0c9506760fb80b082cb05940ce424f8d5e0182007c00f10e20102035c19b00d5092e1ea819b08d6106c03582af0d1637da07dc13b02ed007e00f82d507aa1f6c0fd8317063e0cfc07d4249a0ce1f4c72e4139826208dc61f8138846f04cc31d86ee84632504177415b846644d412e815b06d1089609d825c83bf371c40981df1029088e66e8e05002a04b40ab817683cf04ec02f8e0503cd088603a85f08043292c31a82c50dde04ec099812f04ba00547ff8020843b1d5416d42018c6a1dbc100421b8a021d4c68984d4817720f40d8804b017602f2106c7550545080e2f3851b0d9a018c03887f91a0a26a43cb89850e921d543a9861d08fe2f944ff8d77094e0a22063c131196e059c09680c7026605e201cc5e70a36117c01c420182761bba0f3c1ef025a06ee09d819d82a605da0c2c39d073e328a085c69d0d320212046c08d030a060c031897b0101036609c8172819b1db407b80150a160ac43dc40c39a9a0b4a057c11f00b5029630287b6811b0204061805b03ce3f3c157808d0216030c02d81e70bae02bc030808d0bb217540dd805900fe018c3848fcf055e091c09e882d107a1be41e383d507ba0b4c06c8dcd014a001c1c682bd00821a3c49f80cd0c420674042866f1efa1d6443f85eb0a4609820f3c1e7105a3ab405841ef8282050c03240d98a1620b437c876b01b21ed435c80ae81ff03fc05841e7812607bc04683db03cd07be030882d011a1be402e856100b607bc00a850b09f605447e781fd9ba202c20f7c0b1067e03420f3c2ad0217042c05841dd905a142c27a8cb10489076e15682930f75075e41681571efd06e628581530c2105a609b815706fe1f4c0b9413f880e0052090c05b0187030c03040a5830620b419c807f107a1be43a4800f0d7217843db87b502d20abc28680a500ca04fc0af411f8ac20182066c8c91332033207ac51300b903361b183610242047c3688223017a20642f481b0811b018404680c580b6030e2b0805c811b02040dc808d030625ec031408d8df206e40468d1900fe0104310806100ee031402a80c301fe199432f8059010a070434782bb00ba117c1d48bbf024e3a12062c05d015b15a4030408d83721be4046844701ea0104222882d00c201dc03f800f018a021435181eb1a82251c4a188bf1336033432781d703ba019413781db0a8e02b402c80b505762e141e3840f0816066c03d41db905a076c0c9819b00aa0ca479782d304560bbc00a879f0aea182a0eec1990bb2076e207860f078e2fd20ebc82d055e1ecc7e7896318a5033622384450cc21f3c31981d7055e3f3c066806483af20b43db866d05320a4c207826f215d031632a865b038201042238445105a01dc03f80850d4607ac6a08947112e03143db866d0532103c20581990336327403d40c5853a0abc10a80650642031405a40f5888a20b431686b91d1a17840c981d70bb23f3c2a38c9d055e16f4049841301ea01ea0ebc5e10326020c416860f0c2a3aec3d18e490bba1a1a046c1b900ee1be40eb8447011a018c5c680591ffe0b4c0038997105a01fc093813d0a96221c746804107f617945c98ead0a163d046a980d483af111c0468063171a01647ff82d3000e265c03b8ded0bce01720dcc6f9015e27140c241b58c62111432f415d824e44da0acc15d02b106be23f817682b3056403241ab92663a6c03041a99012201c0ac8b9a834b0cbc02a419d90323dbc4cb8521118e0d8c1128360832b05dc8098178831f146c02e418d80b2022e045808483131ac40d5418580fe01c437d803e830701fc37e8070830316dc28a8c0911fa3b1a0bfcc3303dd05f63c584b30f21043e09e8548817f02fc1534001857e0002086c3d5021d000e37e800280bf017c086417b8afa17da0bcc5af043905de2d4821c82e716ac10e413982720872095c12b0439059624d821c82c7172c10e41618b9e08720aec5d30439056e2cf821c826304c410e4137826e08720acc5d10439055e2fa821c82a717cc10e41438b9208720a0c5c5043904f62e1821c8277127c10e413589220872099c4a1043904be24c821c825b31a410e41278a4a0872008c20705e500060008010822b18b4283408f864e023a089c3cf03cd044600f82aa821f0cfc12d41098c6a321a080c4f900c5029e1ee80a681ff0d1411b40698f9601a207cc2cd07c103de3ed8f7480a718d402940678476019a078c713008103a66b7806281bf2d5c03b40d7806a021206ac5ad0439030634c8670801f003c79040b5801e04ea025c00f009502ce0078f4e8163003c07840af801e1132056c00f19ed02a60078e1e8143003c879409f801e449a04dc00f2131022e0078f8880db003c0364087801e3912042c00f153102060078af480ff003c5a4407d801e0d3a03dc00f06a101de0078aca80e3003c5a64063801e2d42030c00f160d01760078b2480b7003c58b4059801e2aca02ac00f14f9010e00787dc8083003c5a1403f801e2cea01dc00f0d8d00de25d8682805b356c329897712961b7454a8b3714aa2aba010c2d50265006e0d789588033116c007c02105ca00644bf801b139a0084007802d06420c2a019c141082100b600d802d0eee2a02016c021003600dc03d80370036131c1808a17154e00b40198020806f) (q (ReplayFast.packedGroup 6 0x7a40f289351812252c5f28fe303921fec5d2881506ae089a002c01300162d1430c8a9b156a3fa4329810112ee25f44ba89351852250c5f289071e02157404e8021169e00146ac8bcd18322f9c0ba82688043004c55a8a9b168a1c1479684b70d9a1df401089e302d6004c3e28b450c32157454d89e3164e36c45848f690045008600989e300423a8c126409d80262d1430c855d1e0243245f3881519d205d4164826880430e2c1c4400b8026053c141809d024e002c3be8f8f0a6204f40748635004204cc0b2817702f2055c63880150dde1bdc68a82391e510086009863519221f844bb8c09176a1df40248021139e2b6414482d518e200ac37c8d010ff62bb411a84a702750086009863519221f844bb8c09176a24d43be80490e1a25e44a980a30ff608d425384b1182a2174542874900420b5409dc9ff0e8e04ec12e8dee81d3004c64887e112ee30245da89350efa0a0c29890a32172086463f8395046a09c425a885d19de3b62070c1df0f2102760a7800b0efa32047c78283013a1a32061c7110b72340204ec7e112ee30245da8659126a1b4c298870d12f201144a985b904be02f42b38a8d008f23bc3f08977126a254c4ba8be512fa210447e81cb14aa09dc21a87c10f8608440ac81b0808b1a943f0897718122ed432c897d12c224d4369870d12f2254c2dc818702aa05b4453890111c2011c6c08d1f0f26072c106402b84020382005c02b15da00ac579802b00163e3c1418531013a01140a480a38fc234044bb89351812254c23787fb150e305411a4045850604f409385310df20ce438b87150c6a1d9402282371ba6028c6af814917420b5c0678027038d028e3ed8144813b004c57b40458eca080411b8a4b058a0a2c06c402b8506002c7c7802b1672004c5488b3d024e04f44168aff029239ec051897715b2302402287fb070e15cc53a819b1d5a06e4203828a808b1be401083388057002c7c7802b00260a0c005813d024e3e3c2988c81169e276c4e68a970fc2072c4bb8935181230a412f846f182a2d1c01086f90ff205340e340218042292c638815701f500ae141813d0a6205243f08977126a3024614802b029e001c23780450ff21fec11a8c150069011614181270df20ce431a87650dde00847bd8a850186153c6af826a8017002c346400184a225dc49a8c09182a11bc32c81ad10f205b447e8c290146072c21a804504de000417c82df03e2023e3fb816e80173e3c141808f01d205243348531006a34042dd87e112ee24d44a985b9181211bc0b688e1030e229c44580bd02aa25d45b68be512fa210447e8c290396295400582770f8208442968c59037e02742f4870f17cd03a6009808f1f1e03a454d870502021f840fb87c30c36187c30e897708660be440781a1002602dc07487e112ea2f944bb88c7153606740a541a1802610e4584419d8506091c1e0414b8026052c4f18187017a227c46981c3073202741648367102a09fc114408f9f1e19a4141853102921f840ce897712fa25d449a8c2910822f945b6802b029e023c01a87170fc225dc60486590e2a061c45382a502da238444581550e0625d45b68be512fa210461489350396002c10a89a70a5a078c3fb81bf03e217a4104419d85ea3e3c33482830a621f844bb897d12ea24d46048c2910822f94015814f0cb21c5c38a818702da222c45388e1006a002e0e58277054a08540fa800b0002187c7088324829f004c7c9414d829a053c173401b89c6006a043c199010d0656416833f033635440dc80d10029063e156801482fb06fc10e84d91a3d056617c848d013a17ac2c9407580ea36840be41238726073440840f5882a210c604846f1816001c47e85e70cb200bc05e8265040a070c20e8f68819f0e545d0814d0245032e0988c0f0271023e04782a91505030e100823708d2033c650812d1a79021e1cf81a0806704dc0eb886303dd004e129897b002600cc12983b1104a3baa019c0330196004a019c8210027094c41280130bae3ccc019808500b200fc04382d3057a06a40388195031e20da019c013035200ca009c2530026030c019803f00b6016464080b3006601c4042807f1d9624cc5d1808d03f22eac10f80f5010a3b2c4998837036641e415c8077033a0b4a061c2530026317401f80b302b2016c02c8515010a030c0e59079035506a65d8825282b3094c41181a90e6e2edc0ac8c8483430974207415b8c5e056c09d805e833b094c1ea8cc481f703ec0b98137002900ce1368253002631741168253104a175c0ca819d03360cfc756861509da0f740bd8083006506760ce8253104a175c799819504e632040d082490e9a2142139c6e301ad09261398be70866179c4d0419d84a60ec40ce422d84a6004c11640cb84a6209426583450336032a116cc5d1902094c41285d7032a3ccc04a822d1332308483b87e10762092470b422d845a179c590828d15a906be669853b0bca06ba146cea90e9a2ada136c97b04a5065612988250bae3ccc4768127035225ec775826d16d22e6c0ca8c40805700ac01380291ca626c2144c13702ae05ca044c089018105f60be82888517055c00a428986361e4200dc01b0ec50a0e62e812084f72c4c58a89c11615036609680d884eb0b3481d831e84df0afc15b4217857a07c410b889d116e05b2135c0b705f1099e004841d0409) (ReplayFast.packedGroup 6 0x317401ec485024e04f4037854b1d1a0f94069880a805f001c1ff402382b607ba010c02102423174010c02101023e64010c13d001a049c416803d00420b4c01a80590082018402e800708be24fc04286a317d6008c03f4021829e003401e8f8f006200bc010403d812620b409e8127051200f400a82ad04ba01140218f2b07ca01ec0c2840a808b20b401e813d024e0a2400a82ad010e06541ea82cd105a1cfc022850d088e076c2fc854e808b3ffc032822b01f100f609e81270a16054c65881770e7e04d40ee40318fc200c407885670b7d00be416813d024e008e38e81bb01623ab4735854b02ae3fbc064402192ee25f4003894315b62b4456a8f39036e2b7200bc15f1d3202f2006c00d0002018c01f400d8002003404040139f9e066c0358fff00ca2fcc81b809080230f540cd806b067e114a006c00100b200fc01a883d050614c402e800d011a01fc091825f12ba265c008807103f2270466984d50f16049c09e85ef1b4206c445180bf1d9624cc5d181ae80230a0c298800100b220f401f803500fe097c4cb808d024602cc00885e70a3600bc4f082850eb601b404281cb17f220447768933072a0afc16088dd01ca0812008c77d050614c40008059107a00fc01a807f04be265c447808d024602cc00882d3010a072c5fc8811126624e41c38ba3131a352411a84ab0db61b843ae875b043e004c03b81b31aee147428f823d133e012a009c3d519f1004602c8035071a00f2006c00100ba016401f8035107a0a0c298800d00e2011c38686350246004400d851b010a072c4088395002e01dc15d81130366004c30f861d0b72055405e805700420844471899901da24dc45788bb1b020b8c17e821b07a202ea00bc035007e01c43868085039620441c383550c6a20f41ea82cd1b8a0df408d82330206019c5278055002e129c0228065025231c200bc70d10220e5428d812302aa02f40b680231dda084407380b9002e0b8a011c51b0bce1c343e1826f0c8e24cc49a8be5120e23744ae84d5005e0a140be82671ed100864f08d770439006e31a8127027a0a240dd8c71002a09742ca80528023000404d800d8d9a000402e8059007e00d4141877d001a19a431a87650022179c011806d05a602647e78085012601840108077003616e421c8b5e8037146c0d982bb006a072c4088395024620f405e821101da006c49988ab1d6a0144171401b8a36179c5f2890713c20a146bb801b0abd01b602c8035071a224c036808480471d9431a882d007e00d441e86f9010a024c01182d31496026416286ef05de3f3c5ba802103fe1a1c3d981fc804320b405040118002016401f803505060084169838d002200f640881cb010900463b28635007e00d437c86f1010a087c4f8806d11562314755400d8d9a000402e8059007e00d414180410c32004400682d30042179c28d803d0b721fe43cb898b095242da01ec00100ba0a0c01f80590d9a0104008800d05a6008428d80350246186441e8085039631d40d9881112660e545f28bbd120e21f40b6802f131e3c04137826908c23da2010c13d0041003601a81230c3220f415e8007071a3c7449f89971022262c4c284631e02071449b887f118a191428e851f00c210e4006889d023a459a008c001007e010430c877d0d9a017402c803505061c5c38a809f0bce146c04e8011010a072c05188a1121a00f406d88fb00ee0e1c0de858c81470aec0514011806a01043fb80850022028e03b882d0126028612580b0813b146c2f3861900b200d441e82d3013a0af472b85bb1cda1d7c0e8409f800200d401f87150e2e186402c82830a6204f401082d3057a001c49f899708c63c0404281cb13e201b45a988ab102e027c43e855b0ce5027e01a805905a60e3415e883d038e36ac0a388ab118a21f46ae80a10a3a147c0d383cd0095008e0e5800716a601b444789970b76205c40a8c1f004617ac13c81be813b016401a883d05a6027c15e8b53131626140e2887f118a148410b40538472014c099880c80c7093c04240138026080a023c0130151011600989fe806b004c03140238e2e095a002c13d004603ec099812f04720012011c127027a05da000c0010d19008609380cb004208940bc40218042032c7ff836906fe08cc16a8065026605840bc402182c61c84130400585aa107a000c013050614c40058fe9000a00843668f8f0ca625dc49a8c09185231ac0008035040e2a5c4ba890717ca25f44a187a70c32157449a8c6b0046049c09e81cb0af100d62378b4115261c344bc81cb182a05340e380bd0da6011c02240018016194c4bb8fe9126a31ac4ba890717ca25f44a1828300022bbc30c855d150e24d40e58f2d08662ba40118127021d00b641687690f6a1edc285818e800300d432989771fd225f4420897517ca24d463580f1181618644a1855d105a1df40038c090d9a14c40e58c750df200b41098ad500762bec21a8001027a0272000c1cb08de196405e815511de2294246800104b100b64bb893503963cb42198c750df220b47f48c6b12ea241c5f2897d1286001c0118127027a00ec016809d851204e43b481730f6e054c0c7402d97b22b42011c6190a36243416080f48043001400582830a62008419c8d5b1fd2194c52a8977135a097c54a40218672002c7f48aad155e2a047b587e117c62f9c016897712ea))) (q (ReplayFast.packedGroup 6 0xf54001803704b631c433e80dd047609d2005c00d0026024c000801f0c5a001c3a481f90006002c5e88fcf0162003c1628cb7127a40dc5f9400f81ba0f92002c00100ba02bc000808500260034003801503f2007c03f862d00e2016441e80350a62049c09e800500c201dc15d800f0bca05cc0bb8131071e006c7a0854f088e11147ff806505aa036411781d319aa0df40f081a28037066c306400f8d6a334c6d28243132e266c1508c0912c2003c6d44015801a004c00f801b003a3ffc00a81e7005609740118168802b00747ff8729127a07bc0cc813102ce031c00a401f8002007a009c0010026048200ec1410c5e1c9c09781e70445005665b8ca9003a02ac840801480270004003804700ba007c00980ad00a9004e003800100e20104085808500ba004c0308cdb133233843a7845f007219d407181e103d6139403b401f800e026a005c39f1ffe2cb449e844713f5000e1ea82cf04b500060a78f8f1bf602c4000800b0c5a001c010800313622ac45538a810a36179c4fb86b317ce25dc4ba8c21041e1d2477d8be5153e2e1c0c08aa5003e03741f28a9d0b6603aa008c19b0fb60cfc086804d030a07ec06e40038042004401280070312000a012c007009200840cd80010fb60cfc00f80f312ee25d46048be5004a0b3460d810d1a6e0e1c7ff89a30ff609ec37c8108804b001c02483fe803f0cfc0cd80010016001c04980d107fe043400f80dd030900867c7802118ba001c0c487e112ee30a406f80930092066c000800b0c5a049c09e854b0a920f9405b80d3088e316403281c107fe0a245f48e67125e054c1fb4021800e012400083ff067e1f6c0cd8c1b014e04340268fff03f6050477c812d02c9003e37f82348007037c15d87e1019e25dc4ba8c0918522f945b68bb5001e371c2968002800b18b40ae40038da6030c04b4001829e3e3c6fd8f8f01e200b41aa80010c8200440018004801f009c0148c7680072d6c4bb8c090cb21a640618bb512ea2f944be89431082258447e8c2900061d3c5e68cdb0da6204c0ba89c702aa02f40c3816d11aa06fc43988ef110a371c14381ed050200840f880c1039e1f0c31182df05c61234047400580222d6c4ba8be512ee30a401683550002001c001874f179a204c1e385e5005e0bd415d8bd7000a0904012800f1615001609380051f5500be1aa8033048222b44ba8be50e9e204c0ba897d128625dc6048699005e33b40678b0b0f860b044c78d71011100be4ba8be50e9e204c0ba897718122ed44be894312c200bc018815516161c444c7828704d100be3a7881302ea235401783d30502459403a4033802602c2007cbcd0d321d3c5f3817516b625dc6048bb512ea2f944be894312c230a40838ced00660aec1e78bd710c205c40074033936a00bc018cbb5020e33b40aa402f82ea2354492822107a500b67c7801101e22d6c017897680431a643a78bcd17ce17ac1e98a3b03d201d41c884730ce9003e34c874f1b8e003a00ac28903760052009c19b024e04f40c283e5021a010c7954011800e0252007c15504aa0382003c013000e00840c640078026035c00386e3034a0162003c013016a001c416832103360a0c6a8806b0126046406880d30eda0054032850b055e054430a80790e89001e058802100b2004c045802100ba004c19080b5000e024c057882d0336354403580d102320054069850b12821cfc1224007833620b4010805d00b200d400980b506420a0c01f801105a6001c49f8061012600ec00780d1023200b40698c0e80433e3c6fd8013850600cc010800d0026024c03e80b1007a0644018403d890a1ae4316876d1cce065c39f8b7b00ca16f4131820b01ba02941f24033801a004c01080b10d7209f43ed862d00de06d474681111df203340648191202100860068013004202c40c980330063020c35c809300621774034811500de013c0da85bd03a900c635c862d16f61b2c01840338d7200da010c00d0026008401980b0806f18b43ed827d172a1f540398e7480671db441686b900661f2c027806f0cd500ce3b686b90c5a1a0c01984f702f500ce0cd882d17061aac018850b02fe4372018c6b90c5a3a3401987aa802700f4040803d00ba02bc018800d016200dc0498012807b3e64018803d18ba024c0588013832620b4008806b020a004a01ecc5d006200340588037905a00440cd806b01263ffc00984070e660abc1188014806300dc7c783ff029e001c4bb8030806f0b4c040802100b2018401a8007121222e415e804100ba179c28d845f0abe02c4071819b010a024c08b833f1cbe01da019c5d916f500860068021008a00dc0198080806f01140308037027a031201bc045006e075c0404037808a0b4c00680210d7200dc0a1873f0bc2020201bc0210eda011401a8059000e22e400686b90c5a00f402a804b00ee03dc01b801480972ddc02e4037806a016400388b9001a1ae4316850b02a601745bb80770fb607cc01b868303f60354233812b041607645bd403d808a0184010800d007a0312019c0530096064c0ab83d9026e00cc0c582d5059a03f2025c82d0d721db4025819900a1014e41686b90c5a066c0258053028204140f74053826e055c1448c4b01aa1f2c33b8036809720b435c876d0096014639f87b50f6e143411f404b905a050c1cf81b9027d0116010800d0162) (q (ReplayFast.packedGroup 3 0x3e64000c0b10506001c00180b500261f6c19080010336026c08680a7009a306c7ff81fb1df2110424780dd0c6e2742001c00100ba000c02d8001023d000e002800100ba179c042801f001a004c003807100b220f401a80610d6a002c4f08999132e22ec6048bb50cb2000c0c1807f0436365400b829f036202c40088077057603bc1e882fc8007000401a805900ba27844cb8c090cb2001c0388bb511fa266448580610bce146c1aa86690d9a000c03b82bb003221fc02a80091a0a162c37c847f00be38147e7800e8013146c320883d006a16cc2dc800f017a067c43988650012115c211855f0b2603bc09240038fb6) (ReplayFast.packedGroup 0 0xc040800300020482001cf9918ba000607f80010102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441914 : (runProg 6 (evenMask 217) (s2441914,get4 s2441914 0) p2441914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h63 h64 h84 h100 h107 h112 h122 h125 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441914 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3198,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z947 u84 84),Z3957,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1627,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),(R Z4032 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1857,Z2630⟩,⟨⟨(R Z526 u107 107),Z3690,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R Z1347 u59 59),(R Z4107 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2017,Z2757⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2280,Z2862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3304 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z3975,Z1013,Z1013⟩,(R u1 Z1656 1),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z379 1),Z3534,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1176,(R Z4050 u32 32),Z1176,Z1176⟩,Z1895,Z2656⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨Z1375,(R Z4127 u107 107),Z1375,Z1375⟩,(R u57 Z2081 57),Z2782⟩,⟨⟨(R u1 Z795 1),Z3896,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2313,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1054 u69 69),Z3993,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2541⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,⟨(R u57 Z1226 57),Z4068,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1408,Z4154,Z1408,Z1408⟩,(R Z2142 u58 58),Z2802⟩,⟨⟨Z845,(R Z3916 u100 100),Z845,Z845⟩,Z1531,(R Z2351 u48 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R Z2589 u122 122)⟩,⟨⟨Z473,Z3635,Z473,Z473⟩,⟨(R Z1292 u58 58),Z4087,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R u44 Z2225 44),(R u63 Z2824 63)⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,Z1572,Z2374,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3206 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z3961,Z953,Z953⟩,Z1634,(R u112 Z2477 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3501,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),(R (R Z4036 u84 84) u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2644⟩,⟨⟨(R u44 Z542 44),Z3718,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1355,(R Z4111 u100 100),Z1355,Z1355⟩,Z2040,Z2761⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2289,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3308,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),(R Z3981 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3551,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1191,Z4054,Z1191,Z1191⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,⟨Z1383,Z4133,Z1383,Z1383⟩,(R u121 Z2100 121),Z2786⟩,⟨⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1516,(R Z2323 u125 125),Z2898⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3351,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u100 100),(R Z2565 u58 58)⟩,⟨⟨Z451,Z3593,Z451,Z451⟩,⟨(R u121 Z1251 121),Z4073,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1947 70),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u6 Z644 6),Z3801,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1417,Z4159,Z1417,Z1417⟩,(R (R Z2164 u108 108) u122 122),Z2806⟩,⟨⟨Z858,(R Z3920 u107 107),Z858,Z858⟩,(R u63 Z1547 63),(R u112 Z2359 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3413,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1794 u100 100) u107 107),Z2594⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,⟨Z1309,(R (R Z4092 u32 32) u107 107),Z1309,Z1309⟩,(R u71 Z1988 71),Z2736⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,Z1455,(R u44 Z2232 44),Z2836⟩,⟨⟨Z905,Z3943,Z905,Z905⟩,(R Z1585 u127 127),(R u63 Z2396 63),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3231 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,Z3967,Z966,Z966⟩,Z1638,(R u112 Z2485 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3510,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4041 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2648⟩,⟨⟨(R Z575 u108 108),Z3725,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1367,Z4117,Z1367,Z1367⟩,Z2064,Z2767⟩,⟨⟨(R u112 Z772 112),Z3879,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1491,(R Z2301 u61 61),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z3985,Z1037,Z1037⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z409 65),Z3568,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1210 u84 84),Z4059,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨Z616,Z3771,Z616,Z616⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,Z2117,Z2791⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1520,(R Z2328 u125 125),Z2903⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u100 100),Z2571⟩,⟨⟨Z459,Z3602,Z459,Z459⟩,⟨(R u121 Z1258 121),(R Z4078 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1952,Z2704⟩,⟨⟨Z656,Z3816,Z656,Z656⟩,⟨(R Z1425 u84 84),Z4165,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R (R Z2169 u108 108) u122 122),Z2813⟩,⟨⟨Z876,Z3926,Z876,Z876⟩,(R u63 Z1553 63),Z2363,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3425,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,(R Z4022 u107 107),Z1110,Z1110⟩,(R u44 Z1804 44),(R Z2616 u59 59)⟩,⟨⟨Z495,Z3663,Z495,Z495⟩,⟨(R Z1320 u122 122),(R Z4097 u32 32),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3841,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R u44 Z2239 44),Z2845⟩,⟨⟨Z916,Z3948,Z916,Z916⟩,Z1617,(R Z2404 u48 48),(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z3971,Z975,Z975⟩,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),(R Z4045 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2652⟩,⟨⟨(R Z579 u108 108),Z3735,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1371,Z4121,Z1371,Z1371⟩,(R u57 Z2074 57),Z2776⟩,⟨⟨(R u112 Z781 112),Z3883,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1505 u32 32),Z2306,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,(R Z3989 u32 32),Z1045,Z1045⟩,Z1705,(R u121 Z2529 121)⟩,⟨⟨Z424,Z3574,Z424,Z424⟩,⟨Z1216,(R Z4064 u32 32),Z1216,Z1216⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,⟨Z1402,Z4149,Z1402,Z1402⟩,Z2126,Z2796⟩,⟨⟨(R u65 Z834 65),Z3912,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,Z2337,Z2908⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1079,Z4008,Z1079,Z1079⟩,Z1749,Z2580⟩,⟨⟨Z468,Z3611,Z468,Z468⟩,⟨Z1269,Z4083,Z1269,Z1269⟩,(R u7 Z1968 7),Z2719⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,(R u44 Z2179 44),Z2819⟩,⟨⟨(R Z892 u84 84),Z3930,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1563,(R u112 Z2368 112),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),Z4027,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u44 Z1814 44),Z2625⟩,⟨⟨Z506,Z3675,Z506,Z506⟩,⟨Z1327,(R Z4102 u100 100),Z1327,Z1327⟩,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R (R u44 Z2248 44) u48 48),(R Z2857 u127 127)⟩,⟨⟨Z937,(R Z3953 u32 32),Z937,Z937⟩,Z1621,(R u112 Z2463 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3199,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z948 u84 84),Z3958,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1629,(R u112 Z2471 112)⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),(R Z4033 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2641⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨(R Z1348 u59 59),(R Z4108 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2023,Z2758⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2281,Z2863⟩⟩,⟨⟨⟨Z35,Z3305,Z35,Z35⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,(R u1 Z1659 1),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1184 u32 32),(R Z4051 u100 100),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,⟨Z1377,(R Z4128 u107 107),Z1377,Z1377⟩,(R u57 Z2083 57),Z2783⟩,⟨⟨(R u1 Z798 1),Z3897,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2315,Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,Z2548⟩,⟨⟨Z440,Z3585,Z440,Z440⟩,⟨(R u57 Z1229 57),Z4070,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1941 70),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,Z2148,Z2803⟩,⟨⟨Z847,Z3917,Z847,Z847⟩,Z1532,(R u112 Z2356 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3408,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),(R Z4015 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R Z1293 u58 58),Z4088,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R u44 Z2226 44),Z2829⟩,⟨⟨Z900,Z3935,Z900,Z900⟩,(R Z1582 u127 127),Z2380,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3207 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z3962,Z956,Z956⟩,Z1635,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z315,Z3505,Z315,Z315⟩,⟨(R u71 Z1144 71),(R Z4037 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2645⟩,⟨⟨(R u44 Z543 44),Z3719,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1356,(R Z4113 u107 107),Z1356,Z1356⟩,(R u112 Z2045 112),Z2762⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,Z1487,(R Z2297 u61 61),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3309 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,(R Z3982 u84 84),Z1032,Z1032⟩,(R u65 Z1679 65),Z2511⟩,⟨⟨(R u65 Z402 65),Z3563,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1193,Z4056,Z1193,Z1193⟩,(R u6 Z1914 6),Z2661⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,⟨Z1384,Z4134,Z1384,Z1384⟩,(R u121 Z2107 121),Z2787⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,Z1517,(R Z2325 u125 125),Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3372,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1742 u100 100),(R Z2567 u58 58)⟩,⟨⟨Z453,Z3595,Z453,Z453⟩,⟨(R u121 Z1252 121),Z4074,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1949 70),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u6 Z650 6),Z3803,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1420,Z4160,Z1420,Z1420⟩,(R (R Z2166 u108 108) u122 122),Z2807⟩,⟨⟨Z860,Z3921,Z860,Z860⟩,(R u63 Z1549 63),Z2360,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3415,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),(R Z4019 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1796 u100 100) u107 107),Z2607⟩,⟨⟨Z484,Z3654,Z484,Z484⟩,⟨(R Z1317 u122 122),(R Z4093 u32 32),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1991 71),Z2739⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u44 Z2233 44),Z2838⟩,⟨⟨Z907,Z3944,Z907,Z907⟩,(R Z1586 u127 127),(R u63 Z2398 63),(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z3968,Z969,Z969⟩,Z1639,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3512,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4042 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2649⟩,⟨⟨(R Z576 u108 108),Z3730,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1368,Z4118,Z1368,Z1368⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨(R u112 Z775 112),Z3880,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1499,(R Z2302 u61 61),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z3986,Z1039,Z1039⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1212 u84 84),Z4060,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,⟨Z1391,Z4138,Z1391,Z1391⟩,(R u44 Z2118 44),Z2792⟩,⟨⟨(R u65 Z828 65),Z3908,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1522,Z2329,Z2904⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2573⟩,⟨⟨Z460,Z3603,Z460,Z460⟩,⟨(R u121 Z1260 121),Z4079,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1958,Z2706⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u84 84),(R u44 Z2171 44),(R u63 Z2814 63)⟩,⟨⟨Z878,Z3927,Z878,Z878⟩,(R Z1555 u32 32),Z2365,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1806,(R Z2618 u59 59)⟩,⟨⟨Z496,Z3665,Z496,Z496⟩,⟨(R Z1321 u122 122),(R Z4098 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R u44 Z2243 44),(R Z2853 u127 127)⟩,⟨⟨Z919,Z3949,Z919,Z919⟩,Z1618,(R u112 Z2410 112),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3301,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3972,Z976,Z976⟩,(R u1 Z1650 1),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,(R Z4046 u84 84),Z1158,Z1158⟩,Z1889,Z2653⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1372,(R Z4123 u107 107),Z1372,Z1372⟩,(R u57 Z2076 57),Z2777⟩,⟨⟨(R u112 Z784 112),Z3884,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,Z2307,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,(R Z3990 u32 32),Z1048,Z1048⟩,Z1707,(R u121 Z2531 121)⟩,⟨⟨Z427,Z3575,Z427,Z427⟩,⟨(R u57 Z1220 57),(R Z4065 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1926,Z2675⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1404,Z4150,Z1404,Z1404⟩,(R u44 Z2128 44),Z2797⟩,⟨⟨(R u65 Z835 65),(R Z3913 u32 32),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1528,Z2339,Z2909⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2583⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨Z1274,Z4084,Z1274,Z1274⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3826,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2181,(R u63 Z2820 63)⟩,⟨⟨(R Z894 u84 84),Z3931,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1565,(R u112 Z2369 112),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4028,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u44 Z1817 44),Z2626⟩,⟨⟨(R Z522 u107 107),Z3680,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1344 u59 59),(R (R Z4103 u100 100) u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2004 71),Z2754⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,(R (R u44 Z2249 44) u48 48),(R Z2858 u127 127)⟩,⟨⟨Z939,(R Z3954 u32 32),Z939,Z939⟩,Z1624,(R u112 Z2464 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3204,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z949 u84 84),(R Z3959 u107 107),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1630,(R u112 Z2475 112)⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),(R Z4034 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1863,Z2642⟩,⟨⟨Z529,Z3710,Z529,Z529⟩,⟨Z1350,(R Z4109 u100 100),Z1350,Z1350⟩,(R Z2033 u48 48),Z2759⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2283,Z2871⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u112 Z3306 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z3979,Z1022,Z1022⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z391,Z3546,Z391,Z391⟩,⟨(R Z1187 u32 32),Z4052,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨(R Z601 u5 5),Z3752,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1378,(R Z4129 u107 107),Z1378,Z1378⟩,(R u121 Z2096 121),Z2784⟩,⟨⟨(R u1 Z802 1),Z3900,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2317,Z2896⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨(R Z1056 u69 69),(R Z3995 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,(R Z2562 u58 58)⟩,⟨⟨Z443,Z3589,Z443,Z443⟩,⟨(R u121 Z1246 121),Z4071,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1944 70),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u6 Z641 6),Z3791,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1413,Z4156,Z1413,Z1413⟩,Z2150,Z2804⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,Z1533,(R u112 Z2357 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,(R Z2592 u122 122)⟩,⟨⟨Z477,Z3642,Z477,Z477⟩,⟨(R Z1294 u58 58),(R (R Z4090 u32 32) u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨(R u70 Z679 70),Z3832,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R u44 Z2227 44),Z2833⟩,⟨⟨Z902,Z3936,Z902,Z902⟩,(R Z1583 u127 127),Z2382,Z3085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3209 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z962,Z3965,Z962,Z962⟩,Z1636,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3508,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),(R (R Z4038 u84 84) u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2646⟩,⟨⟨Z559,Z3722,Z559,Z559⟩,⟨Z1357,Z4114,Z1357,Z1357⟩,(R u112 Z2051 112),Z2764⟩,⟨⟨Z766,Z3877,Z766,Z766⟩,Z1488,(R Z2299 u61 61),Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3310 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,(R u65 Z1681 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z403 65),Z3564,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1198,Z4057,Z1198,Z1198⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨Z612,Z3765,Z612,Z612⟩,⟨Z1385,Z4135,Z1385,Z1385⟩,(R u121 Z2109 121),Z2788⟩,⟨⟨(R u65 Z821 65),(R Z3905 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R Z2326 u125 125),Z2901⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3373,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u100 100),Z2568⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨(R u121 Z1255 121),Z4075,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u6 Z651 6),Z3805,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1422 u84 84),Z4162,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R (R Z2167 u108 108) u122 122),(R u63 Z2808 63)⟩,⟨⟨Z863,Z3922,Z863,Z863⟩,(R u63 Z1550 63),Z2361,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3417,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1103 70),(R Z4020 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1797 u100 100) u107 107),Z2610⟩,⟨⟨Z490,Z3658,Z490,Z490⟩,⟨(R Z1318 u122 122),(R Z4095 u32 32),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1993 71),Z2745⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u44 Z2237 44),Z2839⟩,⟨⟨Z911,(R Z3945 u84 84),Z911,Z911⟩,Z1614,(R u63 Z2399 63),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z3969,Z973,Z973⟩,(R u1 Z1644 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3514,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4043 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2650⟩,⟨⟨(R Z577 u108 108),Z3732,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1369,Z4119,Z1369,Z1369⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨Z777,Z3881,Z777,Z777⟩,Z1500,Z2303,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z3987,Z1041,Z1041⟩,Z1696,(R u121 Z2525 121)⟩,⟨⟨Z417,Z3570,Z417,Z417⟩,⟨(R Z1214 u84 84),Z4061,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,⟨Z1395,Z4147,Z1395,Z1395⟩,Z2122,Z2793⟩,⟨⟨(R u65 Z830 65),Z3909,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2334,Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1747,Z2577⟩,⟨⟨Z463,Z3608,Z463,Z463⟩,⟨(R u121 Z1261 121),(R Z4080 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1965 7),Z2707⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u44 Z2175 44),(R u63 Z2815 63)⟩,⟨⟨Z880,Z3928,Z880,Z880⟩,Z1561,(R u112 Z2366 112),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1116 7),Z4025,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u44 Z1810 44),(R Z2619 u59 59)⟩,⟨⟨Z501,Z3668,Z501,Z501⟩,⟨Z1322,(R Z4099 u32 32),Z1322,Z1322⟩,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R (R u44 Z2244 44) u48 48),(R Z2854 u127 127)⟩,⟨⟨Z924,Z3950,Z924,Z924⟩,Z1619,(R u112 Z2412 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3302 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3973,Z977,Z977⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,Z4048,Z1163,Z1163⟩,Z1890,Z2654⟩,⟨⟨Z583,Z3739,Z583,Z583⟩,⟨Z1373,(R Z4125 u107 107),Z1373,Z1373⟩,(R u57 Z2078 57),Z2780⟩,⟨⟨Z786,Z3885,Z786,Z786⟩,Z1509,Z2309,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),(R Z3991 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R u121 Z2532 121)⟩,⟨⟨Z431,Z3577,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4066,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1405,Z4151,Z1405,Z1405⟩,(R u44 Z2130 44),Z2800⟩,⟨⟨(R u65 Z837 65),(R Z3914 u32 32),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1529,Z2346,Z2910⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2586⟩,⟨⟨Z471,Z3620,Z471,Z471⟩,⟨Z1277,Z4085,Z1277,Z1277⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3827,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2183,(R u63 Z2821 63)⟩,⟨⟨(R Z895 u84 84),Z3932,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1566,(R u112 Z2371 112),(R (R Z3050 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1822,Z2627⟩,⟨⟨(R Z524 u107 107),Z3684,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R Z1345 u59 59),(R Z4104 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2005,Z2755⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),Z2276,Z2859⟩,⟨⟨Z942,(R Z3955 u100 100),Z942,Z942⟩,Z1625,(R u112 Z2465 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,(R Z3960 u107 107),Z952,Z952⟩,Z1632,(R u112 Z2476 112)⟩,⟨⟨(R u71 Z313 71),Z3500,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),(R (R Z4035 u32 32) u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2643⟩,⟨⟨(R u44 Z531 44),Z3716,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1353,(R Z4110 u100 100),Z1353,Z1353⟩,(R u112 Z2039 112),Z2760⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2287,Z2875⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3307 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),Z3980,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1189 u32 32),(R Z4053 u107 107),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1905,Z2659⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,(R Z4130 u107 107),Z1379,Z1379⟩,(R u121 Z2098 121),Z2785⟩,⟨⟨(R u1 Z804 1),Z3901,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2320,Z2897⟩⟩,⟨⟨⟨Z163,Z3341,Z163,Z163⟩,⟨Z1057,(R Z3996 u107 107),Z1057,Z1057⟩,Z1736,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3591,Z448,Z448⟩,⟨(R u121 Z1249 121),Z4072,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u6 Z642 6),Z3792,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1414,Z4158,Z1414,Z1414⟩,Z2161,Z2805⟩,⟨⟨Z856,(R Z3919 u107 107),Z856,Z856⟩,Z1534,(R u112 Z2358 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3412,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4017,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,(R Z2593 u122 122)⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,⟨(R Z1295 u58 58),(R Z4091 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,Z2730⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,(R Z1454 u61 61),(R u44 Z2231 44),Z2835⟩,⟨⟨Z903,Z3941,Z903,Z903⟩,(R Z1584 u127 127),(R u63 Z2394 63),Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3210 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z3966,Z964,Z964⟩,Z1637,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3509,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4039 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2647⟩,⟨⟨Z565,Z3724,Z565,Z565⟩,⟨Z1366,Z4116,Z1366,Z1366⟩,(R Z2060 u100 100),Z2765⟩,⟨⟨(R u112 Z769 112),Z3878,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,(R Z2300 u61 61),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3312 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z3984,Z1035,Z1035⟩,(R u65 Z1684 65),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z405 65),Z3566,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z613,Z3767,Z613,Z613⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,(R Z2112 u107 107),Z2790⟩,⟨⟨(R u65 Z824 65),(R Z3906 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R Z2327 u125 125),Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3375,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2570⟩,⟨⟨Z457,Z3598,Z457,Z457⟩,⟨(R u121 Z1257 121),(R Z4077 u32 32),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1951 70),Z2701⟩,⟨⟨(R u6 Z653 6),Z3806,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1423 u84 84),Z4163,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R Z2168 u122 122),(R u63 Z2811 63)⟩,⟨⟨Z868,Z3925,Z868,Z868⟩,(R u63 Z1552 63),Z2362,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3424,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1800,(R Z2615 u59 59)⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,⟨(R Z1319 u122 122),(R Z4096 u32 32),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3840,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R u44 Z2238 44),Z2844⟩,⟨⟨Z913,(R Z3946 u84 84),Z913,Z913⟩,Z1616,(R u63 Z2401 63),(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z3970,Z974,Z974⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3515,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4044 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2651⟩,⟨⟨(R Z578 u108 108),Z3733,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1370,Z4120,Z1370,Z1370⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R u112 Z778 112),Z3882,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1502 u32 32),Z2304,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z3988,Z1043,Z1043⟩,Z1701,(R u121 Z2528 121)⟩,⟨⟨Z421,Z3572,Z421,Z421⟩,⟨(R Z1215 u84 84),Z4063,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,⟨(R Z1400 u32 32),Z4148,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2124,Z2794⟩,⟨⟨(R u65 Z832 65),Z3910,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2335,Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2579⟩,⟨⟨Z466,Z3610,Z466,Z466⟩,⟨Z1263,Z4081,Z1263,Z1263⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R u44 Z2177 44),(R u63 Z2817 63)⟩,⟨⟨Z889,Z3929,Z889,Z889⟩,Z1562,(R u112 Z2367 112),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3445,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),Z4026,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2624⟩,⟨⟨Z503,Z3670,Z503,Z503⟩,⟨Z1325,(R Z4100 u32 32),Z1325,Z1325⟩,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R (R u44 Z2245 44) u48 48),(R Z2856 u127 127)⟩,⟨⟨Z935,Z3952,Z935,Z935⟩,Z1620,(R (R Z2434 u107 107) u127 127),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1170,Z4049,Z1170,Z1170⟩,Z1892,Z2655⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,⟨Z1374,(R Z4126 u107 107),Z1374,Z1374⟩,(R u57 Z2080 57),Z2781⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1510,Z2311,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),(R Z3992 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2537⟩,⟨⟨Z433,Z3579,Z433,Z433⟩,⟨(R u57 Z1225 57),(R Z4067 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,⟨Z1407,Z4153,Z1407,Z1407⟩,Z2135,Z2801⟩,⟨⟨Z840,(R Z3915 u100 100),Z840,Z840⟩,Z1530,Z2348,Z2911⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R Z2588 u122 122)⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨(R Z1291 u58 58),Z4086,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3828,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,(R Z2196 u59 59),(R u63 Z2823 63)⟩,⟨⟨(R Z897 u84 84),Z3933,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1571,Z2372,Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3483,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,Z2629⟩,⟨⟨(R Z525 u107 107),Z3689,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1346 u59 59),(R Z4106 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2011,Z2756⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2278,Z2860⟩,⟨⟨(R Z945 u84 84),(R Z3956 u100 100),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1626,(R u112 Z2469 112),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441914 ok2441914)
