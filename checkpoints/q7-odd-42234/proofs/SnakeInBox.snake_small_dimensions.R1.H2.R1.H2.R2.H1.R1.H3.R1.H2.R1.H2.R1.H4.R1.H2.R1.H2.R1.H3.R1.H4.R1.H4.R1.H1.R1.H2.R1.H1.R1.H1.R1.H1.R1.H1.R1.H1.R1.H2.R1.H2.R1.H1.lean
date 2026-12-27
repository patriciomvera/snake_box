import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2437108 : Store4 := (node (node (node (node (node (lf 286739) (lf 12416622761) (lf 8781695141208057757862) (lf 286739)) (node (lf 117658348609682) (lf 125358017388738) (lf 1071986469257216176) (lf 117658348609682)) (node (lf 11476967587) (lf 14027448525) (lf 3162451) (lf 11476967587)) (node (lf 4094009381) (lf 121510733455517) (lf 4094009381) (lf 4094009381))) (node (node (lf 385055) (lf 4094124085) (lf 128108541542568) (lf 385055)) (node (lf 120407060603027) (lf 57179973910536) (lf 901182) (lf 120407060603027)) (node (lf 125906229436579) (lf 50583239802900) (lf 102265856147496) (lf 125906229436579)) (node (lf 7449468967) (lf 6241787937) (lf 7449468967) (lf 7449468967))) (node (node (lf 10403111059) (lf 1432179320012783646) (lf 7315742821) (lf 10403111059)) (node (lf 12684861589) (lf 7315529805) (lf 3260687) (lf 12684861589)) (node (lf 126455515512999) (lf 122609976533143) (lf 1785946) (lf 126455515512999)) (node (lf 1450153) (lf 15369789635) (lf 1450153) (lf 1450153))) (node (node (lf 117108525670547) (lf 13624729795) (lf 61030076833839) (lf 117108525670547)) (node (lf 14966579355) (lf 7449747535) (lf 3227943) (lf 14966579355)) (node (lf 10994736881380318609451) (lf 122060556427466) (lf 126459138850916) (lf 10994736881380318609451)) (node (lf 270246767524986900) (lf 125909316706469) (lf 270246767524986900) (lf 270246767524986900)))) (node (node (node (lf 1597603) (lf 1531963) (lf 1908841) (lf 1597603)) (node (lf 252219172996694024) (lf 6912794691) (lf 6577340466) (lf 252219172996694024)) (node (lf 15235113123) (lf 5704933443) (lf 3309933) (lf 15235113123)) (node (lf 15906218155) (lf 778331) (lf 15906218155) (lf 15906218155))) (node (node (lf 1695903) (lf 4094074909) (lf 495455339820105802) (lf 1695903)) (node (lf 120409073901723) (lf 129206509478091) (lf 3195139) (lf 120409073901723)) (node (lf 125906229502117) (lf 119311307415701) (lf 125355600674856) (lf 125906229502117)) (node (lf 16040452267) (lf 6174670880) (lf 16040452267) (lf 16040452267))) (node (node (lf 1220629) (lf 1564861) (lf 7315693613) (lf 1220629)) (node (lf 2214846487) (lf 14027432139) (lf 3195157) (lf 2214846487)) (node (lf 3837174991453258285064) (lf 1108004270018969750) (lf 116560715481146) (lf 3837174991453258285064)) (node (lf 3557187603) (lf 15504007331) (lf 3557187603) (lf 3557187603))) (node (node (lf 117110136316053) (lf 5704818755) (lf 7449927727) (lf 117110136316053)) (node (lf 8191210140627843104918) (lf 14027448523) (lf 3178801) (lf 8191210140627843104918)) (node (lf 129204361715875) (lf 122060489179290) (lf 129204361715875) (lf 129204361715875)) (node (lf 103915996995749) (lf 1062977070778040484) (lf 103915996995749) (lf 103915996995749)))) (node (node (node (lf 1376393) (lf 103916399583387) (lf 7047274537) (lf 1376393)) (node (lf 7969822190145161576596) (lf 118211393151171) (lf 16510632114) (lf 7969822190145161576596)) (node (lf 55528894275619) (lf 5839151123) (lf 3309935) (lf 55528894275619)) (node (lf 8707709976289488486564) (lf 6376087639) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 1543675923) (lf 12685107357) (lf 495454789460115498) (lf 1543675923)) (node (lf 4093911069) (lf 129206509461699) (lf 3178765) (lf 4093911069)) (node (lf 56628003282983) (lf 120960574849172) (lf 102266661453876) (lf 56628003282983)) (node (lf 167129056133164) (lf 6778806339) (lf 167129056133164) (lf 167129056133164))) (node (node (lf 46732801187861) (lf 855787295642878112) (lf 15906726061) (lf 46732801187861)) (node (lf 4228112407) (lf 14027432133) (lf 3162395) (lf 4228112407)) (node (lf 128104447402149) (lf 14564376728) (lf 128655343566906) (lf 128104447402149)) (node (lf 12550824099) (lf 59930162520101) (lf 12550824099) (lf 12550824099))) (node (node (lf 47830836387863) (lf 6778691653) (lf 16040943791) (lf 47830836387863)) (node (lf 10805813401) (lf 14966972619) (lf 3277117) (lf 10805813401)) (node (lf 1053937981860438178) (lf 6241869909) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 846777897163571348) (lf 1892455) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 1417373) (lf 846779546229620890) (lf 15638257893) (lf 1417373)) (node (lf 10404368998033204142098) (lf 126457663250626) (lf 884796) (lf 10404368998033204142098)) (node (lf 10773348927599370608674) (lf 1744981) (lf 1245208) (lf 10773348927599370608674)) (node (lf 7449485359) (lf 122610245099727) (lf 7449485359) (lf 7449485359))) (node (node (lf 1812127763) (lf 12685058205) (lf 1071986469458493610) (lf 1812127763)) (node (lf 10805813403) (lf 1053955576194228418) (lf 3293453) (lf 10805813403)) (node (lf 127005338443943) (lf 51682885550102) (lf 128654940913716) (lf 127005338443943)) (node (lf 1450159) (lf 7181459523) (lf 1450159) (lf 1450159))) (node (node (lf 86321931657363) (lf 5570617411) (lf 15906676909) (lf 86321931657363)) (node (lf 12819112095) (lf 15906480325) (lf 3277089) (lf 12819112095)) (node (lf 8560118009301034123400) (lf 423388948615282714) (lf 128657088397396) (lf 8560118009301034123400)) (node (lf 29140480991253) (lf 468429893160960036) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 118208171548823) (lf 125907840311491) (lf 131407411994799) (lf 118208171548823)) (node (lf 3422871587) (lf 16040845519) (lf 3350935) (lf 3422871587)) (node (lf 4094009387) (lf 761885) (lf 4094009387) (lf 4094009387)) (node (lf 1515577) (lf 131407143526567) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 548899) (lf 12416622745) (lf 9076843046387410583718) (lf 548899)) (node (lf 1253401) (lf 125358554316997) (lf 811091) (lf 1253401)) (node (lf 15235063971) (lf 14027440332) (lf 3277139) (lf 15235063971)) (node (lf 7315234853) (lf 121510263619740) (lf 7315234853) (lf 7315234853))) (node (node (lf 647199) (lf 4094124077) (lf 1925227) (lf 647199)) (node (lf 120409073885339) (lf 1663051) (lf 770110) (lf 120409073885339)) (node (lf 99517413531813) (lf 46734747664404) (lf 116559507521576) (lf 99517413531813)) (node (lf 7449600047) (lf 6308986960) (lf 7449600047) (lf 7449600047))) (node (node (lf 12013723795) (lf 12819325103) (lf 7315742797) (lf 12013723795)) (node (lf 14832345237) (lf 6241755205) (lf 3293455) (lf 14832345237)) (node (lf 126455515504802) (lf 1108007568621101254) (lf 1867876) (lf 126455515504802)) (node (lf 1466419) (lf 15369789603) (lf 1466419) (lf 1466419))) (node (node (lf 117110136283283) (lf 15235342531) (lf 7449960527) (lf 117110136283283)) (node (lf 12819095703) (lf 6375989323) (lf 3309863) (lf 12819095703)) (node (lf 129204361732267) (lf 122060556427418) (lf 128658162139236) (lf 129204361732267)) (node (lf 252230719546621972) (lf 128108474179749) (lf 252230719546621972) (lf 252230719546621972)))) (node (node (node (lf 13020446866) (lf 279256166205636650) (lf 7047274597) (lf 13020446866)) (node (lf 252219172996677640) (lf 6912860231) (lf 2023651) (lf 252219172996677640)) (node (lf 8338730055520019054755) (lf 5704933395) (lf 3342701) (lf 8338730055520019054755)) (node (lf 12684992677) (lf 778327) (lf 12684992677) (lf 12684992677))) (node (node (lf 1695919) (lf 11658617006051033448476) (lf 495455339820105770) (lf 1695919)) (node (lf 120409073868947) (lf 120410282221763) (lf 3219847) (lf 120409073868947)) (node (lf 810742502202319010) (lf 120960776315076) (lf 126455112319016) (lf 810742502202319010)) (node (lf 12819226791) (lf 1859683) (lf 12819226791) (lf 12819226791))) (node (node (lf 29138736029715) (lf 1564857) (lf 13429720636300764741676) (lf 29138736029715)) (node (lf 4228128799) (lf 13758980293) (lf 3227925) (lf 4228128799)) (node (lf 3837174995301750325256) (lf 1108007568553853078) (lf 117660227125306) (lf 3837174995301750325256)) (node (lf 12550840499) (lf 15772442819) (lf 12550840499) (lf 12550840499))) (node (node (lf 117110136348821) (lf 6778560579) (lf 13503516619794991923246) (lf 117110136348821)) (node (lf 1318945) (lf 14027448519) (lf 3211569) (lf 1318945)) (node (lf 129205167055019) (lf 1810525) (lf 129205167055019) (lf 129205167055019)) (node (lf 99517816152213) (lf 1044961022799544484) (lf 99517816152213) (lf 99517816152213)))) (node (node (node (lf 630813) (lf 855787295844221098) (lf 860261) (lf 630813)) (node (lf 7969822190145161576584) (lf 127008023044291) (lf 16577781975) (lf 7969822190145161576584)) (node (lf 29140078370853) (lf 6107586627) (lf 3252619) (lf 29140078370853)) (node (lf 1433647) (lf 52232909938719) (lf 1433647) (lf 1433647))) (node (node (lf 1812111379) (lf 103916399665325) (lf 130307900137643) (lf 1812111379)) (node (lf 4093878293) (lf 129207314800843) (lf 3195149) (lf 4093878293)) (node (lf 1324083581899038754) (lf 1761367) (lf 116560312827956) (lf 1324083581899038754)) (node (lf 11879702701) (lf 6778806307) (lf 11879702701) (lf 11879702701))) (node (node (lf 10182836931263069331474) (lf 4765294659) (lf 130307900350669) (lf 10182836931263069331474)) (node (lf 6375858207) (lf 14832771277) (lf 3244315) (lf 6375858207)) (node (lf 8560118009301034123428) (lf 14564360344) (lf 117661971955796) (lf 8560118009301034123428)) (node (lf 12550824083) (lf 55531981545509) (lf 12550824083) (lf 12550824083))) (node (node (lf 1252047977422446610) (lf 55531042086981) (lf 16040911055) (lf 1252047977422446610)) (node (lf 88521290514584) (lf 16040714443) (lf 3162431) (lf 88521290514584)) (node (lf 1053944578930204834) (lf 6241869853) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 828761849185206420) (lf 495453140528414790) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 1679517) (lf 855786745484361882) (lf 128108608659625) (lf 1679517)) (node (lf 102815008792731) (lf 5436399685) (lf 753724) (lf 102815008792731)) (node (lf 99517145063587) (lf 51132995624981) (lf 116558433779736) (lf 99517145063587)) (node (lf 4228243499) (lf 122610245099679) (lf 4228243499) (lf 4228243499))) (node (node (lf 5570256915) (lf 1564735) (lf 1062978719843958954) (lf 5570256915)) (node (lf 10537361557) (lf 5167996997) (lf 3326221) (lf 10537361557)) (node (lf 127005338427555) (lf 135804653084887) (lf 1523770) (lf 127005338427555)) (node (lf 11879686313) (lf 7181459491) (lf 11879686313) (lf 11879686313))) (node (node (lf 99516071190675) (lf 13356277955) (lf 1067481769849749676) (lf 99516071190675)) (node (lf 14966595743) (lf 15906611405) (lf 3293473) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 423388948615217178) (lf 119861129461846) (lf 8560118009301034107016)) (node (lf 33538930286629) (lf 486445941139210276) (lf 33538930286629) (lf 33538930286629))) (node (node (lf 118208171532435) (lf 125908377182403) (lf 1958121) (lf 118208171532435)) (node (lf 6644129827) (lf 1712209) (lf 3195205) (lf 6644129827)) (node (lf 7315234859) (lf 6241820749) (lf 7315234859) (lf 7315234859)) (node (lf 3825639465) (lf 131407143297191) (lf 3825639465) (lf 3825639465))))) (node (node (node (node (lf 141841429446674) (lf 101716973658265) (lf 9076870068535266164902) (lf 141841429446674)) (node (lf 18143619768341) (lf 1630279) (lf 811059) (lf 18143619768341)) (node (lf 11476983971) (lf 5839167571) (lf 3318163) (lf 11476983971)) (node (lf 7315365933) (lf 1826911) (lf 7315365933) (lf 7315365933))) (node (node (lf 148439304618014) (lf 4094124061) (lf 59930565173323) (lf 148439304618014)) (node (lf 102815008776339) (lf 12175256455500821782594) (lf 3162371) (lf 102815008776339)) (node (lf 125905692598437) (lf 50583239688212) (lf 117659019165736) (lf 125905692598437)) (node (lf 11745452199) (lf 6308986912) (lf 11745452199) (lf 11745452199))) (node (node (lf 12013756563) (lf 12819325087) (lf 7315742765) (lf 12013756563)) (node (lf 14832607389) (lf 7315497029) (lf 3326223) (lf 14832607389)) (node (lf 1384489) (lf 999917878962077846) (lf 1884262) (lf 1384489)) (node (lf 3959857203) (lf 15772475619) (lf 3959857203) (lf 3959857203))) (node (node (lf 99516339658901) (lf 1017924579749298371) (lf 7449960495) (lf 99516339658901)) (node (lf 14966579351) (lf 7449731143) (lf 3162411) (lf 14966579351)) (node (lf 129204227498147) (lf 999920078253801626) (lf 128658296356966) (lf 129204227498147)) (node (lf 270245118056103956) (lf 130307497435301) (lf 270245118056103956) (lf 270245118056103956)))) (node (node (node (lf 2751668233) (lf 279256166205636634) (lf 57731273498665) (lf 2751668233)) (node (lf 119307280507029) (lf 6912925767) (lf 2023603) (lf 119307280507029)) (node (lf 1351717) (lf 6107619411) (lf 3162479) (lf 1351717)) (node (lf 15906218149) (lf 778319) (lf 15906218149) (lf 15906218149))) (node (node (lf 13825851550) (lf 12685107381) (lf 495455339819909162) (lf 13825851550)) (node (lf 837756402579759250) (lf 129206375243971) (lf 3227907) (lf 837756402579759250)) (node (lf 1026915284316102818) (lf 120960776315028) (lf 128654135607336) (lf 1026915284316102818)) (node (lf 16040452263) (lf 6913040483) (lf 16040452263) (lf 16040452263))) (node (node (lf 46732801122323) (lf 1564849) (lf 15906726117) (lf 46732801122323)) (node (lf 6375612447) (lf 14832738507) (lf 3277077) (lf 6375612447)) (node (lf 3837174995301750308872) (lf 119311441764505) (lf 125356808634426) (lf 3837174995301750308872)) (node (lf 12148170915) (lf 15772442787) (lf 12148170915) (lf 12148170915))) (node (node (lf 810733705035423890) (lf 55531042021443) (lf 16040943847) (lf 810733705035423890)) (node (lf 1297054836638056472) (lf 14966989007) (lf 3309873) (lf 1297054836638056472)) (node (lf 129205167022243) (lf 6241869901) (lf 129205167022243) (lf 129205167022243)) (node (lf 103915996881045) (lf 1062975421309026468) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 630829) (lf 855787295844221082) (lf 7047258153) (lf 630829)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 16577773782) (lf 7969822190145161560200)) (node (lf 55528894308389) (lf 6107586579) (lf 3187075) (lf 55528894308389)) (node (lf 3288719399) (lf 6376054863) (lf 3288719399) (lf 3288719399))) (node (node (lf 3422724115) (lf 103916399665309) (lf 1071986469458690250) (lf 3422724115)) (node (lf 6241361941) (lf 129207314768067) (lf 3244301) (lf 6241361941)) (node (lf 1324114368627269666) (lf 51682885648454) (lf 117659824472116) (lf 1324114368627269666)) (node (lf 11879702697) (lf 7181492323) (lf 11879702697) (lf 11879702697))) (node (node (lf 10182981046451145187346) (lf 5033730115) (lf 130307900350637) (lf 10182981046451145187346)) (node (lf 10805829787) (lf 15906513101) (lf 3277083) (lf 10805829787)) (node (lf 8560081976655523119240) (lf 1794139) (lf 125358553464916) (lf 8560081976655523119240)) (node (lf 1482805) (lf 486445941139456068) (lf 1482805) (lf 1482805))) (node (node (lf 87421443301523) (lf 11953940565911115702338) (lf 16040911023) (lf 87421443301523)) (node (lf 2885984291) (lf 14966972615) (lf 3277119) (lf 2885984291)) (node (lf 1053944579064422562) (lf 761941) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 846776247694688404) (lf 495453140528414758) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1679533) (lf 1548349) (lf 15638257833) (lf 1679533)) (node (lf 120407194837147) (lf 5436399625) (lf 7449862207) (lf 120407194837147)) (node (lf 125905424130211) (lf 46734814781461) (lf 98967321215016) (lf 125905424130211)) (node (lf 7449468971) (lf 122609909481630) (lf 7449468971) (lf 7449468971))) (node (node (lf 10134659219) (lf 4228341807) (lf 1071985919098699946) (lf 10134659219)) (node (lf 12684861595) (lf 6241755211) (lf 3162383) (lf 12684861595)) (node (lf 95668787273890) (lf 119311441649815) (lf 1736788) (lf 95668787273890)) (node (lf 11879686313) (lf 15504023779) (lf 11879686313) (lf 11879686313))) (node (node (lf 117108257235091) (lf 13624713411) (lf 1957999) (lf 117108257235091)) (node (lf 10671579287) (lf 5436465223) (lf 3195173) (lf 10671579287)) (node (lf 10994520702001000833058) (lf 414381199000682522) (lf 126458199326806) (lf 10994520702001000833058)) (node (lf 33538661720085) (lf 130307497681093) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 86871620378770) (lf 125908377247941) (lf 1941737) (lf 86871620378770)) (node (lf 3615787041520735256611) (lf 5436465229) (lf 3162443) (lf 3615787041520735256611)) (node (lf 3288703013) (lf 6241820701) (lf 3288703013) (lf 3288703013)) (node (lf 3825639449) (lf 9076870068535266394310) (lf 3825639449) (lf 3825639449))))) (node (node (node (node (lf 1597587) (lf 12416524441) (lf 9076870067985174806694) (lf 1597587)) (node (lf 252219172996694036) (lf 5839052867) (lf 679987) (lf 252219172996694036)) (node (lf 12013887651) (lf 6107603027) (lf 3178861) (lf 12013887651)) (node (lf 11611234469) (lf 6376087631) (lf 11611234469) (lf 11611234469))) (node (node (lf 1433759) (lf 4094074925) (lf 59930565173291) (lf 1433759)) (node (lf 120407194820755) (lf 12175328513094859710530) (lf 3187075) (lf 120407194820755)) (node (lf 125906229469349) (lf 121510599237829) (lf 119858042454056) (lf 125906229469349)) (node (lf 12819226795) (lf 6308888608) (lf 12819226795) (lf 12819226795))) (node (node (lf 801725406134829203) (lf 105015844126878) (lf 7315693645) (lf 801725406134829203)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 3178773) (lf 8117414157133615939732)) (node (lf 3837174995301750325284) (lf 1108007568621101206) (lf 1917034) (lf 3837174995301750325284)) (node (lf 3557187619) (lf 15504007363) (lf 3557187619) (lf 3557187619))) (node (node (lf 117108525703317) (lf 1613893) (lf 7449927759) (lf 117108525703317)) (node (lf 14966841503) (lf 7449862223) (lf 3309867) (lf 14966841503)) (node (lf 129205167038635) (lf 120960977551514) (lf 129205167038635) (lf 129205167038635)) (node (lf 270246767524872212) (lf 1062977070778040516) (lf 270246767524872212) (lf 270246767524872212)))) (node (node (node (lf 1245321) (lf 270248416591036442) (lf 860263) (lf 1245321)) (node (lf 88520954912905) (lf 56630687948871) (lf 1859763) (lf 88520954912905)) (node (lf 29139809902627) (lf 5839151171) (lf 3285391) (lf 29139809902627)) (node (lf 15906349229) (lf 778271) (lf 15906349229) (lf 15906349229))) (node (node (lf 1204243) (lf 12685107373) (lf 486447590205374506) (lf 1204243)) (node (lf 981886983952629915) (lf 129207314784459) (lf 3350935) (lf 981886983952629915)) (node (lf 56627600613411) (lf 118761551593620) (lf 1474612) (lf 56627600613411)) (node (lf 8781505959783715651750) (lf 7181475939) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 46732801155093) (lf 1548449) (lf 15906726093) (lf 46732801155093)) (node (lf 4228112411) (lf 15906480331) (lf 3277079) (lf 4228112411)) (node (lf 92919941079177) (lf 14564376788) (lf 126456320278586) (lf 92919941079177)) (node (lf 12148170899) (lf 1876069) (lf 12148170899) (lf 12148170899))) (node (node (lf 954848893111279762) (lf 6778626117) (lf 16040943823) (lf 954848893111279762)) (node (lf 10805829785) (lf 13893198023) (lf 3178813) (lf 10805829785)) (node (lf 837765199746654370) (lf 761947) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 846777897163571364) (lf 1062977070777794724) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 147339658756124) (lf 855787295844155546) (lf 860201) (lf 147339658756124)) (node (lf 1269787) (lf 117661570228418) (lf 884828) (lf 1269787)) (node (lf 10773348923201055662114) (lf 102157552558725185994768402) (lf 3219847) (lf 10773348923201055662114)) (node (lf 4228259887) (lf 6376054815) (lf 4228259887) (lf 4228259887))) (node (node (lf 5570207763) (lf 12685058221) (lf 1071986469458690218) (lf 5570207763)) (node (lf 6241624093) (lf 981897982156300482) (lf 3260685) (lf 6241624093)) (node (lf 127004935774371) (lf 51682885648406) (lf 126455917625396) (lf 127004935774371)) (node (lf 11879702697) (lf 6913024035) (lf 11879702697) (lf 11879702697))) (node (node (lf 10182981059645553156114) (lf 5570601027) (lf 15906676941) (lf 10182981059645553156114)) (node (lf 10805829783) (lf 14832738501) (lf 3211553) (lf 10805829783)) (node (lf 8560118005452542083208) (lf 51133398278171) (lf 126458065109076) (lf 8560118005452542083208)) (node (lf 33538661834773) (lf 486445941139456036) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 118207768879251) (lf 117111747289283) (lf 131407411994831) (lf 118207768879251)) (node (lf 6644080675) (lf 16040714439) (lf 3309887) (lf 6644080675)) (node (lf 3020251173) (lf 761933) (lf 3020251173) (lf 3020251173)) (node (lf 846777897163456660) (lf 468430992672604198) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 13691617436) (lf 33539064504365) (lf 15638241449) (lf 13691617436)) (node (lf 102814874558611) (lf 57179973926920) (lf 901214) (lf 102814874558611)) (node (lf 125905692565667) (lf 50583239802948) (lf 1376296) (lf 125905692565667)) (node (lf 4228243495) (lf 6376103969) (lf 4228243495) (lf 4228243495))) (node (node (lf 10403094675) (lf 4228341791) (lf 1941613) (lf 10403094675)) (node (lf 14832345243) (lf 7315497035) (lf 3211535) (lf 14832345243)) (node (lf 126455112851618) (lf 135804653068487) (lf 1753174) (lf 126455112851618)) (node (lf 1450157) (lf 15772459235) (lf 1450157) (lf 1450157))) (node (node (lf 99516339626131) (lf 15235326147) (lf 7449960551) (lf 99516339626131)) (node (lf 12819095707) (lf 6376005711) (lf 3227941) (lf 12819095707)) (node (lf 10994736874783114616866) (lf 121510733373595) (lf 128657222615126) (lf 10994736874783114616866)) (node (lf 270246767524986916) (lf 130307497681061) (lf 270246767524986916) (lf 270246767524986916))) (node (node (lf 117658348617879) (lf 116561924366530) (lf 1941681) (lf 117658348617879)) (node (lf 11208532131) (lf 663629) (lf 3342667) (lf 11208532131)) (node (lf 7315267629) (lf 121510733455565) (lf 7315267629) (lf 7315267629)) (node (lf 3825541145) (lf 9076870068535266394278) (lf 3825541145) (lf 3825541145))))))
set_option maxRecDepth 524288 in
private def p2437108 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe2425183590476025c10a425584aa0a92278c4ad09e208aa2edc23f0bb506d609c81b5035d183e11084988c1b05ac21b460b87a60c8a304c47307fd181e20a811507ad18161d883b30949180e08a81e288ab07040ad426d84e609b42b6445388aa114c00f460180d207c22ffc01b0032116a2f7c12707d116ce11384490931149e1d981c70911145e101858680fb037403e439f865a0cbc062858a832b123c28b417784fa16d20a6c0f502ee057a07bc0f7022d05260a68149032a06c219ac379044a126a187c0250a5d05f611184988297052c0a4817d03610c16222849885ab09741658280850f0a1c16a40fb80920cc201cc0fb00710b56187833485730c1419a419d85de0ae2089c44d07cd00962f58113004a0e7c293402586aa009425182e7071e178411085b309320ddc0ce41138bde0e2408982d48bdf128c1cf811280db02ec01f806c8a13088c24c817b0415133e251823d047e126c24b83a300e6088c1608430881b0b24181439f86de16ca1cac3ad081a0f620cec1c50b7e082c250818303390c5e2f7805485ab071411085b30bc208342518377071e0c5a0f0c37705a9009611e823f038a08841ca85b30bc212642df81e106ee060c0258025095a129c25c849f09aa12ec28484b30132112c107811102bd0e5611085b30bc212642df837703060b7a043c03106220cda01cc42702bd009611e823f038a0e341c5839f004a15a426a84cf095605ec10780990072021a089c5b306ee178411e823f038a08842df8113062e043c25584b9041e15a4273838d02be12cc24f42df895615a41c682de862f071408981e1095a00cc26a809880070004001831685bf135c2b482df01da0e9a172c39505c906861ca859480e70e342ff4039807201ca0ccc1990342051a0cec19d08610c2e185804d064117fe16f83a285370a6c1d345fd84e20c922fdc305066d17de1de844d0bed17e61de85f788320fa22e0c11507b50bc617885c082270714089431d83c6120c18e83d88beb0c2418584a4862b0c5400244a9826204bc25442ff869a0caa16ac2ff0745087e16a83028227087c08981de8be70bac18145f1847e08f421845ef899612d22f6c273063d17ae28f81fb0a5d156e1c4838b0ab502f60b680bc8bd301ac11c81f083ff147c0ff85188bcf151c22085428bcb07fc006814c8bc7164c00f827d07d9168e0b684bd086d168625e84348a2f10f40c4816e8a2b039403f4513876a168a287c3af07a911f61e681cd092111ee23d847d086914161e584908a070f1c1fe450183e207dc0e6812c81870cbc061832a89e7040427944f983e607c40c5812c831310d40c4843c89e7061c09544e5878e168200bc4f9002d136e28284da804b143c01244ad8a1e12b2002c5130009137e28984de8997144c26544dd8a2e1372264c517099112de28a84b68983145427944bb8a2a139218bc503062d12de2808316804b130401240178976005a25ac4b5002d12b625b8016800b12b400245cb875a172a2eec3bf0bc504ee1e4813a8aeb0f142ba40f3840203ca2e0c2cb0b811676249859c897f124c24844b38bc2118c01284bf0a2e12cc2ee84450886005a2f1c453086a0b2c1f340878096021a25ec44f08a2007a150c16704250a7e25e802484eb0aa421a4253853e0a8412982748bc30de42efc2290935177624c84970452089c1bb80168bb70e3c25145d98202084a25cc0170a0a12e22ebc3ad0aa9165e2cb821289f7145c27d45d586de125a2e9c45f093d17461c4849e8b9f05b410940f3824e161a05cc0d5017203ca2b8c21d093102f610d8213017a15c22c9c4590b251736146833881630de4058849a85ef0a5c17582f70901172e20583f68b9304741f445c7838a14ea2e2c0e30695170e1d683af0ac912f628a84bc8b83097415c450d8a2a14322dfc1c503bd02c605883a48b7b018c0f84045808a02b22ddc20704a116e60e784908b6f0ef4093841b07d516d620c83e689b30094260850f09b203b22d9c221093516c60e582148b5f0f1421a45ad88ba12022d5c305063d16a618283208b4f117c1f945a58716127a2d1c45f07e909be13783d48adf0c3c25244b188821262218c56f00490afe218842b057e0a92253c4b1002d129625384a48a230a3419a44c3804a11ac26185050a2113f628a84fc8087010c03e42d585aa0b441f3413b88ea04ec1ff459d852a167216bc2d704fd168624980090526167e1fe840308ea04f20ddc1bb02b5167623983fc8b37107424044f5804a0904260850f09e90b861df849085bf0b7c1704587839608b40f744c58402161a257c025095e13122ccc2210419165e24784368b2b119c24f459388ae007a2c8c38b0945163e0d5802c8b1b0e341d382e185c2127a268c51509a10b9e25182e709410b9619a82e5093d162e13e801e8b1309dc1954587838209422c2c3890945160e0e081528b030dbc24d428b85160fca270c51309c115fe1da84888afb009425e84a709d206c2194c27d065215ee0fa8237847208dc00f457987d60fa416c8459003d15de1f583e905b209fa2bac46d087915ce1d78441085112a6254800483a707440e9800a8ae310dc21e818f059e007a2b7c4bf0957005c25584b2894b1294002456d800a005c2528515096115ae0e5822d042912a601284a90a2e12fa2b4c4bf0049159e12f825d0869) (ReplayFast.packedGroup 6 0xf2427c4187830e05c216ec127040a07ba15cc3c9026e1822064c579024a007a042c375016216a415c85fb07460e9416e80c9010a1362373c40f0826158235ac6b50a5d18c609281528b77048431841bd837a048c0ad45ad85f616b208fc3c3023e0fa223cc06903ed0b2e07785ba8467072c1658233030e08621ffc47907fd1b9623c843c827704ec01642f585ea0be41fe464d82ce114421b44038ab219342af4401880610041fe42f385e60bbc1fe46e3876a10aa229c3bf02ce114c21d46e1807e07d21eac3d50aad197e1e1865e834f069c10c44418936126425484410d391b7e0db81588dbb164c1f3428385b20a0a085c3bf0396048408546db803204a42bc46d9839608d431c81f10252019400f46c98946127c11d845d0179044e1df81128d63070431bc00f02b512ce23284b28a0308e4280435d860e0d722d8c1cb0b61140600c85008c5f102c32443b78d9217aa098c3b5026103f61db80fc8b47071435842bb879a168a0b7c1cd02dd0ac601582b084ab0aec12a4177877a05da0c7c18f0c5d15be019815e86230c442b74577824218da08ec3e707d20974092811d0ccd02ee090857680df06a4312843a807f00fc05d806e8daf0c3c2a746d58356050a1eac45f0ab10b0e16183d481b3036407180928d4b080435246d3891a07c2368c48d00ca1a8a367c07700151b360d2810502850c862438320821705b40854323806e01520e8c1d10431069e0d38214863b0c74244418188920f5c0c0849883b3076419141998d96066231dc3770c750fce22883f28d9711240be43f3846606f40b381918246064205ec3cd03a202f2147c467051e0fca0ccc3350be1065e0cc84a1032e067c0a343d5858e0f52308c4470c2219aa31fc2290c7d19560c3865484e709cc22383d48d9307e40ff86c780ca07da33bc221038a082a1a2c4a30d2e18741a242cd859a0e0a32bc2030ced183622e8385093d1446238860c8317062c0954305844e0c121fbc22709350a361958657066106862c8838b051a06842e68511050e0344241831107ed03f608781c7025e03f2331c01d0cc516c62d88219034e05c2172c2e5086102ae055800a8d8b0e2c2e946c38ce6085a2e0c3750a79143e2e0850f0a71170628785c10a591b0608a84048d7f174c29645cf83a2173a35ec2670d591aee0e5822d0d3512a61ba855887ef12a41fb46b98366127a2a4c3750a9106ce1c5853e82c7058c0d98190841b0e2c2a5415f841e08340cd815e8143028400546b786ea154a0d4c435035210ea35ac1fd0a31029e053800a8d67048c0f746b18442083a357c3cd02d210da030c0610015171e2e3852e815b038405646ad8a86151c2f3850e8d57124c1a146a982ce10ea1a2c38b0abd01f603e83448597072c16546a7861e14ea34fc0290d3d011e023800a8d4b08dc0f842cb846a07d212ec2cb04ba09fa206c40d0a6d1a8e10281f08d430b4418140ad807e02ec056469f8056091a2ccc1c50b311a761ba85548d37080c30046998ac6117c2b04697871615722e1c5c30ac60ed42b0469585a209fa1a4c4930691020611d84a280830374020808088c3049c10081f6826304c423083f48ca307043284677803e08dc33b469389221a460e681cf00151a3e24781f28d1b073c0e686848d170d3431a4689824607da30bc0690c2d1a1e03b834a8d0b0a4c00546838526101a340c47308ea00b233fc4df096919f614a802c8cf70f241e3800a8cf30bac14b416f824207ca084c439086a04240b7461388ca184a33bc06503e10d761b8835c8ceb046c0f7416982d200b2339c231045e007a338c46f08e200b2337c66f0a5210442b0466f88161054295466d830a13c2335c3ad08160f52202c3af080919a616c82db0661030609385ef07d60b64060450180ca080c2804667887610d40d4816e856300241588170881b117c29c407b80f6002a174c2e9081901d603a800a8b1f0bd42c7418b8316084a332c54d022a1482331c019070510060d6802c804b07540124095812a1002315c2290c5505de22b81768bcb105c2f245a7876a169a01cc17b0071190e17786428c4b0404312407d808201f207dc0fb03c5198611d84a08cbf0744248465d87120dbc1d14007800e02b232dc27b066119661c685948caf01a41a84655820204b2329c16d086d194620e81588c9311a4250819f0c91193e1ba84968c9b0e2c15c464b858e0b041d44649875a0fd2323c441075e12c4322c3d7043a04340f7464384c20a62320c4a301a20cda31fc37d093518f609081f484c7098c14c463b888e125a202c44107ad0a061b8849684bf097c14040958916101201ec093012a00f4040463580d20cb2060c1f303de030431a4639839607bc11ac233046a007a31bc1cd078607cc0f783e907d6030416c8635831e007a319c2310146031a318c3c307d918be16d80c5003d0c5618983148c5b0cc41f281f487ff04e41ff426f888e09ba315c221044e090426084a6832b073c1e2848d039a002c0e5819504c20ff4203841d027918a600b850b0895189e06280bf042d0e461c8849e8c4b061c0b74623826206641fa46218222071c0f1461f878a11e4306461d88be12822d5c391094503361ba85aa8197032c06684a28c370dc424d4619860e0dc41904617869a0cba30ac475034a0ffa309c463053d18461618496812f)) (q (ReplayFast.packedGroup 6 0x164c24b85d50dda019c078836b0c6615021a0c69108d10c8605883a3092e126c26782c10cd90c6e183857e85e7049c358422588fe09420d6c6bf0a5506ae1bb835c82830bcc2fd413f87920f1c02d85a8817b04fc0a081ab035a02f20fdc38909460eec32c8359019e13d20e6c2250be106960528214810f021c3024105834a0412028c1cd0c79013602680510ad900962288024831f080c23c40dd83f6180a06ac1430d9a11c421b409381aa0374049418b89e6062a030c3c10786164c1ee8061013e0cc40c78214862b0e141b2855a861b039c2c742c789fa129a11fc1cd07250886005832c841f0efc21a40c780ce031a08dc6910651008608d802084170dac01b41e58242145a0b2c165003d07162eb8556830708b4109417b8826105c294415f878e0f2403d414d8d2205320a9c0ef00f20242081c10300b60f04096414d80b607c208bc3bb01620d0207bc0090ccd03d609382010382107c2bb815b02a602d423086d5001e023c26240b58402107c09381c102b615dc11c857907821a3c02d800e81330f0c1e0848c80ab05b40b380a501360ab400f403b86f617b201cc09f003d00de2f38496806711341904025877e1ba2010c2010b0d0006110849b06f2183c110849b058e00cc0c181c5095a1354012814501ee122401b8021000203d4105820f047e0262010c0330c1e060c110849b058e12e427384b509be12b426a81c5022e12c40af803b01320084067814c806f00cc30781830442126c1638315061900ce0e2822103ca16fc307849b058e02d401c83cf006e0154256862909aa13340fe8489084e082c10780cf00660dcc04c40558442126c1ba81c504420794307817b041e00cc28480cf093602d42df81fd00aa131c2688581013100de0e2822103ca126c05a860f0b7e0c6c01b838702f6142410780cf06ae026426984cb07390e1e01b831b016a0b1c25684cd073900e60e2822103ca126c05a85bf00720c6c01b8387073b07f402a43878442126c30782c7038a131c26684d1095a05ec284820f047e0d5c04c4039844216fc0fe81c50c1e179c211822103ca00e42a143738c36015201cc221093602d430782c7038a16cc29384ad0972135426684e7070e057c1b8863f0442126c30781c5063601342448099019e19dc2cc839d00710c56110849b06e6183c16381c5062a0f420a6c14d0ced0f4607b8488862b0d5c18a80f50b4503de0c1867f01ed0e76010809886430f141ce40f787a203da0ebc1d7064107b624981ec891b017419741f380d207ca22cc00b03e10e7e1e383c900150e76236843680bf017c02341f380a604a41cf832f03e209ec348405383e6014c0fb438780aa00042b74053891e014c348436d8786123217ec38706da0bf41d143938792124219bc3eb07de0f0c1e0859308b208c404f839c861b0dcc25a4071861a0e4c0388336806b0dc401a45b786e6177a03bc293052a124c03b4467872e1902145c467051516d620e81c10b170ba4240458388fa002a246c3c10015018e08880630a4d11ae024804688631844317843081db032c076431d871e032c1d24035806a1862031c483090e0c72005c0630015027e04f800a814b0294005405980b2002a02ec05d0015016e02d800a805f00bc00544078402101a0d7c16b035d11a62dc8505001502161dd808488ab055c2f7442586ee125a011c021004611aa072c29301c9101e11c82508803123c2de867a87f71a0404a43f78526140a1cec219034e05c20d5c1ab0281041e05f8627042a041c0b842f984f60fb2102c2050d8d02ee1498608811700241e180ba81130ef42da405f80be002a02bc2f9073900c6044808b0062015a1f4c1cb04310d1e339821483a305b40e8423d88d208f425040e586920394355431787d20f9c094858a85eb0bd420040c18836030216cc48d03dd084e122821282a30ff40a884068593091401641ed86a60d1a0e7c0e70b8903061de80c0826f04dc08d81bb883a160a0abc1bb02ae080418b806903da003c20e84548377055c10081f103de018c08d800b0402055c0f7811b03e2018c300819505b20b6c16783c704ca0cac3428350832b08042f482370d65055e10081cd039e10740058157032a09ec16c85ff0d1201a40f581ba832b107410081c1032a0b6c198806903d618da0cac41d02ae16dc2ff82010d12007c034800f0379055e16481eb039a01ac03480630402002c0dd8157032906ee16c8195803e003c0dd4157891a0f141ff82cf032a09941fd800f02ad0b261e2841d062e12341ff866905910c5e10081f10d4a063c16c833085931a942368194827b11b41e2844f09020b2421a40ff81fe04f20efc111000218840ef80b3062d0eee24f81a309450e461c8853e86bb110c24b434180e613641d2430b86de0fda03bc07900ee04ec005427189260ff4343867a81cb124c1a080e5080109a6246806b0c59014e13d8331031e0fb201ac3070c36125c18f818501660b1425384ad002e13342858307063e0b14138826908960c2c029803500661224212835c86170c7c162830b07761292359c6b3003d0eee29381c708960eec2444689846e1a2400f463981c6091a025c1fd0392012c0f1418d839607c431c806b031a007a376c53b0c1e14ba375c3bd097d1ba609483e88bdf106c2f74609877a1a4a2fdc261052d0416082813c8b53) (q (ReplayFast.packedGroup 6 0x120c1d9803a809b11b40b4403b876200ec0264273872e128c06885cc8423028c25e8210839316cc31f8273094e17d40e48488864f0e34231849e85ff028c36142f587320bd20cfc3bf033e0acc1aa42fb849618c2163c3ff058d0bbe1cf84be80e301c427a42c785d20d8c054802c80fb0d841b1864300f909b628a8046809b013416381e2845700cc080862483b308740d341c9839209b40ec83d8838f104c2a140d381a608aa07cc0f9026506960b681a4800b071c00242b785de0ada17bc2af06ce084610880a90ce1019e05182ed06620cac033835085e30cc416a8366847f124c11f42ed86ce0bc41b142eb86a20cb2174c2b306c10b9e2aa81c507ad0aee217842b08c60a92130c6910cea002a128c48f079a0f2c22c424d855e10ea120c1f10cb61a42056c1ef091e0fb412e80ac808b0d9c1b080e10089086e01c856a8423028c0ed82bb0155083e2da85ae83fb16d421a41db856a0f2c21a414f852a053a040c0e9055e199c1b3836101c202020cfc1670d520b241af86c2833b0acc16441698c3e0f1417c843505660ad415782c9005a19cc0d2414f85da09c2074c3c508ee03a2075c0850a69004e257850b053e0dd432781850026112c19a84d90c95036621a864d055e007a066c44508a20672063c49f0b5a0e8a040c02d02d20f7202ac59301e208c4112403d8bd6015420f81c10102031c22e8481019a15141de803d043d033604085eb00aa107c0e080c708ba1204174845f041e151a01ec0810bd6015420f81c1018e117424082eb05da0c0401482e905f61ad40fc83bd01b2025429f80890bf20324133814f01e2033401e853d064e19741b040c78bd6015435a81f901d6198406340eb89421ad4077852f03fa03ac0168193000217841ac838f093d03ae2f58055083e03ac2a280d90d7103ae040852f03fa103c2e880010bc2127c0698359033e144c1fa8547075611bc074c2b30869031e0e08251018e127a06cc3bd0b39031e10e852f0366000424d853b06d61704339827d05fd020602a86b5087e0d5c1c940558d6a07e406c85eb038214bc0fe80eb000214ec07681db04a203a412285c100aa020405180c683b714bc0fe86b501da03bc07880810ce2015401b40ed87120dbc08b40818a8617ac29780eb03b607f42f0863b0b6612ac26b80ed0b1a086c108808083b7104c297843f097a12642a381db080901561b785430c7614bc2d985e1094e1304000845d0ce2128424f85470bce034c02a82408437150c06c85eb038214bc07580010a7607f42f0863b0b6612ac26b80ed0b1a129c2608211074e128c1dd82fb04821204068841d0a8a174c2e685470a7e165c0b3816b003e0ffc157836084230e141c78361086216d42a240eb8a861ad42f581c10a5e0dac07480eb01de16341d283a9071e0bec2d984970bc200dc21f84310ce2166c2a240e98a8607e406c85eb038214bc0fe825104761644173831d0942000431d85b30bc200dc29f82df08ba14ec2188193048a151433e841d056103662a1821d0a5e12c42a380010936126429d836b06de10fc33982af06ce02a410886710871024e03c80ef01b2024c1cc80e8842f028c1b341b7859208520cec0ab06c5061e130819c81ff03fc04a41558926167a09dc1d3005a04ec30a821a823f07040aa81ba8203106c1de8475027206dc04a848107720f9a04dc5f90832047c080813b003e026c10b40a58926167c1268027014a061c10b424d8d020e7433e418b82ee106422286730bf2062c122824301fe0fec12682f68317106422281d30bf2176422281d3077a062c10a809f062d114e24f861d070a08ec1b1821506fe19ca228c3c30b9111161e0827b07cd086e055821a885b0e24190442787d2069c0c34213804e061c10943ff87320cdc01640ad86c202b41b3413f877a04fa0efc1c703bd02161c58084818b0064062403985f200e21cdc49307fd0d5600c8452856f0d5415b40af86aa02ba1b3c3670a810d8e1b18540814f029c2a040ab81561502050c0a10a810dfe1bf854087030e042a0435f86be150204ec09d0a81028e0518540815302a42a042ab855615021ccc39b0a810ace1598540866f0e642a042b5856a1502157c2af0a8107360898336833318ec0cc410784460732030c48f00c1031606281068177124c05d40c9883e0322119c01d046510961de845487ff0f1c34141838396060a1fec2010d110fde1e283fe87bb0f1437243d189260fda1e4c3bd0bdd0ee612d869486c30d842a0436586ca15021b4c3690a810e760dc84808727170424b40598d9e0162158c3c5056105560aa8207001d05060a083fc870f1b3c1a541a583a6069201cc437007210d202cc059008d04fe247813e830f04040c3418d846a063213ac275003d0be61e6865285c7192c21242c78906182a15ec3c105f100160e4800480470e3c011849e8563124c1fe42a98966127a115c19f09e902ce2c584348027061427785070456004c05985fd089504b611681cb03ea07c4100812c82fb11140be405583460152098c41102620ed4145861d0ba6034c27a405583360af201cc16b02ce015401682a9056200e215ec42b085a0ee415e82e3058e0a92164c243059105fe0bf857c86f316241104373875a0a2c21842f384020bca1aec46d09010d6612084f509ee163426d80ec822f0c7408b4357887e) (ReplayFast.packedGroup 6 0x1b7a000c00107e201640018001002e012c01d805508320ef4027806301d614ca031c0670b820c7403140678ab202142af406383660aa2027c4930b3a1394164813b004e0e640274055802e000c0008419077a05dc01d804b0ce601542ea843f031611142fc84930b3a0b2410f809b014901661b78389093e0eec18e807309860aa4190405580aa062c2c9838100cd015620c84e503a61baa025c0170d4d00ee01984f30bed005e00080170006070420c83bd028e012c01d853d06ea193c042843f0202031c1c2853f009f1674164802d01520da41b180c50599012e236844d02d208ac2fb40178382000c00083bd02ee0324001817708320ef40a38381002e00ec04f80a3042e0cac0338363030e0cec17a403b809614ba00bc419077a11b402c400584220014118867301b20abc2388086800b015401781b907fd00060028001061e14f400183cf06ea193c24d821d009e005c29b851d064204c41c28389005e14e200bc375093608740c283cf0bc200ec2a283750936075c00b831b0a8d013e1ba849b0c9e0614039831d061e148436b8531082204c42f08629058a192c18f83250906013c0ee862309b10156108802f03a20cdc1ff80d5059211c40d7403b884618a416082c507460c7c1c28307005d00e61c2802e80030004002853d0006107c10481c1028e193c1ba843f0936031c10e8385005e14bc00bc375093601cc18e81d70a8a151c1da845f0c3a15fc00b84f5061213f40cd82be805f08441b482b50566074c0db4001800a00e400085330a6e14c429c83750c9e0c840be8443071a0cd42f8861c800300042a4854f0aa20c74154838d081e00ba01cc005000611341df841f0239005e2f081ab0075001602a830f000a000c0368017068a00e429a840d0b4900e601c85e10d2e15742b2852b0776078418282a9082e129c25580630196034418884eb074e0ce4087829d029100e601c8411026206842af40398a5a1b142924017889a00e400b8135033e0e0400f406d841a153c2a584a30776165413984f4800b0154187853b000a1514030c5470262147a002c005000600e61c4844d077e161424f86c904761174326803902560af42f181d30462085202ac0550a5d01760be81ab0955016622680b280ab0704001841f0096016424a805504fa09ec0e982e10199015602c80030096070420f8113028e0d1402a823b06a201b4030832b07820dfc0614055840e107c0898495009607040a383450476197c02a8445018601741bf833080b3000c0258059013209ec13e804b0382107c066c0c30b26051c04fc0a3013d030e0e986730382107c2288147015608640d382150d9a0bec0b8409f87020bb204cc003083e02640258059038201b424783c107860734086812507be051c055809f01630e041bf801e813f0cc4066804907fe07640f3406d80060f9c1f5843f021a125c1b58331009201b40f185450a8e070c0a3845f08a502661a6809901861b7202cc1c1083e0efc226811308a2111413e80d503a619cc064809f00b20854007824b02b1012e000853a80770c14253402f8c3a174c06985128047193413a4005800a0844164833701d1005e1088005033a0d9a002c135042219cc361821502ce074c00f82b507020d9a001c543016214bc2058001075a060401d83190c220a2c31785e106e612d425c8017095a129c1c780cb0996138427384ff0946174c0b080d1019e03f41998005004614ec0258003005e04cc2f385cb053619aa025c31306de0a9c1ad402f8666128c11d83190006084409a81330ce6172c10a8259091e00bc25b4023890e03740258322800b102c01183ad03020004308862f0bc20dcc1c784b509c212240028111022a051407c82890b9504560e1803b094608ec2e3811504220d1c09ac37f089e0bda08ac5e70c0e06b2088c36f03f503f62e6853e8097045407e83950096095c25240fb842208540d382c907fe03a615983688163008c2a2402f893e1b2422e802f056a10f41b4816b07fd021e1ff836880e301c42d540238a86008c09a852f083a070404381b1092e0dac2f0863b0b66000437684a7032e104c25d84fd0a8e1ab41d78405064e09ac12a842902220aec232815c810f02c431d80870a7d02c60e0841d087e179c09e80e906060d72011c0230a85018e23382e480470c3c09a852f004605ec01d8063092e0dac24c8229044e18ec25c801709ce13fc05883db07ae099c24280fa8163045408886650162065e02682c7089e12f4121816b05fd02c6287852d07a609ac19382bb054a0574232857280c710fc2f3804d0a75008e18781350a5e0fc42d98063092e126405b84130c76129c25c80870a1a13b429281150d8205240cb8023001a0b7a043c4130932125c05b85b3094e12d41c58287000a02c41eb808703c502c62d285910346044418884670c55018e2d983f100760c6421f85e7088e11b40b4820d0a4202c420a8062826b04d40e0841d028d06c621f85e706ba11b409e85f30561051e2e88585093a17541b7843f018d04d629781350baa179c1e2843f08da10d415185b708460fc41b783890ba20c2c2c2835b077618a406782fd098504d62ea852f07e200ec18c817b0a3e11242db844700c712e427684e3022a065c0d88147026a17940ef403b8a7a00f42a1852f082616cc03184850075018e03181c88077)))) (q (q (ReplayFast.packedGroup 6 0x2401381c1083a055c05680250902117434080290002179c021827704160a32021c0010d2215c434d4029800208dc33082ca804b0004034802507fa0c0c078869f080d009600082d305a20a3200bc05f0001000e000800d000600240fc8025083215dc00b40258002003400181ff001207e409f80830a76124c01480a900aa0e141c6802508da026405d4029800200340fc81ff027e01a41a6868b0c2e14040a9836b05aa1a042d080368007000400680290012009c0fc80310382107400781b10ca2000c0ad804306a614f4028802d00a60d24346804680a701ec0af80e480a30a54355828107fd011e1a981ed06920ffc149867d0c32038423540438002014402381e90086038c06b84c480a3000420e8493008e123c34881e90b3a0a4c016834b039e036c26240478002055c0e0841d0926065402383f90921011e000803b07a2120400582d30d420cc201dc47306021202014c0090002107400681f90062011c249802900761a42023c49300f201dc36786810a0500a600681f9005200c609b80008053000401381c1083a06c40148493001a07e40188681005a0f441fb813900b606ec0f88123049205cc0da4031892600c401dc29307a218341a540318002016c02385d5014d00a6000841d092600a423982950b3a053c15c83d1056209c424784810d9e016c02383370bfe02ba008c2790111002602a800900c600ec1e7800d03fe020c29d85db066a151411e865909b20b8c35c845d092a07e40188085002100c6000806900a604a4058800100a2090411c808680230cd42ed801107160e3435b805c8023045c24f837507a90026006806303fe020c0768063001a07fc0fc80110a760cd400483cf0106176c0548385071a00c42e0849700ba110c2a3405d892e01f424d4031800200340ff81f9089a0efc02e8031046e0edc032812100de1b4c05f40098002018c00681ff003210840fc8011010614ec0548385071a0094036845d0012122c05d8501055e007c25e81bf016501b604d854280130004050806d00120f3414c80bb06860d2c1578079011a08dc35781f7087e043432782e680db02fc05a80ba80230004008806d069a18d430b850101260dac1bf82d504be007c01b86710311018e000853b01ea018a05fc2b50c860e1a05dc36906c202fc2d040b58796098c1c340a98b82045a050c02b066e0acc1b482e90cc602fc25e8108813712841c68198804b179c19a8037093212a41bb82230bb6009202bc00104020302012c4a70be20092028c00106620cb41f1827b0235005e1de8050801b005c006805700ff00f40008419077a022c013805181760552013c00108320f241798127016a08142c940178002003402b8177046e1064052801f00d60ef400b843f092e0dac198826904f61a4a00bc00100ce05dc11b8419014a007c0358051084a111434886570002106422286910dd602940bb801f00d60d4419680bf008e01fc0148027002e11741c84067800205dc11b8419014a007c0358051084a0ef41c0833104820cb413d82030d2202841a88047067a055202cc4130d39015e02b80a90bce0e4a02bc00d00b2015c0bd80a90bce126404d80a90bce019c24b409d800201a4280869b06620b5402240578002080406380a90bce003401b849906d60874062840100d21a6c0c786d306621a4416a82ed04b601141b08151013a015a063c0010152179c01b849906d61a2c062817b0136019e05485470a86088c05b83af0586176c19384a70c26019a04dc5e7006e126405b85510a9a0ebc161809a818b0004007800d040210740e0815b021a02a40e38547080a150a054c0a9001a01661f88058815302a400680810079030e236820e8103000423680ad010212f403583810a020baa040c001078a020421b81db0caa1a442bd806b02ca002a056c00108da0f140ab81fc81530034000849308da0f1423e834107360f4415a841d020a15d2040c3c5003a0dfc04040a580020ef436d409f800215dc2ea8581087e0874222814c8137013c2a6818109e102160428000801b0154006409989220ad434840878002164c18b8445091e0f0c1b6822106620f841944067894217c40be8546801b0004006849500ce1ae422e854508be151c042c3bf089a076c349400d8002003403380f5003101f611184a70c52041c012c6130941006620784170a55003602a854500020034033853b01ea08f40428519004a0efc03e844d00ba006404383ed021a147c2e085e5063a01cc0bf8496810f097407b827e80fb00041a9859300ba08dc00f83830252058c1ff807c810b000400680670a76080c01283bf089a0174018801900ca195c0b78691056a199a012c23d066a009202ec001003a0efc15781a90cce0ffc00485bb05ae0d82018c001046e007c1c18129000202b40fb40258bb619642b4805d0a8d00560008593046e007c1c18129004a1b6c1f7848f0dc20bb2006c54500ce14ec000806d06320f3c07a8519009e08f419a85db0cb215a414f84c909ba13ec274851f001a052c018812f010a005411182530742126a042c04f02320522036c00104060d340f9403b8a7619bc01d40678a76018e373803b8a861b2c01d854480ab013c1b7842c809f0754000404b845e0a8201ec53f010a14f2000c03d000100ee19a85db06e5005e20c84450bf20a5c07f40038272) (ReplayFast.packedGroup 5 0x158c34c86e2800f00a4001802d00b200842e180070a850086001802d00be113c01040438172010a02cc5e7087e00860018059002600b401580290382008402f806d00ee01cc28882ad0286003c23d815880b7016c05882f080fb00b4248400185de000203dc427000101e610d800080ef09440004075847e0002039c261000101be2c1800080db04b4000402180420002035c1830001002e005800080d3022c000406587d20002031c1570001017e0ca800080bb0634000405b84660002027c04f09e101661f9800080a70a3400040518b620002024c4f90001011e0798000808b161c0004043898a0002020c06b000100f62b58000807307d4000403583e20002016c1cb000100ae116800080530804000401d8002072c1df80bd021611a200dc001042205b40e883cd046a113c126401380aa000400d8003045a072c16e82030db207c40f2805b04f2115c044801d03de040c35d8083055612441328285092a002419f829104260d84016836b032600641e780290936013c18e80730026169c2a24029800608242918557026215640048494804f00041838003045a072c04b402580060824012805500190096027803708821a7405b84a9075e060413784f08037000400186bb010614f400d80350019006e2f3864e801b0004001822d042215ac11d803909450026000822d039603ea003c0010c8a1262001c007001a07fc0048003007a00340fc801b0832027c033401b80aa020401b85e706d6126410e809c800f00040048027001a07e401881c1083a000c003800f06a206f40ad801b0a7a0dd401b8497087e030a00dc001004e02b42f385d500360dfc1bc401b8002065400f81eb07020cb2003c0030012009c0e0800d03f200941a78029000e117434084a104760b2c10e8440800f00ac0048027004a00340fc8003069e00a400382db059e0a0c00d8045000200ac0048027004a00340fc8003069e00a42f3800705b60b3c018869100b6010c02085d506cd010e0008091049e1a8a003c02b0382002420e848105a20b4c01d85b5001a07e40188003004a0d3c014801d02e6006c013800701de010c022c3c70bce1754000800d03f201141328285080600dc02c86470d39010e000805b00ea0242003c41d005a04e40da83fb047619e40038315094500ae0008009004e000c00681f9004a0d3c0148031083a08dc01585ff08b60ff41c18123037a012402d811f05b2023c1e38139044a091c0a0823b01ce037c1b286190b56154a015c001046e0704240830300561a7c0ba84c501e2064400f40298002070420e80c3027a12f411b806501e21b44203809107ee18e2012c0010006)) (q (ReplayFast.packedGroup 4 0x3c3288031005600b41e280090422030c017803d00ca12f414184330a2a0c3413280168033000c0158013005a011401a803f00f500360068007800e00640004007800e006e0238002800f1b9c00040058006011c0158013005a10640bb80a5003e001c020818b00720f941a8832e80030154002800100fe00140338000801700b402b83bd00661064226846d020a044c0268435012a17742b382b6800f00b43754005800a15140018001008e0824030400580020efc2268003008e0154002849500390006012800b000200dc1b586bd00a50006003800b0bce000c2ea8493005a01f40008075078e02ac02d400d800600ac009802d083a017c0e0806300760b2402182148017000c0158007078a11b4326800b089e12f402e804100da092c2e7400b8c9a01e417c82c900da01040114007800e150c2e185e70006082424b849903020b0c05b804e800f001c010800d0026000c10480270a3615540e285570aa60a3c3248070800f001c001802d0042125428280590ce2006c24b843f05f2002c024806d0496012a00dc49506de006a02cc02b00d609140d2401b800600b4282802b0026084400d802f00de09b2010c00300aa0022003c0070a7a0084003853d001a009e1b880268043170c2f380030412125c1be837b0932013c0c081790ac2) (q (ReplayFast.packedGroup 1 0x14000840900d20294009805500a2028c055859300220052002c009000a001a004c00902f60002004c01b001a14f401380290032004c0148003000e) (ReplayFast.packedGroup 0 0x60024003800b0056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437108 : (runProg 5 (evenMask 217) (s2437108,get4 s2437108 0) p2437108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h100 h105 h120 h122 h125 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4064 u27 27) u32 32) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u48 := (R (R (R Z4069 u27 27) u91 91) u112 112)
  have u60 := (R (R (R Z4074 u27 27) u91 91) u124 124)
  have u62 := (R (R (R Z4075 u27 27) u91 91) u126 126)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have good : Claims4 f s2437108 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1412 96),Z2643,(R u1 Z15 1)⟩,⟨(R (R Z526 u67 67) u91 91),(R (R Z1742 u66 66) u100 100),(R u120 Z2908 120),(R (R Z526 u67 67) u91 91)⟩,⟨(R u65 Z824 65),(R u120 Z2040 120),Z3697,(R u65 Z824 65)⟩,⟨(R u6 Z1074 6),Z2362,(R u6 Z1074 6),(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z295 7),(R u62 Z1488 62),(R (R Z2697 u100 100) u124 124),(R u7 Z295 7)⟩,⟨Z613,(R (R (R u36 Z1825 36) u44 44) u164 164),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z613⟩,⟨Z880,(R (R (R Z2140 u44 44) u58 58) u170 170),Z4034,Z880⟩,⟨(R u7 Z1129 7),(R u48 Z2450 48),(R u7 Z1129 7),(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1555 u27 27) u32 32),(R u62 Z2758 62),(R u65 Z405 65)⟩,⟨(R u70 Z676 70),(R u6 Z1921 6),Z3386,(R u70 Z676 70)⟩,⟨(R (R Z949 u67 67) u91 91),Z2214,(R (R Z4068 u27 27) u91 91),(R (R Z949 u67 67) u91 91)⟩,⟨(R u120 (R u96 Z1207 96) 120),(R u121 Z2522 121),(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩⟩,⟨⟨Z454,(R u65 Z1679 65),Z2819,Z454⟩,⟨(R u71 Z727 71),(R u7 Z1968 7),Z3501,(R u71 Z727 71)⟩,⟨(R Z1028 u5 5),(R (R Z2323 u105 105) u125 125),Z4147,(R Z1028 u5 5)⟩,⟨(R (R Z1292 u58 58) u154 154),Z2577,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,Z2647,(R u65 Z33 65)⟩,⟨(R (R Z552 u44 44) u140 140),(R u36 Z1749 36),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R Z552 u44 44) u140 140)⟩,⟨(R u65 Z837 65),(R u57 Z2072 57),Z3816,(R u65 Z837 65)⟩,⟨(R u70 Z1093 70),(R u63 (R u48 Z2385 48) 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z312 71),(R u62 Z1500 62),(R (R Z2721 u61 61) u181 181),(R u71 Z312 71)⟩,⟨Z622,Z1881,Z3319,Z622⟩,⟨Z889,Z2158,Z4041,Z889⟩,⟨(R u71 Z1152 71),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R u71 Z1152 71),(R u71 Z1152 71)⟩⟩,⟨⟨Z421,(R u128 (R u96 Z1617 96) 128),(R u62 Z2771 62),Z421⟩,⟨(R u7 Z691 7),(R u70 Z1935 70),Z3413,(R u7 Z691 7)⟩,⟨(R Z975 u148 148),(R Z2220 u105 105),Z4079,(R Z975 u148 148)⟩,⟨(R u57 Z1226 57),(R u121 Z2529 121),(R u57 Z1226 57),(R u57 Z1226 57)⟩⟩,⟨⟨Z463,(R u36 Z1695 36),(R u63 Z2824 63),Z463⟩,⟨Z735,(R u71 Z1988 71),Z3545,Z735⟩,⟨Z1043,(R (R Z2328 u105 105) u125 125),Z1043,Z1043⟩,⟨Z1300,(R Z2589 u122 122),Z1300,Z1300⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1462,(R u60 Z2656 60),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z576,Z1783,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z576⟩,⟨Z854,(R u57 Z2080 57),Z3824,Z854⟩,⟨Z1105,(R u63 Z2394 63),Z1105,Z1105⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1510 96),(R (R Z2726 u61 61) u181 181),(R u1 Z370 1)⟩,⟨(R u6 Z647 6),Z1890,Z3372,(R u6 Z647 6)⟩,⟨Z905,(R (R Z2168 u105 105) u122 122),Z4049,Z905⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),(R u57 Z2496 57),(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩⟩,⟨⟨Z440,(R u96 Z1634 96),(R u120 Z2783 120),Z440⟩,⟨(R u7 Z703 7),(R u70 Z1944 70),Z3441,(R u7 Z703 7)⟩,⟨Z981,(R (R (R Z2274 u100 100) u112 112) u124 124),Z4085,Z981⟩,⟨(R u121 Z1260 121),Z2548,(R u121 Z1260 121),(R u121 Z1260 121)⟩⟩,⟨⟨Z481,(R u36 Z1707 36),(R u120 Z2836 120),Z481⟩,⟨(R u96 Z777 96),(R u71 Z1999 71),Z3602,(R u96 Z777 96)⟩,⟨(R Z1053 u69 69),(R u62 Z2335 62),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1318 u122 122),Z2594,(R Z1318 u122 122),(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1479 u125 125),(R u120 Z2674 120),(R u70 Z277 70)⟩,⟨(R Z602 u5 5),(R (R Z1795 u67 67) u100 100),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R Z602 u5 5)⟩,⟨(R Z870 u2 2),Z2117,(R (R Z4017 u27 27) u91 91),(R Z870 u2 2)⟩,⟨(R u7 Z1120 7),Z2419,(R u7 Z1120 7),(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1519 96),(R Z2750 u125 125),(R u1 Z379 1)⟩,⟨(R u70 Z661 70),(R Z1901 u69 69),Z3378,(R u70 Z661 70)⟩,⟨Z931,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4058,Z931⟩,⟨(R u120 (R u96 Z1198 96) 120),(R u57 Z2505 57),(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩⟩,⟨⟨Z448,(R u1 Z1655 1),(R u120 Z2792 120),Z448⟩,⟨(R u71 Z720 71),(R u70 Z1950 70),Z3472,(R u71 Z720 71)⟩,⟨Z1002,(R (R Z2299 u61 61) u173 173),Z4118,Z1002⟩,⟨Z1277,(R (R Z2565 u58 58) u178 178),Z1277,Z1277⟩⟩,⟨⟨Z507,Z1725,Z2845,Z507⟩,⟨(R u1 Z806 1),(R u71 Z2004 71),Z3613,(R u1 Z806 1)⟩,⟨(R u6 Z1065 6),(R u62 (R u48 Z2345 48) 62),(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1375,Z2633,Z1375,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z1413 96),Z2644,(R u1 Z17 1)⟩,⟨Z527,(R (R Z1745 u66 66) u100 100),(R u57 Z2926 57),Z527⟩,⟨(R u65 Z828 65),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3703,(R u65 Z828 65)⟩,⟨(R u6 Z1076 6),(R (R Z2381 u112 112) u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z296 7),(R u62 Z1490 62),Z2700,(R u7 Z296 7)⟩,⟨Z616,Z1852,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z616⟩,⟨Z882,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4037,Z882⟩,⟨(R u7 Z1130 7),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R u7 Z1130 7),(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z408 65),(R u96 Z1562 96),(R u62 Z2761 62),(R u65 Z408 65)⟩,⟨(R u70 Z677 70),(R u6 Z1923 6),Z3388,(R u70 Z677 70)⟩,⟨(R (R Z950 u67 67) u91 91),(R Z2217 u105 105),(R (R Z4070 u27 27) u91 91),(R (R Z950 u67 67) u91 91)⟩,⟨Z1216,(R u121 Z2523 121),Z1216,Z1216⟩⟩,⟨⟨Z457,(R u65 Z1682 65),(R u63 Z2820 63),Z457⟩,⟨(R u71 Z729 71),(R u7 Z1973 7),Z3505,(R u71 Z729 71)⟩,⟨Z1034,(R (R Z2325 u105 105) u125 125),Z4148,Z1034⟩,⟨(R (R Z1293 u58 58) u154 154),Z2583,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1450 u61 61) u157 157),(R u60 Z2649 60),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z553 u44 44) u140 140),(R u36 Z1752 36),(R u121 Z2936 121),(R (R Z553 u44 44) u140 140)⟩,⟨Z840,(R u57 Z2074 57),Z3817,Z840⟩,⟨(R u70 Z1100 70),(R u63 (R u48 Z2388 48) 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1502 u32 32),(R (R Z2722 u61 61) u181 181),(R u71 Z313 71)⟩,⟨Z625,Z1883,Z3320,Z625⟩,⟨(R Z892 u66 66),(R (R Z2164 u105 105) u122 122),Z4042,(R Z892 u66 66)⟩,⟨(R u71 Z1153 71),Z2488,(R u71 Z1153 71),(R u71 Z1153 71)⟩⟩,⟨⟨Z424,(R u128 (R u96 Z1620 96) 128),(R Z2776 u56 56),Z424⟩,⟨(R u7 Z694 7),(R u70 Z1938 70),Z3415,(R u7 Z694 7)⟩,⟨(R Z976 u148 148),(R Z2222 u105 105),Z4080,(R Z976 u148 148)⟩,⟨(R u121 Z1249 121),(R u121 Z2531 121),(R u121 Z1249 121),(R u121 Z1249 121)⟩⟩,⟨⟨Z466,(R u36 Z1696 36),(R Z2829 u56 56),Z466⟩,⟨Z739,(R u71 Z1991 71),Z3546,Z739⟩,⟨Z1045,Z2329,Z1045,Z1045⟩,⟨Z1303,(R Z2591 u122 122),Z1303,Z1303⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z1476 u125 125),(R u60 (R u36 Z2661 36) 60),(R u6 Z262 6)⟩,⟨Z578,Z1786,(R u121 Z3039 121),Z578⟩,⟨Z856,(R u57 Z2081 57),Z3854,Z856⟩,⟨Z1110,Z2395,Z1110,Z1110⟩⟩,⟨⟨(R u1 Z373 1),Z1512,Z2736,(R u1 Z373 1)⟩,⟨(R u6 Z650 6),Z1892,Z3373,(R u6 Z650 6)⟩,⟨(R (R Z919 u3 3) u27 27),Z2170,Z4052,(R (R Z919 u3 3) u27 27)⟩,⟨(R u96 Z1191 96),(R u57 Z2497 57),(R u96 Z1191 96),(R u96 Z1191 96)⟩⟩,⟨⟨(R Z442 u2 2),(R u1 Z1644 1),Z2785,(R Z442 u2 2)⟩,⟨(R u7 Z706 7),(R u70 Z1946 70),Z3445,(R u7 Z706 7)⟩,⟨Z999,(R (R (R Z2275 u100 100) u112 112) u124 124),Z4113,Z999⟩,⟨(R u121 Z1261 121),Z2551,(R u121 Z1261 121),(R u121 Z1261 121)⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z1710,(R u120 Z2838 120),(R (R Z500 u3 3) u27 27)⟩,⟨(R (R Z787 u72 72) u112 112),(R u71 Z2000 71),Z3606,(R (R Z787 u72 72) u112 112)⟩,⟨(R Z1055 u69 69),(R u62 Z2339 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨(R Z1319 u122 122),(R (R Z2615 u59 59) u179 179),(R Z1319 u122 122),(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1480 u125 125),Z2677,(R u70 Z278 70)⟩,⟨Z609,(R u36 Z1800 36),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z609⟩,⟨Z873,Z2124,Z4021,Z873⟩,⟨(R u7 Z1124 7),Z2421,(R u7 Z1124 7),(R u7 Z1124 7)⟩⟩,⟨⟨(R u1 Z386 1),Z1534,(R Z2751 u125 125),(R u1 Z386 1)⟩,⟨(R u70 Z664 70),(R u6 Z1912 6),Z3380,(R u70 Z664 70)⟩,⟨Z937,Z2202,(R (R Z4063 u27 27) u91 91),Z937⟩,⟨(R u96 Z1200 96),(R u57 Z2506 57),(R u96 Z1200 96),(R u96 Z1200 96)⟩⟩,⟨⟨Z450,(R u65 Z1670 65),(R Z2804 u126 126),Z450⟩,⟨(R u71 Z721 71),(R u70 Z1951 70),Z3473,(R u71 Z721 71)⟩,⟨Z1003,(R (R Z2300 u61 61) u173 173),Z4123,Z1003⟩,⟨Z1280,(R (R Z2567 u58 58) u178 178),Z1280,Z1280⟩⟩,⟨⟨Z513,Z1727,(R u128 (R u120 Z2890 120) 128),Z513⟩,⟨(R u1 Z811 1),Z2011,Z3633,(R u1 Z811 1)⟩,⟨(R u6 Z1067 6),(R u62 Z2346 62),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u60 Z1390 60),Z2639,(R u60 Z1390 60),(R u60 Z1390 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1415,Z2645,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z528,Z1746,(R u57 Z2927 57),Z528⟩,⟨(R u65 Z830 65),(R u57 Z2067 57),Z3756,(R u65 Z830 65)⟩,⟨(R u6 Z1077 6),Z2382,(R u6 Z1077 6),(R u6 Z1077 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u62 Z1491 62),Z2706,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z618,(R Z1874 u5 5),Z3317,Z618⟩,⟨Z884,(R (R (R Z2143 u44 44) u58 58) u170 170),Z4038,Z884⟩,⟨(R u71 Z1148 71),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u71 Z1148 71),(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z411 65),(R u96 Z1563 96),(R u62 Z2762 62),(R u65 Z411 65)⟩,⟨(R u70 Z679 70),(R u6 Z1924 6),Z3390,(R u70 Z679 70)⟩,⟨Z951,(R Z2218 u105 105),(R (R Z4071 u27 27) u91 91),Z951⟩,⟨(R u57 Z1223 57),(R u121 Z2525 121),(R u57 Z1223 57),(R u57 Z1223 57)⟩⟩,⟨⟨Z459,(R Z1687 u105 105),(R u63 Z2821 63),Z459⟩,⟨(R u71 Z730 71),(R u7 Z1977 7),Z3517,(R u71 Z730 71)⟩,⟨Z1037,(R Z2326 u125 125),Z4153,Z1037⟩,⟨(R (R Z1294 u58 58) u154 154),Z2586,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z1451 u61 61) u157 157),Z2651,(R u36 Z161 36)⟩,⟨Z557,(R u36 Z1754 36),(R u121 Z2938 121),Z557⟩,⟨Z845,(R u57 Z2076 57),Z3818,Z845⟩,⟨(R u70 Z1102 70),(R u63 (R u48 Z2390 48) 63),(R u70 Z1102 70),(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1508 96),(R (R Z2724 u61 61) u181 181),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z627 u69 69),Z1884,Z3321,(R Z627 u69 69)⟩,⟨(R Z894 u66 66),(R (R Z2166 u105 105) u122 122),Z4043,(R Z894 u66 66)⟩,⟨(R u71 Z1155 71),(R u57 Z2490 57),(R u71 Z1155 71),(R u71 Z1155 71)⟩⟩,⟨⟨Z431,(R u128 (R u96 Z1622 96) 128),(R u120 Z2780 120),Z431⟩,⟨(R u7 Z695 7),(R u70 Z1940 70),Z3417,(R u7 Z695 7)⟩,⟨(R Z977 u148 148),Z2253,Z4083,(R Z977 u148 148)⟩,⟨(R u121 Z1251 121),(R u121 Z2532 121),(R u121 Z1251 121),(R u121 Z1251 121)⟩⟩,⟨⟨(R Z468 u66 66),Z1701,(R u120 Z2833 120),(R Z468 u66 66)⟩,⟨(R (R Z760 u8 8) u32 32),(R u71 Z1993 71),Z3550,(R (R Z760 u8 8) u32 32)⟩,⟨Z1048,(R u48 Z2331 48),Z1048,Z1048⟩,⟨Z1312,(R Z2592 u122 122),Z1312,Z1312⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1477 u125 125),(R u60 Z2662 60),(R u6 Z263 6)⟩,⟨Z579,Z1789,(R (R (R Z3050 u91 91) u124 124) u127 127),Z579⟩,⟨Z860,(R u57 Z2083 57),Z3866,Z860⟩,⟨(R u7 Z1116 7),(R u63 Z2399 63),(R u7 Z1116 7),(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1513,(R Z2747 u125 125),(R u1 Z376 1)⟩,⟨(R u6 Z651 6),Z1895,Z3375,(R u6 Z651 6)⟩,⟨(R (R Z924 u3 3) u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4053,(R (R Z924 u3 3) u27 27)⟩,⟨(R u96 Z1194 96),(R u57 Z2499 57),(R u96 Z1194 96),(R u96 Z1194 96)⟩⟩,⟨⟨(R Z443 u2 2),(R u1 Z1647 1),Z2786,(R Z443 u2 2)⟩,⟨(R u71 Z714 71),(R u70 Z1947 70),Z3446,(R u71 Z714 71)⟩,⟨Z1000,Z2276,Z4116,Z1000⟩,⟨Z1269,(R (R Z2562 u58 58) u178 178),Z1269,Z1269⟩⟩,⟨⟨Z501,(R Z1718 u2 2),(R u120 Z2839 120),Z501⟩,⟨(R u1 Z798 1),(R u71 Z2002 71),Z3610,(R u1 Z798 1)⟩,⟨(R Z1056 u69 69),(R u62 (R u48 Z2341 48) 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨(R Z1320 u122 122),(R (R Z2616 u59 59) u179 179),(R Z1320 u122 122),(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1481,(R u120 Z2680 120),(R u70 Z279 70)⟩,⟨Z610,(R u36 Z1806 36),(R u63 Z3231 63),Z610⟩,⟨Z875,Z2126,Z4032,Z875⟩,⟨(R u7 Z1126 7),(R (R Z2433 u112 112) u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u63 Z1549 63),(R Z2752 u125 125),(R u65 Z396 65)⟩,⟨(R u70 Z667 70),(R u6 Z1914 6),Z3382,(R u70 Z667 70)⟩,⟨(R (R Z945 u67 67) u91 91),Z2205,(R (R Z4066 u27 27) u91 91),(R (R Z945 u67 67) u91 91)⟩,⟨(R u120 Z1202 120),(R u121 Z2516 121),(R u120 Z1202 120),(R u120 Z1202 120)⟩⟩,⟨⟨Z451,(R u65 Z1673 65),Z2806,Z451⟩,⟨(R u71 Z723 71),(R u7 Z1965 7),Z3489,(R u71 Z723 71)⟩,⟨(R Z1025 u5 5),(R (R Z2301 u61 61) u173 173),Z4126,(R Z1025 u5 5)⟩,⟨Z1286,Z2573,Z1286,Z1286⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1736,(R u128 (R u120 Z2896 120) 128),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z814 u145 145),(R u48 Z2013 48),Z3661,(R Z814 u145 145)⟩,⟨(R u6 Z1069 6),(R u62 Z2348 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u60 Z1391 60),Z2641,(R u60 Z1391 60),(R u60 Z1391 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1418 96),Z2646,(R u65 Z32 65)⟩,⟨(R (R Z550 u44 44) u140 140),(R u36 Z1748 36),(R u57 Z2928 57),(R (R Z550 u44 44) u140 140)⟩,⟨(R u65 Z835 65),(R u57 Z2070 57),Z3810,(R u65 Z835 65)⟩,⟨(R u70 Z1089 70),(R u48 Z2384 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z311 71),(R u62 Z1499 62),Z2707,(R u71 Z311 71)⟩,⟨Z619,(R Z1875 u5 5),Z3318,Z619⟩,⟨Z886,Z2154,Z4039,Z886⟩,⟨(R u71 Z1150 71),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R u71 Z1150 71),(R u71 Z1150 71)⟩⟩,⟨⟨(R Z417 u105 105),(R (R Z1586 u91 91) u127 127),(R u62 Z2770 62),(R Z417 u105 105)⟩,⟨Z682,(R u6 Z1925 6),Z3412,Z682⟩,⟨(R Z973 u148 148),(R Z2219 u105 105),(R (R Z4072 u27 27) u91 91),(R Z973 u148 148)⟩,⟨(R u57 Z1225 57),(R u121 Z2528 121),(R u57 Z1225 57),(R u57 Z1225 57)⟩⟩,⟨⟨Z460,Z1693,(R u63 Z2823 63),Z460⟩,⟨(R u71 Z732 71),(R u7 Z1978 7),Z3524,(R u71 Z732 71)⟩,⟨Z1039,(R (R Z2327 u105 105) u125 125),Z1039,Z1039⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z2588 u122 122),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z1453 u61 61) u157 157),(R u60 (R u36 Z2655 36) 60),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z564,Z1763,(R u121 Z2943 121),Z564⟩,⟨Z847,(R u57 Z2078 57),Z3823,Z847⟩,⟨(R u70 Z1103 70),(R u63 (R u48 Z2392 48) 63),(R u70 Z1103 70),(R u70 Z1103 70)⟩⟩,⟨⟨Z368,(R u96 Z1509 96),(R (R Z2725 u61 61) u181 181),Z368⟩,⟨(R Z630 u69 69),Z1886,Z3328,(R Z630 u69 69)⟩,⟨Z902,(R (R Z2167 u105 105) u122 122),(R (R Z4048 u27 27) u91 91),Z902⟩,⟨Z1158,(R u57 Z2493 57),Z1158,Z1158⟩⟩,⟨⟨Z437,(R u128 (R u96 Z1629 96) 128),(R u120 Z2782 120),Z437⟩,⟨(R u7 Z700 7),(R u70 Z1941 70),Z3427,(R u7 Z700 7)⟩,⟨Z980,(R (R (R Z2270 u100 100) u112 112) u124 124),Z4084,Z980⟩,⟨(R u121 Z1252 121),Z2541,(R u121 Z1252 121),(R u121 Z1252 121)⟩⟩,⟨⟨(R Z469 u66 66),(R u36 Z1705 36),(R u120 Z2835 120),(R Z469 u66 66)⟩,⟨(R u96 Z771 96),(R u71 Z1997 71),Z3598,(R u96 Z771 96)⟩,⟨(R Z1051 u69 69),(R u62 (R u48 Z2332 48) 62),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1317 u122 122),(R Z2593 u122 122),(R Z1317 u122 122),(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1478 u125 125),(R u60 (R u36 Z2667 36) 60),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z580,(R (R Z1794 u67 67) u100 100),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z580⟩,⟨(R Z868 u2 2),Z2086,Z3868,(R Z868 u2 2)⟩,⟨(R u7 Z1118 7),(R u63 Z2401 63),(R u7 Z1118 7),(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z377 1),(R u96 Z1518 96),(R Z2748 u125 125),(R u1 Z377 1)⟩,⟨(R u6 Z653 6),(R Z1900 u69 69),Z3376,(R u6 Z653 6)⟩,⟨Z928,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4057,Z928⟩,⟨(R u120 Z1196 120),(R u57 Z2503 57),(R u120 Z1196 120),(R u120 Z1196 120)⟩⟩,⟨⟨(R Z446 u2 2),(R u1 Z1649 1),(R u120 Z2791 120),(R Z446 u2 2)⟩,⟨(R u71 Z717 71),(R u70 Z1949 70),Z3470,(R u71 Z717 71)⟩,⟨Z1001,Z2283,Z4117,Z1001⟩,⟨Z1275,(R (R Z2563 u58 58) u178 178),Z1275,Z1275⟩⟩,⟨⟨Z504,Z1724,Z2844,Z504⟩,⟨(R u1 Z802 1),(R u71 Z2003 71),Z3611,(R u1 Z802 1)⟩,⟨(R u6 Z1063 6),(R u62 (R u48 Z2343 48) 62),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1321 u122 122),(R (R Z2618 u59 59) u179 179),(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1486,(R u120 Z2686 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z612,(R (R (R u36 Z1824 36) u44 44) u164 164),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z612⟩,⟨Z878,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4033 u27 27) u91 91),Z878⟩,⟨(R u7 Z1127 7),(R u48 Z2439 48),(R u7 Z1127 7),(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z399 65),(R u63 Z1550 63),Z2753,(R u65 Z399 65)⟩,⟨(R u70 Z668 70),(R u6 Z1915 6),Z3384,(R u70 Z668 70)⟩,⟨(R (R Z948 u67 67) u91 91),Z2213,(R (R Z4067 u27 27) u91 91),(R (R Z948 u67 67) u91 91)⟩,⟨(R u120 (R u96 Z1204 96) 120),(R u121 Z2519 121),(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩⟩,⟨⟨Z453,(R u65 Z1676 65),(R u63 Z2817 63),Z453⟩,⟨(R u71 Z726 71),(R u7 Z1967 7),Z3491,(R u71 Z726 71)⟩,⟨(R Z1027 u5 5),Z2311,Z4127,(R Z1027 u5 5)⟩,⟨(R (R Z1291 u58 58) u154 154),Z2574,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z1741 u66 66) u100 100),(R u128 (R u120 Z2900 120) 128),(R (R Z525 u67 67) u91 91)⟩,⟨(R u65 Z821 65),(R u48 (R u36 Z2022 36) 48),Z3670,(R u65 Z821 65)⟩,⟨(R u6 Z1073 6),Z2360,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u60 Z1395 60),Z2642,(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2437108 ok2437108)
