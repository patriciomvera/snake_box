import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104060407996) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 1572997) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 139103322218701)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 1573009) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 9445746396616225063072)) (node (node (lf 253975) (lf 3391803) (lf 253975) (lf 253975)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3342691) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 5570617367) (lf 9372026984762097385646))) (node (node (node (lf 873787397950718084) (lf 1153061708313116862) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 2031749) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744825) (lf 6510338079)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 2031761) (lf 102816082649251) (lf 102816082649251)) (lf 57729259987013) (lf 13134568226422340206628)) (node (node (lf 119307280507017) (lf 3211591) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855234388183685070992) (lf 17047224446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 52233044189211) (lf 132507192074417))) (node (node (node (lf 1368199) (lf 141303956250817) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 12483354682) (lf 6912598055) (lf 6912598055)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16644243480) (lf 11611234469) (lf 11611234469)) (lf 14698520779) (lf 61029808365639)) (node (node (lf 50031738740763) (lf 3342673) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1080978823360118928) (lf 15906676909)) (node (node (lf 53328528793625) (lf 3449251) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 122060489179290) (lf 811059))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 16107233392) (lf 26940786647049) (lf 26940786647049)) (lf 55530505150531) (lf 123710025212113)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 14027432139) (lf 57731273498697)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228276263) (lf 131956697071716) (lf 4228276263) (lf 4228276263)) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 2617548835) (lf 3539327) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 68725718556701) (lf 136904835801273)))) (node (node (node (node (lf 286739) (lf 210015244632158) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 9298167940976811344076)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 14228267092) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 6913024067)) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126800) (lf 16644522042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449731143) (lf 1080992019110461608)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 188021991850006) (lf 62129856913489))) (node (node (node (lf 303109) (lf 141304359002305) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171361) (lf 8523604059)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 17046839422) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754491495030974873608) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 15301640264) (lf 3557187619) (lf 3557187619)) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 10805829783) (lf 3408241) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 12765570287955625000986) (lf 132507057856689))) (node (node (node (lf 79790579942186610048679940) (lf 9482770506746634698944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 1105992) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 1144037465621479582)) (node (node (lf 29139004497941) (lf 3375401) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 14698504387) (lf 13208364209916567371846)) (node (node (lf 10404369013426501156891) (lf 3473749) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 126458467762266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6107603027) (lf 132507057823949)) (node (node (lf 106113677910173) (lf 3391869) (lf 106113677910173) (lf 106113677910173)) (lf 11658900734477227884572) (lf 68725987057755) (lf 2040039))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 89464347790445215167578120) (lf 16912539772) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 4093878299) (lf 3244383) (lf 4093878299) (lf 4093878299)) (node (lf 1396146674166186006) (lf 131956831289446) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 12544200348022960848916) (lf 16175194343)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 139100905971869) (lf 123709890978005) (lf 208915598770268)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 15033475168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866527) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747488291) (lf 15033573472) (lf 32438747488291) (lf 32438747488291)) (lf 6912794691) (lf 57731139264549)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 14228652116) (lf 106114751783081) (lf 106114751783081)) (lf 14966989007) (lf 16040960171)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 123709622493337) (lf 13577312605488242360368))) (node (node (node (lf 1351813) (lf 141304358772929) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 1187975) (lf 25841275035683) (lf 25841275035683)) (lf 7121298999747529801888) (lf 8523604047)) (node (node (lf 3422773267) (lf 3244321) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 12886147096) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417811) (lf 16912449608) (lf 417811) (lf 417811)) (lf 62128917192777) (lf 13429734148748914294828)) (node (node (lf 12819095707) (lf 3506545) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 122610379350219) (lf 132506789224625))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 1035923583082487942) (lf 14630838362) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 83417800140907063963435012) (lf 3506473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 139652607492186) (lf 103366442524820) (lf 103366442524820)) (lf 680003) (lf 139104127590605)) (node (node (lf 123708011454623) (lf 3506557) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 68725718605901) (lf 17249018073))) (node (node (node (lf 647185) (lf 3211529) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 10201735192) (lf 97318121824393) (lf 97318121824393)) (lf 97926681115943859833552900) (lf 123709890961569)) (node (node (lf 7822230220957885309060) (lf 3522869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 15906480325) (lf 62129453998121)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (node (lf 3825639465) (lf 16644964464) (lf 3825639465) (lf 3825639465)) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 121510733455565) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 17114718431) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287591070) (lf 69825498701915)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 11745468587) (lf 15436226662) (lf 11745468587) (lf 11745468587)) (lf 113263053914246) (lf 59930430971973)) (node (node (lf 10330428900450345598996) (lf 3227973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 15436611686) (lf 132503030833321) (lf 132503030833321)) (lf 16040714443) (lf 15973843114)) (node (node (lf 6375612447) (lf 3539303) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 123159866671256) (lf 132507192107217))) (node (node (node (lf 319495) (lf 141304224686305) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 11275395112) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933327044768) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 32437673631771) (lf 3342667) (lf 32437673631771) (lf 32437673631771)) (node (lf 29140480991253) (lf 125358553464916) (lf 29140480991253) (lf 29140480991253)) (lf 132505178595533) (lf 16175177933)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 122060556427466) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 3260675) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 15301927012) (lf 31338833174565) (lf 31338833174565)) (lf 42336097181763) (lf 12986944728738600452128)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 16040911047)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825623063) (lf 16644833376) (lf 3825623063) (lf 3825623063)) (lf 1744981) (lf 69826572574823)) (node (node (lf 123708011454617) (lf 3408255) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 53332555767837) (lf 16711884985))) (node (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 12080783412) (lf 128105521160357) (lf 128105521160357)) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 2080579607) (lf 3473719) (lf 2080579607) (lf 2080579607)) (node (lf 12819226791) (lf 12886425658) (lf 12819226791) (lf 12819226791)) (lf 5436465227) (lf 136905372803303)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703145) (lf 17047683198) (lf 106115288703145) (lf 106115288703145)) (lf 120960574849172) (lf 16040911055)) (node (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 139103053766813) (lf 140754468831452))))) (node (node (node (node (node (lf 155655) (lf 1153060608667254972) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 589829) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 139103322218653)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 589841) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964839556) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3440955) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (lf 6375989323) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 6375923735) (lf 1974385))) (node (node (node (lf 1089541) (lf 141304359002361) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 16912449541) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 69825498701903)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 11745452195) (lf 16912449553) (lf 11745452195) (lf 11745452195)) (lf 40136939708425) (lf 13134550210374361710628)) (node (node (lf 119309428007063) (lf 3342663) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497320592) (lf 14227767368) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1712209) (lf 68727060930661)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 51133398278219) (lf 141303419363537))) (node (node (node (lf 1630343) (lf 141303956119745) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 1572871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3375445) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1080987069898670224) (lf 16980484301)) (node (node (lf 53328528777241) (lf 3187075) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 1810525) (lf 679987))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 57728185999397) (lf 2031623) (lf 57728185999397) (lf 57728185999397)) (lf 55531042021443) (lf 123710025212065)) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 12886376500) (lf 7449468971) (lf 7449468971)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 1286173) (lf 3178845) (lf 1286173) (lf 1286173)) (node (lf 4228177943) (lf 16644866148) (lf 4228177943) (lf 4228177943)) (lf 1531274456545771588) (lf 69826438291535)) (node (node (lf 2885984291) (lf 57349) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 1153058409375531192)))) (node (node (node (node (lf 548883) (lf 210015244632126) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 8265136760400524181660)) (node (node (lf 1433759) (lf 3473683) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 14630469649) (lf 1400875) (lf 1400875)) (lf 5302198343) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124826914660876304) (lf 138550948364346) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7449862223) (lf 1117020816129425576)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 188022797156374) (lf 13577312605488510992464))) (node (node (node (lf 565253) (lf 141304358969537) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 139271) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197728441) (lf 6376087583)) (node (node (lf 3422724115) (lf 3490077) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 12101532526851584983048) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3457353) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 15435874376) (lf 3557187603) (lf 3557187603)) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 12819112095) (lf 3441009) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 12765570287955624935450) (lf 141303419347153))) (node (node (node (lf 79791760533807327459983364) (lf 9482770504547611443392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 14227767303) (lf 127005338427555) (lf 127005338427555)) (lf 6644392003) (lf 1144037465621381278)) (node (node (lf 46731190542357) (lf 3408169) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 12886278184) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 87421711769747) (lf 3490133) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 131956025983066) (lf 103916265447573) (lf 103916265447573)) (lf 5704933443) (lf 132507057823917)) (node (node (lf 123705863954589) (lf 3416479) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187765) (lf 53332555816989) (lf 2089191))) (node (node (node (lf 918828892453732484) (lf 3547567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 17046683655) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973103722518) (lf 16644882534) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1531274456545656852) (lf 17114734831)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 7084401006900703232156) (lf 123709890977997) (lf 208915598770236)))) (node (node (node (node (lf 1597573) (lf 17249067247) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3195157) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 15301640209) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6912860231) (lf 59930162520133)) (node (node (lf 18143619751945) (lf 3547567) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 14631305306) (lf 132503030849705) (lf 132503030849705)) (lf 16040730831) (lf 15906463915)) (node (node (lf 2214846491) (lf 3424615) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 136903762026649) (lf 13577312604388730732592))) (node (node (node (lf 1613957) (lf 141304224751857) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 10200743943) (lf 2751782947) (lf 2751782947)) (lf 9445602264933595545776) (lf 8523603999)) (node (node (lf 5570256915) (lf 3277089) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 10201137176) (lf 3288703013) (lf 3288703013)) (lf 1486230763086635074) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 17046683720) (lf 3959840803) (lf 3959840803)) (lf 101553310987325458780586000) (lf 13429788191944442740780)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 122610379350171) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 15033171975) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 16040927463)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 125359358771296) (lf 101167217803412) (lf 101167217803412)) (lf 679955) (lf 139104127590573)) (node (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 68725718605853) (lf 17249018041))) (node (node (node (lf 253959) (lf 3178765) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 11274616849) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 123709890896033)) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 16644472884) (lf 11745452199) (lf 11745452199)) (lf 15906611405) (lf 132506789404901)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (node (lf 3825639449) (lf 138554572243056) (lf 3825639449) (lf 3825639449)) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 87650737709102135901454371) (lf 11274616837) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 139103053766869) (lf 141304224653533)))) (node (node (node (node (lf 1335443) (lf 17114718399) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 16107044869) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 53332690034719)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 16107044881) (lf 102815948431523) (lf 102815948431523)) (lf 126457193447558) (lf 59930430971941)) (node (node (lf 10330428896601853558792) (lf 3293509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607917) (lf 16107700336) (lf 132504104607917) (lf 132504104607917)) (lf 14966972615) (lf 130857723052202)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 136354006204568) (lf 132507192107185))) (node (node (node (lf 581639) (lf 141304224686273) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 12080021511) (lf 6912548903) (lf 6912548903)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 125354526933016) (lf 7315234853) (lf 7315234853)) (lf 13893214411) (lf 1892455)) (node (node (lf 50029859676187) (lf 3359055) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538930286629) (lf 126458065109076) (lf 33538930286629) (lf 33538930286629)) (lf 132506252353743) (lf 16175177901)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 122060556427418) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 15435874311) (lf 57727112241189) (lf 57727112241189)) (lf 46734143692867) (lf 1585320401457250336)) (node (node (lf 99516339626131) (lf 3260715) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 16644374568) (lf 4228259887) (lf 4228259887)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228325415) (lf 138553498501216) (lf 4228325415) (lf 4228325415)) (lf 51132995625029) (lf 62129856897103)) (node (node (lf 7084274890716363292816) (lf 3441023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 68725987057741) (lf 141303956185305))) (node (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 12482723857) (lf 128104984289417) (lf 128104984289417)) (lf 954875284410613892) (lf 9445746397716005191840)) (node (node (lf 2080579607) (lf 3506487) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 12482838586) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3162467) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 139654889193596) (lf 106115288703129) (lf 106115288703129)) (lf 990910679573102740) (lf 16040911023)) (node (node (lf 93469629776035) (lf 12482723845) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 123709890928845) (lf 140754468831420))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 1089608) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 139103053717709)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 1187912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 6778806339)) (node (node (lf 86871620378758) (lf 3522875) (lf 86871620378758) (lf 86871620378758)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 188022797254726) (lf 62129856946281))) (node (node (node (lf 73733) (lf 141304359002353) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744817) (lf 69825498701855)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 12550791339) (lf 16912621692) (lf 12550791339) (lf 12550791339)) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 119307817394325) (lf 3375433) (lf 119307817394325) (lf 119307817394325)) (node (lf 434227) (lf 14630469704) (lf 434227) (lf 434227)) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 51133398278171) (lf 141303419347177))) (node (node (node (lf 1122313) (lf 141303419248833) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 1572999) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 1144037465621479630)) (node (node (lf 29139004465171) (lf 3227943) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 13893198019) (lf 56631493189671)) (node (node (lf 10404224882845128286226) (lf 3391829) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1080987069898653840) (lf 16980484269)) (node (node (lf 10625473221738958618640) (lf 3219847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810909) (lf 53332555817045) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 57728186064937) (lf 2031751) (lf 57728186064937) (lf 57728186064937)) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 12080185396) (lf 4228243495) (lf 4228243495)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103820838) (lf 138553766936676) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1531274456545771540) (lf 69826438291503)) (node (node (lf 3422855203) (lf 1105925) (lf 3422855203) (lf 3422855203)) (lf 139101174472861) (lf 105181121531399715726917660) (lf 2072701)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244501054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 14630821978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 9298167940976811344028)) (node (node (lf 1695903) (lf 3490067) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 14630920282) (lf 32438747504683) (lf 32438747504683)) (lf 56630151028807) (lf 13060754226330580041762)) (node (node (lf 13745439023113) (lf 3309885) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783085) (lf 139650460008506) (lf 106114751783085) (lf 106114751783085)) (lf 100949364644900102929465414) (lf 1117024664621465768)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (lf 864792845361676440) (lf 1540282755110715414) (lf 13577312605488510992432))) (node (node (node (lf 1122437) (lf 141304358904033) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 1187847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 98966247473176) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023240) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3490121) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 483379) (lf 16107044936) (lf 483379) (lf 483379)) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 14966595743) (lf 3457393) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 12765561280206010400794) (lf 141303419347121))) (node (node (node (lf 684626317392527492) (lf 9482761497348356702400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 783718705347707014) (lf 14228185172) (lf 783718705347707014) (lf 783718705347707014)) (lf 97322144410151951708749891) (lf 1144036915530023070)) (node (node (lf 46732801155093) (lf 3424553) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 11274879016) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3539285) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 16644784218) (lf 103915996881045) (lf 103915996881045)) (lf 5704933395) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 3441021) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 68725718605909) (lf 17047683302))) (node (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 17046757502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926090784102505085681668) (lf 123709890961617)) (node (node (lf 7822230218758660702340) (lf 3473717) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 15906513101) (lf 62129454227497)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (node (lf 1396149972701069334) (lf 138553901154406) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 121510599237829) (lf 16175194319)) (node (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 139103322218715) (lf 208915598639164)))) (node (node (node (node (lf 1204359) (lf 17249067231) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287689390) (lf 1826911)) (node (node (lf 139273) (lf 3227925) (lf 139273) (lf 139273)) (node (lf 1342104577880981547) (lf 15302008932) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 98531217785703672605851654) (lf 59930162520101)) (node (node (lf 31337759285257) (lf 3391811) (lf 31337759285257) (lf 31337759285257)) (node (lf 132504104607919) (lf 15033958496) (lf 132504104607919) (lf 132504104607919)) (lf 13893198023) (lf 16040681643)) (node (node (lf 2214846487) (lf 3457383) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 136904298930329) (lf 132507192107241))) (node (node (node (lf 73735) (lf 141304224751841) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 10201653272) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545760) (lf 105785658228184424664121374)) (node (node (lf 82814444134824463330082835) (lf 3326241) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 116558433779736) (lf 4094042157) (lf 4094042157)) (lf 1486237360290627659) (lf 127558718357668)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (lf 101553901283135817486237712) (lf 16175177957)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 121510733373595) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 15033491552) (lf 1384489) (lf 1384489)) (lf 111063963566275) (lf 1585320401457348688)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 15638257863)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366241058964) (lf 126458870415456) (lf 103366241058964) (lf 103366241058964)) (lf 6107586627) (lf 9298240007367613317292)) (node (node (lf 123705863938201) (lf 3359103) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 53332555767885) (lf 16712016089))) (node (node (node (lf 647175) (lf 3195149) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 11275477032) (lf 97318121808009) (lf 97318121808009)) (lf 125907840311491) (lf 123709622460577)) (node (node (lf 1677910035) (lf 3408183) (lf 1677910035) (lf 1677910035)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 6241361941) (lf 3473761) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 139654083887216) (lf 3825541145) (lf 3825541145)) (lf 120960776315028) (lf 140203907735759)) (node (node (lf 11208532131) (lf 11275378728) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 121510733455517) (lf 141304224522429)))) (node (node (node (node (lf 1597587) (lf 17114587327) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421881) (lf 6510338127)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 11611234467) (lf 16107315312) (lf 11611234467) (lf 11611234467)) (lf 126457663250566) (lf 59930162274341)) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 2031808) (lf 132504104607913) (lf 132504104607913)) (lf 16040714439) (lf 15839346858)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 136354476007576) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 141304224555201) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 1597507) (lf 140202833862863)) (node (node (lf 84672462880915) (lf 3227941) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 126454038577176) (lf 7315365933) (lf 7315365933)) (lf 120410282221763) (lf 61029942616135)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 131955623329876) (lf 33538930286613) (lf 33538930286613)) (lf 132506252353741) (lf 16980484325)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 999920078253801626) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 15436144742) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 1585320401323032608)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 7315497029) (lf 1908841)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325399) (lf 139653010145376) (lf 4228325399) (lf 4228325399)) (lf 51132995624981) (lf 62129856897071)) (node (node (lf 8264866511433774596240) (lf 3473791) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 68725987057693) (lf 141303956185273))) (node (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160329) (lf 12483436602) (lf 128105521160329) (lf 128105521160329)) (lf 1026932878448541828) (lf 9445746397716005126304)) (node (node (lf 204823) (lf 3522871) (lf 204823) (lf 204823)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3228003) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 6376022087) (lf 17114718415)) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 139103322218709) (lf 140754468700348))))) (node (node (node (node (node (lf 548871) (lf 69826438225983) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 14227767301) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 139103053717661)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 14227767313) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899528771) (lf 6778806307)) (node (node (lf 86871553228934) (lf 3178813) (lf 86871553228934) (lf 86871553228934)) (node (lf 11215841098488869093392) (lf 131953878499386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6375989319) (lf 1117024664621465828)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 188022797254678) (lf 62129856946257))) (node (node (node (lf 172037) (lf 141304359002337) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 6376087631)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 12550758563) (lf 17046683665) (lf 12550758563) (lf 12550758563)) (lf 12101424440460528091144) (lf 13134568226422339960868)) (node (node (lf 119309428007061) (lf 3408201) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 15033172040) (lf 3959857203) (lf 3959857203)) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 10805829787) (lf 3375473) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 12765570287955625001034) (lf 132507057856721))) (node (node (node (lf 40134926082057) (lf 9482770506747171700960) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 589831) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 1008928926708908190)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 14698537163) (lf 61029808136231)) (node (node (lf 10404368998033204142098) (lf 3424597) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 696403) (lf 139104396091621)) (node (node (lf 10625756950164884652048) (lf 3375485) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658617006051033448476) (lf 53332555817037) (lf 2089209))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 16912449543) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505183301) (lf 141302345490649)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 15906480331) (lf 62129454243881)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820822) (lf 139653278580836) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1531270608053633044) (lf 13503521126143398363182)) (node (node (lf 6644080675) (lf 1089543) (lf 6644080675) (lf 6644080675)) (lf 139100905971885) (lf 105181121517887267174711324) (lf 68726792364093)))) (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15033171973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3522835) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 15033171985) (lf 32438613270563) (lf 32438613270563)) (lf 6912811079) (lf 1876069)) (node (node (lf 31337759301653) (lf 3277119) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849709) (lf 1572936) (lf 132503030849709) (lf 132503030849709)) (lf 14027448523) (lf 16040960203)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764072) (lf 136904298930389) (lf 13577312605488510795824))) (node (node (node (lf 1220741) (lf 141304358904001) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077006856) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3539273) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417827) (lf 2031688) (lf 417827) (lf 417827)) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 10671579287) (lf 3482023) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 12765570287405265141786) (lf 141303419314385))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1035920284480454790) (lf 14630469639) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13356277955) (lf 1843297)) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 5436448843) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 138553095848026) (lf 103366442524836) (lf 103366442524836)) (lf 745555) (lf 139104396091565)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 51133398294557) (lf 17249018089))) (node (node (node (lf 385041) (lf 3178761) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 10200743953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926681079912863791333380) (lf 141302345474265)) (node (node (lf 7822230220957683957892) (lf 3506485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (lf 14832738501) (lf 57731139051561)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (lf 119311307415701) (lf 16175194287)) (node (node (lf 3422904355) (lf 10200743941) (lf 3422904355) (lf 3422904355)) (lf 9298010295745849426076) (lf 123709890977949) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 17249067199) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689374) (lf 6510338139)) (node (node (lf 270353) (lf 3277077) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 10330320810210796666888) (lf 3178821) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751766697) (lf 15302393956) (lf 106114751766697) (lf 106114751766697)) (lf 14966972619) (lf 15973843146)) (node (node (lf 4228128799) (lf 3506535) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 136354476007636) (lf 141303419363565))) (node (node (node (lf 188423) (lf 141304224751809) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 11274616839) (lf 3154452519) (lf 3154452519)) (lf 9445602264933595480224) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3391779) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 17044376608787) (lf 3260747) (lf 17044376608787) (lf 17044376608787)) (node (lf 33538661834773) (lf 123159530176596) (lf 33538661834773) (lf 33538661834773)) (lf 101553901350691461298487312) (lf 16980517101)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 122610245001371) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 1585320401457348640)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 6241787981) (lf 15638257831)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 131956428636256) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586579) (lf 1957999)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 68725987057749) (lf 16712016057))) (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 9445746397716005191888)) (node (node (lf 1677910035) (lf 3424567) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 1695823) (lf 128108608659625)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 16913465468) (lf 31339638497305) (lf 31339638497305)) (lf 118761551593620) (lf 140203907735727)) (node (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 139103053766861) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 2031621) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421873) (lf 8523620447)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 12550774955) (lf 2031633) (lf 12550774955) (lf 12550774955)) (lf 44535120453701) (lf 13134568226422340206660)) (node (node (lf 10330428900450345582600) (lf 3162439) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7084346957107568115856) (lf 16913006716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 16040845519) (lf 15973564586)) (node (node (lf 6375596059) (lf 3211631) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 1794139) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 12482723847) (lf 6912532515) (lf 6912532515)) (lf 4765294659) (lf 140202833862815)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 131951596797976) (lf 11879686315) (lf 11879686315)) (lf 13758980291) (lf 61029942616103)) (node (node (lf 32437673615379) (lf 3211601) (lf 32437673615379) (lf 32437673615379)) (node (lf 31339638464533) (lf 16644735060) (lf 31339638464533) (lf 31339638464533)) (lf 1008921229322190992) (lf 15906676941)) (node (node (lf 53328528793629) (lf 3252619) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860077) (lf 120960977551514) (lf 811091))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 16107044871) (lf 31339370061861) (lf 31339370061861)) (lf 46734412128323) (lf 123710025212121)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 7315628109) (lf 62129454243941)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825524759) (lf 126459138850916) (lf 3825524759) (lf 3825524759)) (lf 46734814781461) (lf 69826572574799)) (node (node (lf 1335331) (lf 3506559) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 68725718556749) (lf 141303956054201))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 1572881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276495052932) (lf 9445746397715736690848)) (node (node (lf 188435) (lf 3359035) (lf 188435) (lf 188435)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449747535) (lf 136905372803301)) (node (node (lf 12684861595) (lf 3309923) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 6376022039) (lf 17114718383)) (node (node (lf 29139809902627) (lf 1572869) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 123709890928797) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac25e0c3f919151a96166806a86b317e45cd4349943e0d24352836f17821b743e48a1706be0d741ac8c0313ee0dc44f9870318ba284a601c7c7144e1f2450b80fd13de31e436e80f313d2279401580270046300c503854718fe283c2b3894913fe219c0ec89890262309c667804e98ff151c01580270c3e159c4a1886d129e26cc4ea85850f8a1b044084c798dba00ac01285930b2a281c5018a0f18fe31a25e0c36f01fa27bc3e487c70fc6285c51385930b2a31e45038a03141e250c2a3848f0c3e2f02352c349143e1f243e38a17144e0d744ff88431082283c50d86a5140533263f48cc7985e271a62eca030d06123c6138cbd0d990d2650f8c5d0691218e436898f0d990d261a489f701fa27bc014802719921f2450b8325068a23a447688ef10c6219c43488cb1312252c63c87e30dba309c50987031406331c4f94c7f928a25244318867124e262463f84ae98f3164c6474c5d943e31e41a489f713fe20ac4208a271436187c01480270f92285c192875918b9333e3818a12999b272c4654c7f997231fa665c9d7130533261c489fe998f00a4012823b0dd209aa662c61f1916320e60a858498e327044a9434981fa27bc1c18029004a27fc6418cc50dba0d243e48c03142e281c63489451292218c43388cb1312309c509870313e608ec135434981fa27bc1c18cc50b2616545038a03141e31c41a44cc58fc61f243e385930b2a285c5138a071406283c24785470692187c661cbcf0b0933064eb894e990727fc07e89ef108620dc4158841141e288c5138a1b0c3e320c1c187c91806285c503875918d232fe5e288089907164c5038a0318d2175c298894719061952638c94510c631c2601c9e9004603946018351059a0d4a65ecc05130532e636e86f90dfe32e450b4cbb837a04c265ccc271425243e44289a1121d24264e28908996f1cdc3fc4cb5891e1b22659c5f3100132c639a86b289ff13f427f4c5186f2314262fc02b004e317a444c3cb069d218603e8861111132be1de839c995b263c4eb89249957153c30b85a898f3283c42189fe986725144e589708d4b00ac01285310dca30ca1a4c9e9005600a401380230ad6170c2eb8a230ffa1fe41db83e107ca0f8c39089f700d60d243a8856711da284c3df886713121a92638c927119600ac01480250dba31e413584af13e614c46384ca987ae2002469c74900d521ae43588d2994f1cd43db4ca58ec62022466c9c11199328e64c87ec9943239c1a24c9f98822ffa613c02b0052309a64ec7490f79326e3a68c7c99332e1c4754c97970e251a64ac75919271a0c3644c918d061b32647cc69140d323634187590dbe1b2a645c61f101932264048c87985e25ba44dcc811135321617c8090990721944b94bc5978a275227fc4ff1011241e48383c89903272c4744c798056009436e8c79095e31fe2988a1a930b272c4c24c7d8e9e01aa63dcb9f1191227e4bc889e9147270c4514c798df21c1450b823b13e531de406850b101531d603e8147110222964e288a498e71c8c36f8bfc98e31c1450d4c6f8b0a14244044c6d8ebe2022635c31d087131a6015802718c9319e23c806a98cb151c2b348cf90ce233a631c4730ae531863a9806a98bf175c2b54c5d868a239c43689d51011316e30287f898b3272c4e44c118056009c6084c57973e239a62ac4091729314e431899098a30c7421d4c4f89921702626c5e90b7523c643588f098970e1c624c31d050d311e43689d5101531161f1806a988721a44a54c418ace30fe4c489af129130f61a28c3b929630e64bc88ee986f249c61ac9cb128930ce3ac84af101630bc4924c3197ba23b2617c9d713a930b6111834e90b7216c0a34c2b8b921fb2614c48d0d91309e34186a2984b237c611c85111aa0a4a462c9bf118930861cd88ff90da23fa60fc8290ff1307601480270689306e434892c98331cf43fd4c178926161428586c8982b254c609c9c113b5215603e888110aa235c1494c118a92159a46dc3e10875216e454885b11b60a4a607c3e10ff5303619383bd0681302e34485510f893026192837104760d143668c0791ce30164eb898e980715d42bb8351031a3006277806a97ff11a43514bfd8d061a825fdc7290e5601725fcc3dd00d52fb62728bec97ef1ad435984f10e9601aa5fac6b50d6613c423d4bf3854e1c7a5f8c4e70b7d2fbe4eb88c897db139c3fc4beb820203fc5c64be986ca1b2c5f3c8f917cb26bc4ca4be3817e15925f0c3af037216ea5efc15d0b752f76433898897b703f41b34bd988d2158a5ebc23b06c92f5607e8bd3819a2f462c38565179f2f144a74bcd89e61c5a5e5c86311d20d0a5e4c855018e214c0064bc7818e15925e2c86d12852f0e35b86b10e06089a5e0c86d129e16125d1c00d04162e8a5dfc5f700d52ef620783b497770f6c5cd4bb98e321c7c16884e700d52ede17c81fa976b22045d9c05d1763215443a4baf90a2031c5d6c84f00192eae264871c9753031c5d3c0cf174b00345d1c05d109e270c4394ba19386213a5cfc9d711e52e764c786c897371d143a1806a9733131c5cbc6410b712e561e583ae97270fe44054b9188d22c9a5c7c4c308a92e3611f82411717003403e8853138a22025c4c88100f92e1e43289cc970b114438b4b8381be15da5c0c21506a52dfe072857696fb2d8c5b586df16e1) (q (ReplayFast.packedGroup 6 0x1ac454a4dc597ca1b2267ec6830e4633f2337c7570e31183e32f80a3013e017c031866f0c1e182c6e286108c1f183c5504ddd891e36fe2c286c91adf2f944aa460f8c1e304e3e38aa88c1f2a043078d6f1b7e17f45488ddd153a1f2469d8a8d0c3234744088c13132635bc3078dbf152a028c0508a990d061cdc3de86dd0d92377e2478a849a77028c0508d3a9bbb2a3430c8a951bba2a0268ec0a1013e34726eec8db14f21f2454c83250a9e1a0c3ac87c51012304c4db4d6f9ade183a6edcd5d1011376626587168c1f19bc32f80a3013e017c031860e9baf210c5404dd59b762a626dfc65f014619bc04f805f00c636fc307c60f0cfe374e5408dc990862a826dfcaa11b7e37226e8c9dd0f22373e4d789ac9b9b115c54286e51b97123c29884a49b93020403089ed0106018c39e87190e2e132c00f845105521ac45e183d70f9e1fea6dfc081010636fc55087c71b8f1f243c04dc58cfe370e41e8a809b83153c30b8d529b7f2a846dec747014602844198c398dfe1ef24a5c94b18720d0a6ddc759091e35ee641880897ab353c1b3466f9542018c02f8d7b0b1e18442ca8a7115122a342a7866f0b862f4c554862917aa29e454088db8142027c1be88da9b731bdc3584db786ce2fac1b24883910601f26dac76b104136ce07e848f0b1124c637986b090e7017443989c3126212ca6bdca8d00be018c305860f1af6164c5504d3b8eae34ea6bdca910b8629c45508a850a9e185c3e38db31af620cc05180a11532123c2c2895712f2277c69d8d79155135ee3b48d7a9b67185c2a78a9d0a6219546d8c9731382254c6a14daf8e8e34aa6d6c07d110a268445981c49b571d5c3dc497792f225da6d4c2a70769369e2a78d428cbf2f4c32f4da58e421aca6d1c3bd0fd9368640c87169b3f33044b74d9b84760da25d0c00d174222b25f7c7c504d62fbc4d9465f8cbe020c03f864b0bd219326a6c759101121b66ae86ce90cb21946cd8d4c90cb1b744ea89db10da21944e389930fd21c8c54e87050df229d454c8d158d0634526cecc05138d366e192836f0142027c40683f3150210dc1c383b714ea1fb410489d311e20d026ccc78b1b2f27546cac9d7134d364e3c087169b2303940994d8f8142027c21c843b07e60edc4068d8d998e1fb26c5c7e9198e20226c4c8411501361e32b87ed1b0b31644b84d83826a16a2699c4851a6535fe05f8d7e90cf26b443389750ca9360606f835487270e3c07283929aff115c2bb4ccb84122ff2479cccb11e535f610486a29af7028c05088330df21eea6bcc757101135de12b878c9aeb1bd43c04d738e421a7a6b8c563180a250a6b7c837150135b606683449ad71a0c6b4c23b0d95359e29886549acb0e1c5404c5384761f143658c53136932fe65f85649ac70d946b0c9db1abf270447b4d5d93b6356e4e089929ab308241a08c3117fd355e39b87fa8cbf020c03f8bd30cbe192a6aac16d0cad354e2478d518a6216144a7886d12de19526a7c957024f25e447d4123824e048c05e4d3992a2272c4da4bd18a8e123c2348585179e158a32fc65f15422a2404e8bd1013e34e40988a710a8e18542e1808300fe1f1c325864d1a8617b44a78aa510da250c4e38d2f1a8a0edc3f64d478796106a69cca890c2a170c69c8d4714e121a6434894b1a5d330e6618d2e9a7334e46a48a789a9b34e453c4d4b929e21b44b786569a93151c5ea4bd38f8e2a825e8caa11512170c30a8bd114f203cc2a38d4917a629c26a4c09f013a01fc5188107016e04cc6a3c38915012f4604f809d00fe28c45e88aa1020a0e0c0994bd181e602fc2a38bd09a8b02fc066835114f1350e07e85869a83250c69fc0fd10da253c2c34d319a620d0a69ec0a301421dac69dc7370f7134e61be8a809a6f18e433e4d358a8e158a699c7570d91315e62b83669a6333044734d2f8a8e1592696c5ed0ff934ae41287fa9a5320943fc4d278c3e2022692c0a1013e020403f84390f8e106a5c3cb87130d348e298878a9a4314c43c94d1f891e1b3268ec3f307f210dc1e88a7c9a37119c34f4d198aa2214268bc7211001345611d86cc9a27152c2a68ba49a230474687c8f313ae2262065ca2d13d2024c06180cb174934362c484a30235214e4e28852976b2ed403e4d0b81fa1622684c0fd06d132b665684a4973b123c298878b134e275c5ce4d0781920d0a632c0cd18c93416439805c9a07185433e4d018a8e33fe066856499fb11a434f4bad87e60eb2428c851175933ee247858499f32744621856499ef03341a14cf588d21a7c61f8562934701f43b3888712da268a679c9c3126133c622884e30901316e41d8cef188a1d3462d4cef8ffa1fec3038c9a99db1a0c3b48b6a99d71fb44e3886d13aa2e4a64ec53d193931161f28c4499d313b427486b099cf339c30087510ff1339e63087f90ff6180c6224ce597da132a671c4ef08f53386277848099a333446708acd0dda2ca2670c6f10dd62b5266ccb330dde2d9a668ccd116c1335666a87510ea6336266fc6dd006200cc50286ef19bb1ad450a4cdb99aa1d3c3a68cd9977e01ac66bc3e50ff933563fc87fb07c62efa669c377008e047a668cb2d0dde2b62667cccd16561bbc56b4ccd8dc21b8c5664bbf8bf22efa63fc5190a1e1eea63ec3e106a123a666688e898f3061c2798c7c98bb26bc4954c038e42) (ReplayFast.packedGroup 6 0xf143f64e3f85d20b9c1b24e3b880238c6312880c97f703241e28342932b088414f82d2931f05d41a149538b722cd243dc05d12da21ea440c6291057153c2c24115822a2cfa338c5c9166904565448a09070e04547338b411c7e1f1c5a1882b167a0c742198439076e0f2c1e783cd15ce01ac18e88750eae0c941c38b230f921f8c3388b3b1102276c24789c10d9e254c475822f06be38ea338c8750eae202469386150c522cdc59a86710cea16e427387bc910326444c989cb138227244ed87eb1a4e1c8459b887f8cea1ef243ac7b509da1eea415ca870f8e2d0c5048a89070e04547338b410f922cec3ac8e3f0fc62c8c2478e75166e165455a80fd12a627044ed88090c62292c40583ff1c3e01f443f89c311be22044e288750c522cd430a89cd135629340268255140e20ac59c8c2d15ce263c3908bfb0d66058c1e282210fda01ac2e18e42931f1e343f583c3060d254e4a989931c6120ae3ac87230d0632544ca898f135e275c4e7882a9ceb14c46938e7313b61c8472c89c1167224a43588457094939ce2988d991a4d39c64d689af12e939be0d684389c7f28245448387022a399c5a08b230e061bf43828b3916762cf424787c7168632544c8898f1396275c4e4882b934e38fa08ac387164609545438a07149620ac420883710862d0c59e8b41166e14c430f8e6f1a4e276c4ee89d5138226bc4eb88eb125226b44b7878b0caa1c8439185dd0fce2ce45fd8c2d0e061acc358887515ce07f422b89c5064a0d1c2578871068204540244e6f90562d0c4208b3d0eb21f2459d4e6d864a03f41b983691a9e162a735cc5912a139a64e089290959399e1e887fb0ffa10cc21a82cb09e6061c0354e2d9c5a1e2a732c5db0fd1398e3418b38923710fc48d485390a6003248dc78d0f160c1c26a88e508da25b448d4e61829a0eba72fc307176301745d888e0923326fc48c4e5d85b60b641b24e5b876e0eb272cc7210e462d0472bc3d10ff5394e3ab88071ca5395605c817d01dd394e2c584850db539460fc83ac9c9f365c3c64e4d8b921fa2725c0fd1569392660a8d429c8f2cec3e48b3e9c8b0b041d6490f847e1a2c36544038eb61d7403e890f0805390e26085b89c830a9c1d64995935a26543c686cb060208bc1434e3f8eb21c8c3c687eb06020edc2194e3d879610d271dc34103fa0a020eec1a702f6077271cc17b075d38c671886c89c6f1e2c6cacd95131d38d64d78757132a1b3a719c54f166938c63df8588985b0f2c6164e2f8f1a38b63f58e2b98b226a2714c3b5075a05fc5dc48d38e96234a48fc9c3123d389e35086a70d0a11b2712c6830eb21b2a711c32d07f20e72710c5f30ffa105e2dd85b905a205fc5f6806a882b105c04584149bc727344b985dd1bc61fb270fc4010c66203270ecd991725386e4c989c113b6202a70cc6070c0a01aa70bc6010c0601aa70ac61d0cb613ec2c24e1380ce01a41f54e1186a60d3c0c480ea97eb2fd401986b49c1f13b429f4cf58d0633d24dac9b50f89383624f86549c17085c3594be984762fa2642c0411909382601780330aed381e57e8afb15fe2f662a48bd89c0b1bfc35c4e03948a0242700c2091862332a6ffca65012137f60bf85be9bdf270c43f4c3198620d026e6c6c9197a1a7a69cc7c51a7216126dec02f006615e26c7c327068134f62b18c3f0d4530de6b7858481971f1c065498997ce0d92495c6df08d221962528c370ac5032e3e48a9910ca2a7455487590c1e032c2f68a910c3e170c40489d513ae25bc6f78a8490cb032c4198d3d0c1e032c2f98a891b7a2a542f68a910f922a642e18aa90c3e2f4454240cb92562a742e1860f0f92032c2f48a9110ca1bfc4a2c0a301421cd46c487bc90cb2a9454a894515321a0c542848f10ca1b244c989c113b6349c6094865952a2a6405180a10eae1f1c5408aa91082187c3dd8d8f150a123c432494595321b84542492b8f922a646fd80cb0c1e17a454885c3150a26243e48a99150a123c2e180cb0c1e17a45488dcd125625444a24df98d3e261c4e08de1939a1fa2495c9cb139224aa6e6ca990dca2a124a2c971145a024c4f486cf0d921efc3448a851bc2359a496c6df0d3d24ae2e187c915322a94065860f0bd22a446fd8945145a024c4f48dcd150a24b4494892b091e1b944bc89c1135e265c4b989550d921b3c6b387bf0d12378630e8beb0b1125164a286dd0fd21c8c54a8703150a29d424789891baf08ec3674989931e275c4b78d670c3e304a4a2c7e90e421c8c6f040cb954a1f2454c865f0146027c02f80630b862a2430985471bae19fc2ca8a71150a123c4c48a9d0dca37e46fd86c90d121a2c06589cb12a2342a434c0cd10d22742065c9451392158c2b287e908ca1cac0654dfb8eb2304a6fcc547132a26bc4aa8d0a93132a642a3848f13122a5405180a10dfe37de39a87bc9313028c050868308d21b842b18943128a25244eb89cb135e263c49389890d9212ac67e8757008e2a7453a87050f7537d64a180fd129f275c4a78588994f028c0508769194d37ce39184690fd237c664b8562928f27044a34def953a2aa430f8d669bdb1bac3f48b870d4137ae4e08986913b270444e4dc59b8a2772093c127125937a61048c089afb1a0c3718d7c9b3b1c8c64a8d9d0fd1379e4e68de5938224a26f1c16f0cad23f648988fc9bc3))) (q (ReplayFast.packedGroup 6 0x1c8c5764a59877a1c8c5268c990fd5295638b8a310ea9294635b8a2f83ee28ba526c209181929262d885f5146201aa522c0df06a60d441668228948306546f74a3d899213042d8847d0ae527964f287e8947311dc51ac4c908a928c638b82c50e3d28be1608226944b2e1423c8dd893cb2c042e48afe93af081c5fe49cb8cb239c43c949c58dc638024e1c83d19cd270636f8c948043287401049bf941227024deca01137d26ee51289bc937328444dd49b7944226e24daca29136d26ce50289b4934327e44d9498193e226824bfca19130125f650a897e92f727d44be497993fa25ea4b6ca0d12f125864f6896c922327ac4b0403d805a00f2191c023122102461758322809f00b4027404d805a0132025c0950095012604a8048809700d40254049806a012200cc0190121005e00b8090802b0054048402194c200824e0ca4d004126fe5228020937b29a401049bb94aa00824dcca65004126de5368020936b292401049b3947a00824d0ca350041260652e802092ff2964010497d947200824bdca41004125e6528802092db28c40104961945e0082043c08700410216042802080830104010403d807a0082488c9e5004102260448020807f00fc010405d92220172006c911001922d648888b480fb25b403e485d92da217243cc9a110f1217e4d0885e90b3268442c4937934224da445c9bf1115215e4df8856917b26fc45e4895937e2252499c9c51265235e4e288d69177271445d4893938a224a346c9c30d1923564e188d49183270c46048b7938222da4aec9cb136911364e5844c83e7272c0f9495b93962572480c9cb120122ae4eb88aa8a1b275c286491393ae256a05ac9130169241648989049143244c450417992f205e2442c9791109255e4bc8960927725e44ab47c5937a1f1248ac9bb0f8922de4db87c4915726cc3e2488f93721f12346c97b0d1922364c0868c911725f4346488792fe1a32286c93b0a19113648a844c83e722dc0f94179915605e205ac88f0169221644680b490fb222c05a407d910e01f243cc88500f9017643e805c90ef21dc02e485f90f20172006c85f0019217642e800c90b32164006485790ae0032670c6df1b39100e3ac840299b71bbc6ac4ccb8e4637b2653c6831b9931fe3708cf497d700dc5f54b8d80722e3263cc09f18f130b63728cfc981720ec66d484f8052213a4eac6e319950c2604c83088617026418541c5812e07120e3c097038d034e01380d2860f0264183421180520842106c0290419083e014820e848700e4121449580761252237c02b08dd11b6015846c88e300ac2384533813614ca025c0250095012601280488a6f026c29b4535813614d2068c02701a1272641b8e56935f0df4444432381420c8a4d6c3791859236e41b88da9327028c70749878de6329a4a9c03319c5150e0198ce08933028c2a140438086126224dc04309351276021849c88ff00cc23f404f807a013a2a2c0a30a8914fe051853e8a83028c2a040e9805e03a2076c02f01d903ae01780ea81df00bc077432181420c8218fc0a1063d076e04f81da809b00f40264105807e0412128c04104a10936020824c820f00fc083447b806611ea078c02f01e1093e020824e84a7010412944818066120223ec03308f9120e0198482845b00c41164229806208a2115c0310455089e018822683bb027c0ee4929805e395248dc03319e1213e34186890d160034107884f138622e2191c2bf0645045608a8b3e91ef131c2dc4425898e1c7208ac11508122d0c5268a89080a101c04883f314120e1c3e48425063a21043828c7f1d3e1f8c3908ea11d4e2d0447b8b370b2a0134143828903ea094a47bcc8b13b2272c4e487e90b8617244a94425884a2cdc42187c9167604542048b43167a1d641c38a4d15121014203809109ee0fcc5438a071496202c4ed89c1130e23dc4c989b712362b9c1928c0b1b6e0dcc55a859516461f8c372848f0e06325459c491b8f922cec1c38c2d11122ce40fe86df0d0639643504425967a109448d8b40884b2cf4212811508122d0c1f987c916761d6430f880f13aa275c4b783d10ffa170c6b38b229237109408a840916860fcc3e48b3b0eb2187c40789dd135e26b44ec89cb1392276c4e08993130e09545438a0712362ce43818b230dca123c73a4425822a10245a183f30f922cec3ac861f101e27744d789ad13b2272c4e489db1382264c4948987070e29342028255150e281c21288370f9e2d0448d8b3916461b942988e469d5719f433b81d90b353aa66cb880a9d4f0f4463c843a9d4b131c38b4ea383a610ea750c51f0a221eea74fc7b50a261ef274ec4c70ef21c5a74dc4c70a41391e3c587210d621acc22b8217095e094c02282869c4b0dcc5ed491b8eb21b7c71286830e462ff464a82410f161a7c3f582b90a62246a08acb231c8e045436e8a8914121b943708b3d167e2ce418e8387108210cc1e783cd00d6234c67487bc9d33185433c4e978e2616fa475c9c111d53a563148b349d2708843594e9182f610d2747c61f1cd93a3639a87b49ca708bc7294e3f9c7e268a745c73f0e2e138c3584e8983660eba743c53d0cf931e63fd8c790ff93a1639c873b00d53a0e5cd87fa9d030a7c1d64def9bde01f273fc4bb0e2d39f627786b69cf71dac39c84c10e2d39e625684af087e11c273bc5dd1ccf) (q (ReplayFast.packedGroup 6 0xe5c56e89f514ea314c5654397864e153c10483971dfe3bd45bd8c8b13b63b4445b4ef5864e153c77d895d13b23bd277dc2091da23bd64068efa9da31a1c34286830a9e276c4ec8deb18e2256c2c285870b52169c01d834902863b4477a4eff864e153c2ac8eff115624544b788e712763be478385869dff170c3418f011df6082464589db11d61ff41db8f08872f0c9c2a785591dfe22ac48a896f11ce24ec4ab8ef90b0e3c1c104854f0b520e5c784c3711b1d3c1e1a48209064e153c2e585c706e2350c07f8d8f068a034c1dc8f05912a21da781c3270b96171c68283b9068e363c053837701a53bfe3418eff1e031f245b64eff87f23bea77ec53109593bee5148aa918a62c8277cc09b012e196a77bca191532314c58c4ef396b628445488b1518a73bc43038605126b2e6c62287fa87330e641f9893518a61f1c5844c5398a61f1c5a6861716b13b8e5468019002a005c4b64c538f8e314c5b14edb92ee1614767c91f0ca9314e59f8b5915e62d347678ada982311bc006891c923f112427d85650ac6031c24f84d5123d24d67618c53126a2de440689db13b2251c6388b59169a2d8c2a785850b0e2cfc4ad8c110b8a15942d38563014e111c268846900763bda703c32712b9314e7618e06926b3b0c6298a891686282459c8acf140e292c59a8ae716822034104854f064e276c4ec8b111bd631c445b895b0d061a143438ef10b8616a42d3814310ae24d477a858498a73b0c2a38c5316a22d145a38a0b149e2a2c5688ae9101a08244ec83711dad314e2a38c531426295c5a98aed16ce1714193880d13b627644ef894718e222dc4ad89770ac634bc2c284490b4e1954268849f018e3bca629c54718a62bdc57589f7147620342e289db13b2251c638895b0ac634bc2c285870b4e11a42358463014e3bda629cc53101a2d747678ade98a70c9c2a389db13b2251c63888b712b630442c28ee30b8a169c2808ede8733314c3e38ec30732381e5808afd161a2c0c57f85c51db630d47034edb95fa2c0457f85490b8a29ec51f895112e227642c285870caa195c406880909f60654174887911523b6c2d4895f128e381a76dc195015e05940a243999d863b6c57b8ae715d62bb44fb8a3b14ee2ba42e285491db230d44ad85630b52169c234846b08c605040a18ef70b0a24ec4ef880d10120fec1cc85051712257434388529def1404770895d06663b4a770c6830d0e3b8276dc3271d863b6c5a18b39159e2d041048b11166a153c5258a87140e28245448ed9130a256c4ae86830d0a1a1c77885c30b52169c0a0814310a6215c49a8ef50b0a24ec4ef880d10120fec2828b889deb140477084b30dde119c26986a69de31fe43fe83e517353b6e1938ec31db6284c52b8a9316a62d9c5a385c50a9e3b6461a895b12ba158c69785a90b4e111406680c70282134477885851dde3bce280891f88de245c48f88510d161252778c93b1982277c4b7880d07f63b22777c585093e19544b78ee9985e376276dc3271d863b6c2a48ee915be3b644ae86831ddb1f2456b4eeb92ba2762774c5491d863b3c5ae8ed91dc70c9c4ae86830f922d52767c5490b8a3b8c4a889710b0a161c32a8657069206541b8809b09f600ec10485491dd21a143438edf1286253448988f10b52169c6c7813d0286133c7674edf8d0e1a14341803b0ac634bc23480c71dbd3ba604d82090a920c9c45b89150f8a257c62188f10b52169c6978d8f027a133c06683b91dcf0714772c85f11653b8e2e28549064e30d44ad895d1822158c69785a90b4e1a0c342868708d211ac06780cd018e05047708585198225bc32a865709f224de0e284b3126e22ca770c03b0a023b7e24a800d12453b6e7618b51168a2b441b88eda9dbb170c3fc4edb8a8e08245458a4f14163b5c76cc9d91bb13b5e1938c35190225741a28d8f0d0a1a1c06780c7077221446828ed58baa3b36235856298a73b344108757167e2b6c5b18b4d16122bcc2a483270f962dac34186e318a53b4e2598ed190ae24d2766cec3167e287c5ac8a6316c62d345848af30b8a15241938ead13b627644ef8947116e256c4bb8ecd1a5d3b3e1dc8ba49d9b1a1434385a90cae02a40b380cd10a20504765c8ad03893b262a485c50caa195c27f8879116607140b2816d0b5215944a3895e9d8f24cc2594ec58a9e161a761cec30c3e18a45a24ec396ba185c5a84ec1865a0d9275fc2990e353af65ac85c916993aee1538e288387287c5ac8a63153e2dc456086570caa070c0e085298a5e14a45da4eb981ce0f7c1a84eb781fa162a75ac57108a216fa759cb5d0b922d42758c8d300d611e435b4eaf85ee0bec0fd4ead961237645bc4ea7854e3a1438c4e759d0a1c5a738c08f0a2e1c7c51882a89cb3146c28b84549cab06dc0824e479bb22aba707cdd915f138060d9815e9bdb020c03f864a9bb30fe44064dcd958a2d7456f8b330a62011c2564d1596ce2b7c68a8b6e9b3b147c3c086498116192a322c649011a19126acc089010a192a67ec79d0f4a1c5a67ac6ed16c5013e04e804e99e32884550806a99cf2b6c5848af314b22d8a671c01b05e60aa4030801494db03f455b49e593ca29b43f44c958aee062c2b94a498cbe17c45244a6d8fd60ef457585c915d129a619082cb14cb0afc38c4a6188a211cc52a4a458036291252ecda30fd2) (ReplayFast.packedGroup 6 0x17e41f582c30cdd38161ca8f831ed20d647ab8e049f0b1cf458b4f579e72276c7ab4f8188d21a9a79cc8eb1b1e0edc7b887fc9c0b0e543fd83b71b1e239c6178e0e86b307f4104835919ba1fec3fc83e301962efc0198a150d72381437a8a1d0eb228621accf3904120e547ab86151f060d647c04f8380be018406583eb0ff90d667ba8359082d3e0610481fd162e3cdc3594f778eb22c627abc3951c1d3cde58b8f370dfe1d6458d4f39841200a41938f3919ba187c7bb4cdd9eea3d5c66e4f7793b631c43fc85c30a8e161401d8ece9e73187c1048b170e7a082458b81fd1e721aca039c61f00e533765cd8cd78bf2335a039cf69064e20244ed89d91bd623ac60e8ef519ba01b40398f771b1e0edc3fe87fb0b86032c3908f711d9e3df435087bf1dad3dde1fe880900ee01cc03689db11d63bd47a78327183a277c4bb89d9120207fc7bb87fd076e0e741cd81930cae1754611cc231a093dde10483271012276c4758c1d0b863b3a66ec3f919b93dd639e8a1499bb167c7b4880913b6276448088eb1e9e0c9c60e8cdd076e363c1a1839d0412031c06681471152228c45681c51eee0f8c1f28f7501962a547bcc73d0ff13dd610489db11d63d3c1938c1d13ba373c7bc8bbf1eea3e043fc4f79841207f44ed88eb1e9e0c9c60e803313d6285442f85d51ef21ada7bacf75177e1fe27bbc9df12ee29fc42f85d50cad33767b4880913b623ac7a78327183a1ff43fd85c3019617e47b88f79068a3ddc36e8f7d1f0200c40198cdc9f03326c66a8cd09efb1bb43718f7d18163dfe3e48a189efb1f245b44f77819a1c844ef897713b637ac7bb86a708d63dee77c8ee70cad3de64ed88eb1e9e0c9c60e8d5f04123ddc12d8ec09eef27746e78f7513ce3b3a7bac7211936335452b8a9316c23dce3c6878b060614a27b8c5f914022e6a7b7c29d0e313db62a385869ed7151c45b4f6993ea29d449a8aca9e9f0c9c1dd80cf06853bfe1cb8f4f1dfe2dda020c019002a01027b3c34302ce0e727b2c8a511ae0a4c1d08f638152051a7b0c7351eb53d7e3a086b69ebb011c2574f5b8de61aca7a9c73d16cd3bfe77f8f529e67082434189d50eca3cca7acc1c50cb13d5e39e8a949eab08243534f4f872e3d3c5bd861f1e3a2b722f3c05d12ce179a7a7c3951e9e2aa46fe8b429e9f3d3c7a944178ffa105c3fc4f5394122a2458889359de217dc2fc89349e9f0c9c1ca8f4f1bfb17cc3fc873d1bf93d3e2f987fd0ff20b441db839500be37b41f585bb1a3a04d46458e219e9e0e726fec5f30ffa1fe41688dbd1c4237f40c4806b17da16fc05c8e009bfb0b442f98dbd0af213c423e806b08a237f27a8c68b17153d3e48289e09e9b1bd437f8f4b96aa1d645ab4f498e7a1ada7a3c38916413d162ec85d517653bd61938ef49e870d142afc7bf0abe1a8a7a0c75917253cfe0ff82051a2530f60668c3d19fd3cf637a86b49e77152c2a688509e733c6c79b4ba19742071279bcb170dea2c6279ac55710ad3cce3518b8909ba2eca798ca9714b62ed2797c2091aff261464086a31afe0d12796c55512b93cae11c823517153ca62e38f278a561952789c6b50d620b3c1134ce999d214fa77ac3b9040a0d02672c73d19ca38643fc4edb8aae15540a08b8a99cb1d4c3fd82cd05861adc38c871d08ee14646724873916e169c2d48689099e13e409e88729aa31bd437f8f130a622da21cbcec3072e1a3c77a8d5116822d3c5ad8af514ce288c5bd85c5064e3764767c54713b6277c4a38c711db622da6a8cd5116f235447618ece9dbb30cc2b14ecf95e62d345ac83270d1e3b742a789db13be251c63888b712ee16142c3803b06922cfc2e28ece9dbb20243ab873d0e2e1fe43fd8bed1d9135467618d5116ba2d0c2a38edd1e293c963ac8c891acd35467618d511e293c8e22b81fd0d693c5639e87f90ff61ac42778ec9831a182a6a8c6ff1d922b9c5758ae91e2a2bc457285470b8a3542764c6f50dfe3b2459a8b2516962d24790c5471b753c2660a88089d931bd437f854f1d922d5c5aa8eef9b762c9a764c54f064e1bfc3478eef1d9216142c383491e113b264a8893b186a277c40487591d922cf478fc0cd0b8a1592784c54f0076123c5918b2d0b8a1d6440489db13be251c45b89771d9d3b2649d8cc113be25bc40688091df20ff41fd8759167a297c7644eef8a9e1bd437f8b3b1e262da42e28d6712e6251c6388eef0ac53bd61cb8ec31e123bd457a8add16f63c767808f1b9bb20fe41b8823b1e2d3c666dd8b309deb3b0c77a8b5d16a2153c5548a291dba1cf435987f90ff60b3470c4edd8dfe1bd45ba8b6f1666123c2c28cc112de359c39e8edc9e2f35847604f158dea2bbc2478ae49e271bd45954f1187121f8a77acec31de93bde1b88bd69deb3bdc77a4f0f87f20d9a785c9d910113bde2a78dd913b631c42c28f0b091e1f2477b4f0b961e28145428c529e071bfc3594923801a21444918891092a359c2e585c71e060814682464581c615ea1ccc47708a90e5e322839507320e5c7858b649e1b0c0c3c84f0b942a2a546298b16872f19141ca8399072e3c2677f8b769e0f0ff41fd8bb49deb28345468ef49dff2c7477dca211542314a1cbcec3072e28345468b4f1deb314c5894bb197620c22779c32d1dd50e5e779839715ea29e44fc8c5315c53b460a18ba4872f)))) (q (q (ReplayFast.packedGroup 6 0x29ac5138da30b86176c2ba85790b26115c5628b330182011c7dd8551090e3ed477a887b11ba363c0ff8327073a0e6c7e98fb28a57308c42d8b4315be2d742cf832700e60ef45bc8699139a271c4e888eb1abe379447f89771b1e0d0c52680bf16ce366c562825b1fa214aa12dc5db04b514ae19388eb15be363c0ff8ef5154e289c75a887b0742237463a425b83fa2ccc023852b0cba042c7f28457095e096c1b44fe59fca12b42478f3d16dd3f9636e86b49b372b7c2c9804f16420e243e4812f16de03cc6cd469996862b7c5bc859f077a368c73b87eb0bb61c847ee88ed11ce23bc62e8be51982227c34c872b0e5e2dd45b386ff0d6628bc38c8b330eae1da45b786e91fc7123c6eb46998b862d0c5538a6b144e2ecc43b89191fc62b1459980471fd20fd47f28b890a4a122c7f38585095a1a6422184709fd306840cb811c9fcf149424584a69fcb069430e8b889fc72a9c53585930ae6115c59983f716420e243f183f517121b74245852509493f8634186e30d453f762e18aa714d6289c1938d8f1dea0d0c0ff887b017e23742ba85790b26115c5628b330182011c7dd8551090e31d475a83a11f6b240c6f28c71094e19442c24eb5833a3eca63ac2e10525216e611859f00e6216c56983f906e223a65478a0f14a60c9c1de8b59113627344e388eb11fe30bc1a1839d1016203463b816701523ed40cf8c7491370c9c1de8da30fd6137c610896502d605d41ce834311d6240a08fc327077a368c3f584df11d225940b8817517f6226c08f49658bc6217c4b248e9840a3bd415b88e904dd216e611859f064e01cc1de83f910b62b3c7ee861f101a276c4ec88eb18b224046d1839d0736170c09a828b15b63ad47edc37315553ad62c985750ae61f2475a80bf01b216ec2df897b1fb60d1a7efc01712f53f764f98a73064e0ef47b3861f101a276c4ec88eb18b224046c783431b460e741cd82af03c602a42ed887b10be23744548fd3028d216e1b8885a9fb7145c0fe864b03f6022c1284fd9802e26da42dc59f064e0ef47b3885b1faf3d9c19383bd1b461fac2ed8c210c3e20344ed89d913be23ac4808977183a363c1ce839b03fe3be47eac87b1fad315e1a48c5718393d9e19383bd1ecd3f3e2cf8327077a216c2cf8327077a368c3f585db18422a7c7e78fd49faf3ecc46e8fd29f9f287c7e7485b939a271c47588ff185e363c77a8343073a0e6c405880d03fe02a4171862510b53f5640689db13b223ac4808c1d1b1e0e741cd8d0503fe3ecc46a8fd380ee0a4a7e7ca631f9d3d9e73b89cd138e23ac47f8f669fa339dc64c8bfa9f9f188c3128327077a368c3f585db18422ecc43d8b8913363f3c40589db13b223ac4808fb307393f3e19383bd05c61d841cd8731120623ac5264c21864e3082782cf0501a53f364e889770cad3c9e2ed8f269f97078c15782929f932e1c3f54fc597663f145c44fc7915e2e240e285250cb53f163118cdd09fe176c773865a9f87130429f4fc18aea2cfa7dfc0ad014e161a7dec8ef113e046a7ddcd8f1dea3ee60ff8ba49f6f11dc2b94fb3864e3bd41a1885f015222a40a34c2380e6308c5ae8adf06e23eaa70ac1c51c293eae2eb8da3139a23ac4a38aa714d6289c19383bd1b1e3d3c77a834303fe031c2a38d35116e11144288d051f4711945994c23864e01cc1de83f91f56283c5478fa300ee151c3198c2310193e8e5ac8ad30b3e3ecc1b88a8f141e0c9c1de8fb51f46202a7dac327077a1d843b282e316ae2d541cd86f91206241447589d31b1e29343f581fd1b4a2d4a7d9cad30b3e3eca611c9db13b222dc62c89011b461fac1cd85df0bc207c41588c229f67294c5078a8f06e23eba7d8c327139a271c47588b711fe0e741cd81f10526015c1028147018e0d1a7d7c327077a3eb463b8fa393b627644758c5912023d3c77a8da3073a177c7d188a31a093eb619383bd10f237bc4548fad1b461fac2ef85e11a0a308677a82b11842239a7d6c327139a271c47588ff1f460e72337c28b0cdd3eae2eb8fa99b463e9e4e38c2f19153e9606783469f470c9c7a783431f43031c0a34f9f819e0d1c2b281ff0a952f1e2a68bc69f3b2f944474f9b8d06336a637c63118dd3e6628485849f2718c46418ca49f1f1cbc3968ba499bb188c66e43979bde3e4c5c44073872e01cc7c74f9795e21d645774f958ffa1fec3a98bbe9f1f2bd47c78ae29f27341422f88529f231a1c34288529f1f29e44fc89349ee3187c7b64073872e01cc5ad8b151522284449a407380e63dc45bd454b8a9615344294f178eb208ec78b880a9f1b07e41544f7195ba2ddc30f8f1c9dff03fc42840739dfe0e5c0398f709f171cf43594f898f922dba7c1c94b1a5d3df645589830d413dc65908aa9145224d2039c073163a2a8451089349ed311a42b34f57812a02641374f3985161c62774c7bf17fd3b5e16e82e704cd3816222895c88bf152c22f856299bb13fc32a40739ed20dc40394cd792e2359a1acc49f0cb501ce7b4807306b2381430f8ee919ba335c0658d1d0ffa20341db89db11d6363a66bcf691dd237643908cd7064e276c4ec89df1bd623ac4bb8c1d1efa1a843df8ef91dae279c5cd4ee98ff60edc6c78ee911cd38167b4807306b20c9c1ca8f831c0a18544038f571e72240c7b887fd076e0e747c3c1350b753d5e1ca87fb0ff2) (q (ReplayFast.packedGroup 6 0x1cc80081c316ee187c27c43978c4618944758f4f1dea357c4a3832707f20d94119823717123d145e38396924324847f78cfe92433cfc2ad852f0ca913e656d8b3f163a20ec5b889db11d63d3c19384f9167e2b6c4ed88eb1e9e3bd454f8a1f13be25dc6af8327165e359c2988f450cb622bc0e283fd10e706541b34495915e2484491849489f32a7c5318a1f13b623ac4a380cd068a07f41048b6304b6115c7a4425b8ad6159c2ea8f3e8387187c80089dd1b9e0c9c0398fa715b62ddc5a681c304b62dac58e883b16e213e43738759060a1e442988b2e89f32a7c5318a1f16ee27746e789d912b624045b886e70eb2153c4ae8d5509f21a0c34586890b86171c5b18d0510f63f44428899b0e660edc0a18f7307fa0e7227cc9df12ee27644ad89db12ba35542d488730d161a240a181411742196212dc07304b6070c56d8b7109f22d326aac5cb200513e64ec83270a9e257435d8a9f143e276c638858508920dc44ed8c710a9e16142c389df12ee23ac77a8d550462171c5d988af1242248c24a853109f2196a491c9df12ee276c63880791c2908c632b8655032a07142978ee483872d3456d8073163a20ec1188b6b064e276c47583771a0e3bd45b8875916e21b9c54f8a63143e27746e789db18e227642a7858712ba03dc07d868b0d12070c42883031a0a14bc3c8423196e22b6c5a685590d763ed45b889db11d60ddc77a8d07153e298c50f89df12ee31c446689d9064e153c2c3895d0b0a03dc07d8449038601ec181892303fe08c413341c396e20ddc0848a9f14c6287c4ef897713b623ac0e185290b8e196c682810b1d6a21427dac6f1165d3e9e5bb859f0ab240044ed8d5f064e01cc56d8a1f14c62a7c8038b1d10762dc41fc837106ce0d9411b8b2f0de2276c47583711dea277c4bb89dd1b9e04046aa8fb51f4e1d7c7fb41718a62359c0b8865a9f6b3dcc7da85e789be179a6aac9df12ee276c47583270776263c6aa8342a00f400456d837713b6357c193900587f22f6a800d00116b1400e09e85a8a0030e5430f8eac9fff0c9c640895b068e034c00581431ffb12cc2d74ffb808e12aa7fcc1b30b7d3fde43c88b29feb0edc7e84ff389621c5a7f8c17d017203a277ec03b006a3bf4523498f864e263a7f7c5c31fa31cf4400498f8776263a7d3c1c50a52196a786cf4517113ad60ff83449a0f0c9c1dd8d0694572f943674937800a0a4a12dc83b163901ce039825b15ee2b1c575893715d217245798a2b13b627644ef8d5f12ee3f4249bc25b00e62bdc49b8ae714ee27dc5758ac70b3e3e9c75a89db13b227744ef8d5f1ab631644808dcf12ee3f442ed85dd0c3e0cb41fc8fed1a0a228c46a8f0d06ea0d9c760819b046608dc14983a29e1b0cb41fc8fed155a164c7864fed877e1fac158839a9e1b2ab41fc832d1fda1f24577823b06da04047864fed87122b8a786c5db13ee29dc2ee8d0511aa228c5d9893f115e0fe41968a3b0fc61f2436e8aef04760db40cd81c5073a0e8c32d87e71fde01ec7868fed0a693fbe5c482930ec6243a786c6dd1fde2bc429887611e193fbe36e86ff0df22bb4577848f0eca324a7f6c7611ee53fae1fe83fb17113f9e292848b09593f4662c87ed0fd20efc1e0861f1fa23f561fc832d1fa70dd45ed4fd194ee27dc3e4832d07f22bbc11d836d02023ed632b8655038a13647724eb584b63ad457b4fab8e5e275a787c32d1e1d3e9e12d8af29d9720341fd83fd0fda1fa432a8cdd077e13645da4a2b95d22bac30c8dd8926f2b1c515837515d6175c53b89f71d6a276c4ec89df128e31c462c89770fda1fa41df83c10c3e151c49b4eb597822baa6cdc4e10a7d28ae57583f91f4e2bac56383f90bae29dc51d89f70fda1fa41df83c11456366c40689db13be251c6af89770cae195426c8d05065a0d9c760810b04663cec2b24da794f2005400c80171341366e30f8aea9457175c3f683c1077e1fa41fc8a7713ee187c2a38c8b13b6277c4a38c7112ee24de69a85870cae137442f88b309f306540e2425b80e6096c5158adf06e22b7c27c8b431d66368c4e68c711abe23ac5a88327077a0d0c05f8b791d86366c6d38ac489f33acc6d189d112ee271c48989cd128e2d445ae83271f5615241bb88b71d86169c2d4813d0282112c32a84f9126d28ae12d80731d6a0dc451549378ac6195c32a84d5126d19c62eb86709457096c0398a2b1d6b2b4c5688c2387f2216a515c25b064e01cc1de8a2b168a0fe461188e711e223fc61789d3073a20342d08da298470fe45ac83bd1b1e3bd452681fd03fe2d4c6118b45151e283c5298327077a0e544f28da30e42137c2e988771d8620342a789db13b222dc480839d0d66050c37a88570d122d52611c9c7185e3b0c4064a2b80e60fe47d3885b1fad05b677c8cdd0cae37bc0b68eca899f3f44060861919ba19545c48bb310a6133c2aa85a690b7172430c8da3198e2032295c4b312720174515800c84b7216c56f83711846216c56f8aa7144e2d742cf832700e60ef42958f6704b6239c4788b9f11fe274c1ce839b1b461fac15885db10be22a41b3819b833602bc0a3425b96862de47b38aa7144e0c9c1de8d8f1dea0d0c52681ff16ce1a644e689c713a2357c6f288ff12ee0e741cd8eb504b63f5275ac0a901a6224445183670336051a34cc3bd064e0d0c05f8f67154e) (ReplayFast.packedGroup 6 0x3f961df87ea934b26943b34fdd8ca601cc57a8f3f106e2b8a7d1cdd110153cfe3298af2846b1a2c11a86ca9b9b114452cc4e308f923a62dd88b39fe215e2329c07303862b7c80c83710ca51a666c286588ca72b7c5bc865316ce2964474465396f20ef45ae869911da239c47788f118ba23fc44f897713a6368c73b87eb0b862d742eb8b430e422aa45148653158a164c80e857301b2038c23b8479136a01ac10d87cf0d65194e1de832716ba2ccc56f804702122c8445988410ca62dd408e86f10b063732474cb7510822c82459cb5d0bae2d0c39085db0b862a9c5138b2110822dd4395885f10f622cc46e88e9158a164c80e857301b211dc59989b50a62077c32d81c500ee065c149839a91d33cfc3ed8b330d621bc44744f3f8ae623a43788b328d332de45ae86991686175c6d189d112ee273419383bd15be33dc7a78c0d154e29ac5138fdd1f462c8479f884116e93e8e4a383270686031c7a78aa714d6289c2b188b7088a3e8c7dd4fdd95be175c6d189cd1e9e3bd41de832713a225dc6388cf7154e289c590884116ea08c47b64699a03e2b7c0278b2116f230340fe83bd064e0d0c05f8b3316ba21045ba85310de240842c98ac50c2e011c34c8da3139a37944748fe48d330c9c5fd83bd068602fc59986f10b86176c2bc88e9124e31647ee8698a0432d7480e85771b4627344e88de512ee23a432e8ac5037a0e24099501f95be407c5904fcd9f9a368a80fcb7910822dd45bc83bd064e0d0c05f8b330de22d742988aa714d6289c7e785c30bb6177480e85930af22b1447480c1124a3eec6608bc8a03b170c2ba5019838601cc5bd9019203720dc5904397872e129280cc1c316f13ec632a81990cb939f673e8fb0a02f14bc26e878a9e7f07fc79f8f3b0a5e22b4809c65d033207127d8c6b70d661e745c2847a9e9b15242b14bc9890e3fe2474c45717922cca12dc5f30ae9070e03981c304b623a44208b1491d3096c03981c31f622d6c1de8ad3151e294c1938b5707f223a459b9017101a31dc4058f4d138e23fc1ce819f2026152a7a6c757077a1fac390872316a61c647a68494a02f2cdc1de8a8f141e0c9c4ed89d911d631644808da30fd60e741cd8fed0b9a177c2f087210e460a2c5a2885f10f62d4c80ac8a911ba2eac38e84c1201607f41a380c70aba051c45b80771fff07c414948e986e23ffc2ac88e92027167c7614fff8ab20ef45478a0f14a60c9c40689db13b223ac62c89011b461fac7f6839d07361c84394872302d6259443b887b00ba2d4c68281430b4a225446e8939116e07c4149885100f61a245aa86f50d6607f460683771ffd404606784651e0d403e1fe83fb1bde24f42ef85e11e0e3fdc39583050de214cc3c74fb587f60ff48014fb1906e2c5242dcc77101607fc0cf82e310a9096e7da825b038601cc1fc885b15b22104565485b90b63ec4645500d98b223d27d8cad113e629cc1de832713b627644758c591202368c73b87eb073a0e6c7f685c30bb61c843918135051621dc42f88bd11521c642dd85bf0a323ec40a380090152083c1a34fb18322192a2a5c327138e23fc1cd82e3073a27344758fef00fa21e45c488dd11523ec42a6854b028e07fc7d2500b88f61ada804cc991b4533de1bb8cf6a00f32641a150039eca3faa800c48d0d9d3ed612d861f07f2216c40689d918b23ed26e2c763091a37146524ff98aa2161212fc25f0f213fde182872b0f193fbe0138029068d3f5e638858c9f9f368c6c286549f6b0dc47eb4529813614a27b3c87b0412179e4cd8730872f3304492425b838601cc12d8add106e2b2a12dc1c300e6179c12d8b4114462a8c5338bc113b63c741b883969c2b151c2c249218a621d643c5425b906e20cc12d8bc116362c4430f83f906e2290c53f89ff13be25dc4ee8dcf13b224044ed88eb064e3bd47a78e15161e14c43788d670cb61e443c585c31e8a0c0c3908fc71002064c1db839c84b70c9c1bb8b1b1782276c4ef88eb12ee341c588861f019a0ddc4758c1d148629fc4a3834504b6082458b8343076e24822f3c1c30bce3d9c5a786191e393e9e1bb8d071dea2eca7b3c1c300e620dc58986191e033c6c65d4d178cb63ca40e0c1c11769179e0e1832707f2179c64589db1abe0dc41b2823b1e012f262988f5c8bcf0fe40e1832700e620dc41985f31ece202c4ed89dd13be23ac6af8dcf12ee2c6c5e485e71562164c2ba80bf06e20d941a2834304ae0edc68b878c8bcf2f2453f89ff0b3e15641bb8d071dea2c3c30f85311ace179c3c54f6780e6070c41988371d6b2c6c70ac75919771f2458c4bc98de22c3a27ccff90b71133e39a86b0851f0b0c38c41c383862b6c1b88a9f14c6287c5ac8adb077a0c9c1478b4d1d7a186442d8da307fa0fec4e689c713a223ac4898c2f12ee30341a18ef503fe133c0b6428f87f23d9c1fc8fce83872d64800807303862b6c5bb84f906de0ddc58e883b0c3e2dc459f828f16d6276c6388ba18a8e16142478b2e92471adc2cbca2f0e390a3e59f89df12ee0a3c5a685c51ace2cba24aca2f0d650a3e35d859f167e276c4a3828f0bb2033c697428f95822cfc54f8a63143e2b6c4ef897713b224044ed8c7111d60c9c2a385851eda257422480f30b2e1254452819b12460ee410283a1068e0a3c5e449239e8a08c22cbc531009e165c65d865a89f3))) (q (q (ReplayFast.packedGroup 6 0x2a7c50f864f167e16445978ac10de2011c08f405980b221543148b71153e298c30a83bd064e2d34319863104c6271c47f8c2f073a202c09a854b189a2cfa131cb4d163a0ddc56081d9153e298c50f83bd064e368c3f5901f0b861ca433c85232006178442f8bb311522e24780903d04c6276c4ec88eb12020d1c7d0839c90ab01645b88a9f14c6287c1de832719ce18b431789e1139a271c47588ff185e303477a839b207a07fc42a49e18c5e18b41de83271b46407c2d085d10ba60e745d989051712278481e4ce796e22a7c5318a1f077a0c9c5a68ce7139a271c475825f06862cfc05f8bae99cf2dc43c7ca9f14c6287c1de864f1b461fac44d87290bc2097c473863304cb0ef41938faf1f66388481e425f877a0c9c47f8c2f073a40f463b819f1f5901665b88ce720562734475862916e20ddc560902b138e23fc4e78dcf139a2c740ec8807153e298c50f8615077a0c9c5a6863120a6415c2a388ab00b20994394872b1e0e3e94131825e80b3151c5318a9f1fd62d344a383fb07fa287c29186790bde17ac67882ab00b23fac1938f9f1e0d0166452832700b213542b480c71eca051c0f883a084cb1e2c132878ea0af2cfc2f49002a0a72c7454f8a63143e193c2e1900f20054146391878aa0572a7c5318a1f2055339e5b88a9f14c6287c67388f113a640ae6d1901f20562d343169050a057170c58e8a9f14c6287c30a90030c62414a801cb3f1f8216ec7f881d92055339e1de8c0d03fe339c4e3862911fe0c9c1a180bf1dea0fec1fe8a9f14c62d345d78b3f1e9e18c48014ce79dea2a7c5318a1f077a368c3f5898f0e5218c4783466f873619bc40548cd80e60ef4193804b0c9e2dc41fc880d13b6276446688eb18b224046d187eb203e0e6c1ce87210e520dc46734fa387f60ff454f8a631fd611664418a9f14c6287c1de8591165e2b0437880c11f4e215c394852d08b21fac6f38f5c8bcf21ec2f34ce782d60c9c1de8fef072a30341a181fd03fe2a7c6738bb31a0a217c49f88d5112e1acc14986dd00ee01ec1818fa305be3ecc299826d0b9a011c7b450559b46407c829c5e10bbe3c1a828c5d10ba63c1a827c5cd167d41264e389130b4d407648289d29ed3050c09e80d288a70d0c05f901d1b4501ce025807308a63da456e50478ace41166218914a083076433d4f69959620d48224a0d8a8e2b3a229c0730096114c5068b1f0c2a0e5441a8a8d0bda1fe43fe8e1305a23d5e1f5817f030a16f478bc67d0a1e1502546c629162528365068a8d16e53c065c48feb1f452ebe2f48574951b1f245b683f906e23c5a506cbaf20963d5c2c78595108618543148a8d141a0ddc8204a0d9e0228344778c431ed241064f890349ed340d45048a050a8e03347b44f5786e2210c825865f064e18a41fc8c571eae276c4758a0d9e02283410483b71b1d3d5e1fc86290c6218cc193903d1e0208243768a0d076e363c47688e7119e2e7c7ab904106ce2e242bf80ff1f2222aa506d0350ffa17b45064f01942a40d25d7c843208d114e0398baf1e01010e2298515008540be33d86810a22150278ecd5b18e240a25d7c0730096412478e904b19a2210c1938dd913b623ac5d790350196197c3fe85950b1e0edc5388cf715112ebe4758327140a28541048baf0b2a163c4f88a0906ee35b25d7c20913d6279c01188eb1bd640dc8178bff06e22eba826cc3b0acd412e42189c30e7a032c3fc504990862dcc823ca9d143a40d2039c073159601cc56e804b107a41164fa8a75206b3bc43019034a0872f744475041806a00e452b820904d540fe04d80990f2140f61fd903b8ec2202a630c75118c12a3604f80a3151a17b433e503983061a02819c4650949270e34789c3006200cc7ba86b68cbf197c8195037805e00cc50485fd0af5197e04f80a30cbe1a025d7c6850d0e2eba67ac5fd0ae901ce58e807319ea2ddc5508a210c5224d45a650359de23a0c1f18e16a067027c051867e9df700ec01b85889d5b09bc13582d9061133d60398b7116ee0e5475689d900960c9c77d8b3f0a8e2a845108985190225744e18cf4a06301744a04cf5953e298c50f8b6319ea08243428687205e0dc45d74fa5864e0eec7d24baf864e3bd47a78345175e3412817c46b0e4a3d524e1cc1907ca270a816c1d1086d40ae2c885e90b7219e426384c10a8101ce039804a90b70e7442d839a9e7f03342b346538f220edc180843080e72ddc41e8b1c809701cc3298f3f009621045715029891e409e36487bf0b09012e3298af715d6187c0254fa38ec20c0c7d15021a03e3f7468285db0e521fa27eec5dd07821fb2025cfdd0ca62bc479f8af715d62b1c02586f10a6240a440689db13b227744ef8de518b224046e78977203e40843c8878b13ee29dc3948723204e0c0c2988a3b02e2359c32d8bb30fce3f1c0c98e22a043408457841c18a62359c793865b0bba0702814c65307f22bda813c5310de2011c7ae8d67095a10fc2ee85d708e2246443b5025860a1e4a80fc3bf04231cac3f5404b94ee28ec4fb83f9101a276c4ee8deb119a357c6ad8dcf2042407c7fb832d0f922bbc11a823b1aee1b3c3658ec106da11241ba810101fe124c42e8853117e21c45c4821100960c0c134502398e2251c7b6810b1a5d35de64687231aee2ff280fc6e7203d40863ac901f8f922bba80cc2bb0fd5) (ReplayFast.packedGroup 6 0x2852835d06b00e541b648a893b1a1541ae38186fd142a19444bf4d318a8e03346988d429aa7151c6a95069990e359a66bc547002600440078bd108d228642b186f9186a335c0104d3d88d2082469e506797a22852832cd6720c725c4830cc590fd1417e36680fb1e553e6e0098011001e1be4382897f12f63e6c502505d88d6118c5d2505b9156271a82cc1bd0cad415e28b85bea0ab27b40098011001e03f41b388fb1276350c7b6854f137e37f44b650538e821cfc035504384761a241b480ff10ad40ae1c1901581ca0d42808c589201f35bc36650038922124c5c54fef87ce0fa40354c018ff61fe41f383e918011a963fd87f90d6606343524fb591fa1f127d9cdfd0be61ff43fc83d907b613c40354f1f8a923c7a7a3cb3316421f245b7848f1e8e115c192836f07120e1c5628adf01fa08ec374804706d2049c2554faf8a8e03344a585669f5b153c45b4f4f8c3a3ada7a3cf471e9d3e960c083b29f3f0d9c5e5cbcb11e93d3e3ec8ac51e9e03f419287c916de0dbc7cf88e7173e0da411d8adf1f470e1c5904fa1875e0ed416183f09f3f0c943eb836f068a07f435a8b2116ce0e1c1048ade9ecb0ebc16183b49e9f02fc066857716853c6e19286df0d06275411d8983180a2e7c36583691e030d940d084029deb088c3594eed9bd623ac3508ea98f820d0251ecbaf0bd23fc42dd8a3d0b7d38860d681da88db13442364d9588d215246bdd0430d3d35de11187410e7e0d3c1a9818900d533c65488017002a26e25d1c203174533861e1872f0fd52436343832912b9194639186830dbe1d646bb880b19e219443648ca719c226446ad802b09b6261462c89ab17fa1fac81f878d02ee0ae443d88e5121a0c1c4ea83f9078d19463ac8d771016202434186511356356c646857d06c222da633c03b18cd19463ac8d771012141c247803b101633c40d286df0d061c8c81f878b1bde24f46bd869f17ba273c3f484d70ca214ca6bdc50709aa187c2994d778eb21b7c341872313b627644ee8deb1ab631646e78bfd0d3e309c6468d770fd21fac81f878d0572136c16c81771cbd319e5d98c6699e31d6436f872305ca0b6c6468d950f19339e1de85cd18770d0c61d856491130dec4444c678a0e315e0d28b8898430d9c172836897f31544243858893e70304195834293c315d42bb818d18cd24de75c8bf892631aac35684f4919b005c00c803e91170764099485b8c5a329242ac47912611ffe4558ca08f1f14f4340454b8a9216a224ac31b0f7111260ec843484bf20e42f687370ffd01ce025807300b22b641fc8a3714e60ef4193825f15b61124406903d101631dc3ab875915ae12544e689c711d623fc1cd839d033e21e403e88a911ba3f2c1a38fa5018e18a40a34495877a1fac390872315aa1c6437a8494889315644f98a73077a0c9c4ed89d911d631644808da30fd6407c1cd839d0b9a177c2f087210e460a2c568885f10f6405456a425f946e27cc539864f15b6112412f89d910161d647764449946e27cc53983bd064e20344ed89d911d631c462c89011b461fac80f839b073a05ac394872312ca217c43d88770b4a050c44b88bf116e07c41078857181a0d1c2248f69021e162a132c75f091635ea08fc3471f420e8203dc1e7041d0166039804b00b2047c3c783f906e201ea12fc3bd064e31644808da30fd6407c4f0839d0e5205ac4b2407b90aa152c44583bd064e01ec42d854b1116097c473826484bf368c2f0901f0bbe21ec46e83bd0b9a0c9c47f8c2f04be0e6c81e893684cb152c6d185e11116177c1de85cd064e0d0c2ae86331f6609941ce803b006e240c44dcc710b1101ee03c807500f618b47d7454b911621542a5488b864e315a42ac8550f922a5a42ac6e70eb23aa481f454b877a0c9c32788550a96216e4e689c711d6357c47f8c2f181a3bd41cd839d207a07fc0cf829311ba01f401b836690ab18b463b8cc711351e3e08f83f91536286c52f878f06e20ef41938855077a0c9c6d187eb0bbe1784610887b1766266c3988a4d11ce23fc617839b073a202c63b819f05c62e223c7c3711536297c1de83270c9e1e3c42ac9cd138e23ac47f8c2f181a3bd442d478f9536286c2a5c629113500960138025069230747de89ee88b30474148c8a112b1047e1de8327023e0fe440689db13b223ac62c89011fde368c3f5901f07360e74394816b08b20dc4148445980da01bc0388f1b0f923cc2148c8eb064e0ef460681ff02d63fbc6af887b11ba0a4c16f8ec084c71a2445b411f877a0c9c50d8a9b07f220344ed89d918b224046d187eb1fda0e741b8816b09be21ec4cd88eb149a1cc202cc073077a012c4668b71143e298c54f8059023e18a41318377158216445978b3f0c6618c414889c70a96311a148c547077a0c9c6d187eb203e17842ef872310be21dc5d988a9171240f44ed89d918e222dc480839b073a0a440a3819b00161624247888a84c7047c54f8a63143e0ef41938263139a271c47588ff185e097c6068343073a40f463b8b3f03fe067c22c8b8884c71e3c08fca9f14c6287c32788070c52047c1bb8ac10b222cbc59f86f10c6241544e689cf128e373c7fb900f1a6a4044697411f953e298c1de8327023e27344e388eb11fe30341a18ef503fe098c59f8f4f0c623ed2131c6311f45047e54f8a63143e047c3189054823f)) (q (ReplayFast.packedGroup 6 0xed2011c6171a85004e06685471f5e0d0c47388ef1982227c6864011819a252c680400f802600440078031213a28a44f68a21135e268401189bb07a220dc3fe85c3005e3e6c696888b12da2604019c5491a0218a46a0402f93da003c0088013004626ec1e88a21106e1ff401889af134242745148033005e05b481b89810aee28442e18a19141105b650883d1106e1ff42e18011001e004c01889af134205b44f885931412335c502416d8c3e0c940098011001e0dcc07e8a19137e412c4b6854f0b0e25444ac88fd06ce256c4fe40238022003c00989ed14424274514816d137e008c6de489d92a231c462c895b13b600b63f683b71f51008e008800f002600c44d789a113ea38242c9898106e6284430f80fd140a0c942e187d5005a25ec66f802312e627344ed8f2719ba1fb46458d27078641f2011c0470c3e03f44f589e7004622746af8de518e2046c07c836918423f9c2c38bf9015a08cc5c5402d805a004c008800f00620e1c83c8285004208bc50e8d6693eb00cc017858f0aed05b6008800f002600c44f68a21135e268419289f5142a05b44c08373019a281484887030dea25ec4bf80470476426607e90978236343c1b450918ab2004c0188bf49f1f08ec79ec48f1cd9286630f8d4882db27d450a8011001e004c01889ed144226bc4d0909d14520c944f380230212222c50885d7140a151c30f8ecf1c76322c1ff8a19128625bc0b68564943300cc0188cc119f63cf450c4a1d86d22e7c4b749f58022003c009803113da28844d789a1213a28a419289f51316263462188f1143a25ec1b88209068a03344f88a0508d2222c5088f7f8bae34d250ec0130022003c1c39079004219447bf49f58022003c009803113da28844d789a1143a27c41c48a0508d23e3c4fa907900421c8c375869f0f7e37cc2eb8a11111716544454f8f88d20c944f589e700460dc410486ef17fe41347aa86870d0a033c0638f8e943b00440078013006227b451089af134242745148a1d1efd413610486ef209941ae80387ea943b194450e906b13ea0e1c83cc70520f141ae34180cd06e60c94104834511ce151c455506788020d9c0d1880ca0ab1cb47aa84db0fd108461e1821081f3100407c83668d731c0435c4d579076355a825c033005e420a7d4c619101a27f62d483f3026a0eba485c3c910be242a4f6c9ed0026004400789b693f3121c5c549ed801e004400989f9137642745148837213226847d48a1113da0dcc82549eda13a28a40078011002627e44dd8fa9142227b430c89fd065a27c481b854f20cd27b684e8a29001e004400989f913763ea45089099134220dc4fe832d13da25b46fe8a0920aa0dcc4f8906b206d41560078011002627e44dd8837213a28a47d48a1113da25b46fe8a0913fa0cb482a906b8c3e151c833ca050066004c008800f00621f243ea86b512fe28542478f758d0634e266bc61f0066004c008800f00621ff43fd85c319ae1f2435a906712fd335e30f8cd71ee94156008800f002627e44dd8837213a28a47d48a11206e2604825c9fd07f20cb430f9054a06f00bc016800f071204cc09781cd020d3ea6008800f002642644d0883713fa0fe419690ab1f363ea48258595206e26044b680fd019a34b41b383b71795412e008800f002642644d08f9b215620dc4458981019a412c48a88ab1886239c1a183b721221ff2825d04b142a1a0c7bf503793fa0fe419680130022003c2ca89810c524152445c38911153ea62a38f9b8026004400789bf0b1e40da4fcc9fd213a3ea47cd909713f13e7e2ef87e89f37004c008800f136e42ac1de8a2907f20cb40098011001e3e6c2c785951412260407e80cd1f3d3e6e42190ab066a28a41fc832d00260044007906b070e25ec02c80130022003c1c38389130242ac1968f9b00260044007897b21560cd4196803301fa3c4c1b38a1511ea32045264f9b877a00cc01780130022003c7cd506b877a00cc01780130022003c3f1906b1f373e6c2bb89bea0d70cd451480130022003c8358020911700bc016888aa15700bc016836f06e627c451090858b2a222a7d4d09d145227f41fc80130022003c5089097134242147d45097802600440079097136d42a61a9841d06a9429e47e83689f9b06f47e650a581fa2f546a14ce78a92339a851c1010b0d0f1e42f890b078d428632185b8a13f056c2dd4ce7819a339a84bc02f0062425a84ec0130022003c3e389b6a1370f441d65099805e00c41f08354a12f0df41a9509587960eb2849c2f1064138c61fe8e30a123004c008800f0b8617b44b685490ac9423e72e8790a11b135426b8d3484cb18c4132508b98ce162278bc1d91e2d422630b8d66a0fb27ac4f38023100e0ba46f1907d0cad421e1528718a10b004c008800f0b86175c6de89bea10717cc2bc508198b21a4c3f4507f8ac20d12349cc3512ba1a4c2b1507d832e2ed283cc02d006241e283dc0f3037a04a283cc31d051141de79d88b9041936ae341823b1d8223d447c8985119e31745f2869f04da12bc36587210602148c6d550758d0a1a1c428504d88d22ffc1a287bf209930c66188f54a0e71d6471750718d0a1a1c5d242918522046a669c48f008e1b74066854711da239c4778c5d1982310c44f84ad19f6159466985230c2a170c0de906f8cfa1f6c33c4fbd9f7a0d127cdc6ff1f36) (ReplayFast.packedGroup 6 0x27414481f5050d0186144828703ea08b202fc07f00be018400d82a702bd0186040806112c205741544dd38c3e2f6c6a78eb68c1f374c3074dc98a9e18a467d4a6188ee298232fc01b02bd183e3078a890cbe163c550460f8c1e449c6e4513d901a06842c34dc99502372432f51398bc21fb2896c5df08ca158a893c595154109e635886b704f21c326a2c5a70fd234de25887210e2d183e55091391552374c32f854714e2183c55280a3013e020403f8083019619f469b8a850c2a44b477191270a8e30d462c85650ac627f43f4845708d20edc3908a950d621f846a2513ba10211ba89ccdd30146028404f9139153a44ec33e8615227a20243ab87bb15421b745388a2d012627a437f87050df22a1454a8a75153240dc247905f124944f6051809f1ba644ec33e86150a8e3924538513b81962a8289ccaa11ba6151c051809f019619f454286151b7644de3e48a989bab37545424f998a163e62637ccc1185e31ba883c21d06a9375606587db0dea441c6ea513593b62022892c9db13b2251c62c910b0ac5300e22b8c02a247325c4fa4dc381d60d52307cdc30c1d34fe0fe8bfc8dfb13242dc460f95421f1c32f858f151216545388a85226a1c84051809f0c1e19f430a80a1013a01fc041864d1a5a0edc39e8a9508d21cdc54e86eb224a34fc34f86a70d06448c0fe8a9914ea1bf41445123876e020403f80830f82448c6d383771f5d44961b78d3f0d3e1f047d791249a7f151c69f8982a26b1fe4307c5ed0c1d44ce617880ca26305741d95031a06214d2897c93f0a6944b6040807f0106175c2e68a910c723b8a6fcc7231bf144ae5f289dd1a4d44a62a38ddca24f25446a1512594f2448e46d8a80a2431b94691511f82ba16fa88ec5d708d237e288dc371138944664c28950a22f257447a8bdaa22b028404e822f047629d41c38705050d444e2a78eeb1a81444604f809d00fe4432887cc2f18d944360998131016e041a885c45718061fa24c3c9871539442639e8aa4a20f028c04f86150c3e19e4548510581ca15d2881caa50ca22a72880c73f08ea1c5c28e8454a1ff0c743da50fd87ca2e6a87dc3d7075929665c28a58a1f3062c4a9801d01d543de153871ca1df0d4c1a7818921dd43d61a790f387a60f5403550f186a60d3c35986b5031213c4877c2d100d543b66bb86b2976f1c3c1678bb71c5143ae152877f0e3143a615283ad05fa1c62873c3b30b6e1c7216dc2db207543963f487ed0e520f0468250e3875e0ed40c682c300d5417e6028cc1204e16142c587630f7e15442a9905ea04f30146609026a1c3255c4ef50df89e606340354f358aaa3cd2199c95b0b4e152c4068505033a02a40b382e910f2220c5c488a910ae3e440a2833312b9437686c86031c2e326c86dc3d90ff543663fe87f907b6326a1f4cb9b07d21ff286bc5790d5e0d5286ac72d1a35434e79386550cae14940b78bb4a1a300ac01486a6a19f037c0738160a0af415c2dd498194e2005c00c801513013dd61928f74a19b14bc2ea90b09ff306240744c0186ca0d9c11d80fd157910fe21f8ff8801f003c6004fb3801e3eca49bc00f126d3fbe0078fee919b003c4664c61801e3182829c00f20a53a0e0078e8298a7003c6294d77801e35da352c00f0d49278600789e0882f003c20b4f95801e3e5249ac00f1269010600780409d63003c7584ef1801e3bc2672c00f19c93a9e0078ea69d77003c75d4087801e021a6acc00f1ab139d60078e749493003c5244085801e021201fc00f007d0226007808898f3003c63c4e19801e3862469c00f11a5385e0078e169c53003c7144e85801e3a12708c00f1c2133be0078cee9937003c64d4c5b801e316a66ac00f19a931160078c449817003c6054bbf801e2efa5fbc00f17ed2f0e0078bc280d7003c0354bb9801e2ee25cdc00f17352eee0078bba9a6f028c04f8d36a19706340c083b09e370dc478d50c989e211f2863c6291011431627184caa18705fc0af50c185861c7285fc2c1055142f60c1843698af06040b044fd89fa315a85dc18b21730d441aa8381045142de0078961173626f41f489b706fa20dc3fe90b583160d4281ac00f206942ce0f48242a163187c32a4827904e1fe25d1c46b08c62e8a4ebc1db0cf9081e3b486da84031a0c1038201215e42c2100cbfd13ae0802858cf2b1712099c15b8bb2a15f08e476b86ca9423161c5088118a06b20f481a4207840e08061008ba4a15b080c1948344a15703347cd509d8e0a1f8a804d009181942463bd9086a0fb011c7ae8a21095541e63cc867c9f371bbc2348c411f354136247904b8a9e185c2c250378dc6123c2348ffa9fcf18c46524fb98ca20082704c54f1c113e6e104904d0f822ffa72bc45d0d0a1a8a704c6290b0d36f643780489a8318a44064d0d8a9e185c2c34d038a8e162266fc5b919af147c38b4199832e06644064bbd819a27d2514c8291cad238e46288e2944313ec29b4a1d8bda32da50cc0fd1ed9285602388f511f223ec61a8c5d113e24ec69a8f5d023a3db42e18523142306f46814a0993b603f46af836a940b0f5c1aa4a018b8619da4fec5cd0fd927d62a485cd0ac9003e0078a0093e314c43c840b5818e02d2283c5070d9127b6462824293d70bf420c49e7854a2ef24a5c2051f71222e318848b0b0905b60978133006306a4083402f854a))))) (q (q (q (ReplayFast.packedGroup 6 0x3caa3d5c67b0f5619e28b9c3ab0e3945c617e82f50e3145be2e687e8a2db05ec33e516b82aa0eca8b4c29f0e31459e42290fea2cb06d405e51638e42148c3d950318bae187c5e8854713b627644ef894718e231644bb8d351a5e16143f487ed216211ac0b984930e5e40c28b0c7bb0f6a148c39090630ca9366e2878d9aa2bf27645c94bd587f20cb45ea515d87f20cb41b6515b8a8e37ca8acc5410ced455e0258ae0a2ab1944578515380be19a40eb8e850f7145468118656a29f1c8463f514d92ba452e4ec881083df07bc149514180be1324260815502ba01ac5db8086934730bc489880d1012169c1748505134544de2349109891e1b8465351018a8e31fa85fc32d15c1400e30b86549fff151c7e3d05b0fd13eae581820915913e360da84129e8f17042dc818102bd3cc603286129e5702ec0af4f0d8dc21b7c5964ee195e22b9c5778c2d15c93b7e57e80cd155d233602f8015119924b6341892c8ce319c459b85cd168939f648d85c10b72060427786129ce306241f84e038a8e34e43e28493092223f46db4ded8a8e1b7c24784690a620e5c67d4a11864a151c07e80cd06e62f6c47a88fb186a227c49d85650b8628425e5cbcb17b5375602f8017003200544dd4dad85f6010602f8040923f1efc48f4d3b8a8e3b7a02cc25500b101ce402807283870cd40e14c13864a304a306c05f02fa01aa304c60900ce1832118cef90461016640280589a631bac69d4ba380522e8a673c03b200501ce19a8072990f1cd473e41c3900a070a642c0391e5512de25b910098730c9c6734c1386e634c25e9c0971b592a8650b8f3090ab1d2442a4a9d88963b8254cc51f1ce12a563718faa89fb026c27e446d888211b2542c7c71e8d2a061588ffe945b0bcc7c6498783ee42fa4a6c05f002e005400c897e91b7017c701460f80be3212020c0170081032e00f8226814722844a640a187a21ff202fc05f1509024e196836881070fe4760408180360874708405f80be2a0203fc9771acd018e30f848f094a409c492405f80fe2a8446d8a950146028402f86ff10821ef202fc09315422f4c516806308f6020c04089870f02032c46d8a950c1e020c38c8a251bda017a548c8370ff129d664390b0945b01fc0498bd3154202040418a2d108229d2516cbd31542024c0408083145a29d66e38b84945b236c54a80a3014230e24f4c6190b92195212ecc351a69024e04988db152a01fc358409391b62a5436e8aa10dfe1c0c37a8a9d14ea2a64609848f0c1e2a442988a2d012627a430f8759204e25bc4d3892502e2196c3c8878b095a1294181830509ba011c12e8bb30d9e3f1c5f2819713ba203a554c6d30e3101fe46d807f15292a262c58c151915027e1eb8fd080ff1c8403f9108813b1d74786407f95422a0403f837d013a2a7442087c7013d0276540807f06fa0274544860f1522151c2eb88db152a1f243e38a991552027c3ac8dd51bc34494693407f813a2a243078a910bae37845508083010201fc6d3809d1512183c54885d711b628b44f485470f921f1c54c8aa9064a187c8a088b71d9e35963608d2692c30ef48354945819a0dcc1a1409d91b62a54550894501021c0c4c380a1013a3594143896104a544463118ca49cd303946fdc37f06a536261de87ea94e30de41a749878f922a824a2ca75128a29c454c88db152a2a14378898694e31ba45424945954229d44a291370c1e2a44542911114e2011c2478d89153a14c47348dfa9bef0c946efd0a71331362646d8a950dfe028c05087d11bed251646d8a9514ea25143e48a991bbe2a7437f8d890fc5452660a8eb69bbf183c5488a85222229c402385311bf637946ef84ac9bf7183c5488531135637ec3c549458fae1f1c4a28a9d15522a143078a910f922a643ac8e72928b236c4a28a94a28f210478851118b262a041c49110a28b07dc1145115854e1c6278dc7231e353d3e2498f4e91b72a8446d8c12a207006c0fa8e109c4b0c941b44d4792b6169a69dc4690bae37e2692c8e7173e3b0202fc05f0b75347634381e10d4131ee05f83b706a1236e46d8aa0954b0dec80a48db8f92236a04fc0a1013e020403f84391a8e10ea53cc36918f609aa46dca8511b62a24540860f15222a64552861f091e29e42c98a710142027c040807f01061f6421c843b1a4a3adc1f983cb12b2369c47e8a7d864a389253cca850d1e2a0446d8a89154a123c3078a910c3e2014041807f0c961a0c06580a1013e0204031857308fa11442dc8ee30a9e3dd469c8a79065a0df453e83cb0875301e23e801d01d12a9654088371082440a4c4cd5d101d236e89b8a81010201fc0418d3b228a2a9446d8da713122a7436f8d1d06de0e1c1c48a7514e208ec1928209180d34765409145154a20dc050809f22292626041808100fe2a048a28aa511b6369c41b8d1d1a76028404f8989222b10ec1e88d2493130dbc1c38a75222a0c943718989227d451669d8a810c1e2a44040807f010619442eb8a9d108245141b7837d070e0e246d38a7514e20c9410491150dc6301e6b68c07227d4516050809f087210ec1f983b7223b36344054d3b8d062a043078a91014602843ab87591a762a7455288410f721eec39086dd223a2a128a1c5d70fd1450630f85470bae161473587e8a27f1a0c36551278e4e341269dc759153a20cc69d49618142) (q (ReplayFast.packedGroup 6 0x37342dc526b96c62de45bb926b16d54a2e034918aa513005428b911ea50f472c6c051fb864e47ea090c12104fd49665848b7924b22b6a942c4e308a211ea941cb0b16f62b7402c8af4a503472c1aa5045a08a34d293fcb0915e60c9c1ce527d81b602f293dcfab15c149de93b85bca4f335844085277a4a215d2657c32711fe32ba653c48f194d199e33286670f7149d61bf8350a4e713a429f5271891e474a937c83b0f71494605c9250a4db24143e2526b8ca22dc2934c4e90905499e033806907d93e3e5b48ad9165a3e3c55f525f8372497a932c2f924c70a840fd526199be45c400b81b922e2005c92fc1b10b7549760258b08a4b7203440592390eb248f292cc05915e5495e17e8716a4ab21143dc5253837206c42de525182fa057a66bc51719ad347e5b78d1f1665493e1938caea49b09440fd4cdf898e337a925c547167946768ce8ad2a493311440052478a8e2bf2915d22b167149161c091c4a4870e041a7524196ca299c5518b6d15ba2bd40d0c325034148fe5bd861f16b548f630f8b54a4772a9c5358adf16ce2dbc78d8af6a4732dd430f8b56a46f2d745998b4316de175c6a9523596d2123c59652338c3e2d62918c31705a548be40087f907a2212a916c61f16a548ae2eb8b52a453138c87b522791ea29f4560522589d211ea911c4d712c948860aa818907653f6600a8fd89f733ee44be521f80d6130473a521d8e321ce4742916ba1e645aa0d7c2f9083102ee0d780bb020d486e5b685cd169148662478547094a306c48a521780ce01a41f7521590a6484e1fa83f717114846111837906ad47b600b91ec8f1f21143c7520f89d213bc34043e787ce1d3c3fd520d8be63de2905c7b90f660bac15f8701063d296673a8e8514b1482603591cb239d481e27791caa40b1bdc901c21717e948066e78c5d0f16300c25251ff843e0d5a6a2cc5912b6351269bcd370b4d3b4609e8ed0a3fb01744ce8732a3f70ef46c4901d073947e660f91f78ffa0f9463051f589921c5a8f9c9770cb547c62a08680a3df0bbc3dc51ed802a00644da51eb8f761ecc165831ea3d322f443b51e78992462a8f2c4f300d5478e0c580ea944312ac51084aea3c301ac23c8572a3bf150433c51dd98b239328edc2c7064147662c891930ae9475e11290ef0d6d45d631d9174a3ab0e140ec812c9913322432c490b9a9235b460985d70bb21754105890aa3a7151c69c50cb89e620dc8658437030e01ac8e8c2c50759432e27982cb00d6432c1758737064142361c38433086a0c5c0c3806aa067423481951cf81c20d428e6c5cd0b59472e1ef83dd00d547262dd85b902aa130403551c79abe22dc3448db6a3830f647404e218d02388433b500399de47043fd87f90c0a3fba76ec5c508d23b7480151c5842a0d3a8e1c7fd0ff247063a68feea37f20dc62951bd8e42348a8ddc2a3002d46e64148c528f5f1ebc33d51b7876606c40b051b58b923ea28d9c3cf079a01aa8d8c3db07b201aa86ec82521b10e4e1a7839306a920e641c90dca35f0a9c0fd51ad891e18a459251ab891e34e28d4c9011c45469e5cd8800a1fb2d642e28b4c80bf017c87e4bb780be2eda86fc05f21bd438e02f90e2a1df017c87750f580be43d21f4c05f07d1437602f90dca1b3017c86c50f180be43c281ac05f2069003e02f800e9f67017c7d94fef80be3fba630c05f18c1414e02f90529d07017c7414c5380be314a4e1c05f138535de02f8d768d4b017c35249e180be278220bc05f082d3e5602f8f949bfb017c6fe493580be24d2758c05f1d613bc602f8ef099cb017c6724ea780be3a9a75dc05f1d7539d602f8e74802f017c00b401580be005200cc05f0031386602f8e1891a7017c4694e1780be385a714c05f1c513a1602f8e8499df017c6774c9b80be326a62dc05f18b5335602f8cd4988b017c6224c0b80be302a5dfc05f177d2fde02f8bf6809b017c026406b80be01aa5dcc05f17712e6e02f8b9a9777017c5dd43c7857a0f1a62bc3b3075a06c462b51a580be17d42f8806aa347061480a493781ca24da09cc8770272220a8d0c2cd04593f6602f80191fb137fe02f86410c8637fa876c05f044643b28cfcc05173e45dc3e08368a33b08ec5aa519b8cf619fc2758540a1e7017c879493780be40541a98937059a06341f6519985a20b3c1ab519781c20dec1a850af80be2e6c38c50798f2e41e27efc05f00323f7a795ce2b0f153a260c08f2a920f06e474441a186e208ec371868304121a8c4c1898d180a2e7c43588f1227e1b341b28369215e099c1a083450a12068415a81731bde241a1cbc3970b11465623e8578a327017c2fd85ff00d54646407918f9aba44fa4c4c759131232328c6c5f10b7d462e38e871705ee0aa28c4c05f002e005400c8978a30f206c38b518585ea0aa28c1c05f0bee17e47f78e82a303017c1f487f8a2ff017c41b8934a2f7276c4b9861f1a4e175c71d8fe70eca19546f187ed0fd22e2484682bd176545e63e48aef15ca1f1c57b909d15e2123c3ac86e522f21b2402f83870f8e2bdc84e8af10eb22f944ee917b0fc61c0c576865115ea45f481a8aeaa2fb2f944ee87591a4d45ee4218d2715d545e61c387c715ee427457887bf0d062bb438187e310862bac30f8dbaa2ef08ec37486cca13b0e1c420909ca2eb017c260806b0bde053c2dd4f2b835e) (ReplayFast.packedGroup 6 0x1f2c04686ad08ae1b7485085bb09c6069c0ac92c5010a1d5c38a881303f608bc2a0867d165e2d645b58b710a62123c65686ce8243190c85085bb09c61dac96240918a8609f49878479012218e42dd81211732150409192f102be20c48b64123802a054c974806a824318e44168db48123150c98784790d5a09f45cc8eb10f9636843868091024600543bf92e9259a0c4438c806b0aea338c0a98120824709f42a186ad261e3ac46d087cb0e1a02445cc8107024616ec40c92d7136d048e928815f0aea05fc0bd93170b3902465cc884d25e200543bf92e9259a1c644108a2d0aea02442db81218b3a048c09080bca5e34bc446d530b983a27da758d30f173249cc2a186ad0ed64b5c38c8eb10b7620543dc920b06360c541544eb18ed61c6496b930b261a3ac2748c17f1d214c5e1c2812904f610c298acbe522ed4c4e2479176a6232cec67d8b22a17b062485e530f97324c1a986d2e925394c2e0328153010e0aa2984cef9151d36866d085b8a60f4a1494592fd002d07762198437070a0772982d1e9041902de07f8ce6807f02dc01f53038bae2d52980c37906a54bfe0af91bb0a3e16f2963cb39258e2d02966d2fd09824b5c38c829925994bf638b82f70e394bee5c98b02a5f34bdc3ac8dd9160d4bde6ec8b049f7300546ea894d002e3ee48f652f385324bcc043528f8e36023c15445438a864a3c38352f59b122bca75fc77f1d7d4bce12281faa5e31dfc96b8086a5df2d0457a8c6515854bb6045878125894bae0458780a5d31dfc14c8718a5cf056404252e58e4636222a1ce9d0a86373423e92bb0e2e4634033877b03664a722a1ce9d0a86120448d80690e3a13e48dd918aa5c7087c1a752e196322c5c58f865116354b7e6c48aeaa5bb151c6bd52c7967a194459d528fa51e4b1a96dc2c10e314b266e684f8a58f4b24930806700d2138c96392baa5b30ef41d052d7a3761c6296ac1b701794b4e14e871ca58b053c0ac92c500d54b463b688daa59f2c846938b14a59b01ac15480dd010d4b2e2dc92bf0b7d4b266e6870b0ed21c5a963c5bf1c02006c8c552c59ede0212961d25106a94b065b68cfb166142fe19290bea57f06cc9284a4587f22c2a018c133148a00c409752bd8b7a19e40d39276a577373423e84ef0b714ae61048af4a56f0c543dc529d802a057a1d3c5e90a8509f613e83ab074d49766b38b0e903f0df41a843a7903e09f41d384ef24ae4a7435686f5201646943e38f8ca4af1bfc23e481f84fa207c1d5c4510e3a45c45c283ab0b8206e492b4aa9853e1c7240fc27d074e13bc40f91a524ba2aa4930929d0dee3e32930c70108f92aa693083a7103e469413e870d053e2aa2930d29d0de61f3492ec3a7103e17a413e84ef081e1024208929d24ba1bdc38085450936498292ed25d0f961c3292ec3a7103e09f492e91a4a56b2bd453e8ac2a53b0e9c947c4ef08f9498646d8e9b8c821df474d525d853e42a63b587189f1b45c414f87190e3a23de2638780919b06d44664425977e0f647ca427d874e13bc47b86ad22e209f47c6856d084a1bd4381900b009e17a42b88415083606d40d590a90256489e0258f3d96022b245868ae115f62c14557823b0c3e3cf27c6c01f24c22a640dc8018884b0e9c40f85e90849207e4a983a6903716c438b851f0f0115b62b68952884b09f447b91710d5a0e9c2e183f312a615c42f991a5082a4a4420d81ab2152497437b8701062e1e04423871915e60b0c21d8385244e31641c78b7684fb0e9c21287c704f910962d8881f0e2d09f61d3926104fa104e2f48952871f2c246d18af284fb0e9c93091710b864ad42b8856d0be6469440d87cb071e09f42068425230e131c947427d87e6104c7c6929d035604ac13e812c871f45c41d385c307e61c34027876b0e2e1c6426382bf24e61ee4417929d071e3e34097481b874e498495a91a50ae223dc27787cb256e1c34951881aa56f23dc356876b0e320b0c1aa52b591ee0e9c8b884ef163a103494f8613030217042638fd8a4c30074264926099ab20dc66a52b395be2bdc67b8ac4a563012c58652afa0d22032956c5ef00d54aae57e8b4300e62b9a954c9c7185e202c5bc52a7831606341aa5291811a4a42952c0fd155d4a8e8e59210a54307ec043529f9052335292bc51f003123de1d388f70b62495c0dc929f0836207c524529f8a86007c54c801891ef23dc1d34425853a109400b529980962be240dc81b25314a7658f8af925361fb462c922715e54a6e1de8ae2a5333dbc8c391710b6a104c7c680bd010923de27784831b9a11f42fa85c1003a23da94bd1cb06a147be17e91eea52b210424a5291811e106a930cd750b8145ce69a8b3ea0730cb46bd4d75830223de0d8815e874f498447b91730d5a45c46ba847724be11e494883a72512022494786ff0dea15043c08719053e01ac3e787d50c9640e42ba43a7a52245c45ef91c90b76022414f83a70e320b4c3d086d30f014a4640e91c9053e206c38c4d75a52a06e48b991712522498494287170a3e00646ba928ea52b45cc35686fd0b7213048055291903a4a42949d0f306a945ce47b8dcd22e616fa948d26111ee2f7c37e8409137923de92f917111ee106a947c015136d23de92f9261103a45c42dd88f702be01948c287191036106a6bac6ff1ae923de47b8014a5174a14945847aa51b))) (q (q (ReplayFast.packedGroup 6 0x246c906928509c616dc1da91b3053e1f547d0818913c125ee031827d100225ec74091c893431e0437a8dcc92f73abc3e3897b04fa018c7208eaf13424d2c88f87c9267926864bd827d00c63abc37a934b1b2525ee13e80631c823abc37f80631b9a447c4be870512f61be44bf8457123626841048fe1130630bc04480872576185427c925700d2019c6bc4eaf80c609f475792d504fa018c757934f257209f4031934b1d5d4d3e87b85b71b5135e69a2921f1af247b296ad20d09c648342db8da9076a0a7c152806b031226dc96a9288a69716dc1d7520da41a16fa757c06323920a7c2dd815b0b72131c13e83ad17be0b344db8ebb1d5e005a9a4c24505fd4ade3bb882f256d4d1e1ec8800a573447c4db522986e2011c07e8a789b87370c12580169d570a6c0fd4e45a5722b72710c8451d5535669518b3c9237018c13e891b1ab213bc2b891a521e639149494d59a68e1f5448d857501be3884031934726924aec3e392291ab138869a387c912364d1c2c78baf01be039c3e3932700c64d246548dcd08fa01a427490f7267a1c1441f8229135e38829a4c6ad08f21f5c87a534780c6246c9a4856f269637349a3534d87962a929a5c6ad08f24a4a9a4c91b0aea037c4db922980c6246c13e857501ce48a48798e8100d5246e4a9891b08fd4d1e88f90f7136d498e0ad863b0b79370e931801692371ab4031827d1236447c23d80671b86447c87b89bc9b870f2c4448dc2a68b1dac90f5343a1ee022494753418c6e4a3e38b92fd0f0148361d4871c9237138c48d90f30d5a0eb41d79293053e1832700c7cf0ff1018e03187c9241a018c0749333251e495c6e6806700d213bc2dc85bf09f23804325801b011e1db49a04649811e19226e9c32d1ba54a3e90680e92666373423e806700d213bc2dc85bf09f23674700864b00364a3a9a0c2a90e354cfe9658574a67b021c04480851f714cee8d289798fae25e41668350a6731944581520d80c648342c78baf01d20e9c99bcdcd25954836074847ea143367438b40e980c603a485087cf24194c1e11d8aca81d3018c38186f50dfe1ab499986dd214203a42b885e912f24262976d0bf16162db45b98add15ea291411d875917260dc46b152cd80e62bc45778ac7155a08ec3ac837507f2358c5c95099a562012c57d8ac916022c14583848f22fa08ec3ac86ce92f31f5c1a940e9a14211e403187030dea1bfc35693330dba4cdc4bc933901d215d26d0cd69158d03a666f92ed0b76013c074864b035a06dc9138389026103a666f92ed0b76185405f85411086368434081d703b201ac0748015259a4c1c3ab83b7217e426440489db11d64cec039834306e22b2299dcae51e3a2bba84ccb6f15be2ccc57b8ac50476011c1b8909892f34cdc850847900c61c0c37a86ff0d5a4ccc4bc93398b26163c913497999be15d497685bb0a82013c3e787d712f22b8c32581ad036e04c479e8073164125e666f8da10d02060c0ed80d9102625e44da5337a14211e403186ad266e0df48e5834e9ba70dd46e9533780c61bd437f9333266e364a93bc541011a144493b4d93a5fa337c6c9533780c64ccc35686ff0dea428423c84c70a821f543e787d70aea44141a780e725da0fb471085bb0586367438c50a180c61bd437f933312a6428299accd3077a33da999c7c700c53e3e7c78af0a663175c58f53038a862cea951cb730bae2d5a2a1d30316d902461aa834f070603aa031c09100c617cc4a94393a53e2c72031c09109de150c35680630dee254c2b885e925461f2c031c393012213bc2a186ad00c61c044a985710bd24a8e584804b24e74a0458e40638726024422b86dd16d62de45b8875912a62cbc2f48b590a622d640318b2e882745b458f439384fa02442a18393082646942b884ef0b86115c951927316394a8e5b58b2f091e2d645bb86dd0e1a2dc429884a5124e31641c792a3163949ce3b5882f092a20842889272a2db45b43f6532f96da2dcc5ad8dcb166145b694d8af8882713bc2e186ad08ae184c5bb8b3f1a6a251c4e692a7071d0e4e20980918a8602441c9880122da1bdc5848b1d206a0f84025532d97262be2995cb2115f24ca60398ae28f631ec421c53278b224412992cd8915dd4c8e1a9842706a94c86583807315e14c7e60d89b0a63b2c2c58085d715f94c6e9198b78a633349c58053178a8e2d0a97fd2f910110e4e2a1809107261bcc3e6528b8cd210da943d20b0e31338e4ed8c711ab62cbc8148b6a872702442a186ad19c645b437b8e9d251611e497f8e9d07261b4c96b9259250e26da97fc5430d5a0244671916d0dee3a7413e928b08f20e4c98b88470da6022c96292fea62f18ec2dd86d325890e4e1c99258a61f01ac986c0e323b14c1e14c830d05a54bfe5348437035a16ea409d1bb10254bc64048f779eee2c6a976d2ed24a1338e0488543163a45b437b8e9d251611e467152a185920fba945d28509f24c1a8b6c0910f994286942847b25161c5c38e92fd00ce006c97f808d0f013ac66ce85b89b43205431d92ed0b75338e8e5925892f325e403989a0902b131c31b85b890271c646d692a10f01024604887f9102a204a656c39b033a051a409c09110021fe42dd85b902fe138c03582c3102642ba63acd4315790ade3c882b70f1520661d08c75073904860a7806a8123024432185430242) (ReplayFast.packedGroup 6 0x368c57553d5809212ba9e9c38503b210ea9e8c4c9146137ee06b8dfaa79f21140e88c50a79b061433e53cb898243da8b2d35922ca00529e4c4c91e62421c11553c7a16a01aa9e2c1550b814f0e8b584c10e3945ae8b5806aa74f14f49d342d387a60c6414f821f05a54f0619288b6a3eb3aec8fa89b6a77f066432c53bda3664edc406439f8ec6124c36441ef930a240454a887b176623745c4819f073e07bc1ce53bba34a47229dcd1b327594ede1f993aca76b012c5814fdf802a3f7a27dc4fb0d9114d632b8655033237bc49e853508d6136434f53b3927a14d29d8c76f062a10148a98436a75f43cc9d6c3af075a05549d453ab8e72018c9d3423984721d9489f53a9853e01aa9d3c739098217ac27a53a5807600e436653a3a14247220a4cbbf239102d64518851029202d289cc3c5227135ce2ed872d0fd103a636e84571ae603a29d0c2c122894e7e235872d0d3d4e766058b18a737069c9ccc17b03b53cce3b18f32a3af01a48eb53978a7a01aa9cac4c124914e4e06f8578a7232e4c583538f8bc2177c682538d89924d8c37e938b8b820604829538986f235de1118d770d6d4e1e355873f21dd4e1634486c8a70736245715381830217029bfc60d0af122ce9b991a511654d76073935ca6f721844a0937a92d721644b5466f9206276c337537d877a0c9c1cd50438d16410a9bdc4ab095a135429b53798d5203a29bbc3bd19d54dd61e691d0a6e746942dd5371a6da2cc29b7c48f19f61b342a39172a6db2c8c2eb8b26a5134a245ef5313864a2b949898ac6a6d71ddc18a82fea6d3123c59853678eea1ee2212c4250ff14d966548225177d4d8e26484550e2e14749475361a1ee0a9c0fd84c70e320bec3c0535f9992202a9aed1a50af14d6e2dd85b902aa12f4035535982ba2f7c7b283af0b824694850818d09ca184a13eca2f04fa089a956c15507aa0eba930c37b2411421e3b79086a14317ac9564f31898e1db438b4cfd880a4b0a671c3c30fd921962b9857901ca1672184cdef11be0c221d8c2cd23490ea60348f30874f0b341f8427d859a0ec2115c01902b61702031c0e919c6018c3698b8481d30ea4277822b090609f43e383a909de0e9c1158ce301d2114413e90a1003a17040c092608f431f543e7919a84fb338c074822b0752170c22b86dd04fa17b43d08cfd16e22dac59f8b2f16b2123c298854710c9321e1fc8b2084fb338c0748451003a08ac1d383a909de09f42e0818102be01ac30981a70f422eac16182bf163a20c421b47a199c603a422883a70b8200741d4818102be02349478ce301d211441d385c1003a0ea40c0815f034e08ac277806b0d5a09f46438b8517561e84161843716394d5615f8432a68348e47c752cfa1e60242671c3a909de09f4671806b02aa438a671c3a904fa338a8b9c23b159d08ae11587c722e5495e10f8352a2e70e9c1d492570bea45cc031801d08a21704930c15f011a4a3a8b9c3a904fa45ca92bc22b0dfe37341d385c1075213bc92b85e9234a09f436e8b8517564bf43ab876d0f420b0c00c81a726ae4b3c4ed8d5b161e2c6458b891b8d0632d2115d3590e0e08ac48d8cfd8ed62e12115c22b26b21c1a671d341155108ae1d485e9234a1b74115891b08a22e1455487572636338a48dc3a904fa4d52115c3a926b217a48d283a704fa08ac22885c10e160c6c5d58cfd05860772115d35907524694277827d00c6246c93091b3053e39041159332a6b30ea413e847726ab018c8b9d173234a1c749a0c5b51ec94cce18d91b305a545ce14f91a4a1431bfc241497ba3660ec2240cafb16022bf46a98b04874f0e9c3218641075216c427790a122e625ec2405173875213bc1d390a10c8619042d886ad12f6402a850c3a707524694321864104fa16cc2d88f6526663afc00c43a7875213bc1d385f32142120a1d3c3a909de428424183a7075246949a0917321424d5430a85c304fa2e145d58cd70eae0b0c15f864b035a4d5c96789d913be31644bb8b1526b22cc46b38b72a6b32c5c3f4872316354d5e21b87dd08614d061d485b304fa4d5a1d3d0a1075216c41d392fd269d42869aa9173075216c437a934121414d5e7b28062a68345cc37a9355075216c49a05355a2e61f1c1d491730dfe13bc24185e9234a495c37c85b10c2a09f436e8b851756335c67e87570f420b0c32581ad086e4b3c4ed8c711ab62c3c8148b18a2e74d541d485b108ae2e1466b92fd0eae00649ab86430c2a170c5bc880913b6251c8b95357a6aa0ea42d892fd19ae00643218b8526ae1b4c9475357a6aa0ea42d892fd19ae00643218bab234a0afc161829f035a2e143ab861504fa1b7467e8769086e338e5908ce31c1d4d561d484ef04fa16cc8718062a6a72c2c5988b6d16b62d04247861f065a474a9a8c59322091ebe2c787aea69f18dc31d8018a6972cf46098abea6930f2c1be92d5875a0bac21952c3862a10da95ccb29167249c45af50c3a1864b0a3d7c7af0cf13e862a38b3e87530ea422889a084e70c44218827305fd3abe5738209159d38062a38cfa9b87082456d4d798a22147c3dc49a189f2337c4bdd2fd0031204e188934887533abc031897b1af22f7c2dc85bb2392056c1d482cd0f8e138c92b84c700c626846e188129343138c92b84c7010e268438c4d799d5e38044bd8063241a373413e80631d5e)) (q (ReplayFast.packedGroup 6 0x179274dc53d23953a261b88af292d70cb444dcf9d22ed204e2dc8e890b810e4e1ba836884e751e43e68393081e1c343e682730b7213042dd8b990dfa2c74a3c937910261dfc7ec814f28ca01aa409c4c128fa414c389814f02a63f644db840b102509ce20782730e1909e61b8900884e72c743e682730efa1dfc7ec81910eae170c5848b7728f24de42078b7116d6298c50f88050dba167c13c8b2f167e151c247938915e60e3c44d8327139a271c2938531128e22dc8138635178e1a2c344896a9137151c5848a9f14c6287c579838f064e27344e78947116e373c697912d178e1a2c34482b7174d09ce207870d28f24de496d8b3f179a170c58e8b7716d6103c3e68b2f0a8e123c74d82731fb21034a1c88310c264e240c38181071e06ec4e680f3113509ce9bc92db0f9a102c410883104e53a6e74d946721412e8e0678ba2a8fb4b140918fd8a8f7102c2068fd8a8f3103c3834fff8bae3ffaa3bc2250d6d51d62f991869b6f2cec5258a871b6d130e046801d0986057c2e054739fa216eca38c2cd02fe01aa49ac829126951be576868315dd51b616190ae995f32bc4e3451d8a3a146422a8088a1b717a486d52d7a0a61c3c2f792d6a8d742842dd538ba14216e25d2c72917493a963be8ea4a6ff42848ba85b8a5af053c2de51e78dfa0ea426486fd2716479a13cd46526fd048e96b8123010d09ce386831126f22f3430981870302063413984310b821c4c13c4e9b811e131ca33871f0e2e0aa439f801f0a8a126c74d52db8bea469482992db1ebd51a68d29467898e28c2a32c2211ebd518e2638a54a8c3124c2488bea9c87390c03543ed97720b0c1f6529786f24a5aa2fcb6916be4c0c39187e8a887492ca2c4bcd89822f32a1ec31708611e7627985b8884b2d046808af4881f1f34a1e879d0f9a103ca1e945f084a1dac39a9442a8bf4e043e65443a1d64f2438c8fd9054e39eaa1ec40f0f9a50f431c86430c824a1c24a543d881e4de43e6943d28862c747e18fd90ed650e2a21c77521ba2082a1ec7cd250f20bc58e4fc38eee102c41044258e8e109273dc41126b20212212c825084912563b587351cf63f0c38c92d7250e125495b82a8a53b16ec33e81a7834e05ec94e541b834e49428facafd22e63b0286ec76b0e6a34a286dc5bb0af206c49284d29a2e21e9638c89870d6d103e3e68d29081e209486e874f977e1d3c86d440f9a521f34207879d9bfe421c742815513cd103e3e68d29081e4d646da87a50f3a47d2207c7cd1a52103c2088fd92703131ca2d938117314d16263941a9a534d143e687371a514d165848b6b16c61a0c3e68b77163a20bc9a28b3f0a8e50f46da86151bfe0b541968639167e151c4ae8951116e25cc5318b590bae34e46f184930cae3db46a1819517a550f64178b09081a102c7ec832d0eea50f429d944728b550f65bb8b3f16b2175c7e387211d494d163e68b1d105e50f46da86390f9a2c74417943d1b6a37fc3e6882f0eee0c5452494431d0a4ba49a2511b865a0ef488d543d963a1f34206840b1fb237fca1e945aa8bb154c3108b8ca8b73a147985459865a2572a2bca9727de2a0aa2ac017003225f2a29d44f165151465c686cca89f2d7c7008b38a89b2c8c57285472811512e5828afb248e33eaa24cb3b12362c8a2b0c5610d45511e31c85ef288b075c33e5443a17a15d42ce870b03a651061c28438a87b17d4a1e543f881e3aec043543d8b76053c946d28d230f16ec92885789f873f0c320853e9f871dac41091871e623f0a694d43d1a51268626489a09a532efc694543d80ca1dac85782c31a554d76032935ca6d7102c9b5543b81c249d2a1cc40d0c862082a1bcbe51b9e1d7489f82d90f1950d61188f6c9f631d743c38fb1171150ce14f9427175626d25d1c0c7174550c62f987fd0ff20f5c7f784f109ce50be9658578a8571a0ca15542d973617e45dd87fca8572ff45d1869ea853151c785484b90961fe2a13c29f226150962fb91b10ff5508e17981f904a53c2e7038f0aa8430574044541f8bee1fe2a0ec0e3175d3a5e0aa8e9722d5460e8c19180a83728c49dd433986721a8a971d2e300d5259e3288b568bcb01744b385e4a83308bc8d75417830606141a85415967a19445a05413815a034aa08cb43262e41129e5c7392795503e11481f7278550369ef91ed136a0a9489853cd8f4e4f3464d540b85ea0ebaa04c3271155501e1618bb8897312e4a0384f4a2a70c543b79152a80f1e542905405817e34baa01c999280323f41b553ff852e0eb29fec5f3196d33c600c8cf0a7f746cc20284369e8726146408f4312b909fe1bc821f04fd4fe6580832715d54fde30f8b26a7eb123c2e191a5055637644ed89d913be31c46ad8c5912ee40a42c587ed0cae1d940ca90d2a7e731c46ad8c9117924fc65f5858aa7df026c04a8f3b891e12b225ac48f1d6d11362348683130a31645ff939f19c244e41018d0510ee33cc79d84b512ba0cac42b848908994fb64ed8c711c014fae1018818a7d343543df912ca7cf0ce42b353e5863a0de442291cb08654eae29e93aa94e30f2c53842e5a27e0b944054d138ad6158c0678d1285a71cec16953e387a64b8a7f2c72f1fc94dfe8d293730b7213049bf53e199c234129efcf3127bb4f7400b51e7803e479a9eec76f25ad4f6e4228c50a7b33fe42bc53d79602) (ReplayFast.packedGroup 6 0x51fe2c78572a8ab08ec2264e459c8a475e3e382728a1f1f5c3e787d523ae4284270c5b90cee143c27085409c8b39149c6c1ef2719513e9238ac9155e123c11d8d0b1adf35bc367538d84e61c0c02793790fae1f549c691d7270e1adc10e918b098e1304a27806b0116021ca0b80db02a6443408280bca6db4fdc9b68d8aa89f1e043d250299ab631c459b861f2051492e583924b165a2d5c1fc8cc4a07311a45994e4584e6391481c8b410f8e2d940f78b731546288c32786dd0b3e50465bd875925b72cc4653c54708d2246c65389910e4e1c9496d503984e640e459c87c70a8e2c0c54981ef16c2295c50986dd16ce1d64594848f04ca4bec1fc832d13b6500e6388d5b238e16241af86cea07309cc3e39038a8032c1c9259235157e342ca218950a07340e499781ef163640e60f78e1b04e6391436e868328021c8c3288b43262e2ccc2349038a8031a0c59e924b165a48a499dc4c10bd616e2795cf2b0fd14ce60f787089c37386c586533596364cbe3288b209c8b07bc36e8e4526332d945a0809d96b6151c3418b731546299c5118b3108d2123c2988ded265e24ac30e8621124e24944c28c0517fe1a7c48d82bb0139452600a9454a14f429c5b34e459c8a09cc8a487c716194526722827322924a8e3e38b66a29307bc72282730f8e429e3418b7516862d74391832d1ffd39160f787af1c374ce45834dd39ba62ca45b08b3916a648ac9168d529ba72014a0a865125462cb491c8bd08f5f1ebc5098b6116722d4c915922d0eb2151c6ec8d8b19d6276c4ef872b078231c44bb8d4328691ebe40294150ca2286c54d8b572472521a0f7c2730dfe1c1402787c703de2c1456b8b6f1ba61ebc91e804b00624bdc1fc832d157a276c1ba8d5f1801374e13986ff03de2d7c5958b3b08d21f1c5b7870515ae2c1436e8dd3107e0fe450a87b116312856582832d157a0dd407e8a151801374e0f78b6d167609cc5958b550f8e2dbc37f8b5f08d248f47bf8943140330bc97b41ef84e61f1c382804f0dfe1b740f78b33161a28043d7848f25622b7c0188d15065a08ec56289991aff0dd407e90a6940309cc37f87c703de2d9c3418b0d16661c1456f86dd168628049d593171afe523c57b4d7fa62e2d0c5b3868324522c82500c2730f8e07bc5a18b7b16ba175c59986ff16ce11a43418b0d065a50420f7c2730e0a1bfc0f78b0b166228043d7848f16b62d94341947f15b928060f78b4104e61bfc5b2868316622c2c38286dd14024eac2a38d7f28ca2c7a6bfcaf51c8a0c9ca464a0183de09cc37f8b6504df1a0c9a9403181ca0e0c2c9803083df09cc0f787af0f8e1c1437f826f16522c0c56a8b53091e012c4b58abb07f2374a137c27303de1ebc3e3870504de2b345938afb009625ac55983f9047603f41ba8bc11ac20daa137c68304e607bc3d787050dfe1e0c36e8a0113f629ec5648a3f16024c64247861f0eca386c570927b04de2abc2c990bf06e245dc5d8cd7f132109be30f848f0d06011c1bb905f1306271c46490d5152a39dc5d8826e9c37123c564896b155e45dc6b78eb6940309cc0f787af0f8e1c14025896b091e28045558ad30c3e45245e04a01891e1a0c50083f9047645dc07e837528052806247947f157125ae0728593267644122b0c327266907be139944f0dfe07bc58186ff1672151c594848f0e0a2b541fc823b089a2aec3d88b16889b342c07e8375280225620f7c273289e11342b08af9161e2c44341883f0dba11a42a390bf03de22dc90c8595139a148c500916c8ac3513c2268af904e61c14a27844d0dba2c3c1fc8683107e123c588948b1c361d5c2b0896b155641b6196906c9b5724ec48a496b88d236ac5584561870616544b583ed0bde075433d444d8d0609cc9d587050dba167c2b089fb14f62b2457e9247147e2bec2478f9324522b842269491932245da914c37d2396327a2b0c68304e64eac38286dd28ca48a45668b23289a2b944c189c711ce0c9c1de82091b4615841a35229a17e1ec40f7c6830e0a1b74247903708d2151c7c99491115607bc4a18c65158d40de567917315ce3abc9148ab48f6320fc382804f071207642ca81310cfe44340da87b083df151c23486830dba40dc4938925130a30d47038c05198232e486a869f1a6a28ec53b891b047233ec2f087e7100e07baa48caad1556523e1938209291b22ac4c18bfea8cb1a0c41f804f06fa472c506896b15662b3459180fd0a8e0cb411d8fb522b928360ec8595026244340da843492d71a0c247896b141a151ca3c917713322f9447e89dd28ca37624b5c683193e25ac5674c9f88d20d441a780bf03fa327aa45c547162133162478cc4a89f09cca27948129132bf457d8b01263a51f2a40c7832902280c5418b2716464fdca43d0311bb1520634187052902520aa42c61f1d6d520e5698b37091e151c4b554818d061c1436e948112a226449b7c61f26dd5206341870528b22834247947f978235748bb544f84e61bfc5098a5716522a4c5818b53245648b4a27895118e231644b989db1bc63b2a98cccb517ca277498c4dab808e0fe41ba8daaa8fb187c5e852db986a4b6c69a541b939a1faa3d7c5e9189a163c3d7941b0ae951e61fc8afca5b74b6c2b34e1b9c3632d2a32cafd22e60cb41b6857f111d507e16382cd086d4e263a8941ea1b7436c41052db82ea)))) (q (q (ReplayFast.packedGroup 6 0x2aba6bacb7b148a42fc5118a6715462d9456e923f15ea1a0c1b88e02919b012c57e48139aea03c402788130712489a409c3a90fc61664466861328b6487c272876f0b82204c0d38929025123360e9818d031610d421d812925220c544664d7581e20df46ba87e29ef30f7c85a4d7586fa0ea42e1804f0b324824033873909ca2f34a2d918b25fa1c742e088130eae006c0d39145012204a41db80bf1aea2c145b68ceb16dd35d61398e131aea333c5948f578dd22b52709cb5316022c9c34194829aeb34bc4a18c2f180a349c6ba8b668fb748fc960427396822bf46758b4281e309cc078825f1bfa17cc3ed85750b7615cc0be8b9b00c524ae24785311255097e8eb827301e2097c70988350bda3de2709c0f104e6097c66a870325321f3c1f6cf9527123fba12fc27301e20fb412f88350bda34b43fc93cd05a229d47098f5694eb34b42f68c4517da16e212fc3ed01e209cc36e825f0e0a354485f879d20f62c0c5948b6716722d4c1fc8a74a0f745fc2b08b208f3b2da459e8b610d061e7212fc0f10e12097c9ce507780962c12838c835082f17b420b479da47248d48e9425f81e209cc38488330f3a097c2f693cd0ff11e7613980f10e1220cc1f693b5196e170c3ce4cd395ee2ccc56f93171a791e76958804b15fa2beca3e8b0087db03c413986dd0f3a334c1f6838120e22c1459d8b6f16be2d54595923d07f211a429885471916276c4ef89471bca31c44bb8567095e31d47b8865b017e011483d507184aa13821f6c27301e20fb46a8d17f1631334e13980f107ce2c1c6698b688f3b20d42f68d2d0ff23fbc273879c89c3354419a918322fe20d42708b2916ce48b47908b3889c32c843ac907115f6138458050718eb21a0c5c989db1bd637946388d5b28ae4e94a2486c90d96309c83893f728c23db2838cdeb08d22ffc34f82bb03c20cb483b88b69aa30f9c5838cd396c22cb434183e7167a510c4a88e01247220d48c14a758a8e33124e0c61f1bd915863ac8b0f162a13868be891a87db09cc07883e7230645fc41a8af9162a1b745908b1715963ddc1fc861f047646421f3c83307ce2efc8e141ef87e629f2078d1d704e613840788b0516de07bc9bc8703290e0fb40e18aee87db4e340f7c1ef01e22db45b784e116d22c141398b5f0e4615841f68aef1b12271c61788f7a47a4bda2b0c5e90b1e521c6e6806309e249dc95e43ed89c20fb499c44e184e61f1c0788b3b09c22bbc0f780f116de2c14139856116be1c0c039456181e22db458281ef16d22a5c52d8a170dba1c8c6c489cd1bd6251c59584691f021a7c105854722b644b42b385e10a1f031c83844e183de09cc2b084e126f2143a270c0f116762d7c0f78b6d0ac22cac5b4915b0b862c6413981ef10861f54270456181e22c145b783f903de09cc5aa93030ac2354453a925a8ac303c45828b6f07f207bc5b6945f138e30bc92d40f184e61f1c13980f10e064de447b81ef0dba1584a4390988ac309cc078870311ee07bc94188f704e603c4381804f03de27042b091a92655158685f86dd0ac24b249798cd325554bce5868afb0eb2513a964d0bf15c24b3457b51a9908616540ec83892336023488645618ac22bc2669c3bd00e64acc5998adf19a62b122b0cb07167a2b645968561157d466698f84ac9ab33e7465a49c1a562012c6538b01263a187c24040f1a3ae09cc07881ef1ab22dcc5b28b3116f61a0c24789c1132245f44c28b5b01d2521a6bac91b1665356647b90bf03de386c07882730dba35d46ac8b6116522d9c92b8b5307f245f48cc87bf1969356685f86831ab21c8c3288a27154e2bdc5998b5d1b12123c4e68c711ab622dc65a8d1f0aa2154c3ad8beb171a18842c54d5996ea2bc491c8d59077a37642dd89d9026a46a26bac5e9290e4b249464d5996ea286c52f8a9b165a48e49fa8b5681e309cc3e381ef0dba35646ba933b090603c26bac8f703de09cc36e859f1ab2193c9aa90bf0dba374c6ba93929ba7386c6e98b3916522d9c92b854707f246662478a9314ae284c97d89db04ca500a6e9c6830ca21c8c5a18b33262e11a46bd4d758dba2cf45b08b2d0d0611a4a00921903b2148c8374d599aea4c649b88d591ba648ac5a18b5d0d0634c2653d32116e9130e5118aa316e62d9459892db194d03c62e188f703de09cc36e859f267250443279199070e4ce4a08859f0dba07bc47b85c30c9e46642f784c301e14bae17c8252a333466492b933525b72dcc3ac8b7aa4af2d843ac8b66a3334b6c70d916d138e30bca468b93265e2dd20afc08d25d503c62f78273214207bc421831702be131c2da87a103a207647dc810501e202f499e821325e5057e2f785eb2142170492b919905a2057a96dca2315462dcc5b292db168150462e181ef0dba35d29c9cb1b265e2c5a9aaca2315462dcc5b2941116813b867708aec884b1094561502d89e61d526bad3191ba62dd45a18b6722b62cca0afcd75205a057a92bc5c114aa05648cc82cb05a210cc17e841aa3334a3c38e929105864d5247bc2730f8e23da722c2251ebd23de9c691d7267239141f6c273070207bc1f68dcd2576018c2dc84730eaa15c48cc43ed84e60e040f7935d0986495c99e8215248a1f542b985f1234a472c87792f325a623dc1f65257a726037c92b91a4898728d4261849ca91b4bec5b354878bd2) (q (ReplayFast.packedGroup 6 0x40dc2cb493f8b2a499a299caf901e209bc65791a90f8e4af43278b1916362c444ff8a7f14862c847bb8547065a2e4c4ed89dd1abe356c45b8dcf0d121a2c9648acb0dce08ec8ae86cf020203fc247849319ce214c8928303127e177c2998790a5930e0487652bd81e241b294cc59507061f8a8d4d1a90f8e2be42cf929b16322c6c58889ff14fe2b8c5908f770a8e0fe45c98ceb13b627642f085df18b224047cec2111b12341445188d51f3949de33e93990b7946a665791a904dd165e39a86b10d664a142cb51a981e246a2933c38b0fc546a639a903726761ac4359847b145e2eaa8b1cbf711a60b1c3de4caf995e2c7a836c7350d621acc9428225043a462a81bc7350d621acc9428221042e462a772cfaf12e6273432e87e91fba407c0e287291dc93ebe2a3894718e2356c45b8d2f0b121a2434580a717d6214c367875d171137c63ae8bd29ba708745fa4d25a50a333697e9276995f09bc07887c7162232bc580931d161a187c92391251c1d32be078826f0f8e2c4458a85d71642151c8928bc0987b2c4458a85d723521cd43df86b108ae28566f8916c84df28545b28b4116da2c2c137864f01e2167c61e88430f8e2cc437084c3065a309a61eca15163d309e2a386831a4928566138a1516be2ca45b086e516060cb46e94a15984e33346578b3b04de309c61e8b2b08d22da4375854701e23c4450a85c31be53c4642185951e2128563e38b6f07f22cec4218abd142a2b5c7d38aef267616ec8c892969f4f0cb41de83731f5d32be341826f187a210c61380f11e1a32bc3f1837d071242fca008dd38f8e374a657c6830b2a32ba61ecc3d162d3e766af832d1c4622dc1cd819b150209048ae4ccd960a1f1c70d4cafa80219443e3906c987b2c646138b1b0f8e4cba613c26f01e220fc61e836f199a458c1be8387071242fc6138b0315da2aec59480fd077a004a613d0bf24ce309c9238ae115922abc6248afa984f1a0c6678547115625747ce898311ce24944a88991206e4e7c61394571df6305c6579213159a3e9c572526795de2b5c55e90ab1655458e57c8b19162e09bc61e8683199a20fc078854722c60e0c85f895d132232bc58751638d060dbc41f80f10f8e499c8b1527b8e761ef2933d06d07f20cb481bc5470d06445a666cb3b16722c441be8387071242fc5918ccd206d30f6137883f01e21f8c2ca804d187a2c145818aaf248e2bec341848f0dc22be458286751592494607e823b2021259e117898512ce0a12855c54718930ddc8554c3d989230f28e1c0cd077a0c9c2a388ab1286271c4738c651b1221fe34e8346845b0c74143828903ea4684116843b059e21fa624c26f01e220fc3f187c70b2a013433a8c4915ae2cec5af8b2b16de1bbc1fc846914293126078826f107e1f8c2ca804d0cea1f1c6248b3915762ca45b38ad50a8e0fe42479454989303c4137883f0fc6165402686750f8e1a0c666906d1892458c8e190bf2676519233ac31d050e0a240fa825305f60be43dd86750871470e34185470f8a24544ae88fd127627641fc80fd17260db43638588a2c70cb47ce4c49809a281c5438ab5164651e4196848f0dc203f45c6836d045e31248b94b8d8d0623d447c8d5f12ba2f944ed85510aa60e7c6488e1f171941b698b8b33158a123c8364f9d8d062acc2a38d259f3a32ba61ecb1704de03c45888b19107e1f8c2ca86831a4a30f42dd85c3065a2c3c2a391c29a4b20fc3f18595217e2b8c692916186e62ac2692d29b0d062ac4066834311da239c5f28caf2899259e0fe8bfe84df1f1c13748f796b62d4c5aa896716b909be692826f16da517c4e38c2f11ed34ee5b78a17247a151c7ff858519ba34ea698cd310f7e37ca47bc8f716dd45165bd923f285134961378d2516162d045b28b7b247e4b6c34185471aeb3bcc4044d2584de386c3d7c7af214d204ea0a8b3884df09bc58a826f10262c6261ed19106a20d4c9339470919b0b34035481384de2c7c137878316222c848a28af884df204c092826f06de0e1c1c49077119a2d6c5a98b0116ba2bac569919d149a0fe469248cd919a35d42eb8c3c84df204c092884101e209bc5ad8b53166e2c045aa8aeb27f21a0c2a38e07116e26444e693d726e232be2a38683111e2f7423486e11236486434f875722c509be40980f1108204941378b0516da2cec5b78b5f26062bbc83b923d064e151c18e908122c227643ab8d2684df03c44208813024a16ec2dc826f195d3f361b98e0284df49ec1374caf826a2104657826f96ca09bc5bd4cafa17e3f346578b67262e48268eb8b32995f482485a83f9195e368a904d20915d93f3657e8b4315ce494430f8fcca4f7175c466831d0982131c29f87bd0e1e1eea928cb4115fa2d0c46683bd0c3e0c743f691610872271c3ab83f3188d049642080f106fa1f8c2dd85b924f64944092527ba3220d44928c4c12395464605c817d01d504961a8812524a206c421a48139026210458c8b150f06204c4209190a4ef261c38e51a995c60c9c8d48b1ea41351f457251a9a2da3dac4e6481390261e0c8d451d78d06470e2349044a3532c6458a919195f22c4458f8b21228b0fe46458b1713fe29fc81850b5a9122c0a7cac4f31f29204e0788813063a0e1c84cd07b031a061c21d507b9d0a184c7cac4eb0f7930f685f88cd0096491c570927b187a) (ReplayFast.packedGroup 6 0xac4452811e827f35ac79080131612097c09f883d14e904fe3478327167e151c5b58a63153e287c5bb83bd11561f14447895d1306271c47e890517ca254492d8b7116fa1c8c9cf93190fde17845d9942b182e484c07f836d0482493c09f8b88a4b72cfc4228c27165d34a639a882d0ed6208438b92851a513c860098b3f16122dac12f859f1e421a0c92d8cff96b2298c54f8a1f16ee175c1de868b0d121a0c2a387ed139a271c4e8894718e223fc4bb8f7f0bb22f1c428885710a622b448b88a719fe135448f846f0b1214940cd9213249d3c860098b3f16123c846b545d9819e17642b25313839a10e2790cb590a8e2dac54f8a1f1dca2ddca04898312864c4c3c18e0713224cac94f8b7d16c64c54790532b96f24c6c98fc7591e154c5676a931917663d1406785649e43151c5318a9f12a23c8460b931517114c66393820b17f94c563ae82410d954c4e5ac85471dca2ddc6058b70a5f32ddc92dd0f116c50cce2a483329e671b8c79950e5a03e43928e6c80524b52f2e1928bca8fef1fdc4e4519787be465a48dc6e112353be62a491cc84031b8c1004ecb9df23b2a199c0270665242e1b9890aa1a73be4869517b98be45ea7b9d03f1ee536de5038db6845b211411644958f3a125274bce9700d545960ae91649dbb151c76e491f8076247a713d0d11c4d4bce3e09312a5ab01949d1510f8c62443a7c9c4931f25467e36f94368f631ec4788430981320c22865c40525a93ee600c8fb88fef1fdc86551418e2645028a9c23b233d2ede1538bb680b30cd402c423d8d1608f2335c66b22a54b5e31d92d6a5df19049c052d9880a4d2211cc6e30471481603493329e2b007c9024961864e2582672cce51e2948b62c8941ca35320c4a2350f98efe50fa13fc31704fd437e19392d89f8720bc7e150c58be615ca838c57121f1270e41e89c2a02711448624f9d85a2437a790c9510c4204047b64ee5864e175c82d8da299ff151c67f90130ca935ae0098b1c847b1d7411e86ca93831d6c5c441938326051a3cec7351e61138605488188027004c838801322fe2c64772801322fe1f1c7ce80f121e21e748bf8b1b13821d645c989db1ab62c3c37284e11ad62c5a4e0cafd16022bec4e08b028f3b1e7458c85618ac22ce49168f211651158678685608f3b1e7457850f18e7a34963588d250d6540a658a861f28513e763e3801322fe2c823cecb07064e1e72495cb4316ea2d9c5b78b5d262e24ac5994ee5802603c45f3c833196e17b42fb85f9177e326c3fd82c90bcb1ef474f853e8a674e243a386a484df2f9c3674125824a1ba43728ad8824b2cb43738acc802709bc078853300260df40928f110bca472c2f585b9250a139c35845e5869e0d44112919128d50e4e57e8b3b16862ad4a3c8b23159e45cc07e848f22ba113447c87bf262904963e3812507262db45a08b7316f648fc2a38f1887270e4c078826f0a66004c09285e51dca3e1c5804ee5872603c41378533002604942f28ee51f0e2d52772c0f104de14cc009837d024a17941c988691dca04243ac8b9313b627644ef894718e2356c62c89771dfe03c459390ed0dca123c8ce86ce8bcb0df43e385e5168534662a98d189e7708748784effa03e175c30f8c5f1fba50d2772c5471dca2c145808b07155e187c3ac8e4910113b962a38ee516aa48f463a8c1517813b96434875917260cb44ed8c711abe151c45b8f8715720fe407e85891b671b141b648699f0e2d5a2f2cafd1676281c5438a4b166e2cf45e0875913b627646af8d5b18b240848768acf22e61b9c6b4823522ba1a2477f43bb8eb21b94814439381e209bc299801306fa1f1c0928b6f161a2d7498b8b4316ea0e4c1968b4316ba175c5538a6b144e2dbc91b8b330c3a188429886e5091e3b921c9c32d154e29ac51380fd077223d48768adf04760e4a1dcc5d7186a31644ae8d2f20421a2434580c310a10496078826f0a66004c1be81251ef2234c30984ef0d6109ce4348da2816b3cec5b740138a6609bc078859f217e09cc3278f1100262c2c5118aa316822bd4561837301fa1f1c5bd8a451e1e2f2c47a83b9077630d468092ef09b61792009d1a901e23c4485f859f0f8e4af46d989fb14f62c1451f8b0d15c22c1c5578afb01fa0dcc3ac85470dca36ec24780131ab218cc68583c3078a1a24345895112b202d461a912d1a0936ce0788f11257a151c7ce8aef15ee2ab47cb8b9313b62b946388db29f3b03c478892bd217e167c1de92f31f3a0ef42a383f917962af453789ef19d54bce1de8f11158a0dcc07e801316654af659d8b4315ce2cf4a3c8ab50eb229f46b0880a9f3b2afc1fc8bca980330045554bcb819a0dcc5e5427384e62db45a08547257a2dcc3e38b7b247e3c62139c26f01e24af43e3827315fa2c047c38b0c84e709bc95e87c701e209cc59d8b551f0e2dba139c26f257a1f1c85f80f10b3e3cec13985471f0e283c5478b5715d633ae3ac83f9101627644808c5913b60ef467585e10bbe3e727c3c5470bae187c89292f91a4d09ce59b8ae7167a0ef45e0875904e627642e189011f0e388a79dc04b04aa2d7498b8a2714d62d0c57b8b750bae368c4e689471bca22dc6808bc70d121a2c428886f00922ccc29886e51e7540de81b8b42a57b09bc8d4c0f1195d40de59b8ae728f22ad45e08d6114f914ce2998b1e995f))) (q (q (ReplayFast.packedGroup 6 0x350a09fc7210f69047e08f80b5071e04fa1c9c845062a1cd43b787b4871f18e43e6413f816a2c245b58b3f023e167c1c9868316c604fc1c7864919fe1cf46058cd7251e206c9ca438f96c62d642a38b09143e185419a929f16ee175c1c78fcf1a52273224ac82f09290e4e05a8b5916122cfc2a38b6b027e142c1c98c0b26562dc21c9c39316b1142e49a854707273b945bb413f963a02d608f8615066a02d431c850b027e2c1457e8b0d0d062c0c61e8b070eb220244ed8c711c022bea09fc6390c6e18ec30a8f8522fe04fc5b78b6d077a0e4c5b4807314021fac3908723251e2d7c94287030d61280650089c687272cec30a8f20827f45fc3e083350d060e4c09f8d511e1640a496d8b311c0231c44ed8ea4a0530ef403987031e224d2c3ac880913b2316481487ea9e171a0c3df90369aa30cd47378c3d009a0cd45b28b2915760ef47008951190233dc6a88ad4827f0cd48bf83930d161a2434188430f7e29ac5138aa716f647b45b383bd1e162ccc7008951186a3204896813f20d61cfc829854103ae1a042ca8c13158941ae3e0833525fa2684260928520161ac40fe87031d52013c959836f1f9b07642ca910c9f0b3f342f688350ff22c643418f84a06f2d846dd8b289f9b2c6430a8639162218dc19a86831f9a2c849788073162e276c3818c711dde4bc44ec8c59066a4e0c814c7210d624a149474fcd987a2c5a785cc3d16cd142e08f80b50c7218ec30a850b16323c2c8bf8b6c9e172cec2a38b05077a3c2c790ce6f18262af2785cb05077a2dbc19388ab138e381c4ec8a97142e296c5b48d891e161fb489c8211101a137c3af8f06943b1c14933450b823e18542858afd066a2bec24790bf23a5142e08f80b50c721854285917f143a2c442a3832712ba27645908c871e422c6a1c6c38d0fc53c863ac8810995f1b9465a4a1d906a2872285c327023e02d431c863b0c2a0cd42858393195e151c48a893b1ddf38045984ea5948a2042657c3350c7618e430a850b072632bc30a83270a8e34e42479235263e2cca657c3350a160e4c1938e6f1d4a151c48a893b1c0232bc37f8b28995f151c48a893b195e514a752c3270a8e34e48e1848f15650e4e5a1839310264aac3818f1125790e4e1c98c3d16710e4e1c98e6f9e2207641c485950e0a013c88643938d1e01341c98d518e0a08b61c3822d2139142e2858b108a672a143f1450b8a8e0c9c48a893b1c022c3a139c3130a1502d608f8273016a35442994127824e12ba299c0b516762d5458287bf0c2a150c5b68fcf1b462734595894718e23dfc24f8584816b1f0430a83350d061f1c299917f016a28fc4fd8afd16022c34581931d1d9e20243ac8c3d160d02d63df87c70a661a0c752833500963c843e086151cde1c0c7f380b51f9a3bbc5ab4fe78f7e2dec78ccf1916e53f3619a8f8701693c8630a8b43167a1d6440489db18e24c42752cc0b0c2a0cd461e8e6f96ca48aca2983bd1cd61fb261ec6ff195d28566a78a7c8c6b21041c3831d1d42192c0dc8e6e8a6714cc57c4561930e1c62299c7c7066a14cc02586830c6a158438190f08ac32d9c2b08b608c6b2c443418615142a2c7a299c7c70d060cd461e85330c6a4ed261ec33500961c1419a8b17187a2c7a50acb150f7e0cd42eb916d142a3f3c4e6802b1a53251c638891f0b09264e3dd89930f692f9e3418b1684e7047c30a827314b62d5459d8a17160a151c1938b190f8e2dbc70388b7122a25c44ec89cd188617648bf85431d962db2139c11f04e634a430a8be722fe1206583931d09012f9e75287c71a5218548bf85471e422f9c5ab931f16b93c8696d91449d4b1f1c6948615167a2d0c3ac88090777276c1dd8b229a531854694924728962544192895c9a530cd4694838910821f1c025831d0e0a3a8432581b9262534a619a8c0b0c2a1f1c69490369baf34045624d6b998e3762694cd2915722d6c1de8c129a530c9c5f38a231546299c5bd8ac3148a3f325f3c5471dc92f2e6a18ac494eb005400c8a7484e72be41398b110f8e2c8458d875920512e9e00a8019002e26ca53ac017137d09ce1398af892d31cd48b8427384e61f1c19a8b1f0c6a012a337c5c3196d14ce41986ff0a6518d63828be684e72be4588854704e5142e38287b484e73b9458a41a38aa2124469c411f8026097c5b58f211ad6047c3378b711612167c3418b6313862ddc3458689167e151c54f8a1f034633ac5bc41a396e22c241de864f167e151c5318a1f066a167c402883104e604240ec8a75139a37946388d5b174e19f42918b2f091e1b947008589095a068c07f885710a225a443786350092142c6eb4ba7906217bc85090531d4a51eca0f86b284e70ef41938b3f0a8e2a7c50f8ac1019a251413980fd06e6304c5e588e70bbe178483583f519821cac845466f8d062d8c19a8cae827f170c8508565178e0aac5d3411f9ad63c84009813f16c6270c0098d6b1e422c241938b3f0a8e2dac5bb83bd11561f1445b89c711ce24143378d2916f21fac390811e9a532c2419385471156239c4e383bd066a25145608a7583b220c43f5838f0e42170c752867d26761502337c013167e2c2419385470f8a241445588e7138e22dc09f8b631e422dac39a8d2916f2047e4ed8b09077a0c9c5318a9f143e0cd42cf87eb071e44e47f3866f0bbe3c1c7f583fd0576) (ReplayFast.packedGroup 6 0x1cf438b8719250a0a7c1538bc29c27384c4ed8b151a4e391a709cb1118e2384a723c7c71641384e58a85470f8e2c8430f8dbf99f62c3a248c491270935d60aa83b49ad3115c684c6ff099d28069c491b08e9f2c5c58c874f16361b7c5888b1514022c847bb861f0d06151c6df8491092644d453f89ff18e2356c7b88beb191933fe4c28c352629280650081ad104631eea168ba1a84a1fe2500c74f14022bbc5768af515e219443e38af694031d3c3e38a01163d190e208864293cf2e840ae89e68c87056c6d4808b0c8639ec61ec4c904552e863bf82a521f2132438f4a0191ee2c849638b1716321944500474f835a2e84419874f21b12e865718b1f0f8e2c845888b170f062c5458c8a018bae27fc5218a7f0a6b40c429a8d268d7b203440483f30eae3aea29acc8b0c3e2f442a38f930d060c947ba88b711561af41ff8973130614d2409cba306811ebe26393c528b5160626482a701090ee6009863b0c6e45fc1be88430c7218541dc8fb90b022cec5b78b5f16da2da42a3872325ee276c4ec8c7118b2350c3f58abd076e076421d82ef086916068bf85810a86151c785850a8b034c5c2c0454390262d0a1dcc0130c7618dc1be884307721e944a643b9802618e41dc85428f4b0c543b7866b0876472c9d588748773004c31c86150a8e16041dc86831652380460a8dd88b032d9c59986831dc9150e59c8b231686185424786e10d06281c5438dd90a1637144ed855118e2356c9f88c9087db004c31c861515de2b9c57b83ed187a3e5c40489db18e212567008ae487db004c31c8af715de097c31d861515da0fb4578865122fe2bd21f6d46f15ce151c737838f1559097e57c8ae3092a0fb412f8b1887db20d41f6425f84be33e40098543162218e458f8c870c2a4bc44ec890118b2276c6388d5f0f823fb4345868913fe290c53f8b1b0b0203fc428885721ca177c2f088768b031efc2c686c522b9150e00986391641125658c8be704bf2c440098639140106b60d6825f0f990ee62a3850a84bf150c0d6811f15e62c242c0929f16d61e9424a8b710d161a243e08b77167e151c5ac8a63153e287c3d786150c42097c49a8adb0dce08ec1dc8ac11742305c47a895106da162463d837b1e7531ee50f8a9f16120fd467380a523ce26da60bc5d7186a31648858f7e9743188430e85d70b0603fc7d78851139a40821dcc23b0a8e0dd407e83b911ea0da249ac37921d91ebe2eb8d53165d1256417876b287212523d2cb3f16b22c242c0929f16ee175c2a38b6b14c62a7c50f832d12ba22ac822895112e226444a189c708ae159405f87a516e23ffc3f6901f1fba1c8439483b70d622ecc90886dd15b6305c7d88d688f4b2c2459f8547065a257447a8b6b0f4a185412f86b50d62088c112874915b6472c930823b06a22b041b78d088f4b151c196895d12a22e822c0cb6b126a0cb45b18683167e151c5ac8b770bae41142348b2e8a8706b458e448184463cec176c289050a0bb412941ad823e004c30a8cff22fe12041be81ad1676150c5b687c716de0eec61a8c591a5e31ec3f643bb93b24bda0d6ccff023e12040d6917f0026185434187c707762d9467c8fe68777047c67f81ad0b021f1c34187bf07762bf458087a516050eee3e3917f0f7e1ebc1dd80130c2a1e945ae8dd91aa3276c63888699c022c9a3d2c0131b3a192430a8c0324961d646dd8f8726da4de439087a48b03047c67f81ad09021a0c2c08cf91605160608f8cff035a12043e386830f7e33e45b38b5307f233145944481a2fe004c30a8aef15c22b9c5758d5115ea2bc42eb8d5315c906b60098615035a2cec2a387c716de2c1477992f6835b004c30a8ea522fe06b4240917f0f8e16045a08b5b16f629142a38cc5166116063e38013035a36748bf86490c2a16041dd854710d21c0c9bc8c031dfe1e943ac8dbb0e424db2601d23716e921a62a38c0310d21d646ba4c038a8e2d742eb832d1f8e300c82243bb966e2d0c59e83bb1781160647b90a71026151c1968eeb178106b63e3917f035a160467cc6ff20d9160685a8b0c835b45fc3e38f21035a004c3e3864b0a3e1444420837d0b021bfc3f18ea10f660c6c3a492610b3116062c085470f8e004c30a8cf90dba1c14709832d122a22ac69c88b71886306c4e3803b091e515c8bd8b3299f306b400987c70c9621041be87e30b32465ca2d41ad8b0221043e3917f06fa004c0dc81b7035a10d421c83b707be472c7238cf91e434d4c5bd4e478dfe234c358928509de13e267cc31d002618542a38e471c26013c2eb81290fda02fc67c4e478a8e391c1c78ab89c8f151c2eb87ed139a271c4e8894718e230bc4bb8d2f1eda2f2c32b810b1c8d16063e3917f00262d0c790864b1686004c30a9479101a276c6389311002616043ce8b388b032d0430a8b4328f220344ed8d5b1abe0cb4a408635159e45cc371836d0b021b32790cb3710820df430a81b9035a10e4a3c831d101a2b3c4ed8c711ab62c8c374936e9dff510c56c8b2d246a5242772c32d23553a96009861515c22bac6a88af10f8e2bdc3ac880913b627644ef8c5912ee45fc638894715ce2bd477f85d722a135463e3804b0e0a18d267fcb1915f233fc3e387bf190e2c545908cc5161d33fe57c8cff162134a66c28d6699ff004c3e38a018c2a151c590850b9de637621c7c32d1b56)) (q (ReplayFast.packedGroup 6 0x2ccc5418a030a690c8e2eb85471426295c5498aed16ce2b54192861f06e23e4c7678d271c3e1d9444194532572256447e904285a7302c4208783063a1c141c3863521322f7c37e87af239216ec034873b079a056c9d693df0f6a421ca06914907e6244419187570c3e40c4407413f8a8e21045b2923f0d062cc43ed84690dc225449209129130a0c743828757027e1a7a04ec7c705a6040c1be81ad07960d4405f80b722fe02742a188f716be2da45b693030e4634bc64b9142813b02dc08182d322fe150c47b837d035a0f2c1a880bf135e07f419a8395013a175c6978943129230d44a38c2f19822f744b889cd069a31cc3f4872d247227342eb87ed0fd23db498483491bc60f1a1a6cb6724ae349a04ec10322fe02dc2a18b6516e61b7c04e42d38f8e02dc081917f11ee150c16985d71256175c2a3834d15de2d7c5b483250e4642048a1895112e227644e689471a750d362eb834d16c22bc454d8a5f143614d21a6c61f0bae1d643288d271426295c576834b864a3b3a169c0b70a8623dc5b68b65247e2dcc6f68b30846b0c942a38d4312a2320448540b7820606b466a80b7135e0f2c1be823510821f1c96c86ff044a08743ce8d090e6a115c16992250f661d5c1a583ab08ea349c4ed89471efe26fc1a68a7488eb26e41a68cf0875726d41a6940c869726ec1a68dd4846b1f1c08180b706fa06b41e58351135e089466a80bf07963bac9d6806b0c1a0fcc20384050316415c6ea91ed19e229d4118c5d70c3e20345e28d2e816f040c05b86ff0f3a1cd42cb88410dfe0c7467487bc816f1f1c0d6810304622cec5038a87022a2cdc5738b3d159e2d0c8b9875906e21b9c1928d2708ea276c20083ff1abe356c7128235016e1b3a118c103035a3bac8d98cd50d1e08c450b8a5b16aa2bbc5b79303247a0c9476793b7239908c608181ad1dd646cc9d683ab0696151c08181ad07e6101c202823115ee2d745138a6b154e2dd456f91ed0bae0c941b8823b09ee0d948e388f5139a30d44ae87e9227208445e386890d162e92118c1ad0206101420383f30756151c11891cd15d6283c5298a8f15a633c44ed832506e213dc8e344759ac64732118c103069608c41f981ad1dd64ee2118c61f0bae151c8e68cc513b627644ef894718e231644bb8c691a5e3dc48a18ae5165a033c066872b04610f9e0aa905287570d2c0d6810319aa3bac8d993ad080e10141f38c0323da18541d543e786960f9c0818cd5035a11d430a8eeb23664eb4203840519e20eae26383aa88eb2d5c3ac8d5110110f9e38185470bae305c30f912512a2349c2c2875924690eae2dc85c102aa184a1a5c547020633545bd923f1e310be61e7905285a711d41d593ae820706b436082f904561f1c081422b854e2efc90e876d002e056c1d993cb21e5040e36082f907ce16040d68bbf05a608ac0ae8e59103602340818e6f01b62fc43e9834b0fae509c1d7831f20f6497a5f8cbbf1cb202340ae81031cde02fc87a834f09820edc5f8911e9987151c66142d3835a1b0417c8bbf07ce0e04169822b02ba39640468103069a39bc92190f5017e0edc39c84c1241a2fc62e18b111a5e251c4e68bf09cb3057420c801525120ebc7ce8f30869b057404681031cde0d3489889071cb139be0ae80bd1caa4592081c0d7020602f2115c1ad0d820be45df89bd291608aa5dfc76f054a4872115c4c90d820be41f381ad177e023427c822b0b86185448383b721e613bc51a84850b0a254462c8bf18fda2c7a5dfc01908324ab4a2d42f98f8e0be21a5c15d21e60d2c26080bd1caa170240dd3a104520b3489842f98b0206b4360881b054e2efc9b081fb17e2094417c82fb1c512fc60d6924307a60f547ce8bf11771150e2a18b3a977f06b4360858110362efc15382150432503c8b5902d09ce2fcc5f8cd9d23912efe153801b07ae43ec92283b302aa2e6c0488f8d281d206e0d686c1177e39bc5f8834f06aa0e0c8c883b3075e0a7c152841910360234042925f0f02036c5e6cbcd00d52fc687983d30982206c99e815d17e2170466b928e9cdf06b4737822927420b3c1668f8d075939be0d68381043e206c99e815d17e24f0c72c8cd70c964a3c48384c121e52fc63aa902d17e139660ae91c926b217041d284c1278d206e264881b0eaa40b427886fd09f23964325481b8992364c9b192fd103639f25dfc3d723062efc3e9834e977f2efc11482cf1f1a47025dfc21f177e32a43a18e968b031f1c2c04de180ca08945fb4a09a23e26d22c0c1ad0d8239bc2c086ff0f3a342439a90870d6608741128a09275e43cc03583ab0832241c04280db22c92826260847509de447c4de45818d8206b47728e6f1dd64ebc1f98ea50b020dbc3eb8a091bc22c42504cb5d233a2ae450491cc9bc34cc458c854716362c8458f87591bc1160687993af21ea0d44112919122d601ac152818b01b610642c085be9d4b0e0c7524eeb8e7e130497e928f1b26206c25b85c102ba4d0a772c70325913a9687990f506a20894070806a9cf71cfc8b54e6f8e7a4d94709c6b700c61aca4f8c6e513e11b063608b188e9f0ca460846c1962a06b43a78e131cde2c4458f8ae30f8e29fc4ff87570a8e1a3c590861f0eca3ddc79b87350f3a342484387170e32305c46d845712a206442c08f7f0b0a02944a186c119ce0ca44554e6f8eae) (ReplayFast.packedGroup 6 0x554035832327fd0e9e87185ba869b022c04782f71b5a0ed41d6828302aa0e9a11cc09d010220fc382893f1072076c1f683810fc6106c20c93591c22087c10a90a126b625f44df89b312fe0d3434185470471106e0ad85bb214219b418c927a87db0274040883f0e0a24fc41c83ed0832236c29d830d0bde428418c8e9f058a0c8c1d643ed813a02041f6873b26fd0fb604e808107da0fcc0ad883f0e0a24fc02681db0b764dfc18c829f24f61ed41d985230cda1d5c16687e305060dbc117841b0a872a1457b441b9622151c20d8325027d130e192841b955a2b945778aed01fa123c23486e1072d0fb641c890a83b7020404e81db0c7618dc46d8735210d0c3633e939b0b75076e04e808103b60c32150cbdf05420a5c9ad8086869b43cc1ea853d13ad0c3641f8d090e6a4a149e4895308f614f433b859524ed076e04e88391a12206c485928512a6494a040c09d03b602d412f82d301020ee48bf82f196062c145868b070ca22c2a040c09d016a097c169837d1086004c31d86371372013404083f1061a0d3417882ef22e210ec0eb905285e310d421981d705e20bac8298718869b106c3c08a6908650c368e583dd09821cfc8c542d387da2b820edc09d03b618dc31d834d10860b4c33185eb0bda4284186892b1f710c3618693fa85a702740ed86370c760d34421849d0c2a193c2cf80a105a63ee42a1840525b2130c5008547137625246a18951130a30d46408ee118ca0c940668c1306e6115c4ae8345076e1a5c1528a351c8244c44be49bb90863c441c481d90b2a4434384827b087126e6788838903b216548868703009d16ce1c48fcc85a702741a688431dd646cc16989af06fa26b496c822523b60d44035818308750b4e1a681db1dd646cc04e863b0c6e0b4c9dc92850b6e10141d98017053e26e2241c843071228321a6c09d03b618ec31b86150c9e167c24185c30b6617b44dd8fb90a86130c500834d076e16024ddc09d090642840ed85ef0b62147614f90530e39120e241809d03b618ec31b86150c9e167c4dd8fb90a860a942618a0125e226f44ed854718e2350c4a483830a3a43cc8b590f5059e439a28ec06909824f0c38f872113d6396c28e4a0196de4c5c5998b7516ce33ec88c8c2c937b150c97889db0a8e37ac7708325116e3c2c58c49bb906a31ea241c09d0906076c31d86151dd60b4c94285b7137610648b885810e420edc590851da5e2276c4ec8c7118b21fac5a08eef16d9120e41a8a010ff90f9e026828883b7147404e81db07ce120c2dd815b1379120e2cf864f0a86130c2e185eb214246cc2418407080a3ee41f985431f1a518c390875726be281a241d0a1284e39042414945864a25124a4cabd157e194455d43e7813a14744218eeb12561bf423d83e7098e150433e867703ae1f54488806a87cf1bf45ef934307ce16f2495ceeb0bde4284829829f1f1a2aa42da897a8a3b02740ed89490a3a26f42f590a1053e2e344f584191f1a24ac8a08a54971b4eb48718f9d0b6a1c724decbdf0b7220548e48483002e2edc87482cd26c114764a4809d03b6027428e841922e21d049d1451d9dd602749ac93ad275e14744de8da902aa414c1d3900a8a3b132437e90a11f3a2aa2241d33d09921bf42f5848314aa28d428e849c940f2dbc599913716cd26ee6d493af1eca0ed44dcc7131785252604e815b0b7617ac85090e312573e3414f8f9d0765244635a82cf0d61130e5b68b651e1a130c5b6490b9036056c9ac8da90109206e045808d1879076e41a85ed1a5a2e8405083db236213b45f6867d0cee498c2ca81da901f2bbc57b8af522aa2bb23fbc06700ca1d523edc2fb0e3d1ebe5098a5715262ed2360caf5064a2bd4561863586e635b2309c8370fee028223acb6d16ca1a0c23a4581a8160eca29ac7bd0f660bc418f448196822d945988469248111d63708bfe87e31c0c1c08480875704945b48ad70de22caa1a6cd8d25e10c8e16883f085a7364c1f385be827f358c4054103a00e1fb204ec7c7013902de9d083ac813b04fc081837d035a0f2c1a880bf013a302c42080b716762d545b78b6d260648f46978231186a0fcc4b88213a0b210d205bc13f020606b41e589af016e084c08a8b3716722b3c5a193a10d060eb41f98c8b1646276c2478d5b22ed084e05b82d316a61a0c05b8b53035a151c081813f135e027411582130452333c593806924510b4e09f8103035a027405b854706fa0f2c1a880bf135e302c11583230bae0b4c69793a10452250c1d6873b286630bc1f98c8a86472d9459883098d0608e63708c9e827f1f1c05b8103013a302c3c1813f14b62a5c59d8b5515de2d7c5b78b6d2606151c192908111ea25444b889d91ee233746938e3b19160d7471f413f813a02dc0818c0b035a04fc08a8ae716722d045678b43064a2cdc30f83710dc61a0c5258a87140e2c8c0d1848f1b8a2e348bb8db713222f946ad8401130a27746f18a951e66349a09fc09d016e040c6058783035a151c09f8aeb14a62d4c5ae8b5b0d060c944ae88ab119623d44c8898304262b4c8ce82090dc60dc411c8a9504ce0d941cf84010611084e6058841063a1c141c3863521322f7c37e89b923920a9c109873b240904fe04e80b70206302c0d68395027e175c16983230d060d3430f8adf0dc6334a1a6c5d717a21e0c2eb8a4715ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1496245b18d3a1292238c30d2775103e2f98745268d0b562f994750dfa4aec23c94731f1504465c686390c821f2c3e38dff02222dc42078a0682231f1c597863916b214c43e58b6b0dca37fc4f38b09091e0b545c691b916ee2a7c5318a1f0c2a156423884a50222115c57988650b8646942d88bb120c911c6493892518ba3164660902712ea40842c5875b1482196a088c327034614c47e785dd0bb61b9424784a5095a11c44e689c713a231c481389770b161d6c0884471a03e362443b8723123211c20d1c68903452ec63908ebe974b039c94041118cb606540888bd29743373423e871b09d20bac3db4b8d8f8e2c72542c591208129d618c821f051129a602781289257086c359430f861e24aa506c0e506ad281e3bb882f062a264a500caef077a2db24ebc435254210e24decb2f16e22d8c6658b7693771bac5b149b98d52018a4d9d0c900c525fe96f8b00925714fc3db48399bd631ca40dc6410efa4d123d2c683064a45dc1048bb08ceb03642bb46639b9a1c7a2cbc38127c5130e58c8ab1161e0fb456544b99f66431224dc5f328621ff47d993d8890702fc08d44819c6e32d220dc3ed091e1efc68543ed891e08ec1ba80fd1bbe45da1dccbf51e26089c034847a805f00bc58843a78ef61c7a1a6cd8d10110c8e5ba8b670dd62cca18fcaf714fa2b12189cdd716850c3614f873b0e310a6e14d83b285ff16048b242d3906e0282150c32515d90a5e5a18b3315ee2b7c5628c4916cd097e3e480ef8f8e004a05bc48f1ee902d641f8705127d02064a48ac2805f28645584013813a020441f802f016a004c12f82d30c6e18ec1be8cf907721e948c4402f813a020401780ef135e0f2c1be8351052e0a84026919107664e8438280b685433c442418705009d0a5e41f837d052e101c4d789b9044a464485085bf250a342214bc3cb172a10d40ec919081df00bc040809d107e03bc2038405052e08b4027831304e60a843b683a7063e0bfa14bc09d107e1bfc4dc804d016e0a5c31b82ff0a320c3474f874b11a642840eb9078852f0a5c53a42ff8a7618dc3dd831b0846428433e429793022e9c4a68da71fbe03f40668373008e0c9411d909681df020414b876f01dd06be66781af165103be04080ef052f020404e8839005e0bfc14b822d009e0c4c150890b06990c3618d938a85ff020404e802f061a0bfa18fc53b107e4a5403190a126b619f424d81d7097201aa189c7b10c7616ca186d3ab27710bfe04e8297045a20e441f8f110542242c139853b074e1eca150c6370c7609ca116c83f0e0a08b449f804c852f027437f8f11009a165c05bc83f070e19d484e402f810200bc5df80b6835f3d5c5af402f816e02043b7802f0c2a06bc1f98b21162220344ed8c71161e380458c4245876e08e64068cc70fd5076e1528e28835f02dc04080ef854a1c646ba8e84805f02dc040809d107e00bc07782f5035e1e9c38c41af874e47ba077c0b7011e1274040809d1072076c9ac80ef24d208e2077c83f061a428414b830f0f723e741d6402f816e00bc0278081013a20fc07782ef074e1ed2077c09d035e14f40458839107e4d6408382450bde19cc33680ef02560e32122c2a10b760554035830f0f6a0bfc1918e51049d08e675d8a35010d06be41f87bb061e428418640b7805e076c040809d107220fc11c81af048a0c4c3cf831f08324d6418685eb0bde43cc05b92ce863f1e54031879f011a242c24e81ab04564eac51a906f21e60214a1390a086270274040802f048a08e40d783130a7a0c7c20c93ae863f43cc0ad909f07660a7c8504313907e08ac9d583a721e64ebc3dc93c908320c7ca138084848b02740408239035e20fc12283130f3e10640d587d50cfd0d363b682728627091404e8081047206bc20c815b03560d34837831321420b2415f83b2869b020404e8239035e091420c87a7213e45a4850431387da0272122c09d010220e411c8313013a02040ed802f047206bc36e834d048a027420d85230a7645245d38a75129a369c3418469064a486220dc09d04720fb641f83a70f710c3618685950ced0e9e96a8e84869b020404e8839121608e631b863b11b506be0ed8081013a06bc11c8419103608ac23f925f010a4e9c85090f3284d08e604e8081107e06bc0178839048a08e4189c90b25a108e643a93ae835f00bc040809d107220fc11c838d035e10640ad85bb0b82428433691eb24f61c5416483b2835f091448588db0a763a7c0d7830c84e726047ef9149174e29d48558da6847300bc0278081013a20e40ed8395107e16543f1848104720fcc20c815b039e06d42dd812b0b8617bc85080ef284e3a141db82c90f6a1d5c88e8542847308e4122c31f057e0b241d642399216236c29d8e9f0cee06be8508f9d23a100be040809d107e1c1449f804d035e18dc31d88db062600bc1c087e3050e199417d87ba805f020404e883f0e0a24fc0d786370c76236c189804d03b600bc4f587bb0a462c442a384c316322c3c6138b16805f20e441f83130e0a0d34139887507da00ba0d7c09d010220fc382893f009a20e411c808b06260e9c1c08287051206bc122821f26b2021c850935a874f020411c83130116027441f8705127e01341d389eb035e09cc14182cf27450e9e0408239013a20fc382893f009a20e41898705069a09cc43a83a707db) (q (ReplayFast.packedGroup 6 0x2a9c5358a2710861fc45ae89cf13a214c46e7878b0f261d6c1838e5f11be21446f78137037e05e26efcb7b16ce37ac28785930f922dbc63981fd0d061bac6ad85331a3e32d411787571baa29248d293d101e23aac4da4dd59f5a2d42689c7fb0ffa1d1470c450f8a1e2de25d4c725224d143e08f8b43128e143c5ae8cd90ac617145d44cd9968615245d4c25f16a1143e287811f16862d9c19a8deb1baa2c845b7822d0df22b7c788820919b23ba414b450f823e2d0c5b389471bd62a9c5358a2716ea0c8c2878b5d1bbe2dec9f487230d3e1a9c3df86870d0a082c5d485668a1f37ac5a18de5128e2a9c5358a270a6212bc6898f8117fe1c9439387bf0bb2143c2b34d13928e37ac5538a6b144e0824101820b1a261a7c3df85d90ace3b542874d1391d6251c5538a6b144e1c84391872516f6344c2e18f45100221c41db89450091377e81a8b209baf1ff43a28e169bab2d0c4a38deb0d761a0c37080ef17fe2d44104854915be02d479f8ac49b6b2dbc373823b06e20c945538a6b0fd23cac4e68d5f1e0236d26dbc92b00d536d65b7823b1c49367e4928cc12099363610486ed0e463bb26bac489091a2e2a086c325130626345cf886b11e23894135810d068935b65ab8b551a9a2d72338c671169e2d6c2e28b409ac71fec3fc83d91c2d354683a87309a7720dc58d4a2d961a2c045708e8f155d1f6e51687da9a5b06dc3234d03967e43f46974cf9897e1c5a325c6511695191e323803f0c9533a6279860a84ff09fc0354cd5807e1f3264fc547193e1592665c24906220a1a64fc6710b8a2d3a64bd1cb23fe01aa649c03f0c8e208263dc01d020d3196278918a987b2d442ab895c985b210c59045138a26147c33f4c03a6ba039c0338fb31fde1f7c1a84bf19b3e161a5e6cb21177f0df475c4bb781ce0e0c2c991a302652e5e3278ec31aa5279e2a48b5091c70f8441b87fa90e720d43fd87f90c8718047f7463983c20b64159824311c60c1a011c54f0045105e584896115e5069e82986b7044a08748c584e500d505960cb887282931a9c3c98f550566397a08fcb4320722d9a088c8e9167d00fe3e381490c722e5c58e81490c7205943e58111082e190c08f8af3267651ec0d3803f1fb105960b281488c87279c3214b97811e1df45cb827894cb1cec53287b4976b0b2c1688436807f052431c937f03a2069c3e58111239610dc21a8317058e0afc165932306f649345d5803f232206ea5d8c2250d652e661988850972f131c3be81490c722fcc9d185c127a250825c8c6f71de92e36557894515c1281e3948f9e882f052431c841690370734a2041498f8e0522048d2a701211a7649d8588829304440a4869c902730d464088130ac509e626394670e3e09e400d82a8902f407c9c790e48f3b1d7450343a9905e36d20fcc1f9049905263ce881b02220524321877d098e2e5c2e083a902aa2f320a4cc7b0292205c8e04a4183ea094a51cc1470741281e120913e940307f470949bd807600dc68149bb96e226de4dd8b2e91d32cbc2348b6290ff2cdc5c88b5290d32fdc110806a909b1884851481b8222206c3ce8dfe90371f2c077479d93ce044434ec7cb0359190639e8f8b13721ada26ac433087246cc8e582d1030a0fba207c32d1a710f065aa8869166d0c3e47a8e24824304849b942d596ca324c5b64279811a131c7a3415994022c12091c4db09aa1952088c27902b21dac20781110f8e17a4626933b105a2e6437e864121b63f6495d8735024509e60ac876b0f96044420780f104f21cd43ce8ce90e321acc3db82eb130d09e63e3811102b21dac20787cb01e209e404686410bea17c4742853f250e1eca13cc7c7022205643b5840f0f9603c413c85f5234a17c474292ef061e3f6213cc111081e4a320d3c40b0efe20820acc11102b2103c99d85e9173215040d3808b253a20c45c641a782b2044499d85e9173215043e38c4d0dfa3f643bf81a70246414c8d48b1c834f1f1c0ac85e902221bf420792bb21b605964188b1c82b31f1c2078b090f96044407882d502ca05642e185f5234a17cc8298b770d6607f4112822115e609e456d41598dfa16e42dd84c1029e05640359053125626da0b2c2d503221f1c5978b7116b214c43e58b6b0dca103c5848a9f14c6287c5b18683034e170c8d285f305562ddc3918df9137a1fa47958467138e27443ad875d11fe25dc5c488d7176619741968fcb078205941d041a78f961f1c5b58b630d060b545978b7116b214c4372840f1612044437e85b9257621942478af3064e069c3ab870f173a246c3918991132e2ddc6408c1b2106200425280bf076e21fa0d3c1110dfa1f1c2dd8159136e16e4260814f00d60a743e5808d10ca022c20781a703624b144108bb9215e0b2c167884d086223a41c2924c85ab0b545cc877d28d10b5640d87c7165e2dc45ac85310f962dac3728fd9093a123c51c82d50bea469482992e885ab1f2c088840f01e21f1c7ec877f1d160b545bb8b09165e16ec8c3812308ae1a7439084a515e6379c6c4481b8f961f1c5b58b630d062cbc5b88b590a621b942078b09022203c454f8a1f091e0b549468b770b861c8c6fc848120ca1fa4196845d0eb618844e68fc71ab6154ca28440f82221f1c9dd89e71036103c321c6431fb11a7609190530d5e054c86146418dfa16e42dd84c1029e) (ReplayFast.packedGroup 6 0xe146354ca991ae214c0a1881898af153c6ac4c3786fa210c3f14979a5324c9c072897923251a9639e87f90d6213bc3524c338ffa180c7414c0397ce22da3efc4f10ae5096e04784188123024412d42c588d22aca048c091003a0b141eb87df1fa21cf43e789530d611f7e04882c507ae037c6c08351044a1f7c70c857484b7096c1624091858a024412d4ba7957239246b6409f966a2cf4725875900290246048809e8fbb1abc2bd41f78ae615d4278860c81230b145d383d70fe630cc62b809101d70a7c70c4091812207dc16080eb03161f4c1a840eb81d601ac1a890b909de1f7435842c587ae1ff460182c5186717cc12f4c0387ae1ff44b6801b1d06019485d42c587ae1fec3fe84f312da315c1628e1900d602440c581f721712e9e1eb8383202a0d3c1a8825f01c2035c4c082c100d62e9c3fd84f30ff92e9e1eb838306a2038480a825f01ae26041a781f7058220dc4118c0301162e6c5d3806b011a20cc25f8dc70e2d300e0b0858108320eba5d3c089010e0214009498187ae260212dc833104620dc41a83d7162a2c8412d8383202a0d4412f8b11017e2c4c2e286190a921f247bb8cbe84b720dc12d8ba7162526068db90fa84b720dc41a8b1510462c844198b1b130217cc654825b18062e6a12dc5f31952096c0738b9a974f20dc41a8b1510462c845588619174e20dc4118b2110663ad44044ba793b631c40114981962e097c5888b130c32260458749bf985e244c7d449818b8a25f66b38c3317b125b61eb8c1892d71c8c726494d8246158a491c73d124501060208d6291df337446dcbd30cad22161119300840f1bec103449b80263f62020cbbb1bad004e00988da807b0c9c2a7814301ee03044f9888511dd006661b86ce80271f1c4be804119e2210c0098f110fc626041c3837d1fbe369c3e4894d08362e9a00ace090c523c22009c04119e2210c00b8015003200f43e485b3174e25348f6804119e2005c00a8019002600844b5827312da126c77a933c84e7153c139496b929a005c00a8019002600844df80ef0a8e25aa4bec7c723da1f2400b8019002a0104678858f137e151c5d3801300422534077896b9dc609ce3148dba80832e9c00b80150032004c01087c9129a1b943e391ed0c3e1d648be8f011969004e46d87c70082006400b8015007a312c7ef82731b4e1f246a786ff174e25f44a686830dba08ec8f68019002e00542478c91132e24ec6e4896d002625ac4c083ed0f86342a6a7c0410032005c00a803d189609cc6d3837d0f9225348f68fdf10821f8c5d38d4f06363d1400991a50b1e3ae43238e429e8b2e9c24786e904763b8c6e4895517ca324436791490eae1cd46848717144a4a12746cc1712a1353e0208019002e005401e8c4b04e6369c1be88410fc61f244a691ed1fbe1ba42478d4f132e24ec6e4896d0026164c2c78981290a33c26a7c23b19221b3c8a487571d19312e3828c4a84e70cd48f680170032353c12f8ee30c5209cc7a2914884e72e9c00b8019002a26fc19a803d0d1e09cc2d98cf10b8a2f443e4894c9e8b1bfc1dc4d4f9fbe1f244a68ba706e22104374848f083626041c485930fc61e9437f9148883708ec1b8832501fa106c6a78e2499631bfc6584f3fa41e47c279bc0e303aa04aa6e8c6290eb237444044d379a6e3932799c065053e42ba798c74122d12906520828897d703fc5f586cf0d9a1d747a84f21831a184278cc4e909de19f2786c5911f6d3be65a185d716f538f61f98e3c86670ccc4044d51a40e15da3d8c0e721ad15c62778355254e15c430547a19e2207643d885b3011a1e82228cf9d031a1adc2778451218201aa504c37927c52676420859307121f243f1909d16662dbc36e86ff15be123c3d28b668e6326845044337951600fc55340d198b230d42a489fd0fd2158c15e817309ba341442f805d112e24744ce87311df2034419b8d5112b93be600580ab22751cc661a85490ac6137423487308a07002c0548ef90a96140c2594f0b8eb21b94774861f1e031efc6dd4eff89e2311277ac9b9290d3bce0db81309dd71bfc8a34ee9a25632d2770cb871ea93afe776941a9d57163c5d74e9796f618645a7425d84ba2542747c5c9163d39f67598b7a9ce3276c6af8f0e9cdf17245894e5b982a385272cc6291c29394698b803f1c2127ae1d983ad036227aa71fc3f3075a321e6438af89c6f2cc42348b649c6717349af4e2993b631c40174e118a8e38ca6ffcb1f0b9a2c42226caaf1592491c2264de7990e3b020a5c14b24f9377e5bd92db101134ce11d848d0eb61b3a694c96115f130f67b28e71075d19d64e6895f1bb227fc53f85c90a9e16a42d3850f8fd21fb42698169078d04de287859316ce356c590813716ea1f2484e8b6f199e123c68a413796f6143c2c98b671bd61c8c09b857308ae24b47c441798b9234a4726413796f62d9c39186eb16420c9428785931ab623ac6f58aa714d6289c09b87c916de1a0c4ea8c73263224b43ce90d503fa080c22b845d02f2210c5ae8531037e15dc05f834312c20f145868d051cbe21443c989a9187a469433a89b51d5608bc68f4675946a34cc9e841bf8b2619d20bcc50f0b2605e209bc5c316f62d9c39186eb064a143c2c98d5b1bd60dc43e48b6f0d0631cc98c892d0f3a4354101833f0676115c22e813702f319d46ef41379642))) (q (q (ReplayFast.packedGroup 6 0x42fc086841d0e4227146c48aec938b0dbc39089c5070e4bd24e2c7570e42337437189c499bb1c846c48ac6938b1a0c66e8da1077a271266ec99911fa2f5a086c36f16062b84584838707123eac5648aaf0dc6275411d810c8fe31d5c39083f30fe24d7a623c32d1f6a3b023f8c1ab037206c42e1818f24a641e407386708f2b06ac3cd87970eae0fcc58c8407087610743ca837d16d51e5658287212649107662389c687ab06ac0dc879b0f2e1e543ab87211f3a494c83c83b707e636dc6ea83d50fe246cc20e87e319ba164c520922699bb19c466e43d587aa0f7c20a4dd596f62d3c5ad8b6516da1864408868313b2153c4ae832d064a2c2c1ea8af49b6f0edc1f98b7725521faa66ed11d16ce2bdc5b78b5116861a0c1928cdc8fe30fcc58a8b1f1cde44743f88b6715ee2dbc4e68683064a37525e6c7190a321c725cec1b909352dfe2c285890c2e29b24dacff1075d242e27785768c3b038c0c6857482df46c4419860521b104be2c9838301ca04ba0a4cb430b263c448a38b5d16ea1f240a441379686164c3f285ff179a2d7457b853316662c844208b750f9204dc0b741499686164c5998b6f091e1f943728531154e289c09b89ab02de170c2ee85db0c3a15cc882857508ae2bdc06c80e3094a249c4928985180a242c5b387230f3a0522485c5731f6e11e48298db7136904de2c98b6f091e1b9429887831bca31c4252904b08ae2d445bf81bf0ae62bdc8d281370e823d7c9b1821b1369187632785c31d6615cc4dc902716cd05be5a1838902122ccc5b789cd12e614c43c18a6b121642246b3865d16a21854310861d037a05bc5b38703126a2bdc6d18b0d27760f34a1e87411f1905be37286830e461fc45ce816f1be1242e5a1804f16661f942c9838912e614c432790891ace19745a88615037a3644958910d080e242a5cbc0ef172e17145a8502796de1a0c2478457094a249c4928985198203a48258b508c8746043218c32a03f2cb45988b290ca22caa4becb69165625f45af4bc3965a2f645b0449584be182424a809117862b8a803c3b3075a06c420c4d538eb2431a5e1c4951622097c24a8b1304be170c24a8d530c1220cc4118b151d862f0c4b8925d16352f0e4ad8c35064a0e5412f85c3092a354c30488231c222c5476187f50fe602446348d35178e176422b8a431642152c2d381350962134438b8aa91f3e1d5c5e18015162e040423490269aa7407c12f85c30c1212548038d530e0a1f245878b1917a21a9458b4d53a03e401c24a825f0c12170c3e48e11206e2c3c8188d5308d234d44a18c35198225c467d8b4921122da26a9cb611aa62d7a81bcb55164e2f448148b52a0631c0c35250298e063392813c95b12ba152c2228145114e246442b890d08dd407e24a8b10a00f1f1c24a8b2104be125458986191629125612f86090b860e1c1e889c9106e13cc84687c90c160fcc204818708760c0418e9007092a2d445a28ec316961d6440689dd1b9e27c45924495822a097c2e18609106e1f244e484f307a242341f98409070e182c0c3843b063a401c761849513b6407c5e88f531022306492b501f901a2cca24ac09118e2407c24a85492781407e41b86831832514a803cb5516922dbc5b48619101a277c4bb8d6716553ffe30c8d8a9ffb17d40774fdfa1c64dd40c0806a9fbb0f4416989c9106e184c3a1908c9fb3163c7b685751f6e3f3e06e80849f9b46cc1d74fb981de2cec5a480330b860b4c90d4635864a18d25efc6fd17be02127d9c651246a32426efcddf16d93ec663889471c220f0464f93109f5f448c8b74f9f854e0eca7c3cdd916013e1642294449e5b1a247964f77881a102c24d4b8388fa2e0c0424f6da32647827abcf4720a63d4635986b1044a11e40354f4781ce3c162ff8574859f0b3c1144f01a7222dd26b5c6191ad539265b38b530c322d1a681c7790ef6126a17ad18505ea332e203849a87d30fa47808b9a87d30de468183e106f20d44665808723c60fa2681cc7d01b62e6a665c7f3107a20a43e483e1010e0de41a8834f017e46441678215199616fc2dd84e70c92145c72a806b0992126c0a590b699972d645608d03169a2f3c0114c838a9e320a36ac6fb063a0a02043c0870796022427984e71e0a03943e487cb25963922043c08909e2139c1bc8351069e037c10a808508aa1b546654085810a021a665c7c919953d164ed8bc0999702242788379202a139c2798573069e11540268ccb092e126c7a287cb032210f426686d909f21c7c4c38407075e04d45bc8a9f14c62dc45978ac1169a03f4314854f1c12005413289510ec221844ad89391ff93d163e493cf0b3902261bc8eb923964b8a043c089010e126a724cb7915822d3458486290a9e39246ec4f098fd218a46b54f0586f20d4494b8f9d09e215e2780c0671fde50ea771c3b7120d3ad639c853d0f65390e07385789baf46cc203843694831c142c9804d14820a1a3b9cb3f0b9a2d323b8c7730ee2126a6e3c59b0cf5369e3148b4e9b0320f462284349ac7240c4af89cd073a0e6c2d387ef03e2112c26982b11da10d365bb834d16f1353e15f832098cb007c0348c6499e3186471d82e921a5189e3139212849b07d41264cdd8a923f1a60acd41182a3822641c629190635020b9c203001242b41a081731e0932fe8d2942e85d32024174880c98d7) (ReplayFast.packedGroup 6 0x1be458c84270e0a1b7482187e5162e290c53f8acb15c611a411d83710946379c0d0466f99de384467784270e0a013c37c86dd208619bc4fc85930062153c8248b47164a2b445748b490afa0dc43d249f9884e1be43828cef119f1f0c3df854f164a2b4455b83ed169119be4198c528c27153c5a84011a09220cc6299049206a41244198011082b170c77840119066410c21386f919de0a843e390491972184c46787050dba10540088ef08c2713ac3098b330cde2dba309c3f919a513aea3c8b42882b0c9420a8acf1dee2cea20ac3250d260c94493895128ae0f0430989bd06e22f5c1b28367142e2cac5b7884d1116161411b823301fe27e2008d043084e1c1437c8cef05421f1c8248cb90b861cdc467883318fe209c2758a97082a0fe40088371159a440456b40119aae0edc19284270e0a013c37c836700223e0c07980bf18020e24094842d039a2a449374cb98e6e2722467c2a12092109c37c870511ea23ec4c28c351276233c16989c92622170c39086130ac627542348b2a919f0a8421388f5130a32e447d893b11f231746408c350df2412438286dd106640d47788d5726220f042e183b728ae512c3098bc7137a176476a85631c0e0dc42228fba8c272b3467d8ad6854341248218aed05424a8c82184270df22d7c3828ad506e208ec467836507e60fe43098b02919f410c21386f916be40d45a98cef168e2ca447d893b2099128e47c8be5119e23d44c28683159608ec8bb820906e209ac2518fe0a0932c3c8218b17084e1be458c84270e0a33bc824848f0d0645dc5688ac720f7153c05b5049a09241b62a78b12a093265c49d8cfa8cdf19bc5e84cef884e1be441993fd01dd05be419816f19dd3ee65a38b2515a22ba455b90ab1669109e39b84269d8302f40424cd395c22c0c5828b0115fe2bec30b80b6971b2e3457e441595ce51e459d8b39082a2b3a63fcb0515f631fc57e4c03961a0c9c57b49e793ce2d0a471cfb9157919b63e4832515dd17b61c083508a87404c38e44278f921f1c41987f90ff6170c821854300d23e5430085f70c0a13ac70887b3084e238c04885350bda2c345b38b4316de0cb490445ed8f8e024441987f90bee180476188e3190e1d5c40889db128e0e0404888e30ff218145f685c30bda02fc6978b108bdb33341a9442790661ecc3ab8e110f8e3b0c3e483b70b86410c2f689c9084e0c7421687e30cda2a5e56f8b6716862dbc37188138d06334a336d0bf0f9219b45778b3b16be2a5c52d8ad7160a0dc47c183f91026452a336c66d15da2b54581837104760fe493c8ec08cdb42fc341891512ba310c49d89d9102251e42b280bf0b0e03cc53485988bdb063429a849507d5150e3e487c710661fe43fd818d208601ac7f78c4523620b2464390bf0f7a1ed43ab90490bfa17b43368e110fc6150c60189db10224164835868312ba264448d8b0ea0d718a45a450598c522d1a601d0bf18062c62824c8330bc9410e37f88330d490f5e1eb8a05076602e40be8980a083466c033818722b140e60ec884508753f7e18a840b08713d262798fde8c830c8417583ac867f22ac4c1894317fe0cfc2b341eb8d1625740f586cc858b0b1455a41a78e7a3d2432081a6a06f0dd4818c23b027d409e41e8802a01714648094ce98ffa33a43fd4bd581fa0dd45ea8d429be320d449f44519be211426e9c01f1ba53eae30c8f249d9306e4323496d8e6e238a413c7f91d921fea2b8ce17104d069e2b88800801f25b439e91811832003c0c681a69f1b036c0424db58c7a36d27afd19106a13d4e28f86469d670e0c8e74e6f886a10ec177832088a31cf460c87f9031a01ac1668451201537c63a187f917da375627789229b6f365c4044db58c7e126a34ec69d122936862c7883f0a650c7e4e88977158a2ccc5ba853106e62b146f28d5f11d62c341de8327066a2a9c5358a27181a0d0c4f980bf0af2115c25784a50226121c245865b0afa22dc18f81e72429181e5bd8b5d16a239f47268d85211104de58681370a660cd4616804a826f2c342ac8da10d621acc23c847703fa088410b806b010a03742ba85c30c0e2dec80481371b6936865998b0d064e1a3c3908f5320a62dec1de8d89139a23ac6d085f50aea02fc07183431b6b0dcc5624da196a231c45bd85590f922dbc2a7848f1642342c0a48ac499bb1ac43598ccd145e404c28c871897d314c46da4a918eda1dbc24d479ba2ea13e23a8c79b07a231143a88837152227165f688f389de333435b47f18962248a3cdc83718311e5e82487e889f71b7c3ad84fb0f151e5634186870485118655f841d81fa305212dc08d04b510561b8841c87ab214c2308bb2821b1cd439c8e850e6e1c843b787110eda1da43cb879b0e1e1dac24d81b103560f540868415163e2bd45b68b6503560fcc21d836f083a2b741c38b76883b0c944ea88f317ad10561d9841508760df45bb410d8ed61da439b8e850e6a1c3c3b7876d09361ce41ea81ab03621e6c3cb87110eae1c841f9810d16ce2dbc341841d06de1e5420a8b0d065a1fc46288adf0dc62fa23f8cb0d082a2dbc5b383f315ee446c56f8387255236223cac76f0ed61db424d84071641107621d841c821b1dac3b487371d0a1cd4387876f0eda126c39c83d503621c443ca810d083b0ecc20a410d83561e6c3cb87570e420fcc203843b0fe2)) (q (ReplayFast.packedGroup 6 0x146c4d68f79254e09341be86ab0db61f3230ece7b2785156e01f8cd70e7e096c9d744b797be131c2e0818102ba01ac25b80848a4b062c70c85f301be0b044c043638f7e1fa42ad869e85df13cc21a8433030e0b2c03541eb85de476a092cb71004304243e48b69165a008459e80ef16960d8c2ca8b57091e412c2e2861712a22f445b08b1b132620dc8148b69024a2cf459680ef16961714247904b12a230d469a846508b631c44b9895517ca256c30b8cc30a92297c50d854b03d6059c0548851115a187403c85251eb118764ad85490a96169c0f580a91da50d8e1b18d3b0c3a21fc3f1461d8f9200840778b4b0f8e2dd41b18b3d0a922cb45b48dc90c5225446388c3512b6276c30e8ef10b8634d45e185a708ae1c0c00787f08c3b4bc45ba43638f8e1f2401080ef16962cf45b98b2d16d204245ba85cd1536297c50d848f0c52396466180d112a106fe31493ed1a8100860108b1a82db19ec340863d0a8100868df8b730f8e2dd40b681a915e21f245b48b2d037e3c445ab802108f218745a5854f0b924134611895118e20d8c583461d82da164c0df802108ee11e43e381a916ea16cc03590531c2624ac16682210582021489893208b67038c2fa8574837f46fc0b68457165a1f245b481bf1696018c9bc872116c22984239c757221106fe0d48af1237e2dcc3e38b7502da0c943e48b690b262cb42a781bf0d062d84381804f053611e45ab85c9209a4c844a88c7106c746cc4ad89db1f510a6e1c48472837f1b745968b69091e35644ae8757132203c48bb870315b105b60b68b73237e2c6a0b6c363009e06fc2c9829b017e05b2277c3f31d750a6e1b1804f037e164c14d816d90fe05b214dc0e30f8e0a6a239c1d90b663bcc3d0429b8b261f245b481a915e22dd458d85730b860d8c14d8ad906e2013c0928325165a4c8423981030b663b8c3d0447396d22b6411d8af12472123c82986b703fa28bc60487190f7e1d5c00c43638b2615cc64a829b0e0624448f286b08353164c0728577025e06a407283830b2639a480a866f043e0214239861d00d506a62c9801b003a06fc6fd9105044613bc5c1412f81ca0e0c0278bb7025e00c423c9015119a0d4a097c12f0706164c6c881a9037e041a14dc021163502de7eb89da8043164c3e48389237e008438480b701c6074c2ba8133031a09ec3e7843a804346fc5b987c716ea1f245b48b610d062cb437085931e222d5c91c8ee91b8a123c3ab876501e206fc2b98577004203947ba8af08043170c54d8a5f1436153c2a88553169646949e8802103be3dbc42b872111061fa46638e1e81e337345f740b78f921c241c48593016e039464b890b220902de5b987c716ea1f245b48b610d062cb4370859315e20c943e7848f016e2d5c0ec80f1169618a42a7911312ba25444c8858d06c63eca078c5e9290e205479f40b78f8e2dd43e48b6916c21a0c59686e10b26187c77480b70eae153c5a589b314c215cc2f891a5149229549e880f10b6a02148d9829a94c3018c53090c8936700744d981be980317247ff4bef94c2432438b4bbb864a1a0c1b886e31e5d2e064ec880c87b3344c1ec8bbb1c321fe246dc61f128630d44a38c2f18de25c46f18e1f05d2236a54bcc3f1ea929e619282091ef927e6204843493272cf45a58b7316ae172454d8a5f143630d40688c9e92db328c1a0487f87122c6a419c705070e4274420831d1482023c4c943b18702164c072910524ea0ec41a947a99e161bac5af474d9f921a9a37cc373157119be1c08b80898736c432d44a396ea2dec5998df316cd10a6327804b2562329c57d8fab15fd109e3819202882b42fc8ab804b1dbe040a169d21708523c848f8408181022b12162c073155d0a863be877f09350a5e8b08ae28343123c8078cfa82df2b443148ade802305bc6778b1302de068421387052086013c0088031209218a472341a182de0684588416f82de068467784270e0a410c62d8b3916462cd45678683091e45dc4cb893b209a40d459b416f8342109c37c8b3b18b6109c37c82c50342109c37c8b3b002233bc382804f208600c48359048802305bc21386f9106600440d09003167505be00888332006004404881a1084e1c148218b3916462b3c55a8afd0d060cb41f640118342109c37c87050dba0a5c008816f16462b3c59d8ab515ce3abc8b98377008e0c947258a78802319bc67784270df20a84577801120d60b163e38b6e854342fc14b81a10cde109c38286dd0d060a845918acf156a2b9c757917306ee011c5f742a1884e1be414b8683217e1c1462d84c2852f109c37c870520862bb456a8b2916be106c55d41a1834240d43d487c7084e1be40d0866f19de20cc150829707123b0c3a689c90ff242fc2e1801115de475c572429785421ea40d0866f084e1be4382904309460a5c85f832505a6272457285c3229d0a5e82184270e0a1be433787a909460a8434181a11066105414b42a18f521f1c67790431c920a8214bd043084e19bc3d487c70e0a156414b8cef1f7224548228c4310fe0b1430c82a08f5325b40d044a396be128c59546018c023112162c55908d20b145928f1f15c91d363a687a9188a31e421d47a597da1c5a0d0c7c7161e33bc58981a10f4a024421386f916322c8457c832d0d0618a493847a5a0862c5a251caef15ae312455e41a1884e) (ReplayFast.packedGroup 6 0x414c0b1873f0e6a1c841d587dd00fe4ac497689e5139e271c6e78c2f25fe069440384b707f23c047fb89fb147e3dcc580407f8e6a1cfc82986fd0fba1f1c04e801702c61cf4390807e8fbb210c2ff858f060b075c817407f875601fc5b98b7b16da2d3c96d8b31060a2d6a03fc39507561e6c03f8af115d23e5c5728aeb060b18646db8d2280ff0eac1828ad315b201fc566430587560c140109340860b1e845a28a53141e2a3c5aa8b270eb20ffc20087dd0ba20c145d98b8910b635746994305860a0f0c83947dd87fe1fa47958d8b139e14b427e8dcf1fee2eca3d0c07f16562c943ac8c0080ff01fc2e48f0b169101fe29887e91e562744403807e8f372dd457b8adf166639f45f48b5c8dfb1f1c5908735002e0eac58d8b190d5f2c4c3ac8acb161e08ec863848f10d91aae1928371206119be67d8b248ab72ba44b08afe883331d42c38cfb01fa2aca12dc5ff1fb107ae0c780bb025102763e3809c829708740fd409d83d6027439f8ea5002e414c39a814b04b62c8458986291c524bc21d3cadd159e45bc5684245848a2dd212dc0e70bfe163c3ee9292829707ac39f809d1d4a1cf4879855b163e005c76187350e82414c390814b075e0eb40c0860d02a21c4c3d89293010a19c470886af0fd211544e68ba7090a31c45bf414b813a07ac39f873d21e6156c58f8735002e414c39083f304b619bc1528713083206d40a580850d564a4c07383a68d571abc24e84548cdf07ac1f9873f013a1cf48798b1f0e6a005c8298721076606043d883a7874e2c822adc2a7043a3904932900683d70274772873f21e61cf400b90530e6a1c845df837d135e505c1a881eb017e210c3388ec31f6227344ed87e91bbd12de569861915a111865bd8b0b16da2b745618a45065a4b6c81b41cb96e62dec5b68b4f04e62cc20acd21b1675027639e801720a61cd4390809d0b863e740c592a706a21abc1be87d9190e2c8464a831f163e05649af875920d5027600b874120a61cfc39e87350e4202749c390ef0d5e390ca0b8ee51c22072c8e5926103d6210c7618671096e1fa423089cd18e22f2a25bcb7b16162b745ea8ac288c319c47618e11074e4bfc89284ea83d710ec0f58434874f47343388cc88397321c5908b1f02b218548358ec30396148c18f8759265a27746e7878b0dce2b2a18fc0210489072e33e87d10cf1056697f823913b60edc6388eb3005d0276772873d002e414c39a872106de0e0c1be87d90fae1f4c6438b21013a3d1c1228b1f02b2148c33b86811ba62a640e5864c82b3056458c424588c22d2a0acc759265a276c4ec89dd1abe31646e791f50f1645bc3738ad0813b1cd45908b1b162a2c647858b0e802f414c00b8159048a0c7c04e8ffd26ba039c35785750fb20d4a18fc7c904890c0e1f98434858b3be45ae42458ab600fc0ac8017048a414c39f872116f22c245ac92331bb2276462c9143167e4d7407386af24e505660ac873d048a00fc00b872116f248cc25b41d5961a2d0c5628adf15ee0ddc066896082b31f2401f873d0e6a005c122872102b22dcc5ba8b0715e236244e38c2f24724bfa0acc017048a414c0ac81ad007e16cc2c98b2f16f22dac7858b5882b305640ea4279948a4ad20eac017048a06b20acc73d0e6a005c12287410e42469401f81d5160a2db45b78159247a0fe411c41d5807e07545868b7b16ba2ccc57b86e51b120c7c4e641d5807e09e40ea824c84f31d645ad923f04f10a8e5bd8b5b247e2db496d827996623f9c8be8cae849b2c3457d8f0b160107563ac8b9313b2277462c8dcf1b1225fc8908ae482a742843cd401781da005c66a40dda07a0c0c72740bd82a6021200bc73501da091405e80dd098e1c4c0ea801684970b145564017802e092c01f81fb043a085c92c41d581ba1d048ba40dd817a1d04850824501ba0754126863704f1093627c801683ab02f43bc92d7002d037615183a681b7093400b40bd8e82091482980db245a0754042815301ba313472a80bc83ab132423b8cbe81b703b43a090a1048a036c04286fd09924d3c30a87db0ef6075451a89b90db50756122803f090a2de45848b3f1cb6376206dc74120a603b439e82450e7e1c840a990a10b7618ec01f8615096e036c05e810503aa49840c78c87076e2ddc11c8b78896f2ddc5798b79096e2c2217fcafd15ce2d0c27582fe896f0fe417fc3bd047103b63a090a101da006c7ec825e81db414c17f80ed0f9203bc0738eaa85ff1d0439f860d1d56097a126d1bb074d03b63a090a120a616ec30a87c901de48b47559053030602fc3a090a1102a091401f873f0e7a1cd439080ed0b1e3bd42a086810f92210c09b8ae325fe321c14b89db1a52357c95a4137826e2bda122c74120a60554126824504be469425b922d1d563f6406e8ff91f3d091601f8b7905fe19bc31d863720a605543a090a1093616fc39f858123661cf430a8245163d19be17f86150e7e1c842ad84b716b22cfc8a189c7185e00fc5bc880d07e64ee458e461da0ae160424d42458e421c4c1da83b307e6091225bc2ff20a605543a084b68ab71cf45bb44b7a34a16fc82b87131d920ed217fd05302aa0bfc7cf818d0b750bfe8298155189e1d0439e8bdf096e02147ce818b05fd093682981550e82187438985c10e821874388905302aa1cfc8798581007e241c24d855b20ae)))) (q (q (ReplayFast.packedGroup 6 0x2bec3818b050fc61f1c772858f0b262c04026848f145a2be4117824d18962c1a388c09d0d611bf62e486c487ab1f1c1ea46c58c2e352c82646c18b1e427433ac04f05350f5633a83d50d822c042c786c50d822c045648b0516060f542c78b0d0d062bec2479177132e24ec6e48aff175e521c2f493368d831b0457d46c5a13a2be2360cb0d0c3e2c14581868313f629ec370848f1b8a4fcc5868b050cea00445858b030dc21a0c77487650eae187c6e2848f0c9e0f544fd8a7b147e25cc4ed8de31e4e383c71d883317122b245d99177197a2a52355c8350bfa163c2b987fd1dfe1fe233acb051c362c2c1ea91bf15f10f5607787c715fa2c1457f8b03161a2bec31486830dc22f4489485cd0eb20f5458541ad960a193c32080110dfe2c2c8a387c715f6164c0d68ec315fa3a347004641960e182658287c7049b193c12646038f821b141b444818406120448645858ed632dc3018e17280e30ca2adc189173515162f99249109514466178e3a89f715242d485a70a06051403c84b281a330d406889f489d70cac063834489031efc3e18f4287ab004458341a59f221a8434f820307a9067e0cf81a524fd11be6c4901d26f911862c885751f6e0362214c49f0ac5109e34181a0884b04045f543bb8c3e0eea20ac61f0ce90ee636f8cfe874f1a0c27d434b8c3e2a2218fc03f0e610bfe372848085a71dbc5d04245807e364a0dfc01f084d0656196900482c31b7c98c40df8dbe1e72042c0df010905460a8808482af055c04240d581aa021206cc0d90109035e06b808482bb057404240b981720212052c0a50109007600e81608037006c0b041078036041a0c2cad10b9a2b3a091cdff1625027600b905302c61cfc39e87350e42027403f813702461f1c0c28b6d169e2d045bd92db0c52431c4ed8c711ddd0616381818500423c445908b190eb22c4c6ff86291b150616708809f032a06fc4218184813f2d0c04f8b3a837f065438181bf07e638440c2838703ae10d41db91b30fd6273447583f9171906fe0ca8245037e0b4a0cace1116de2d442e68194837f0bfc5598abd037e2ada17fc0cd1f5e2d24592875914220c941b98bdb0dca123c291920111f10b4e1698af6832b2bdc5998ac50626123c6fa412382461f1c0ca424b969e185c5ad41958ce21a3c7618b1b06961fa44e389d1185e25dc6b692f11ace2cca091c6710d1e1f1c761834b0fd2048c08a82fe82473b0c4e38c2f1ada27444bb89cd18e2251c3388e111a6a16142c3831f049610fc0918e0d032a11bc0e288b512390d2e76186711446299c57a8b4116b60d2c6ef431f9d8619c408483a70fd2271c617831f167a2d0c6a68b3a874f10945e28dde863f3b0c4e6902304950a8e74b8dde83d71b045a0413780fe156438180170e82414c39e8735026e00842c980e307161f1c2ba91d90fc63b0c42482a30b861c840a487e9138e30bc97f91cd07e63d2209bc07f0e06027400b874120a61cfc39e87350e4207ac3ee85ff0b1e096c2ba81f70f8e02fc0c48f9f052e072c09b855b0a9e06120f5c0170e6a1f1c0f58b57168a2d54593827316b907ae39a873d002e1f1c0e58ec30e4207542e48e4d139a271c4e88c71185e25dc32a81eb0c262f2a0f5c0170e6a1c848e6880903d62da46e48b2c83d71e243d041d596962d445a48f0b1649061654692f113b631c420c417b830a05ec7cf41c980422afa03fc07f0dfa1f1c39e8017013a1d04829873f0e6a1c840e487dd03aa07ac5b78af716a22b7c5a185cd064a0dc43f4900d17ad07ae0ea87dd03ae210c169807303d62d2459d8b0522de46cc4e68e6f128e0e245de8abc85a72ba47cb8e3315cd07ae0f58759063d07ae3ee880b13b627646af8c5905a60e9a0e4c07f0f8e1cf404e8735039207565bd8af516da2b7496d86aa83931f1c39e8735075601fc00b809d0e42012c0f581c9101a276c4ec89dd1abe31646e781d515d62d5456982d3864a3bda0eace4d16962d244908b248393005c761407f8dfa1f1c39e8017013a1d04829873f0e6a1c841f9807f05a607540258429236639043208f1307724a1422781eb039210543e98430839315143388721037a05ec0e4897b054a1c4400985210c2a092c3f48b7316da2cc47928b5a8497271c4e88c2f12ee195c6b641eb8f362dea0eac2d303d601fc1f986fd0f8e027400b90530e7a1cd4390884303ae105427584610496075220ac7410e7e1cd48d98e41086e3c4c190909305d64a1438f42d383d601fc1f986fd0f8e027400b874120a61cfc39e87350e420b4c8d986411c724d5a169c3f30fe20b4c21481d71cde4d5c3f08321011e150482086810c2a170c23081d519924bfa169c7f1076e3c840c2860908720dbc3f082d30ce2105423042d385a61a04288867a8c130eac1808321011e022c2a086090c9a41ba304d2b120ee329c839846083d71cd41d5804f00fe0fcc37e87c7013a005c3a090530e7e1cf4390802103a60e240f586090fe2135421a8301076e062484292b120ee41cc94147f1908610a6338804b20ee10a45804609871246cc3e78e6e83d71bf41c4905303a6013c03f83f30e7a005c3e3809d0e821cfc39a8f110c1219c47618e110fe246cc0f5843112520c84175897a8fe313ac9589283224a4bfa125d0bf259a092c5708aff096f1734019407f8dfa1f1c39e8017013a) (q (ReplayFast.packedGroup 6 0x30340fe86b30e0601cc5e1c7c7154d2ef61b98a6f0b2615d25dbc621150e2a7c038806f00da01540288053190231641de832706860d1c0fe8ba715360dc453987c90f8e2a845538651152636243818da4974f1f1c5538bb7038642742c98ba6976f1b045d3c37314dd288646c881894031bec87f475d817e28041a3462198b2368c2ac85cd1516097c54f44dd9e2229fa03dc69500f5110e2218e0489b7137426d87ee89af011c7ae8a2109b2135c3f74611907a314a1f6c06900ca184217fc03f07da2dd45c68b6704be17cc5bd87230bd22d748d282ab029209542e18a6b0b3e0cdc3e48b6f0d061b7c599853105fe1d743ad90650c4237bc46f83071a4241844d443ed84be1f241f64ba1a13a2c821f6c03f171a2d9c5b786830292469418c870516661b845cb83b115ee0fb4562804d06e603f4143822f1bee347a1d8c7050762013453a4b979f4605220aec15d07652e3600b803f171a384c11091a504be2de25c6c14916f12e0e3798cd496ff1bec66a4b3da4260e6a580cb011c25191e27c86470b712c2e73e87ed16f52c1e31d85ba960b0b340c4806a9603085c110806b017a4dca017ca8d005d2bee54688088c97416483586290c962d3a56fc6510e46486c3f449b983922cf425b8b4a933b331c8b748ed8f9202723a7c987011e404a21fc9df12ee276c63889471a6a31a4866843f178e1d3c7674839a0361a923a8c96b107227320a4cadf02922b145808b328deb46fc590414995be1bd40978af706e205244ce8b2087db1904590414996421bd42ac91bf16f60fb43e7814887db0fb437a812f15ee2b7c1b891bf25620e545bd8b5d16662dd429886f1064a164c29987c916de48ec03f823b091e1d4422b89b9094a367c5a847518aee1adc05f81fd145e0d1438c8e3511d91bd6590810916660fb4251cb5d09461f2457d44a39ca22d0c5998b5d16ea14c43a88b7b058a128c58186f5182e25c46b3825f1d852c0e5818b428ea31d448bf8b671dba2d42581cb9716dd2bee0088b7b0f062d0c5538a2714d62dbc0778b51209a24a44a849e7809606b2409c0e506a50fb65998adf07da013c5808afa87db1f245818b4315c22dd40088b7b107e2dbc0778b510b9a0fb457b881316ce1bfc299481396662b7c374881316850fb65708b75107e2d0c0088b7b01de2d442e689e716662b7c5b786e907da123c56292990dfe047c6b88d1496072ccc56f8595158a2c063e48b6f0dd20fb257fc0d90ae92b865998ae10f922dbc56f86f1009e0fb457dcac515f62c8257ec58f1e62096c7b64afb8b1e0a6a1f6caf90f7e1f0c1f64ae19ca22ccc5708ac515be1bc47c48af981fa123c11d8d0b202225643e08d7e95c3013c2ca829b164111ce22b868f16661f24078847316dd2b260e88dd68ef7115c3478b33054a198c3ab877b22122dba28cc7190e3a1464265496192c21e4225cc4b901dd2afe03484f30a692abe19288aa84bb097470a4a958c263b0c2614a8992863304704445988b2382250ac1c916962d5c50a802283432cb45b481a1169529ee30b81711a2d29867478b128343153c0d04a45a5b62db24a2c3bd128928fe3b48718945b3e34760461d8c3a056c5f049e187864064754435386a608944f0835085bb1e2c3c982b305ba397a270c0d300121382515c4b30b4d08ae9d7822b09821ce42f885bf13420572511c5c919c528465bd8b6716de047c5a8868313f717346fc4041906a01024f2d2f113b6357c1b49307163127063ae89c089d301ac8c9867709d215ca4d9c0b5004111460e8849a801f003c22849ad9a162ac24c9caef16922cec61c8abc93030dc41ba8aac92ff2adc0668b3492c3365c863462b907e163c3f140fb8a9e18ac07d85869253173406849218d9a0b9c364491180c6521a483c22f189523363208705025d22d62e98e6690ff464c542486d8eee1c2c3da485b8a76212e4179366909306543f8cd6117811f86319913c8fbb0c6c03547a19b6a20823cecd051752082c3534507994a1d8c283479b8dee33523c4c1ad16111cc63b18c288d2f1bec18e90ff0f6e21146cd46758b2215ea226c1d9108a31aa201c69720fd0f568c9857a81ef1acc7a88225043a096a051c0f70186159c051811a835b1f240d6424d8c6231b20d6caf915f6093457e80ef15fe15241ea8b0508062c1c00886ff161617340d68f11254a123c2c48951186a35a469a41ad87aa093458081ad0b321132304c1fd196111361ea8b01035a100c58388410dfe42743f187c706fa3cf2201c3d5089a2c040d68402889b0f542018f110b2a1c0c33a4403960a2bec247824d15fa03bc57f854907aa2abc0268d0b0806254438181bf070e0fc464082ed15c207f431a440395f62abc5648047091e1b9453d8a3f04760dd495291531a16113444c89551fd2100c515426b8b8a3eaa126caf90e622c141268ac904d62c1c373823b07aa1e2457d86090b1e1f1c61b8b0d1dea1d6457f88cf091e18a400c460984d62c1c3048b008e632c141268ac915c22be43988789849a0f542c981ad0cea2c02135c78915c20f5437f8b05049a2b2411d8afb025e1ba42478aaf254a0dd40239153119224941358f2309551e261ea86ff160a09345648af90c821cc6557841b15f519062c99146849b09341c38af8849b0934320884115f1190612686411602210c57c424d87aa) (ReplayFast.packedGroup 6 0x31641de8f2d011e1fbc15d872919523b441ce86270b51023e031803f169a153c193895d0d062d8c64083bd068602fc60681fd08a620c41ca85c30ee62cbc1cb808f08161dfc2bc865f20262894560804d14621c7c3ed86a908360bac1418ada872f018c1de803f169a153c193895d190230342298343017e1dcc597848f0a422dc437285c31e5a079c50f8a63106218844808db5150a2b042bc89f301fa106c22b8853072e213c29382af1679197e0ec859123b215dc5da8a248a4331646c487210a42018c58e456d94c6287c5c54423905a20847bb885b0a760c6c21191930cf914862908453105a00fc402806312b6240464083bd064e0cd43b58717096209bc3e583a90f4215b430a863d256e0c541b790130cc2199443683430ae60e14728897f132625742d386830b9a2ce22b6c76b105a0ea43d0866b1fbd1486229882d066a197c229882d0df21034205849b1b6a216c29d87750636108c33e867f23261adc2b69285089e148237cc3a908a618f46da87770d6e00fc34ad0130e2d197e3b58719145e182638090fe8a67145c80986b688a700fc0318c59077a3af43f643138b4a3cd40f190de85bf14c473c426f87e63ce49be40638f8e018a0e1c2bb23d201ea031c2d304de070c0318c59077a1f945b381491b122c2c3918b750e0a3682169c26f00c631641de87c716a227f45a142c58e0a3e8c3f1426f8f92070c031803f05fe0e54077826f0ae6373499f426f8386018c5b38c8118b209bc9728b7484df164c56282d30291070e0318c81038609bc3e482c485a70dcc60681fd07ce2c82162c03f01de164c56283bd013a384c0fe83731b1d09be1de806303861f1c62c8c350fca2d44585858f0b2a2d0c2e6831284bf2f5c11d826e811710dc1909093011e022c64941c380c6320462c83bd0fca0c9c3e381490e0614cc6c487ed0e42170c35981fd068e02fc590857510860b12031cc8118b20ef4193825f00c6163c229806305a6210c12f81c30b1e240462c833506de1f8c16f83f906e64df40e4828b14ba36242e187210e3a1c64a3f891120150b7e2c7884306de1f8c381804f05360472169c1c304be018c2c78c8118b20ef419a8b1b1b121fb439187210b862c5c7db82d300e61c0c3598297042e2bfa169c335181a07f435987032651070e12f80630b1e32041de8327107e070c1698b170dfe1f8c1b78c0d068607f405f860885a7018c12f87c903862c6464083bd064e1a0c4ae82d315960dc452642d38b1e0cd405a82970686153c05f8baf1625070e031825f0f92163c310890119020ef4193909d0d820474606834303fa02fc5d781c3149a18245a382df14ae388c1fc82d326f918262c786ff1e0a2fda16fcf2d19622d7a169cc810b1e4274360811d068602a40b381ff017e07f460e8c591296215c2e888d90fde1c847e582df05c60d946af89db10223c0c2c78baf20b1070e64083bd064e04741a18c0d183a18844808c59155628dc56b8ad11c460fe40608f2d26fa0abc0f18ed110a2174445c87ef0e5a083a08ec33513023f6a031c25f19020ef40e18063162a04745a981931b1e0dc456987050c821be20c9c1fd04120f9c569411d8386018c58a8a0f14a6097c4808c81077a1bfc3208b271572388c1fc80fd06e64df453e8c0d1a0e27cc0f188fb03fa227c49d83e71c122fe45698857008e229c0c9811c80c7070c03186090386018c1de8c81064e0d1c013868f18b21fb46c484df1cee1e0c310890105a5018e62c83bd0fda362426f8e7703861e0c3108901064e018c50982d38bce0fe47f6406398b236241de87ed09be39dc61581c304be1884670806314162c4c43d885f11ba225c16981fd04120f9c56842d38ab2240464083bd064e363c1a3837309c1018e62c8d89077a1fb42e187210386097c6408327072a268434a8347017e15e4031847d1b9a0b4c95d806700d2191c8c684f90a3e197c15486628d2b31646c483bd0fda170c67084df1cee30ac3108901064e00a4101869510f6217c46e88a9103204d42dd861507f2142c9be80b30ac119261b98e711bb1070e3108901190231641de8d890fda137c0e192e519c22d5c0e48a1b1856177443d885f11ba22a471183f906e64df460689f30ac33f2c149c077028d070e62c83bd0fda362426f872104be15643108c81064e1f241498b55141e2d4c5ab821103862c9c38186b303fa0d1c0ba827312c90a4e3e48c59077a20143f685c31b121c8412f8c81064e0e54615829303861c0c0ea875d0af211e423b8b010d6636743248560852731641de88050fda1774615862112022d7c5098b6124ae084481088a311aa0ef41ca92fb1c460fe44ed819b26fa357c8ae823f04820a4a12fc25f0f9218846408c59176e2e9c59a8b4716922c4c5de8bc5128a2ada5e2ca0b166a3c4437f8e1119d62d2a5dec7e50ce2368a5d3cbb7190231641de8335072a2ef45888b39178a1bfc6118b371e222ad41b98ba6978b20143f287ed255619c43818f11013d2ef662c83bd13f92ede62c83bd176e2cec4fe8b48976f0c9c3418e1112b918863108a7e974f182460646218c422a1c54f8095012e32045db8ba7181a07f41f38a7304122a4c37f864114de2f0c07e8d1103290f9e84e8705070e0c742c983e6976f2edc05f8a9b0c422a1c54f8c8118b20ef46c487ed0e421c8c2e18a93177a))) (q (q (ReplayFast.packedGroup 6 0x5240898ba0828f0f646fe41138f92067c2c9804d02922c841c38113063a312c41982fb1481044e590819f16662dbc2c9804d158a2d740a48255144e2a9c5ba85310dca46fc5bd811315ee0fc45b387230c0e0bfc0a38615096a41944a889550bb617744c28dcf05ba31ca0a3c5b909820222089cb6f158a2d745138aa7166607fc4b788e7124a044c0a38b20822707f4590848f158a0dcc1928b5d066a05241f38b75022614c437291bf094a2dec22b8343076e0ef4586820505fe15e47f8861c840b2d745a88e7d2111051e5998b6f158a0dcc0a48387064a2d745138aa7091e16640ff88e7124a0d141a083b70226210418e8833028e10ca089c0bf16ba2dd429886e5094a12b422b8113152a0bfc2bc41ff891e03f41b98b9f198238946858bf9096a3d3ca2e419f8b32042459084a31665051e17e8a40821f234c3a5930c811f018c0478b79015b018c0568b1c816716447d040ad821e067c05680290c42240462c83bd1b121fb415d84df028e0fe49be81e31ece31646c483bd0fda137c05682bb0052188443b806314c60c9c0e1826f016625720a3c063021e2dc44808c81077a1f941938335072a058c2ee816b131e2d641ce836f108a07641f989d6816702b462c8d8905760ef43f684df0c4200a443d88dd10be22a44808327103202cc0a38077033a114a0cfc10f00c62dc462c806303fe36241de87ed09be02b4014808f0c420c9c5608ebd16b2167c73b820503862574056802918b236241de87ed09be0aec310885f1152018c4808335072a388c05981470336067c3244205866a095402541ff815a043c0318621077a0c9c0ff826d158231640fe820916c6320467b837713e62fec1028da50fde17445a687351c2508161048b63040a298c327802903fa31644a5829312ca179c3f742939e5a3d845b5426d80c62b041b98063158232041de8327068603344f98bfb14c607fc149864f015a00a4310890118b2388c1fc937d03c60abc13687ef056221dc4b288bd10ae1694107868512b90ac662c83bd064e188403180ad052607fc6408ac117f627cc1a180cd167e240471183f926fa078c157826d0fde170c05f84cd0ba20ac445388d90ac10ac65318029117a215c107843d0d1e4652136cadb063a298c42281fd0e4243fc02682831b5a0644136872d0d662d8a136c02910be21dc0e188a910ae25742aa814683ff1b74056802900c618844808985077a0c9c5318ac1072e2d340ff8adb0e021bec5b18b2f16d6082c1018f2d0d06257486a8f351da228820ffc063015a0e5c5a686dd0c42320462c83bd064e08241bb8b6317f627cc37982b1165e2dac26d85d1008e1fbc26c84d303fe123431687630a1a249425441ff80c602b41cb8c81064e0ef41048b6318b22d34310837717f627cc15882050052298c0ff86f316d63cb442b88d9120220640a08851127a214c597804709b61b74327810f1fd632142b6937d05ae09b44688c1b09ad0e5e5c18b7f1b862d8a158ca63005208244a58b630de63cb45b54293908a14ec031808d015a00a4087862118b20ef46c487ed0e42137c15d8293169a174c2f38a9104121ee418e8ada85271c8474e8cd482eb076481c853b1d3e1eec7508f9d20f102b66408327077a0d1c013810f0c4231646c487ed09be05d4056868f0bce0c9c4808c591fda023c03183f916f102b66408327077a0d1c62c87ed02ea009c6c782930aba02b4158837301a50c4e5488718856331641de87ed1b12137c047862112020c9c44888971146217c67082b11fda2d9c1d083fd0b4a051a149cc81064e0ef41a38c590fda05d46c484df004e018c310895d052603045318b6320ea4f82149c32719020ef41a3806316c631641de87ed02ea362426f80270c4224041938ce1121a217c43d88a9112e237427088190b9a0a4a087c08f00c618844808c8118b20ef41938d890fda084426f83130ab20fec2e983971b1e0d1c0138bb310be21ec44b88dd09c2043c5318b79165e153c1328feb18290e5e1fd890118b20ef4031808f0f0608443f68d8909be18842e9802910f623741cb85a5117e0c9c19a839512ba01ec12a925887f70e5419a8c5900c6023c3c18d890e421c8c1de87ed0b860c4c2ac84df042218844808c81064e287c5a68b6324b21e6c359875d03fa3f041a3817510be21ec4b2889711ba193c27081090b390c4e62c862100c6287c0478783167e205c46a88a322722de418983bd0fda36244808c81064e016429083470aba031c149895d07f60e72290c02918b2362439183bd0fda137c108862112020c9c42f887b038622a445f88dd12ba083c1cb80b303c632b2149cc5922720ef43f68d8912020c9c2ae80c712ba051c0ce829287f70fec1fe8a8114710a4e9be924f05262a02189cc59077a018c82787ec84df31641de87ed0ba6362426f862112020c9c189826e88a73f2c9be4397877a0c9c1ce90df05c23f2a137c1c312b9023e0318b1d00c6148401f8b4d08a620c44808c59077a1f941938395011e153c3e58b6b12ba1a0c5b1837315820e5c1f9840b28f64df46da877d051609bc38f87210e7e1fbc2e18f16872f0dbc418833503b210e421a921705920fbc0c683971b6a1e8433e877d0a810e5e188837115b5023e03187cb16d63204606803f00c62d342a7832712ba079c2908b71143e298c310895b1202) (ReplayFast.packedGroup 6 0x26f45258ef5149e153c314858c819b02f4760409b854e0a7c0ab814d097e01aa04bc09b012e1cdc41d87fb0ed21cdc38b883b17da311204dc7371076303c0088b630ff230643528c450e0213946ea409780221cdc41d8b2f0ff6004441d8c53167e11a45b586830e6e303c579878307a22c246058327012e1524066809b063a22ac56d89831af9033600883d116121e0c6228c0b012e20ec6298b3f0a921cdc6078af3064e11a45b586830a7a43f4822409b80a200441e88b090f06311460580971076314c59f85490e6e303c5798327099a0edc5b586e108d21a0c50f8a63013649bc5bc87571c0e22ac3e289911306241439886c90d961a8c24481e104163b446548feb0739026e622883b0e6e1dac3d24099978e03fc5444097969600445a64063835a2e4c4ed89d91abe018c13c4095927212ca038c2870512091c8d0406f8d6a113c5fa406d8ce2092c5a08e3704b9015630b8e6c80a7177c7664051950603345458a9f04b603bc134948708ae3aac05f809900da01bc029807100a201545508095012e026c24784a7125e228407e811684d32a7c12d80cd151603bc19b806d00de014c038805100aa2a841348a73151e09bc984896f185e349c3ab8759153620cc53f40cd8132025c04d854f06ee02640848293154601b4037805300e2014402a825b15422a7c1348a730f8e2a9c31482ff0b1e2a1c541804d0b9a123c5e88cc3152603341f88a7685ff2a7c1348a7306460e2a04cc25b153e09a45398a6f05fe03bc545831f154e0e5c54780b51536026436e84dc872f2a7c12d8a6f05fe03bc5458a8705262a8c2e6806d00de014c038805100aa2a8404b86c515050c7e3e38a9e85ff2a7c5e182ff153e164c1348a73063e0e2e54d909d14fd0bfe54f859304d229cc1c58293154601b4037805300e2014402a825b15420cdc1cb87e3143a1c0c17f4397866e2a7c2c9826914e601b4037805300e2014402a825b154229fc84e884315362a3c7858a8285272a7c1498397153d0c7e036806f00a601c4028805504b60c7c550409980da01bc029807100a2015412d8aa10132026c6e8439780220c8c54d4377951e09bc261432380da01bc029807100a2015412d8aa1153e1f1c553831f84e62a0a17fc7af0ca22a6a16ec5fb0f1d02861e880a11e921fea0a8c15100d50b2e2c891d9058b038c7b642b1870a1122137c6170c3e0cda135c7011939087e0728e69043e4762134ca9f14fe1f1c553806d00de014c038805100aa096c550826f01de2a2c5438a8304d22a8c0088a9b04d640d4547426f84d22a8c1378a8f106a096c2c784b9151601b4037805300e2014402a8aa100222a6c3e38aa70eb21b9c04c809b12c109be1348aa304de0a4e545917f14fd09be541806d00de014c038805100aa096c55082691546004454d86e71b3e515a134c269153601b4037805300e2014402a825b15421b9c04b8a8304de2a3c78586fd066d09be036806f00a601c402880551542123c04c809501361f1c5538759207e25844d58a8b1bca03bca438457095109a6036806f00a601c4028805504b62a84541823b04de01b4037805300e2014402a825b15421ba404c809527de24bc4358cb103fa09a2137c06d00de014c038805100aa096c55087af0d061b8c11d8a8327de123c431892484db1cd451f425b8f922a7a102d0c7149d07fe16d8306833f4b9c583414986f640e208fc01316f1044e18b806a8083055430e4013822630b4020811f16f6004c0a4870319b22d0c5998113127e2b143e48ee516de03bc57b848f16a203346858bcf13e9047e0a4870310710106009811f16ce2d0c599811302921f247288b6f01de1b843418b51033e1c143e78b7503ca2dec0208643180648646ac87871b2907962e687232201067e5b38b330f922dbc370801301de39445cb8b43022605240cf80b51be228445ba419f8d062ccc370848f158a013407e8d0b2022259c4a841378d621acc23c82170442096c0354013822630b40098113033e04dc5ba858f166605243e48b970c262dbc3f1848f0dca1c0c5b3868303fe2bdc1928d59122a1d5c49d87170e32342c6e68ac50ae6464c16182bf03c907fe3e48b6f16ce1a0c0cf8b7516661b9424780130c26044c09b858f029221cc5bd872303fe11cc1968573161a165c8c9419f8226163c0a4883f058904de3e48b33002604dc34783230c26067c57b8b6f026e1a0c247868f0e42044c0a481ff065a2c340208597205a1d54278947e83ff22ac48a898312761a8468581fd1cd22b120cfc13716de1a0c2478721022605240cf83251af6245422b893b28fe342c8c98f9d158a0b2c0f2d3d31641067e6168112826f23b45b340138226004c5b380ed0292044c2f48e13042e08847ec40138226521c2f4858f0d1e373440a933f09f2004c3bd872121ee0c7a089c7c903fe067c5ba811316ba05245b781e516ce1c0c09b86b30d622ccc10b822108ae11dc23c86e500d6372c7e78c5d0aea25d45c68e19040907960ff86f5033e2dd45b786df0d0607fc2ac8b5d144e29ac5bd872304da2d4473e86130c0e3b0c3a887971f8e37e4220846d03ca2e6448b426d833e2dd45bd872316de1b7c34181ff02262d7417f857308ae1a7c4c58c1b1b962cca09dc2b305ba0c1c46f8cf31bde12cc09d861b0b5507fe3e48b5d033e2dd45818b32833f)) (q (ReplayFast.packedGroup 6 0xc7c01880ed1dea3edc23c8cb1026e03dc0a940318f9203bc2c78031016a1c143158381147900c63e480ef0b1e521c01885b3036e2962018c7c901de521c18f858f147a37347a384f9152239d200bc0310f9203bc00b8e13009646944d08cdf0c8e1304035806301ce087406680bd1a5a4dca031c7c901de00c400b804b234a337c32384c11342384c191806b0f8e089c4f393bb02aa3b246d4404b8062005c70987c704420894160821b059a2eac0ae89e680631f2407787c705ce0cdc3b6849d00c601a439d853f0242191c554871d25a606b4666942305860afc0a3804f009600c41aa9071146a02120a3c7050f7a1f4c140412185ce0cdc5488757028e1f1c00987c90e2a04840ad83b507660fcc0dc83b70b76170c88e8b6d247e2d9459888091aba246a090c3370e2a373426482e70eda018c034853f0e761dbc3ab81470f9203bc3e38013035a2e4c4ec8c59024215cc2bb85c303f6012c1c5841283f71f240778085043207ec1288381076104863e387d10faa1f643de8319058e0b241a7804a80c70b9c19b8a910eae051c3e480ef0f8e004c8d284f90982373438a837700d604849ae80e3244218540d680631bb22b9457782f113b50cde17387c901de0d2c1cb91a50742191c2dc8717197e0cdc54c43a185ce0e5c90f87c901de46943e38013069606b41fc81471b3637341bb8c9526ba038c3e887d5009622cc3d9838b0c2a1c8458f929b04710e5e39d8a310e32366c15f87b90f9e1eda1a5c7c901de11c41868a49243e05542df861d03120dda178cd5b18e212d448d8aba85cf014400181470f921f1c47b8013203e187c07783a1072e164c04080fd25c20f641788bc107f20d2c4ed89d913ba277c91a848f0916357c62c8dcf12ee14c450b8b6d16be45747f281c10f520b9c82843d98f9203bc3e383d900d213048c691c9048a191c6ce851b09e22fcc2bc8b8f01710f663e387c927721014203849b28c6131c75843a18f8e004c30f87c901de170c2f883a1178206b49de92f08743276c4ef8c7112ee359c5b484b503910e5e0a387c901de1f1c2b980f11b9a3ac20a3c7c901de00442f981470fa243146e682450b7e1d140fb438b906642741c3831d0ede29021bbcdcd0af10cde00f90c886472c0411082171a5a16dc0358fcf1d81054e5178152833f1ac423c847702a71f2428c8719063e2a440cf892b02a506de3e481b715210bfe52c830d232651fa17bc6ff057b234c7a84293903e1ac43a491ca84bf123c66141cf8a3e1932065c83f0dfe0e340db87c7039e144c32680ca839f19cc0c38abf22c601aa065c83f0dfe0e340db87e30022144c33f849b0f320bdc35886b3039e0fb40658952839f07f43e385c3161e0dbc3ab9193059a27ac71f90bf035a073c56e8b6d26d21ba412f41cf86de402457141b78b2a013c14d883f00221f1c3ab808d039e0af414987d7036e19fc33d8799063e0bfc65886b1145e150a18fc5e901dd0bfe3e38013162e2c3c3ab8b1912362f944ee8afa85d71a0c5718de9159506de3e68595009e0a6c0e780130c2a18ec0dc81b7036604ac61e8c871022276c6ad8b0f05d601fc66e42eb9632246c58b4293839e20fc2ca813105261f8a15ec1cf107e16541c1929902620a4e3cf81b70cfd0a1e2a7862917a909e60d98f5284df0cb45844269a5ee2dba115c82f1fbd08161e590ca83c30bac6a7419b879627e208bc3e1232e469a074c00305d2378c4774075803e462a01dc39b074605a40cd4037817e31f201ac72109621c6a003ce0906ba3502002c7571725000e53180030f92296a001ca6300061f1c535400394c600ec08b8a4f0a9e00dc314858d18e2276c4a8895b18b201d400380050006278c01a8a531a9a297c0088a670b92169c2d480e91c9a1fb4397872d02d214aa074c117149e153c01b803b0c52163463889db006a294c6a68a5f0022299c4a8895b18b2278c12540358076045c527854f006e18a42c68c7113b6081408b803501d21aec3ab875914be00e452b86e1148d00e641f809d1a121ecc29d8694806b045c527854f01d21aec01c8035006e278c01d8a630456299c0f0858d12a2255462c895b18ba2f9464886cf14ae1d5c04e86b108ae1f1c535875914be092c529883f0f66148c2548a46849701442e48e4d0fda169c2d482bd09a605a42f3422b94c608ac0088a5f022e293c2a78037007620d44118a6b1d8602de05b8d528457045c527854f01d200e401b803b0d4a295c3419010822f298c01f8a6b01d21aec01c8035007603bc08b948708ae08ac52f875904961b3c4cb8c1b0956291a12dc0ef0b1e20d425c424b8dca291a115c22b1e22290a115c0ef0c560dbc75580bf007200d401b803b1466425c08d87c3129e226208bc6bb01de00fc53580e914a6187c08b895918e223f44ed8d4d14be092c5198c8b07e600fc5358039006e00ec736915d147608ac0d6424b8b26451c5214117807e29ac529861f006e00ec2c540e98d7600e401b803b0dba298c08b8a570d0632444c88997130a24ec4de8a4b0496293c01f80e914d6521c529861f0b15092e531803b00721b7408b8a571922265c49d80370a9e16340f0c6290f8e004a08bca630dba00e401d86ff14be045c5298efd124a301466086cd0f7e3bea08bca630dfe297c38186dd007200dc01d87c715c21d6436789971276) (ReplayFast.packedGroup 6 0x41ac3368aef157a153c07e83731632427418d8ad704122cac0238bd508b23ef40d681bd017e375c2bb8a9114b10a5e0af87c70b1e004c3e48297213a0bac314854f035e0474572946f155a2b1c2479250823b0c9408e830f15662aec5558361891e1a0c44d430f864a03f418786830f8a257447e895106d212d411d8acc861f2b5420d8b28852f2f9c14b80512326170c3e3801305d62b8c55886290a9e0c9488b88b707e6321c4af8d831ec901463e4815f0b1e15d405f830f016a1b0458c8b17035e0144587430f8f92163c2ba80bf05d6153c7f8830f16322b8c58b829715620c9434180fd06c21f12187c58f0aea3fc43e487c70026005c0af8573017e0bac2a7883f061e42742418aef13ee51bc5768aad158e03f41ba823b0dc6124447e836906d60cbc198840107fe13be1d890108923266497987c48907153c3e380130f9204742418abd01fa0d844ac8e0889070474192848301fa2aac55d82090d061ffa241c32506c225643e2858d0d06123c5944361864a1f1c00988f111fa0d0c1b38f0f076e0fcc1d781ac85d7057c2c780170f922d1c5a48b1315d21b0484e811d14da2b4411d82ea861f1854314867b0cee2c4c0ec81d70a7a301a0afc7c700261f240af830f06c24b82212d1930fbe01aa1b0c58f19ea20d42fe87f90ab61ff2187c7c9061e1c0c09bc09d026d0c3e3e483ab02be1f1c00b858f00260c3c58c81cf0d5e00820e7c7c907561f1c00b8013039e0d4a187c15f0b1e1f5c7ab830e85ab08ec16a430f8fae1f4c1b787c907561f1c00b801315c60e34192802116321d6457d89db11d6356c60e8491151a2c3c56589e5091e34cc212415f802e1f1c00987c902be0df41c38389061e0d845a4866d157a0bc496680fd0eae06b460a84ef15f90d863e487c70026005c1a983610eb23e5c0e4841b16590f665988ac308362bd21b0c7c90f8e004c00b835304760eac16a81a086a72b4456b8ad904e62b32187c15f070e1aac3e380130f920c3c56b8ad515b2194456e430f82be1aac1be87c700261f24407858f06de0e2404080fd064a005c1878a1716d22db45af8b490e461bb4104854f14f23afc3438685078a0f0c1a989511c110d4e104898518b2320482a8345019a030410d430f864a005c3e3801304760da447a8d5f1776276c5a38d5316c10bc65a48abd01fa00520afc15f04aa163c42187e30f921c240af82550f8e005c421858f00261f24027829b05e22d248358abd119e03f47048bd5002a31c40d6875713b61af457e42f184aa1f8c36e80170f8e004c3e481cf8476073c16ac8cf0c5246b45a58ab71a161d646b741cf84aa1f1c00987c903421d6450d81c9165a3e3c91a80fd06ea011c1ec83531132120a0d0c23b1012276c6388d5b0d961efc20c415f8b1e005c3e380130f92057c56c8ad115ae05bc6a989db18e2013c56684b505362aaa0afc58f10861f8c36e87c7002e1aac00987c90e060b5432581a116d22d7c5a4872305e21d5c0af88091b16073c4ee85c31b9e19dc291905085e31f243e3854f0026005c32580f128fe170c8c98797096228c20d0c7c700261f242c788430d561f8c381901f091e1b7400b82f10eb2495c5a581c90d06153c07e8c1503420d8434e42f18f8e004c3e4858f10861aac3f18703203e123c00b86dd05aa20244ed89d911d631c46ad82f118b232d4367821f0042076414d87bf28de09ec2c68211087603fc1af83b700623aa216acb6d1b4e29149b48ddb05a90bae5dd830e827703f41ba836a80a3123c17540038006014409d452980a215b20e1c0510385148602885e68a3f0144773443f800610fa28dc0512445143e001805112511436028879c89fb000c0288a7a89f3000c02889c0834b014400181a489e3000c46d40d18006014406844e180a22ea20b9c05102e5137e0018cf089bb000c0288d7489af000c0288d628667000c0288332884b014400184248987000c028905c8973014428744ad80a24c121dcc051077112ae0288816846b014411a44a980063462251c003182112760288e5e891b01448fe447380a233aa238c05100062e8a229c051000650aa227c05100064dea224c0510006484a21ec00300a23b42209c00320e904e6028800302710fee02880031c050f1e02883c687e3000c02889a287db000c028917a87cf000c79a43d980a2000c82f420180a2000c10043b5800613f21d8c05119cd0e8600180511e350e5e0288c668383000c02881c086ef000c7c8434b80a2000c783433780a22592191c00300a23f1218fc00317a50c66001852885cf000c76542c980062172006c00300190afe001885884b7000c42942518006014476d421b8006215a0fdc00310a1057600180511711054e00180511105051e02880031bdd0486001805110c103de001805110f101f6001805100f903be028885e81db014443d405d80a20172066c05110ed01ce0288bb280c70144682404b80063b3a018c003109d005e3e480ef002e521c18f80310096018c6e6824480c7012c00b80310f920c7c40a80ef0b1e521c12d87c709e21d5416880630f021c3c17e93ad267d018e00b80310f92096c02580ef01e2521a025c01700621f2418f881501de163ca438eab0f8e004c0768ef508f204dc70980f7009e28bc58287190f0243a40d690bf00e64b3414d8ae280631f24077858f290e))))) (q (q (q (ReplayFast.packedGroup 6 0x47424786ff007200620acc0171c221f1c009803300fe2c92098c131002504ee12a8e1102dd04c612a83ab03423e3a08ac0b504aa057a05ac0810042005c02887c7002602d474a8b4115ce2b3c08a81ad05a63b6205ac0c30102008400b80511c221f1c00987c9016a2d3c5688ae9070e2c942478131037e1c0c788804d156e0bb468581fd12a2320431a413195d22d1c1168651137102d606180810f8e008400987c9016a2bd45728ac70c521734247917917a209743ea8aed08ae1c4205ac0210f8e004c3e4813116622b342e6803315663c4405a8703203d04c63e380130c520c940618081002e00840288e110f92123c7008f7523a6068c4a8868b190204c45b28add013a1c0c3598f1103fa07aa098cc3518d2256c31485cd011e27d48968099019e003415f8939115213ea061c0810f8e005c010805100261f245a48b3b16da05645778033157a3c440618ad7016a1c0c59589b922b62d7a061c2551692004c59d815900662af40ec83890b2a030c4a18cc11c1203cc0278130818709541c48b6d16762d244fa80bf009e4212040c021002e014470887c700261f240db8081009e048c133841912a230d40618b4916da2b5c55e89f517aa02fc0d683cb103d030e0288081009e048c0db80171c22099c3e4841912a230d4634895911fa256c09d8ccf030a1ba411d8b2516622acc2e689f50b4e03f41ba856301860da422084d1065e128a0c2c05100421f2404081af0dba013c09181b7002e3844133841912a230d41138ad115ba06144fa8563017e115c149413b80a202040278123036e005c70882670f9210644a88c35044e04ec5668add030a2f442b18d6915a904ee3e380510102013c09181b7002e384413387c90832254461a8c6912b223f4113801302762adc5598ac30b9a0dac6b48562827708ec07e837502760da420083ff0f820cbc19884ee84cf1f1c0288081009e048c00b8e1100261f24835816f8c5205bc592825380fe2ada113c7c70102013c091801700261f241d58353044e0b5483541a18eb20682113c7c90f8e004c00b808100a2008402781231086384420c8c7113b60df440692ff07e626bc1e592d923b610ca102cb4916da05640fa4123824600820fac95f139a276c2d485a71bb212e2040c1b70f8e014400b8e1100261f24772808120d62cac5b6815916be11a469a8943128e33044e6841915be26ca040cee5036e1f1c028802106fa005c70880130f92020484e901f0c96123c700895118e2261461a89db03ea06b44d783cb03fa089c23a41f587f2103c408868324ad020677281b70f8e0144010837d002e384400987c90faa165402681f5203e192c040841901fa25444ac8c71130a30d447e89db040a0a140fe8475044e0f2c0d683f9071e45743618810844f3b9400b85ed061202fc4fa8b46840b00841be884300a21f1c00987c9045e440c8ae8253040a06b20fac37d10860c74625828903ea4bac12993e505f621d20dbc7c700a2008400b8e1100261f2459d8e951646123c0af8ee5022a2ce40d68683081d057e3e480511676008400b8e11009e043c091c595053500be0fd806280431f2458c802f15962c3c02880171c22008409140398eae00e2091c07f1561043e5678ab5164601fe3748af8805f008400b80510f8e004c12a807f005d032e5b0801116c900be708802f13fe2c4c5878b11162e25444aa8629091e11a434186e1084e261461a8c5d17a23dd434f86a3047e40cc2e782bb095901fe010801700a21f1c0098ee516262ac45888ae30c5200cc60985c31fea048a010c07f016a00843e38cbb002e032a03fc59500a2005c3e380130f9201fc1c1810f107e1f8c58c86ff0022005c3e38013151a2c3c588812317a22c5a09bc14700c5043e01083ab16321d647088b1315962c3c314823b091e006203fc0170f8e1f2403f80211632032e0098b1304e62c3a03fc01700a238443e4807f16322b8c58b8acb161e0c941b0407f99621f2404e86ff107e0144358807f058e14d4113853d003e11ea03fc83f0dfe06dc3da4051802e1f242c7815f107e014437f826700fe04dc05a810f05961ac4359892b08ee0b1c06c87b5019615d209bc07f04ce057c02886ff107e163c3e481370719067e1ec8adc80ff057c2c7909d04ce057c02886ff0f9201fc6588a2f033d099e028815f0b1e3d1c17b40518f92099c58c87c902be0144187826715ae20fc4bc8abd06ea03f400b8b490f8e004c1c0881f165602fc023829185223822133c15f00a20c3c41f8979002e163c3e482eb186e0df436e82ff04760e0440f834f03fa4e841ee8b291566233c3418375085a099c180843308760fcc0d58c47219e0ecc0d6442d91962324a2c8b9f035a2eb409d43dd82be014418782eb05fe163c61b86dd107e25e41b543818b1e3d1c0af883f002e1f1c8e583dd05ba13a421281d1085a35e4326436b84761f1c00b80130f92233c57c8ab7157618a421342ff82be01442c7830f05d630dc36e883f12f23d1c3e380170f9205bc56a8acd119e1a0c2478ddd081e1d5c17f81ac861f1c141c0862a85d72b2c58b87c902be20fc0288979002e2c3c34188cf091e45dc4cb893b135901460af858f0f92014405a86c1162e2c3c58c8ae3091e2b2c14bc68317765242028c0510bfe17ec8c9815f0f8e005c41f858f00261f2414b8b5f1692) (q (ReplayFast.packedGroup 6 0x27606180b900660044040854f064a1f1c00b800f00421f242e185c90aea15cc55c80e308ae032c5a9809d1f6e11e428c80d901a30a7403540cb8d1e1a0c47b88ab213a064c4c18fe115a5030e05c801101020c943e3801700423b0c00980fd06e6153c2c3801512a225644ae88fd0d860da2012c3250a9e0dcc07e810900460244012801512a21a0c3ac8c5912b6092a05cc0110102153c3e3801700423b0c00987c916aa172461181ad017222746a140b98f8e004c01087c916aa020450b80330ab2004400b8ec3165602562e4809512a231c462c897313b61fb451184de812b0c942e480910a9e2f244458d0d109a02544ec89df18b225dc73b8a231e523dea04ac0ff064a322c17480b506ba054c47588950436079c7548345078a034a019c0110102153c19287c7002e003c0108ec300261f243388095142e2d5459d8b2b012200cc04c84f10bb22f6469a912d009611146458e1f05d202d44758c71111634340a98aa106ba086c1e181e7068102d64b980e8812b3b0c00980950a9e3e4c05a8b3726222c8c63886fd198a276c6f1819907fe0c7a05ac54f013e283c1e08b2712a236ec068409f8132153c7c98325034602442788c5f0d161a0c025821b1c3e0ba40a940958a9e004c08480330b32043c84e809e8123153c889895d116e10044a8897113b2008c074408180221f1c00b800f00423b0c00987c9168a2d3c0408e110ce22cd46a484f11a6a115c5a48b2503aa2f446848b468103005c3e48b4900422d1400887c71d862c940ea848f01022d1c37f8641156e013420d8e6d120e2b42040c0170f922d24592848f00422d143e381d500223b0c00986830dc23dd477487571066233c5688593052d00463e3801700423b0c00987c900222ba40488081177e0bdc5a38b490d062d1459288cd091e1b8455b8eb71dd225543ab8be5106645dc5684081801e005c0088b4f0f922d240108b450f8e3b0c0098e11166a02044a88c71186a31641f64091802e1f240108b450f8e0752008c00f00421f1c00987c90a9e004404880b5148a02540618f4b0046072405c87590b262af2061c0210f8e005c76180130f922544638895b13b64bfc6b683cb236902560088091001e1f1c3e480b5148a00842a780171d86004c33880951a8625446388c35191e07d204ac7c90f8e008400780110122005c33880b5148a153c761801303921d6450b8b55040a2cec2788c710aca396405f8095103e0f2c1dd40b58042003c3e3854f002e3b0c00987c91012276c63880b5258102e600787c706fa004c3e480b912922af477281ce817344149a680e5121624da05ac7c7002e003c009802101223b0c40489db18e227642a780151a8622041a481c9016a025481580e50b2635449a8409592b6316433887e90fda16a42d3872b0e5205a4223850100ba025205ac7c7002e008476187c9083102869d0871881231f1c00b80211d86004c3e4809116aa2c9c05a880913b631c405040b590820df43e3801700423b0c00987c90eae02d463889db1f0e20341e5830d0d7a0fcc40f83af086a060c30680b9097e39d205acb2716aa028625a83c115720e2c097409190820df42a787c7002e003c0108ec300261f240488b6d0b9202d4050897113b2195c6458269037a38f2050c7570f92003c0508b6c816b285c3c182f11012042446689d901a22cea048c7830a9e1f1c00b800f00423b0c00980911012276c4ec8c7119f6008c5988a03156623342878b22812321041be854f0f8e005c00780211d86004c3ab809116621724050897113b22f0464581ad07e60f2c10940a18b921f1c00b80211d8631644ad8d36812321041be854f0f8e005c0108ec3002633ec662895107e60fe44ad81ad172a04d474885af096239d2008c54f0f8e005c00780211d86004c3e48af515d62bbc2e4801115ca33ec662895118e20fe44ad89db035a169c6938fa909621d5c1e78e74802300843e387c915de2bac0098af11e162b92007c7c7002e008476180130f92004400787c3064a0cb40d680910cda3e5c40489db18e233ec57240818cde2d22007c011001e1f1c00b80211d86004c3e492f113b641b46388dbf163101466388d5f0d161a240fd80ff007336cc2c6400f802e003c8df8e10801f020441b80110042005c3e380130f9201443ab91bf1de2003c24a83d101223f74799840519d23e5c1908187142a10ec3ac838911c5003e01087c7002e3b0c00981ad0a16005c0108837010201448df800f0f8e3b0c00987c901421d6459d803904d1028600887e516d21a0c0654039802e00843e38ec313b600e46388a18801f3394381800e810320dc3e3801307e60fe405081ac80a31f1c00b80211d86004c8a6881113b631c40288a19007101463e48051237e398c59d4051906e1f1c00b80211d861f2498880810c0a386462287530ff500e600881c9106e00e40288081a3ee1fe2028c559106e005c01088ed104e27244e24039906e00443e3801700423b0c00987c91de2170c01c837d181e3de45cd4039a8de00e45aa897d169100e64ed8c710d06380421f8b528043008481a801700a238443e380130102030c05a8255022a013c091819f023a04c437480390b9a094a098cb25096e2aca08ecae500fe2ab201cc7c90f8e005c04080c3016a095402781230026014408a813b026208ec70881591566) (ReplayFast.packedGroup 6 0xc74135429781361c5a0a8c84510424ec43d0409b854a0a7c04d849b097613140a84113907a31146c0843303ae044a149c405199504de39481368513211429d853d0936472c7e1840b062a4a2a13fc72d00e509a605f8a68838f05940e3409d98c60272133c1d90b220b748e58aa484bb40f40a384aa84a71a84122c33b0fd508de18e9038846b03fc1d8422d93da054a113cd1d065e0d9210acd1d0485084e0078b4c840b25cc4e689db1bc619543f487ed05ce13641e340358f8a245445b890512ae27341cd85a70fde0a2c01a4201914a02a20d5c53b0a7a21149f291cb18a206ac0eb860f04fd07e65608b09167e2d345798373187107ae205840d0936107c7ce884a83cf1f1c5b541d58636375a0e7c3251841072e03e88e483930e1475141bf863a4f4a0dbc4310f5a10d20d7c99d1a81029e053836683470dc419281a30d063dd4104895d111e1f1445590450926232c4a8899117ba23c44a1846b109a13ac2ec8200815302a40b3814482370d9c687811a835b2f5411a41a992a231c461a89db1a6a1594231833282af055c1d741a18ec208dc09f419f89fe051c9d941938fe23c3a0c5c6ed12aa31c46e7897309fa1c9c8124187863e196a0c2c2f303f1060e2348c411f0105de71587ec805f031c067802e82df0d7c6484159881a206a092cc53024a05643f9873d17361d0c0738ba50af211f400f8089059d056609283e1237218448df8c5b196620040ac8b7882c30dec506415996b2170c0b78b7080830f848dc861118a646fc62d804102b248bc70c829f23820f5c210852518f90566629873d17361d0c75c80e70112108450293a121f504968dc91bf02b2184462d8177024a0f440208b5916e22cbc5b58b4d0eb218644048f2513ba170c6e791bd245d01062f98041234d049662d91bf18a618448dc8159024a05dc0b0804d0fca287c5ac8b71165e2dac5a686190a621d6479288090b86172c2e389dd1b9e348c15b87910e4203b4180880113360f8c21587330d1e1c1c030925882c305dc8df81590c22316c2f981831fa2469c40081630e42287c5ac8b71165e2bcc5b58b6316121d643418d231356269c6f58d5b185e058449687311016119c1a5418398a61fd402f8c4518b6060a092d1b9237e316c0928b79237e061459791bf04e633545a64185a37e2daa0c1c4c1048905de8dc91bf16f105668df8c5b0dba05644dd416f965e2d347d58b6a82bf0f841f4880082b346e430891bf0e7a3e2c358847908ee31142a285191fa20b0470c400d801a247209dc1db0f4103763b080dc8263495429d853d1592126a097c75f02b9048e0249198823b418c8584115a31e202a087c3ff2075022e41487fd0b861fec3908c5318323a0c5b181630302022c57987cb16fa043c20483ae821f2dac341803f169a2cfc2a480211306250c5e38452811720a43fe8e830316060462a826f030e30645b1903518a62cfc3fd874509e6287c3e58351252e2dac1b7808b002e1a0c1f983fa81d32b6c560807f165d032e4ad89508187311481340b9988a48c2048c0910965027e0728e190fea0dfc8ff409d810a15d204ac53110ce348a048c93302b90206044837908f235da036c0e728ee01aa02acc1f0ff61814622405181c6063a01cc21514e100ce8798580805b05dc19b402580962032010c26f1155005e5ac931b0c2e00fc5a640138b5e16ac1f385cb019900467448ada801f003c0088b1f0022008458a8025021200843e3800f0022005c76180130f9227fc5898b1914c2153c0168b11013e07d4638904d161d00b600b8011162627fc012810900421f1c76180130ab200b45718095161d00b60d4802580421f1c008800f163e005c76180130f9200cc589802d162a172458c802515c500ce0088ab0805b0cd401087c70022005c00980fd16262c546868c7113b61052008c7c7002e003c0108ec300261f240088335010200b45b68b5b006600e45619369009a067c02a822f1896072a01ccb5b0b2619c45a08b3126d23c9412e806d1ad22dca019c021001e00b404080110f8e005c3e48b3116b62db42a783351d86123c8268f7518e22d944ed8033033e4274151403396b63bac151402d810200443e3801700423b0c0098033018600b42ac859315662ae44f78094805b1f1c00b80b90102153c0098f9300220c940108ec3034602740168349020203fc01c82e902a6086c3458d390122123c593403993b6276445b8c5912b63cb434587e90fda169c10d83c50786134c066402d80221f1c00b80211d8602e4040854f013a00cc3e4805106e200b4569838b1ada276c5938c71091e1632016c54f064a1f1c0098c23035a00e44ae8915116e27644ab89cd005900e62a787c7002e00847618013007225444ec8d650b1900e62a787c7002e0084761801318b2256c3f685a9076e04d47d483af13b60fcc6af8c710071014600887c7002e008476180b9064a004c040854f013a0cd40658c23035a03a462c8c8112b6257473b8e4d0fda288c98585a90b4e134c1db8063026a3ea41d789db07e60142074c8f512a227641b4858d0d8e349a065c0110f8e008405c83250102153c04e800f0f92032c347868311ee257484e88f5233a0da2065c021141e1f1c00b8ec3064a004c2a78b27091e16344a88c7118b232044ad895d13b61fa43f689e10b4e354c26983c50a41))) (q (q (ReplayFast.packedGroup 6 0x136613e837304be003c09d84d9107a137e1f281c889b31c84197836f0276019c13e837304be076408f84d109af019413e837304be132c16581af0505134e1e081550f1113461f983f9086246cc3c442318c9e005c406823913b20edc19e83bd18b208c43c487e9050605542e18050899712d421e44c99ed20d1a16dc6250c46201c3c882b705b6072c0ff44c782aa0142061c845188a0f941e88c9b0c0214f494891ef173a030a261d035027513061f58716897b20f470b86808977055410944b98dce0d8225ac3fb081601aa135c84504d512b614984348957056c2078426894714ec206867c892b056c1d74491869210d2241ccfd093511f63808845063a074464e8dd688eb0dcc12f446b8c2a109a065c30f06a60ccc065904c88d30fe43c44151863a054436a402586a60d2c00b802488c711dc35844538dee3a4a00ec41b0039113e30c8204803b1044035401b803a006c06b44478ff61fe42088c44888b0f1c95f8212887f17342a48d448313152482d89fc825b0e1421d8189025910f620683eb078d000e001879286171f0426b41a98c5206a20b9c54702e507fe0ff830a80030ca400044038f82100a14bd115052d015641480548867019428e442d8b3e182a00dc59f003500762cf801c8857167c26542138b7e084a213c5bb042502f605e8212884717c4109441f8bea084a20dc5f9042510662da8212829f053c109415582aa084a0adc15b0425105e2f98212882b12f410944118bee084a207c63b0425103631b8212881717bc10943fb8bd6084a1f6c5e904250fae2638212835b132410940298982084a001c029000506a62a781a882e7187c0d64001800205ca0d0c3ff03410fa63778d3c834b43440d243dd8b9a140a11ac101046905d6422817481471534051430580ce0c12163c70110d102e637282c6805f01a405c4027804e00ba015c02b09850f6e01484ac838700a40e142ef9f3a0bba1ecc4e318c90aee2c88f3680f70aec03d43d78e822ec21e3c5b904250f062de82128777170410940ad8bae34c2008cdd9015a2762007c00f0021005e00780168117003c0454021801e0082074c00f01d109be007826e8757003c29440b3801e02ca1d4c00f1b8d0d36007834c8723003c4dd438f801e105a088c00f02210e3600788e88717003c4db4389801e4be21c3c00f10c90e0e0078e208703003c935437f801e49fa1bec00f24b10dc6007922e86d7003c6764361801e2b6a1a9c00f16b10d2e0078a1e8693003c1c84331801e2dc217fc00f108d0bc60078b2e8533003c2ce4289801e166a141c00f167d09f60078af284bf003c560424f801e1f32115c00f0e1907ae0078b6a83cf003c383418d801e2d8a0bec00f16f9054614183850099026e2a78fc6807f003c04d818d03ce1dac01f8213163a2ddc5b187cb16d6153c34181eb0e423a14115817d02a22bcc56d86e314f108ae0078ebd04de3f1a0f5c1eb001e026c0c68b63163a1f2c5b58683007e084c2a781e7002e1dac5bb8ebd02fa2bcc38b8325096224544ab85a683d7003c04d818d16c61f2c5b58683007e084c2a7876b03ce09bc48a89571fe60cca0c6c76b104a1cdc695818d0f4a31120c6c825196e07ac178876b031a51b41f541eb8e6e20943b587fb0f4a3fba0bec76b061a102475d809b18aa0b3c14b817d1d09079e007812b163904ee0078b1c8257003c0f5812b0f96079c7bb853b0ed620b440e809b0e161ecc53287211d0a3e142e19193001e2cbc09d8b3e83d7003c0958f770a7620b440e831d10b63a1439d81d71f0a19fc0f59193037e166a095c09b105a1dac3e5803f04260ea43d086150cd60c5421b812b1cea079c1ef81f9801e2cbc579907b16c504ee8808b62825720b43b587a1075219ac1158315086e18f409d809b206a1f2c01f901303f23a1439c87131f3a0f7c85e84cb26d615e400f812b049d07e600783150c7e20b401f92b70f6a199c14486610e1615cc095c385001e07e45bb409b8ed600fc39a83310e2e0d24416812b0c12026c1d487a10a2e18fc95b90130512294204dc76b069204ac04d87350e2e437440e8423250904ae1a4882d0ed61cd438b8331007e482c29d9013025625a424d841121b904ae0078349105a1dac39a8331241614ec38b803f0a7a132c3e58805027620843d085850c2a19a4332863f05320d2c17f8c7b0e0239440278b2f16d62ddc59f877304be03a405f812a81370cc43b58735222a1c5c04d803f081220bc3048c55075209f4299434b8e6a1acc3a784ce86931dac39a87171b360d240078b2f096200fc10980170a9e1f2c5b58cfb01960cca1a4c3310e6a1dac412809724150cce007803f0426153c00b8b771d7a169a198c73521510a5e14b871883bb20c43d0413b905a04ea0a8c82f08120f3c18e815103ba0eba197c00f16ed095e12b8638802710f4009430f807e084a009c0130b8e16aa184d1dd13b10bfe38b8b85097e325403542fb8a9e36ac2c342f79cfe01aa055c073225d029e05580a685e72004075c0eb07590bc63b588250e6e34ac8d883db17da39d2176c6030b110bae195821a807742cc01d42e7938a311216ac82923f10b4e38b8d9b0f6d0b3e1e5835506a20de411442c78a4e1d6c3c542c1930e3d6a15fc04904b621c2151c1471b7a113a090c12113490a6e4da85788187211474380c284d7) (ReplayFast.packedGroup 6 0x11d413e41f1930a07c2122c9db13b237ac0f8cc59048a1a9a0a6c10101fe0eaa093c13b03e2047c00782550086063413e825307220bc4192833106961c8402f827b024e10043198e1f0202276c4ee8deb11d6357c6388d5b1b9e0db468e82d10eb2090c46188c1029a237c3c9830704ae0ad435083471f7e0dda168c13b001e010c0c6833105e20e440f8811f04aa09f4129805f0e42246c3c58243029a230a13dc5270ebe3664126405f8e421d8408789dd1b9e348c3c68353060220f402f93d2824f04ec0f8811f001e0954021818d04fa094c1c8832506620d2c084872106de051c0ae889111be053408981270a8e15442a9825b04061a844c1898d130a30bc47889a90f2607fc15a805728260d1a093c88f116e2f746e789db0d421e4c10581fe8227042412a814710de01240a988c502ba0e44178834b0f7e0ddc3ca8b9b0e8603fc0b1831f03061844089811107e6049c1b6418386a6005c5f8865a829b04ec021839105e209f4192833106960634390800f0a6214b41a981d9107a09d40a6859101660a0c0888d7b06ee2e6c06381630306082c039425387220bc4192833106961c8419786510492094c6178b9f1982387c126810f028e054c0ae88df118a09ec19d820304161fac12181ff139a38bc16888b70aa2154c1d542d18f7e0ddc07f836d100e161a13dc331049a051c46f815d065e0e44178834b0e4209ec3a686a707860f144c281ff00e626a4296879284f7051c4b1832f07220bc419881090e42115c088838d08ce1174168805719c209ec18f85e313a214c430f91f285a3051c1a58063078a1fac4e68deb11d61a841a38687018b0d2c0a383ab018a018a13dc721065e1fa44e88977139a23ac19882ab078640b43aa834709ce02fc1e3857b0c2a16446b3835284a7260c4e389a719c21fa43f5833b078a1a9c7c08467005a01cc7398d2111c21d841834249865e0c94198834b012217442e982491306271c67087eb00c60cec12986a101fe104a129c073002a1d843af815d08023052124cc2f1982001a048c6290a9e0cbc19887e91b163f1c3cb89c70eae1d843af8685096230bc52a8e1f099a02420f8c2f10662010c0c68721001e04ec18781f1065e1fdc0bc883104ea1f2c12481eb03ca0a0a124c591084905e619782f106620d4c00b817883e304ec02f808a8377074c20d80d48303261462c825281ab05547cf818f01aa06b4109414d9c2e20f425e830509da01aa032c4950935010e39a827d06e6097c09d804303a6414a021c73d0302010c17f832f04fa0194390813b06de05344ec8c59011e1fac3c483b70959053639e818100860bfc1a9832f0662047c13e832500ca003c09d836f1c760534188849b03760bbc21a81f107f20be43c441f186a6203430a8619029e414a0ddc72107e60a4c406880b18ee1e2430c876101ee05741de8d8923f611bc82988a911ae27347e5816311d63d8c1a3414d86a610ec21c8f9d05a20fcc149880d07de185430c817f084d010e39e832f03020cc408f827d06e6097c0328721001e04ec1b781d9029a126c18881bb13b207c421883f30086414a0f8c36f02761c8413e873d03020cbc1b9825f03b201940a6849b001e0c440dd89d90662047c16881f10f120fbc1fc804283e30be409d41bb98b2023c3f58789076e10142184043901a202c30a87570eb207ac37b82490db618a4021840b078d053613e837304be04ec0ec873d065e0604198811f064a0194390800f04aa06440f8814d076e1fac4e689c71abe30bc39f9053236605fc3c483f908de203481e8f4118ee18540a981bb118a03cc859836c829b414c09d827d00ca060408f83310e7a0cbc0f88721029a276413d8b93218e12543c4414d84fa0dcc12f813b03b2316404787e90f12170c0a6849500a245bc141427b82c606441a587610ebe057413d89d918b2023c10887e90f1201cc2e8849484f709ec1fc8e610f1109ee4068d410c2a102c0a7c14f084d07c60c883250e420fcc1498789011e0ef46c491fb08de276411c89cd18ee40f447580f702ba414c45488d702c63f2c1a386291ec5060609d81810e8e02320c0c13b00ca3ddc007836f03020c743a4882f09a90606390833106de04ec007806504fa0dcc12f8f7703e20d4c1978181061d07c60ec883108720bbc1888db50cfa13b42a040658e42003c09d84f70e6a0194187827d064a0dcc12f808d065e061c31e883105e209d443f82830a9217343be882107e610243c483bd0fde27344e3894711fe0e741cd8143028234bc2b1912d116e116c0f88027051a0eaa13ac31705a24f4a0c3c32f06620c3c1a981819c9a27444bb85c921120bc2046cc6107ca022a032c2f104fa0dcc39a833100ca193c08f872102760dbc829873d065e0bfc04686150c320fac1dd8181078d0236298816309ee02343b081870fd2271c4e88c2f12ee38ec18f8658830f170c2e483eb0976084c9488e90811b30046c5880907d6170c4ec808f09761e22037c84d030d01968298353027609f41b9825f03b21cd4198811f011a1c84007836f00ca13644e1832f00de44342c880b305060bc413881eb0ef2135c1ae84cb0c52382421f895084e30d2c1398473081610341f584d280df0c0413d827504e20bc403781eb0eb21b943c689a7185e354c265406f8ef21b6c165806e816f18a42a7848f016d)) (q (ReplayFast.packedGroup 6 0x1e42299192805b012408f832f05e20cc401a8253001e04ec1b780570b8600b4372839103d601e414185cd024605dc4054123801e094c01a832f04fa04ec1b789d9011e048a0bbc32f0b9a0fe4091c2570f1101e62c8857508a60b12016c0570b86094c09d804903b2047c19782f1066209f401a800f06de00b403c83c304221cac4e38e2d185e148c4048b930c2a1e2433c85910506173412b4079865e09f408f807913b2023c3c48253027600d4007823d0b9a0a0c13a82ca80f3170c129813b03b20cbc1a58035001e0dbc087880910162e4c30a83f30f1205dc03c8523039619e403985910bc20a0a03cc3f302ee0d2c0848255024601e20bbc1d9099a177c8d98283287a0b2a091c5d304ad01e624e839700e61e444388122805b015c129813b00920764327811f065e0bc4198827d064a0d2c0078255031a1c8c03c8e2d0f160cf419d83c3078a26ac4d489a71b9e37ac0f88181185e3e0472b84670f7e1a1c404880b005a03342d0835d10fa086a03cc32f0e46170c32782f10696148c293852d00f205dc1e280730396276c1228c71071a127c440851a8397043c40483b5101505de3f58e2f138e30bc087880b03fe10040e54079865e1c8c1e182110416271c3a68c2f022220242c88e9880af012408f832f05e20cc413e83250696094c007825502ee149c2968079031a0e2c39187e926be27344e783ff080237ac4758dcf00fa051c3c688e5060e015c15583c3056614341a38457022202fc2c883d480f309f408f8331006a094c007813b06de091c3728078848f0cc408f82470a5a149c197827d064a0d2c01a8253001e04ec1b7828110120d344ed89d907860f146ad895b00f2033402e890f1e5a24e41f38a2a8503047c314824680f31a3c03c424784fa0cbc9bb8789047b094c09d8035001e0dbc12b417784fa0cbc08f8253027601241788331006a003c1b780770dca0e443758079865e4ddc3c483250696095c3148809069a362c4ed89d907860f14394895b01de01744548078815f085c12391ae80f324e4314854f0b4e16a445b844b0966223403c80a58012051203bd3770f1207641a582551e561c8c0c6825700ee02944ec89dd18b2373c32987ec814b043c404862f0c5a05da03bcf2b26ee1e243958729064a0d2c1f982931016447427b89db13b227741e28d5f1ab6256c6e780ef019a01743c888a91272127416c807706da2f3415380a50e2e1de40f5823d1e5a0f9c10d84b3015e16b2052c4b1098a02940a285ad0afe16aa13ac317079a265212bc1d903920a4c12b83cd2879095e0ec84b5046200a48d980d500d508c697e849b081e0f1a0e4c3eb0866132a0bbcf2b0e561ca403e815d11ca01cc18383c502ee1e42024c11f065e09f401a8253001e01241a941b7a122445438b83eb035a00a4149849b2366055a097c761025d05fe0878e3b025e202209bc17f0cb232244b8896f0ec21d7c62c8c2f04221fa471d813682ff39dc2ee869881a7043c71d88090ebe0c7a024c33105e214c4192834b02120954785861f03d606dc02486dd072207246b389e90cb63c9c2eb81bd02fe0a0c4e388e708c608442298e0b0d661ac405280cd0a3e07f423c8895080201ac06982310fce0d1a0e4c61f036e25c44b78c59185e443c2888211021e349c0ae87851cca01ca024c61f036e14c4024865b12e225bc62c8c2f221e1444108810f00fa0574472807303fe1ca42ed89ca836f05c46c28e768093187c298817f138e25bc4d389250422359c7938073019a175c28f887111c2246403b8049060e39e43918d2082ff30bc8878511021e0c7a096c779098104ae41e93d310060c5c70b41278e2e0c34014806a821b1a5c38b410782b62a4414b40618d3e1a9c34382b907b5010e1ff8401064500d601a83530276003c129812704ae0cbc18e827d008620bc08f872106de1ce474281d309a208c41848c8a808700d41a9813b001e094c0938257065e09f418e872106de00fc39c8e85023e074c0e483cf02fe13441db8f9d0f1208e4611846a806b094c0938e8504a60dbc09d800f00860634093827d064a06dc18e8257089a40e4422827505a20a0c08380b31f3a0edc1f981d9065e0bc41a583cf02fe04ac0868789023e023c47a892712a204b433e85230f4e0184613804503d6129c24286db045e457421385830b9a00d42b18947061504b630a86651c021eec37d81ea820f0c7481c8f9d108a09d422681d90f1e1eac340806b037214ec3d3812d0c1e0a0408391a085a307642c882dd261d06de1b7800f04a6010c093813b063a115c08881b7108a076481c859104ea0b747ce864500d506de1298127007e047c09d800f04a6010c093827d06a60bc40c6846704ae0cbc1a58017036e25cc4b8896f18e23164617851119c239dc64582e900e60d740ae82b58916162a0dbc13b04a6049c0db81d31d0906de09d8253024e003c12b827d06de0bc41978353023e005c15a82ef0e4206dc1f98c8305a10bbe390836f093e27a432d81bd036e0fcc168c2311d090ad600b82b5023e0dbc09d800f04a6049c18e8257065e1c841db842f04721ce426842b5823e04ec0078253024e0d4c12b832f05e21c8415a83b70fd627344e389d118e230bc4bb801719160fcc1ae8c6b0b1606f41ac42b58276003c1298127063a07247424257863a326c41d84de84a7) (ReplayFast.packedGroup 6 0xa8c319858a816704ec016836f001e094c11b81d9000e0c3c22680c3065e09f404a91b30f12023c4ec929107e6211401a811f0eae0bf4408849b0c2a06c433d8a850cfa0f04059879f250a06cc1b586b1031906ce3ab813b005a0dbc0078253046e0764003830f089a030c197827d012a46cc3c4808f13220bc419281b303871da40f541b3891e1a7405ac35f0da1025642283fb242e128c1494007827600b40038097065d001e016878304fa094c084803f023e06cc3c4809506a61724314854f069602d4638884d000e27644ef8c5912b647744bb8e771446092c3968f7a812b00b401a8253001e04ec1b78237089a0e9404a40b593b618a41a985c91c7602d20d9c27d005a00fc08f81878c5200420bbc1ad0e2d04561ff8765048204520b4c20b0d41050e6b98b8721a9050611f81f282630c743db8097065e0c7413e8d9b0262019c29c81410f12036c3ab8e7482830c741498e7515221e8c40d41319b3617943d187168257144c09840db811e457a04acbcd052500be5e6813c805b00b401784c306a5015609680292316084c1e381b301b500be01680350276193c0178055100231140148717042609e41e3405580aa047c327802d006a00bc1b8878904a601e619886191bb2277c4bb89d91202276c63883f905e214c413e83250696042440083b702e2153c426888b0cb63ca41cd806f051a147a017c02d005e0a0c19882f10a62015408f85c3082e42c44b9896f18e230bc003402f80aa047c1988079005a0bc406f80950276003c178827d01be106c208806b0b8615641928035025a04f43c483f9005e0a2c095845302220502095c13b006a0bc406f8411083601ac096813d0f1204ac5c9414193b627644a389010ad60cf41cd402f85e21564298827d064a00d4007813b005e42bc0fe82210eae06341c58111172638744ed89d91bd6251c349855f0ad504f614f8aa9052610644bd412b85e2037c208841b00d6193c3ab8f330f12005c6ec40df8c3215242e28d6712e625c44b7894712b630bc2b185a7101205fc232845b0a0a3b1a04ac07900aa00b401a800f027615643278371025a12644008c4507c600a427a918b07b23c5423f407980aa047c01682f1066200d409d81eb00f220f41a980df0f1204f4141809506e1032e1f58292812b14c43ac86e50fca09f41a582530212003c12a85c3028202544b989db1ace0b6c40540958eb21b942988141056e27c404a89471bca356c0958bc7121e033c065901708be0afc25741418a621d6437289ab1362251c6ad812b12ee2f1c0678d670cba18940a040958a621d643728d23012a26ac4d88625128e356c0958977178e033c32e814182ee22c40e2413d824a04ea095cd5b128e1d643728bc70aca1efc79286250281037e178853103d61d6437287e504fa0c941a5800f04aa04ec1fc8f411c3a276c4ec89dd128e356c4808dcf024a243c4f882b702560a0c1d1839b02d20cf406585d5202e15aa065c49d01be123203cc1eb00aa047c01682f1006a04ec03c83b7188a0f443c480cb0c021fe2095c791056e0b5c61283068197133419887590dca0d2c1a985311e82276c4ec89dd1ab624046e78e23056e04f42234079806a1fec0164055805a00d409d87cb03d628a4187802d006a04ec02a828300f20d4c2e282f10a9220a413e832523ae063416a82e7011501e601a813b04a6003c09583e30ae101263e581eb061e102487580cb086a10e46da87572366315c78c8683031a050c13b86b6805b00b419782f1066200d4129813b06de01e42048049031a0e2c391818703b220c43e58439086a07ac18083b701961d5c7174049805a01e409d803504a6003c1b78049081243ac0e181cb03b220c46da8439086a09dc8d98f190d6d072e0f5830f065e0bc40c08330838707ac187832f05e20cc406582a1039a050c0c0c3530b9237020a1d0eb081220c46da84352366048e78c86b0819743ac2048717096207740654079805a1f2c03c832f04fa1e240478991005a0c3c1788331064a0d2c01a8253001e09540f586e502461ca4395813d02861d5c38c828b21be240c482818113a622d40e18fac82871e240478991077a0c3c192834b121e050c45e820f0302437c927881905c20d6c1fb88d7200205720c0c789077a0c3c481890511d6274c1a38da3185627f405f85c306a60a0c2c8857482ef243c0a086890435050e1de88d9019a206480e88b48283243c36586c90482137209ec6e5028204f40a18073019a13e4487821b0d121224364412386620bc40f586e5065e09f43c4808f13520ef4016830f064a0d2c12981091b1202e44e6812308de47ec0bb82e305ae38ba0bbc143028223ac1de815d02a6224c0bb868b03c60624264412384fa1e241978d89138e23fc4e68331011e26a417881eb01721b941de802d061e0c941a58035001e09541fa83f7028e054c46f812321be050c0bb868b0a9e00820bbc3e704c6086a091c28b0e321d5c71782ad060d01e6197827d0f12023c4d48991005a0c3c178833106961c8c3758d89139a271c6f5804903d6037c1d3868317fa24b4010820308ba155c12883ab07ee47ea024c7cb005b0cc413e803504a6003c09d811f009200b43ab875903d6015c0c6832f06621c8c02b80790e320a2c12481b70f120fe423740578dee015a03cc6dd0722015e38b86b1250a)))) (q (q (ReplayFast.packedGroup 6 0x2e0200cc13b003246e400c8353002604ec08f802f012e1cf40d686190a9e01e41be402f823e006413e832500260d84003813b031a025c1988cd106fa005c131854f034200bc342868700cd01e6131813b07a220040e185c31c3227641218aa880cf153c00b835306960bc42988265029a382460a818318e2062c200831f12e605c2017c13b07a20c9453c88b70e42276c0e14019802604ec00c802f1052025c3e5822b0d4900be00c828306a604ec08f8097066200bc02fc0df05e10066141827d06a6004c1b0834b031a006418785c50a921f2c0f58017034500660c6828304fa0d4c0098361069604ec08f80970662334400b837d0a8e05cc12f805f03762e6c096800f03d608ec4c48c8d00320ffc200899109260ee40ae405f8a8e0c942e280df03520264033882a805f004c112837c802704ec04b813b002600bc08f82d5011a022c62283d109ca23ca017c0790506004c347833102761f944e1835300be07ac37b82f10712037c017405f802604ec4e1801700f20a0c02f8e0105e101e603c8012813f04ec1f0808a8027063400981eb066204ec17881250506130c1a980171bd9019e1a583310276171403388b70a16257c4ed878907a23ea2033ca9d06ee169c870817e80bf0a0c00b83530662254463889db17821e24054802e80270bc41c884c306a606341a5833102761f2c08f8013021203ac033809f188a001c089841704c620048d387890e42017c0718bc1032609ec2bc89db020203fc22b8deb04960572089c10901d6027c13e832506a60cc417885310722005c2a78265027e044c4ae895112e205c4037411386620e441a982f10a620424075809f04fa0c9409f854f04ca04ec1c2818d0d0e1a140988789029a30540c183f3032e044c179413f87fe1d844b082d9027d04c65e0819313b627740a68d5f1b9e1d8484740eb86a60cc417885310722005c0c6834b04aa0a0c08881630a8e037c07f802f0f122f0428589db0826379443793d48027130c3e5811f05e20d4c12f80fd02c6004c198813b02be01042348130802704ec178811f04be03f40b18391002e0d4c0c6827d000e08a43248d0d182a1e244a883f307a203ac009416386a60cc414180df1ee200bc6388f450f11042e0c6828302224b7207cc62905f503d614984368027256c6408985023e0d4c30c83310a620c941a580f50f7e155c2aa81c501f21e246ec864913be25dc32d86550216168c1a18345215a0ae400940f9864a047c1a9833102760f441b891a70e42058c07c8169034903d608f83530c320c94198834b1902256c4ae82490f1219246aa80f508260ddc27080f884930c9408f835306620d2c09d87e5072a0f441b891a70e42058c07c890906ee09244f9805b079103e60bf89db13ba357c6e780f9025e348a124c37700e603041058344817b11dc05e4229882e00bc14c8248844b1cf409d8251003a104409e41ad882e04ec03c8fd1188a11e40148922834f007411281a6827b04f41f5843280f31cf409d80790249035e9d080d7045201a438e842d0359050e0a1813a813f04ec6298125013e057a096cb9b02760dc40968411027a01aa0ddc13b07a206ea054c5c51c7605fc45280a8850315242e289be84ef04ec1e88e4104ed09e609d83d1047a094420d841100d60a7c8e083b308423d7a13bc13b172a47048c882ce84c7105c128403b9e82020c787832d07f200ea129c1531a3a27b2017c2510276106c2088b9b00d60a7c017425182760f4440091a709760fac38982932135092e1bb869e849315cc2ba8dcd088909161228566848f01640f68082848b14340638412848712c46a342418baa2532054c549186a256c2b280a90a9508f68c0841b08223fbc7414221881e0c4a107c4eb06ed07b60f6824283e7261461a895d27ce2ffa0f8c40f0935046606080f50231078e19482ea83bb0b2444341cb8a2a10aa0e2c7251a35070e40683f305e506ce0148107042506c614c857482f718c415a416f83b2164416e40799b72114c23c8e192491019e302807900d2019c8d38b9b07a2015203cc14318b6181403391a7173646e41e8811f00f21e220a1c3e1154904c62e184170c324aba061c3cb06aa0d441bc93a1076502d629d8ea717e60a9c0bd83cf0a2e3e9433e4095803e3a9c5f98067085501968e2808480870a5c5ca4035879604b4016d09105260192007c75706621d640db81ea800f06c404a8017000e0c3c08f802d05e2003c3ab876903d6202424789db18e2356c05a858a801f00b401a800f0276030c04a8007061e04ec0168097065e0bc40d8801706a6047c13e834b006a094c084800f091e04c436e8701031a050c0b78973139a276c6f18ce10086322a0b7cc711ab605bc2c541b1805a003c0d881c30e0206ca0e1c095000e0c3c17887bf002e047c01687571012276c6388cfb038506ce016813b006a003c04a831d05a506c60168035001e04ec0c6868306d6030e08681ea816713c47bf4095800e00b413e8325006a094c007813b06de08dc04a85c3096a102c1f682cd05860a0c2a380b3208a1c745dc928506d61ae40c640b388ae1ae40884095827600b41b7800f04a608dc0ec8007061e1134061832f04fa02548d98789011e26444a88927006a0bc4422864f023e1e0c0848255016628048b3860903d61b740c6848f19221a0c490835f0e62) (q (ReplayFast.packedGroup 6 0x37ac63982031ab6273c6e78723074e2754496919f0d06271c48985c90696156400181070a9e32ac2368441116e02c400640038a62071422e800280df00fc000c13b00020e440008017023e0d4c13e80df003a04840c681eb00de1e243418017023e0d4c06f834b0ab20494397872d0d3602344ed89d911d6357c62c8e7701de225c192895d068a153ca0981ef0185023640683f301560f142ee832512d901be08f80d701bd000613e818d003a032406f83310e46005c08f83530696156409689cd139e271c4e88deb11d6357c638808d1b9e30bc4bb82e9049a0c940bf8e1f000208246c686a1068a0f143df8377063203040374001849a387c0a988c5028e237c19286510e4607fc10a879306d214bc18c80fd01fe17740008377043615447e3412d81be0cc43288723069615646708d731cee018c039805d1182247409689db13b227746f58d5f18e2373c192813104123d540d086a11c4e110c3df868704f605342c3413191c204c43c68e5d060d04c63b0812f042a10041b2412d81be0cc4670834b1ae639dc039817e8193005c08f835304fa063406f801d0192048635d812d0f1204c408bc7830242271c617880d07e6030c2e4854f022d04c635d8783031a037c1a58721008a1da42e4854f0e2e12c42d3895f12b6255c63889d913a20ba44048e77019e267c7cc8766825b047c08ac27d0022037a064c27d01be15640f5868301920454092c121138e30bc40683f3018617242a783251f8d04863f48e4d0b86032a08ac683022a271c617880d07e6030c2a78aae822b037c396872f072a1a0c1a58e7700c623541928115052a04844ed89d9116e12a410181408243444470f814681571cb439780630f06444417481470332030c37e80aa81af023c47a80db0d7e020a055c0cf0c321724396872f22220ba405580d702ba25bc9df411792260fc40ce85a8812308bc041401380260242089c01302f101260098048820f004c19940f1802603c207ac013069903ae009838081c7004c17f40df80260cba06bcc2f019e38ec0ae40c980261a0c13e832f06961e24193808f077a26444ec8507008238c40a9807d02ba225446e80c901ae1fac1c78ebf139a271c7e588b711fe437c0b3941281af0ef4193872f019e39dc2ee89c7020625b447f816727d50326009832f04fa1e241de834b0192033c3f5838f1d7e2734060820b1bd60692067c72f04fd03261de83270bba032408140cb804e030c0658212806f15cc2bb85c3017e00da061c0271f9a108c39c81b2816721140df816f236500ae4228a910f661ed429d802a81530fe40418c77044e08b204fccc1185e153c31490c718de1f84174812081331bec390876922cd025e0ab849a8117103c0a740538a120482017c53b03ae00ba015c31509350076009801d031a00ac1c0817d0662004c1978283061e17340f586830e4609f46fc87e9139a37ac4a38c7308e2004c197830f13ea0a0a015c0070f960074015811f050609f40c6833100a6276404589cd11d623d41a58547049a0c94833810f116e0574348820e8117004c197834b2272022c70f824d021e0572029c013065e0d2c62c8c812272338450380630a8e0c944ae84130d2213aa015c18d05060074198802b11ea26a44ec8013023e0cbc391827d06960c94833810f00ce01e404589cd1bd6251c0468073034a1534029408d8786082c776408b99c2281c039407982ba04bc27f90508057004c0c6832f003a0cc4141827d0696316450387230fd244e44c28363190230d401584030489007601f801d023e0a0c088827d00260cbc1a985d700e2151c059407180260cbc1a985d7002e3522022c7210ed206da01bc34319321fba00ec18d003a07ac341828304fa0bc408886e1064a00fc01b8547067d00de0f580130f06193c1a5832f023e151c370868303e6475c02288ab1af6411c49389910bbe260c39780c70e622ffc101803680cf0f142f080cf0205017e1e1820b1d7d01161e285e1019e30ea020c76505c900ae4c28c3518b212044ae8ce122720cac01583390acd00de02e8063128207ec29b845d09121292013c1551d0a041a00ec03f023e09f400e82f10222001c192802706c204ec00986fb04fa0c943b4832f108a076418e8385089a06fc75a817509a21eec14980710a461e24022808f11ea249c1b284a7045e121410340278026044417882830a8e063419786ef1f3600dc34386850082009c3968a9700a50106104872f078630c201bc01305e2063437782830a8e0cbc1f48cdb0fce042a00ec013065e063413e828304be04ec4228769003a0d8418e86fb14021eec74281110a76075c0178fa70f1100be1e780f4803b42ac178401982b612ac7b284b4802704ec81a8019003a050c12f801700320074017813b023e01043c48dd913b6357c00983f906c209bc7e9402f8276316c04f401d827600641f0801d1fa2069c09d8019003a00bc04b8331023e0a0c02f8352805f04ec1f08daf013d007600b8019050604ec04b83e1011600743c48013023e151c6ec89db128e00bc08b837b0b8600dc2b2402f86c22f5412f401d8032004c09d802f047a094413c87f3003a106c1bd88890432035c63e402f803204ec04b83e10116047c14183530b8a1524140894317c604ec1f080970116047c30c82830b8a030c63e813506f6152c13b895b07e6) (ReplayFast.packedGroup 6 0x5547f8857908f2003c03540719e3a44d2025c1eb023e164424786e50eb201040078d53016e464c4ed80f31e1a356c8ea80d90d9e085ca0c4025823e006419881eb0eb209f406f80db0f11003e3a0827480030d4c06f800f0506175c000868f0032047c198827d0696005c1928071004a019c02583ff0802034c09b8d8707860c62007c0010d1e0d4c00c811f066209f41a580df0ab20bc4298809f06c21bc400b800f1a4e39cc4ed89d913ba277c394872b11d637946388c591b9e25dc5e48e770f22359c06687e71232078c1a0826105bd003e1a9809f01be0064198800105e2047c00b837d0a62038c13e834b0eae02bc05483490532003c6b3813712de06f41819132801f037c2e185c9001e02ac3a081f71f3d02be1e791b31772414c23c8a50813f0d4c00c833105e214c408f827d0696037c00b8325013e349c4ed89d913be357c6388c5912ee39dc108865b1e4e059428f80fd02f6073c0e0409f84fa0064000809f002e037c08f835300221e2437b82f106621d5c0578e8b236602a412f829901fa02ac6b3897312de357c63891331ca63892055c0df0b8617242ba8fb7001e3f3c82940a984fa006406f811f00221e241988531069604240548d67026e25c44b78c59185e39dc06940a981be170c2e4800f20a6074c263409f823e006419881eb06a63c2c1784099864e0ef4081400d87fa003204bc0af08c2464c3a0845281230a7c25a408d8422281c89c807280df12ac21e849a80a30c3c1274041870a076412b874120a612d41e780d4805f18cc1fe880c805717343f489c7122616a200cc007007e04ec08f802b003200bc06f827d04be12dc141402f80a2093c020802f012201ba028c08d027500ae09d824f005e2154020884500560744028808d08fa101c8d98490811b00bc020808b049d0146028808a80570104017824f0de600aa02fc99d10110146059805f009e0744422816f03aa014202fc8450b2202cc0ec816f009e46cc0288cfd0e960c6c095849a80330104017805f011a006409d408d8082017c046813a8033025c2038018812f21143798771012e075c04c4097908a1bcc3b880970133234c3d987b50a7a1f7204bc84508160f3c25184828123211413591b3037d0236017808b8de609b439a83930581017e09d808b008200bc39a81c90526017c54884ab07f604f425a408b823e022c0208789027600bc39a827d108a037c04789d907f2202c3ab86090e321c5c51792850d6d022e09d804107da00bc42280b10f12037c13e81eb05e2023c247892701160d843748735087a023439a836105e20fb412f8ffb08ae15e435b8ff1145e0884213408d8b222a147868575081e4f7406c408b8e0209ac1f6802b01160b1a015c7350055010609d824f005e01bc017831d008101be1368a2f1ec1010637987690081017e0138da90e321c5c0938177054a0fac1e7809680bb107c03540418e6a0b4a017c03f00ba004c08f813b0006063402f802f00062114020405f86c21bbc178405d802607ac0c686e105e1004e009813a80a70c3417b4051a32607640b791b300d60aec05d8050805f00bc3c4404184fa000c00e83250df60c7406f808f07f223d41b2836717b608bc079825f02a216440b793d3160a4752009c11f000609f40c680df069600742ac8041066203ac391805f00a601642a7808d06c2082475f83c5064a068453c80130d0e1a142e8807300c601740378413123a276c07f8deb11d6357c713834506ce09ec20080c4811b037c0c683310e46017c328834b04aa0c9400985d10ba601cc461806f13b627746f58d5f1b9e04c2037d0c71c3e04ba02cc3ed095610f4681849b0526076a029c0df031a09f408f804106621c8c3288789064e4b940478059139a23d44ec8deb207a419c0544041800609f40c680df003a1e0c02086bb0ed20234314806f022a1e241869193005e0d8417880530ba2119c77087e880a7153c53c832501be082475f83c500be0d2c039806311c2104c07f8053130623244738f551d5a0d1422b8047017e19d412f40538a9e18a46178cc1218e0ba470f80530b1900be3b48845063a1bec50087bb005e3a12037c7690d761e0c0c680df06961c8404c8361041201bc3c4830d0e2e464c6e683250af202fc04f8ca0811b000c13e818d01be00740588789011e0ef447a808d1d7e07f410483610df602440a8408d8ed2063406f872101321c641b0828b149a0fe447388ff26f9010600e8003031a09f40f5808d00821e2405580b187da032a020c0df00be1a0c1a58327011e0ef46c4899113b23afc4e689c7073e01041018deb116e23fc34f85510aa60bc4233821b11b204e440c408d83d60234055c62903f1023606f818d0e5a1cbc34180030c9e09f400e855907da032c3c48327011e26444ec839f008202ac1b08209149a0fe480488e7101a0234455857d0d9902ae0c680df04fa007400183ed01961e24047899113b20104341839f124e1cb439787210c9e156418e82f11236123c3ab86cd24aa148c04685b12011023606f827d0f120ef4193834b066e263c0b588e711fe22ac86f837f0aa2154c0f483fd075501be104808f20120fe446589d90ba620344058c77019e18bc76b815c801b18bc4064003800201bc00187cb02f9000e00e818d04fa0004037833100061f2c0f5400381be0d4c187896b139a))) (q (q (ReplayFast.packedGroup 6 0xbf42284057a4c20002028c0010dee24d2016c00106f61644409400980023d44016805100d6002414e86d70295015600087b120a50126000802d239601240288009220e1b5c07380d1029501460008e4500da01742bc404980021acc2318f5107ae0874042841f24c206c2020c0010de624d2009c00110aa472c379802b00d6039c8838013083e0d442ba837b053100f6000884506f605240ec83150636128c21a849b036a103c094838301c24e5a01dcaa5000100de0168088803f00043b4802f00621ce4742873b2396039c20f9197036210f42bc8845232a075c331801f05520bd49614031800200b438c817727424a0407380d1010900be0008769010e0432016c06908460152015cde10001009642281d1081e0ea200ec0010b2203941bd81d90266087c0274011a3161ac427180108027006400988d3003a0026000847908ee1ab4004401d80020fb435b857900da021429e84151261006600083ed03ae0f7c073818f0af2441c05e4013857a0002008d28500ea11ea007c34f0001001e0018006801702040004009810a4a02003c5c9089d000e19a80018276001c00087cb001200040098409061e07ac001854f106209f406f80190096002c14185cd00220764007801d1b6a0c8421b822b079e46cc8298122803b1dfc0ed401185060c9412f8d0101fa250c5cf8cc105da22aa007c27d064a10244188019066207641c282b1079e0bc482986e50091002e009800108120024025827d064a07ac00180192326003c187854f03d6002c4ac80e911fa0044165400f8002037c13e8325061e153c327801906620d2c00782f123260b2c372800b04be25444ac80fd18b23cb44ae88a111fa389410888b50d161b0c00e85d1007500761928073019a22bc10d81c70231004e3c481eb00260a0c13e832701be0ef4000830f0b9a023c47a801906620d2c0c489fd20120264344868b139a271c063825b11fe00741b084b904762f5c1fa83f709f2027a00ec68b06961a240fd88b904b6037c13e808f135200641988255006201ec17882af017211249be40138002002406f827d011e254447a83bd064e0c3c0f580030a9e0d2c00c800b2326004412f80fd007a2f6c0e78e2507ee08fc1d88d0a80231d0441881eb03b200441b08bd707e6507c11586b2802320c418b815927a60a84147400b861e153c41882f1091e342c12f81d90b220b2c034816c801300641988001061e037c1a985c903d63704178400383d6006400e8003031a05f400c8331000209f400487890d060c3c2a7832501be1c8c6bd845707420d842048831001622dc4e68fc70fd6170c1db829a8017164415883b7006d002606f87230d060c3c1a58327011e0ef44a889910a9e3df445b8d7b0f8a082c4e6845709b623c43f783430b86263c05f80730af61644178804109f2246a000c019023e0cc413e834b01be009435d80130d1e004401683950c52000414183250012019c01740018022047c0168013004a0004015800a808303ec12f400b81be09f486389d918b222d400c83310422256c4ed8c7105e218a42a783950d760c946a188b704be002c6c585a70e4212c421990f723261182005c54f0d1e0d2c06f85c30ba2118403181df11461a340058487089616342d78101028900ae0158013009e0bc4008811f0c52153c1b0802d0002193c00c833104fa037c3ab87610ebe02bc1928f312326010412f804701fa350c852845912a225642008c5911fa051c45a88ad038d010623091151f3e414c05d82ba80771ca42968f2a805f17342a486bb00be2024394872b13b6276407680ef116e256c21f88a90a96169c681844b032202944434009864a019c2e685490ebe1d843ab843f11ea2764833812f00fa229404689cd138e22dc489854b0b4e05142258009110d00ae016801100261a3c01280010032047c198827d0a9e18a4178802b218e276c6388d4304be00bc04b8282805f0e142a78325218e276c45b8c71128e18a41a580df0b9a017c70a8d350e42247c2508076805718a42a78255072a1aec00c833104fa037c3ab87610ebe00bc02b8721012e0a0c01581af1f5e0674100812e805f18a42a7832504be03f46a18c1501f2256420088fd00fa389446381ec805b004408f827d01be061c3c44011802600940008011015246cc01781c9005900be05491b30e82414c25a80708023009435d8019023e0cc413e80df06fa1e2412a8327011e23d44ec802f207a093403e80f7118e22a40088f0f048e00ec2bf926c802700641c88012804b006408f833104fa0d2c06f81eb0eb2009414185470082354c31485cd13b2017c07a895b0e421ca439583c50b4e018c2588cf3251e0c9427b8f2d0965010613e80190662047c012828300a21e240f580eb00020bc419882830a8e36ec3198265091e1b943ac834b01be01041b0832504760684367815d1322316404640a987f602a2020c2f106620a0c2a38dbb0c2a037c020800f051212d4054806b03ae09c48ef40a98e7e00a40e48230813f357c6ad8e25046a1b3a038c1550b0201ba028c1eb0696037c193808f077a2764017903d049a09744e688eb1ed60d0c344868b018e0eaa025c3cd1d01009608f8001004a006419881eb09720d8402882f11aa6276c6ad87591fc50096012801901d6047c19881eb0eb20bc4372804b04e60fb40388615084e) (ReplayFast.packedGroup 6 0x42c6f58d5f0d0a1a1c7c0814d22ba09641b340058026001c06f800500060bc43c4811f031a1c8c66883610c52153c13d80dd1bb2142c4ed86850d0e31c40a68ec4800b0bc43c4811f04de0014007813a800b001c00183f905e20d841f6806d04be011c07e83750236065405f8d5f0af2276c00280f0801f001c06f801306960634391800319a209ec3c4836101ba0fe41a98017178208e44ef83b7077e25dc01d81c104bd000e00587cb0016000c028813a8007001c009834b01be047c00d8255031a000c00f82830a9217348b789cd139e271c6f589471b9e30bc489810f006a0bc41c881111f02003c03c85690d0e22ec499824b010a016c1ee401f800e002c001801f0036044c01c813a803f037c001811f00361e2400f82830b9a3c2200fc7890006063408f83f9003e0d4c031841d04bd007e00980df1ad625aa001c2f10006007c141800b0026037c0c680ad06a60086032813a803f002c00180b30275000e0038391023e1e24137801f0506044401080df07f2063400d825526be2e4c2ef85e113b627646f58c5900061faa010c007002600443af876105060e440c6801b04aa151c085801d0d0a1a1c6f58d5f18e205342c3915d0c66094a00fc13b006e002a00ec01301be0d2c4e689db1c3e097200dc01301be002c390872301620632008c6bb0017002c09d400f81be004c0c68283022227ea005c007049e0c3c0f5800b06c2003c2a782f1045601fc05b825f00e2024400d8831005a076405d80570e7e004200dc0df0302004a007c1eb00160d8411d824f061e0634341854f003e0074007825f06ea03f4025807a801f004c00380df049e0c3c0f5800b031a1a0c00f801d050617342a787230972006c038826f00423df44e381fd0fde0edc007401d861e153c00e80e8803f004c06f8007031a1c8c18783530b92007c04d825f003609ba005c24f0046037c0058283061e173403a8073001e033c1db80bf22461fb2011c0070026037c0f5818d0d061c8c0be8073049e0c3c2a782f103ce044c0f2848f0506018c12f804d01fa342c8088951045e261469f8284803f004c06f896b1cd6008a009c331000f04ec0038013011201ac0454007807e0d2c06f800705060d4c2eb808900261bcc3c1811f002e151c60b80c9224a25444b8894705d21f8470a90b1048210a40cf40138696037c0038111007e047c14180130b9a15243148f4d128e0312009c13b061e047c0c680070026193c00f825f05e20444026802506c2009c1a580df000e0a0c1ba804701461bbc2a387830f1209bc1fc8195222e23d447c8413130a30d462e893d27d241f2012c845000e022437d8073063a033405487bb096a00943b8401f80262114003808900e201a4027803d0172023c04c853d07f60e0c207805e8027037c1a5800705060d4c2eb830f023e0634009825f002e286463880c88027037c003828306a6175c187811f021201c42a384f11a5e02fc009807700f9004e06f85470bae1e241378bc121022762003c13b0112001c37988550f96047c015804106c2004c02b825f050e01ac3c44007807e04ec003801f01122114017876900c2014a017c0070112016400f40078276037c1a58353023e00c412f800701be005c1a9801f023e022435d8045022d007e09d802f06c21e2408f803104be0224143801e805f00bc09d80890df60c74043884522ce1ef429e805c805f00bc1b083530f12047c018825f06ea2122017c02f027500c609d803f01be027c3c480c706a6022408f802f0062172430c8dd913b231648ee87ed0e420edc3b480a1017900c606f802f013e1e2408f83f9018e00c400b8239076e00ea018c0890e421da4018402f805e022601f824e80f71e241378fb50125001e0118c71000d01be03b90531e9202aa035c05104da1bcc39a8769030a133c00087170db63a2c5c281ca8067025c1d783ad02aa4ea2013c03300f6009a032c0af000201bc7a484b500d60a4a029c30d00a6032c0468e8480c302d404a403980ee01cc01c8089010e01842fd809d00ca15bc25f8cf90db21152059c0870001014e1868043222a0a4c065808d00a5020606093a10101012e03b80b3081246440258e41019502be20282a50181018605780ca806b18bc200880c8007000c0304001806a0002067c8850001010e021800080cb0194000409d813a0002066c1ab0001032e16780008193000c10240c784ce0002062c00303e900e601c80008187391400040c1a12a000205ec161000102ee0cd80008173052400040b787ae0002059cc550001021e043800081632e44000408981120002057ca09000102ae3d88000815329d400040a5870e000204fd34d000102668e58000812f43cc00040919e760002047c3df000102360738000810b000c106408186aa000203ec351000101ee1e9800080ef0f2c000407584460002039c379000101c61bd8000806712d4019406d80020fb49934027804e01b4019c001004e00ca036c091076500ce109806f005200ca00dc00106f60f2c1878c55081242549d081e106ae10c407081cd003501ae3bc83eb146100de0008087006d01a60008845063a1bec133844d046e472c29e88751f2a1dc40dc838280cf28b40004063843e000202fca911d0a1ee201ec00104ce0c5418d805f096a00f474d838280bf10340f8405d8002472c9f293db2522)) (q (ReplayFast.packedGroup 4 0x97c07e8c15002a0fcc3ab806f0085000600580df000601dc002800100ca1c8439f90530e820d4c00b803302aa015c1f9840705263e7c08283eb00ce44cc24b8399138e450c141400380161f2c09d80df023e1e241fc826f0006001c004800f05061524178800d128e31c445b801103b201c470489f501e609a2008c0df00220d2c1fc800d1abe251c2e68549000a1a3c001836104be0dd44fa85630106029c22d823303b9003600980df069627344ed8c77001a0972007c00500060d84016828704bd00260098007023e1e24002800306c20bc400482830a8e099400e8d5f1faa097c007873f0e82015a007c00f00160014369871700524a140618056801f349400240098016001400c90530011001e06f8013023e1e241a980070b9218646ec89df12ee359c178400781be004c1a9811f0f120bc400382830bae005c8348bc0800f002c00280490e7e414c04c841f00a9001600287cb0015001606f8013031a0bc4003800f0276001400382f1023e000c1b08077013e097c02380fd06ea0a4460a80bf07e60202007c2830a9217346f94007801600140108013000e037c178811f031a1c8c0018cd106a602b429882831ce61d5c07880a50b860472002c005023e037c00980070f12000c668818d0e460d8406e82f104f60a0c13783f9003a) (ReplayFast.packedGroup 1 0x587cb023e04ec1a580df000601dc00086290a9e001414185cd018a251c6388a1904be01c4a02807c800b00040018005013e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h58 h59 h60 h61 h64 h100 h117 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3209 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,(R Z3914 u32 32),Z849,Z849⟩,(R u27 Z1553 27),Z2369⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,(R Z3990 u32 32),Z999,Z999⟩,Z1744,Z2487⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3591,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨Z1163,Z4082,Z1163,Z1163⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u70 Z668 70),Z3774,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u43 Z2185 43),Z2857⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3261 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,(R Z3934 u60 60),Z884,Z884⟩,Z1620,(R u43 Z2389 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,(R Z4010 u60 60),Z1041,Z1041⟩,Z1802,(R Z2563 u58 58)⟩,⟨⟨Z562,Z3644,Z562,Z562⟩,⟨Z1212,(R Z4101 u32 32),Z1212,Z1212⟩,Z2005,Z2753⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2280,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3308,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z3952,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨Z424,Z3498,Z424,Z424⟩,⟨(R u70 Z1089 70),(R Z4029 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1886 117),Z2606⟩,⟨⟨Z596,Z3696,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z2060 u100 100),(R u117 Z2786 117)⟩,⟨⟨Z746,Z3861,Z746,Z746⟩,Z1491,(R (R Z2328 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3972,Z963,Z963⟩,Z1699,Z2463⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1935 70),Z2650⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1333 27),Z4149,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2135,Z2815⟩,⟨⟨(R u1 Z795 1),Z3886,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,Z2348,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3918,Z860,Z860⟩,Z1564,Z2376⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3994,Z1003,Z1003⟩,Z1749,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3599,Z527,Z527⟩,⟨(R Z1187 u32 32),(R Z4087 u60 60),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1977 7),(R Z2696 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2865⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3294,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3938,Z894,Z894⟩,Z1625,(R u43 Z2394 43)⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4014,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1822,Z2579⟩,⟨⟨Z574,Z3654,Z574,Z574⟩,⟨(R u57 Z1225 57),(R Z4106 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2019,Z2767⟩,⟨⟨(R u71 Z717 71),Z3827,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R Z2299 u61 61),Z2898⟩⟩,⟨⟨⟨Z162,Z3314,Z162,Z162⟩,⟨Z931,(R Z3956 u100 100),Z931,Z931⟩,(R u1 Z1656 1),(R Z2431 u107 107)⟩,⟨⟨Z433,Z3508,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u117 Z1895 117),(R Z2615 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3712,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),Z4134,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u57 Z2070 57),Z2791⟩,⟨⟨Z768,Z3874,Z768,Z768⟩,(R Z1505 u32 32),Z2332,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3337,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z974,Z3976,Z974,Z974⟩,Z1707,Z2470⟩,⟨⟨Z468,Z3564,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u6 Z641 6),Z3753,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4154,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R Z2142 u58 58),(R u117 Z2833 117)⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1526,Z2356,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3237 u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z3924,Z870,Z870⟩,Z1576,Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1015,Z4000,Z1015,Z1015⟩,(R u43 Z1760 43),Z2545⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,⟨Z1194,(R Z4091 u32 32),Z1194,Z1194⟩,(R u71 Z1993 71),(R u117 Z2730 117)⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,(R Z1425 u91 91),Z2262,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3300,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,Z3942,Z899,Z899⟩,Z1634,(R u43 Z2399 43)⟩,⟨⟨(R u1 Z385 1),Z3471,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),(R Z4019 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4111 u100 100),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2028,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z726 71),Z3831,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2304,Z2904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u91 91),Z3962,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z442,Z3514,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),Z4139,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 (R u43 Z2078 43) 57),Z2796⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,Z1511,Z2337,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3352,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,Z3980,Z983,Z983⟩,Z1718,Z2474⟩,⟨⟨Z473,Z3570,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1950 70),Z2666⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1377 27),(R Z4162 u60 60),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2161,Z2838⟩,⟨⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2360,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3254 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3928,Z876,Z876⟩,(R Z1585 u91 91),Z2385⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1034 117),Z4004,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1794 u100 100) u107 107),Z2553⟩,⟨⟨(R Z550 u44 44),Z3635,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1202,(R Z4096 u32 32),Z1202,Z1202⟩,(R u71 Z2000 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3792,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,(R (R Z2271 u100 100) u107 107),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3304,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3946,Z905,Z905⟩,Z1638,Z2411⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4024,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z583,Z3670,Z583,Z583⟩,⟨Z1277,Z4116,Z1277,Z1277⟩,Z2040,(R u117 Z2782 117)⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R (R Z2323 u105 105) u125 125),Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3323,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3966,Z953,Z953⟩,Z1694,(R Z2459 u64 64)⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),(R u123 Z2637 123)⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,⟨(R u27 Z1325 27),(R Z4144 u60 60),(R u27 Z1325 27),(R u27 Z1325 27)⟩,Z2117,Z2811⟩,⟨⟨Z784,Z3882,Z784,Z784⟩,Z1516,Z2342,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3984,Z992,Z992⟩,Z1736,Z2483⟩,⟨⟨(R u27 Z480 27),Z3577,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1153 71),(R Z4077 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1962 7),Z2678⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨Z1412,(R Z4166 u60 60),Z1412,Z1412⟩,(R (R Z2168 u105 105) u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2365,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3210 u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,(R Z3915 u100 100),Z854,Z854⟩,(R Z1558 u32 32),Z2371⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,(R Z3991 u100 100),Z1000,Z1000⟩,(R Z1745 u100 100),(R u57 Z2490 57)⟩,⟨⟨Z501,Z3593,Z501,Z501⟩,⟨Z1170,Z4083,Z1170,Z1170⟩,(R u7 Z1973 7),Z2688⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u43 Z2188 43),Z2859⟩⟩,⟨⟨⟨Z35,Z3291,Z35,Z35⟩,⟨Z886,Z3935,Z886,Z886⟩,Z1621,Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1043 117),Z4011,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1803,(R Z2565 u58 58)⟩,⟨⟨Z563,Z3651,Z563,Z563⟩,⟨Z1213,(R Z4102 u100 100),Z1213,Z1213⟩,Z2011,Z2764⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2281,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3309,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R Z3953 u32 32),Z921,Z921⟩,(R u1 Z1649 1),Z2424⟩,⟨⟨Z425,Z3500,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1889,Z2607⟩,⟨⟨Z599,Z3707,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z2062 u100 100),(R u117 Z2787 117)⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,Z1499,Z2329,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z966,(R Z3973 u60 60),Z966,Z966⟩,Z1701,Z2465⟩,⟨⟨Z460,Z3547,Z460,Z460⟩,⟨(R u7 Z1126 7),(R Z4050 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨Z633,Z3742,Z633,Z633⟩,⟨(R u27 Z1339 27),(R Z4150 u60 60),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R (R Z2138 u44 44) u58 58),Z2823⟩,⟨⟨(R u1 Z798 1),Z3895,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2351,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3921,Z863,Z863⟩,Z1569,Z2377⟩,⟨⟨(R u71 Z311 71),Z3407,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3997,Z1004,Z1004⟩,(R u43 Z1751 43),(R u57 Z2503 57)⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨(R Z1189 u32 32),Z4088,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1978 7),(R Z2697 u100 100)⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3297,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3939,Z895,Z895⟩,Z1626,(R u43 Z2395 43)⟩,⟨⟨(R u1 Z376 1),Z3456,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,(R Z1823 u44 44),Z2580⟩,⟨⟨Z575,Z3656,Z575,Z575⟩,⟨(R u57 Z1226 57),(R Z4107 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2022,Z2768⟩,⟨⟨(R u71 Z720 71),Z3828,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2300 u61 61),Z2899⟩⟩,⟨⟨⟨Z163,Z3315,Z163,Z163⟩,⟨Z937,Z3957,Z937,Z937⟩,(R u1 Z1659 1),(R Z2433 u107 107)⟩,⟨⟨Z434,Z3509,Z434,Z434⟩,⟨(R u70 Z1099 70),(R Z4035 u32 32),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z607,Z3713,Z607,Z607⟩,⟨Z1307,Z4136,Z1307,Z1307⟩,(R u57 Z2072 57),Z2792⟩,⟨⟨Z769,Z3875,Z769,Z769⟩,Z1508,Z2333,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3339,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3977,Z975,Z975⟩,Z1710,Z2471⟩,⟨⟨Z469,Z3566,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4155 u60 60),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R (R Z2143 u44 44) u58 58),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1528,Z2357,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 Z3242 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3925,Z872,Z872⟩,(R Z1581 u91 91),Z2381⟩,⟨⟨Z315,Z3413,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z4001,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u43 Z1763 43),Z2547⟩,⟨⟨Z538,Z3620,Z538,Z538⟩,⟨Z1196,(R Z4093 u32 32),Z1196,Z1196⟩,(R u71 Z1994 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z688 7),Z3787,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u91 91),Z2265,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3301,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z3943,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1635,(R u43 Z2401 43)⟩,⟨⟨(R u1 Z386 1),Z3472,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),(R Z4020 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,⟨(R u57 Z1234 57),(R Z4112 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2033,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),Z2306,Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u91 91),Z3963,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R u6 Z1915 6),(R u123 Z2625 123)⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),Z4140,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 (R u43 Z2080 43) 57),Z2797⟩,⟨⟨Z777,Z3879,Z777,Z777⟩,Z1512,Z2339,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3372,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z3981,Z986,Z986⟩,Z1724,Z2476⟩,⟨⟨Z474,Z3572,Z474,Z474⟩,⟨(R u71 Z1148 71),(R Z4060 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1951 70),Z2674⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1378 27),Z4163,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨Z814,Z3905,Z814,Z814⟩,Z1534,Z2361,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 Z3255 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3931,Z878,Z878⟩,(R Z1586 u91 91),Z2386⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4007,Z1035,Z1035⟩,(R (R Z1796 u100 100) u107 107),Z2554⟩,⟨⟨(R Z551 u44 44),Z3639,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1204,(R Z4098 u32 32),Z1204,Z1204⟩,(R u71 Z2002 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3816,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R (R Z2273 u100 100) u107 107),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3305,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z3947,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1639,Z2412⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4025,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u117 Z1881 117),Z2594⟩,⟨⟨Z584,Z3680,Z584,Z584⟩,⟨Z1280,Z4117,Z1280,Z1280⟩,Z2045,(R u117 Z2783 117)⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,Z1487,(R (R Z2325 u105 105) u125 125),Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3324,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3967,Z955,Z955⟩,Z1695,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z453,Z3522,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z4045 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,⟨(R u27 Z1327 27),Z4145,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z2122,Z2812⟩,⟨⟨Z786,Z3883,Z786,Z786⟩,Z1517,Z2343,Z3095⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,Z3987,Z996,Z996⟩,(R Z1741 u100 100),Z2484⟩,⟨⟨(R u43 Z481 43),Z3578,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1155 71),(R Z4078 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨(R u70 Z661 70),Z3765,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,Z4167,Z1413,Z1413⟩,(R Z2169 u122 122),(R u117 Z2845 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3911,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2366,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,(R Z3916 u100 100),Z856,Z856⟩,Z1562,Z2372⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,(R Z3992 u100 100),Z1001,Z1001⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3596,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1176,Z4084,Z1176,Z1176⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3292,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3936,Z889,Z889⟩,Z1622,Z2392⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨(R u117 Z1045 117),Z4012,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z566,Z3652,Z566,Z566⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4104 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z2016,Z2765⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,Z2283,Z2896⟩⟩,⟨⟨⟨Z141,Z3310,Z141,Z141⟩,⟨Z925,(R Z3954 u32 32),Z925,Z925⟩,(R u1 Z1650 1),(R Z2429 u107 107)⟩,⟨⟨Z427,Z3501,Z427,Z427⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1890 117),Z2610⟩,⟨⟨(R Z601 u5 5),Z3708,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z2063 u100 100),(R u117 Z2788 117)⟩,⟨⟨(R Z760 u32 32),Z3868,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1500,Z2330,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z969,(R Z3974 u60 60),Z969,Z969⟩,Z1704,Z2466⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨(R u7 Z1127 7),(R Z4051 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4151,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R (R Z2140 u44 44) u58 58),Z2824⟩,⟨⟨(R u1 Z800 1),Z3896,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1523,Z2353,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3922,Z866,Z866⟩,Z1570,Z2378⟩,⟨⟨(R u71 Z312 71),Z3408,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1006,Z3998,Z1006,Z1006⟩,Z1752,(R Z2511 u53 53)⟩,⟨⟨Z529,Z3603,Z529,Z529⟩,⟨Z1191,Z4089,Z1191,Z1191⟩,Z1979,(R Z2698 u100 100)⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1422 u91 91),(R (R u43 Z2196 43) u59 59),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3298,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3940,Z896,Z896⟩,Z1627,Z2396⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4016,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1824 u44 44),Z2583⟩,⟨⟨Z576,Z3658,Z576,Z576⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4109 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2023,Z2770⟩,⟨⟨(R u71 Z721 71),Z3829,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2301 u61 61),Z2900⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3316,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z945 u91 91),Z3958,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1661,(R Z2434 u107 107)⟩,⟨⟨Z437,Z3510,Z437,Z437⟩,⟨(R u70 Z1100 70),(R Z4036 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨Z1312,(R Z4137 u60 60),Z1312,Z1312⟩,(R u57 Z2074 57),Z2793⟩,⟨⟨Z771,Z3876,Z771,Z771⟩,Z1509,Z2335,(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3341,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,Z3978,Z976,Z976⟩,Z1715,Z2472⟩,⟨⟨Z471,Z3568,Z471,Z471⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1947 70),Z2660⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4156,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2154,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2358,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z3243 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3926,Z873,Z873⟩,(R Z1582 u91 91),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3415,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4002,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1769,Z2548⟩,⟨⟨Z541,Z3623,Z541,Z541⟩,⟨Z1198,(R Z4094 u32 32),Z1198,Z1198⟩,(R u71 Z1997 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z691 7),Z3789,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2268,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3302,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3944,Z902,Z902⟩,Z1636,Z2406⟩,⟨⟨Z391,Z3475,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4021,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,⟨Z1269,Z4114,Z1269,Z1269⟩,Z2034,(R u117 Z2780 117)⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),Z2311,Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3964,Z951,Z951⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,(R u6 Z1918 6),(R u123 Z2628 123)⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,⟨(R (R Z1320 u89 89) u122 122),Z4141,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2081 57),Z2805⟩,⟨⟨Z778,Z3880,Z778,Z778⟩,Z1513,Z2340,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3373,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,Z3982,Z989,Z989⟩,Z1725,Z2479⟩,⟨⟨(R u27 Z477 27),Z3574,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1952,Z2675⟩,⟨⟨(R u6 Z651 6),Z3761,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1383 27),Z4164,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R (R Z2166 u105 105) u122 122),Z2840⟩,⟨⟨(R u65 Z821 65),Z3906,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2362,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3256 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3932,Z880,Z880⟩,Z1614,(R u43 Z2387 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1037 117),Z4008,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R (R Z1797 u100 100) u107 107),Z2560⟩,⟨⟨(R Z552 u44 44),Z3641,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1207,(R (R Z4099 u32 32) u60 60),Z1207,Z1207⟩,(R u71 Z2003 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R (R Z2274 u100 100) u107 107),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3306,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3948,Z911,Z911⟩,Z1640,Z2416⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3491,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4026,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1883,Z2600⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,⟨Z1281,Z4119,Z1281,Z1281⟩,Z2051,(R u117 Z2784 117)⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1488,(R Z2326 u125 125),Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3968,Z957,Z957⟩,Z1696,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨(R u27 Z1328 27),Z4146,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2124,Z2813⟩,⟨⟨Z787,Z3884,Z787,Z787⟩,Z1518,Z2345,Z3096⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z997,Z3988,Z997,Z997⟩,(R Z1742 u100 100),Z2485⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3579,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨(R u70 Z664 70),Z3769,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,(R u43 Z2181 43),(R u117 Z2846 117)⟩,⟨⟨Z845,Z3912,Z845,Z845⟩,Z1550,Z2367,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3231,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3917,Z858,Z858⟩,Z1563,Z2374⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3993,Z1002,Z1002⟩,(R u43 Z1748 43),(R u57 Z2497 57)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3598,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R Z1184 u32 32),Z4086,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1976 7),(R Z2694 u100 100)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3293,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3937,Z892,Z892⟩,Z1624,(R u43 Z2393 43)⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1048 117),Z4013,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1821 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z569,Z3653,Z569,Z569⟩,⟨(R u57 Z1223 57),(R Z4105 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2017,Z2766⟩,⟨⟨(R u71 Z714 71),Z3826,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R Z2297 u61 61),Z2897⟩⟩,⟨⟨⟨Z161,Z3311,Z161,Z161⟩,⟨Z928,(R Z3955 u100 100),Z928,Z928⟩,(R u1 Z1653 1),(R Z2430 u107 107)⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1892 117),Z2613⟩,⟨⟨(R Z602 u5 5),Z3710,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 (R u43 Z2067 43) 57),Z2790⟩,⟨⟨(R Z763 u32 32),Z3873,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1502 u32 32),Z2331,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z3975,Z973,Z973⟩,Z1705,Z2467⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1941 70),Z2654⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4152,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R (R Z2141 u44 44) u58 58),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z802 1),Z3897,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1525,Z2354,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3236 u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3923,Z868,Z868⟩,Z1575,Z2379⟩,⟨⟨(R u71 Z313 71),Z3410,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3999,Z1009,Z1009⟩,(R u43 Z1754 43),Z2541⟩,⟨⟨Z530,Z3610,Z530,Z530⟩,⟨Z1193,(R (R Z4090 u32 32) u100 100),Z1193,Z1193⟩,(R u71 Z1988 71),(R u117 Z2729 117)⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,(R Z1423 u91 91),Z2261,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3299,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1629,Z2398⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1825 u44 44),Z2586⟩,⟨⟨Z577,Z3660,Z577,Z577⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4110 u60 60) u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2025,Z2771⟩,⟨⟨(R u71 Z723 71),Z3830,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2302 u61 61),Z2902⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3317,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z948 u91 91),Z3961,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1909 6),(R Z2619 u59 59)⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),Z4138,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 (R u43 Z2076 43) 57),Z2794⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,Z1510,Z2336,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3351,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3979,Z977,Z977⟩,Z1716,Z2473⟩,⟨⟨Z472,Z3569,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4057,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1949 70),Z2663⟩,⟨⟨(R u6 Z647 6),Z3758,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4157,Z1375,Z1375⟩,Z2158,(R u117 Z2836 117)⟩,⟨⟨(R u1 Z809 1),Z3903,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1532,Z2359,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z3244 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3927,Z875,Z875⟩,(R Z1583 u91 91),(R u43 Z2383 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3417,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1784,Z2551⟩,⟨⟨(R Z549 u44 44),Z3632,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1200,(R Z4095 u32 32),Z1200,Z1200⟩,(R u71 Z1999 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3791,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R (R Z2270 u100 100) u107 107),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3303,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3945,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1637,Z2410⟩,⟨⟨(R u65 Z396 65),Z3479,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z581,Z3666,Z581,Z581⟩,⟨Z1275,Z4115,Z1275,Z1275⟩,Z2035,(R u117 Z2781 117)⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2317,Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1693,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1920 6),(R u123 Z2629 123)⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4143,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2083 57),Z2806⟩,⟨⟨Z781,Z3881,Z781,Z781⟩,Z1514,Z2341,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1727,Z2482⟩,⟨⟨(R u43 Z478 43),Z3575,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1958,Z2677⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,(R Z4165 u60 60),Z1389,Z1389⟩,(R (R Z2167 u105 105) u122 122),Z2841⟩,⟨⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2363,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z3933 u60 60),Z882,Z882⟩,Z1615,(R u43 Z2388 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1039 117),(R Z4009 u60 60),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1800,(R Z2562 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3642,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1210,(R Z4100 u32 32),Z1210,Z1210⟩,(R u71 Z2004 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3820,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2276,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3307,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z3951,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1644 1),Z2418⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4028,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1884 117),Z2601⟩,⟨⟨Z592,Z3690,Z592,Z592⟩,⟨Z1283,(R Z4120 u60 60),Z1283,Z1283⟩,(R Z2059 u100 100),(R u117 Z2785 117)⟩,⟨⟨Z743,Z3854,Z743,Z743⟩,Z1490,(R (R Z2327 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z3971,Z962,Z962⟩,Z1698,Z2462⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1925 6),Z2648⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1330 27),Z4147,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z2126,Z2814⟩,⟨⟨Z792,Z3885,Z792,Z792⟩,Z1519,Z2346,Z3097⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,(R Z3989 u32 32),Z998,Z998⟩,(R Z1743 u100 100),Z2486⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3589,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,(R u7 Z1968 7),Z2684⟩,⟨⟨(R u70 Z667 70),Z3773,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u43 Z2183 43),(R u117 Z2847 117)⟩,⟨⟨Z847,(R Z3913 u32 32),Z847,Z847⟩,(R u27 Z1552 27),Z2368,(R Z3208 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
