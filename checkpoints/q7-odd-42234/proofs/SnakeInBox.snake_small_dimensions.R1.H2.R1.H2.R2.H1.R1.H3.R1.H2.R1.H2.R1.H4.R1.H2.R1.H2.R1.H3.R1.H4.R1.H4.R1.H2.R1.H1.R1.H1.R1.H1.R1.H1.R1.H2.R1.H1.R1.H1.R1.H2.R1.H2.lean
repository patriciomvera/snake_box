import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584211053) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 12617996332616565440534)) (node (node (lf 647185) (lf 1153060608667254972) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 15435874309) (lf 26940786663433) (lf 26940786663433)) (lf 175926021586976) (lf 68725718605901)) (node (node (lf 7822230220957683957892) (lf 3522835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 15436226662) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 17248690337)) (node (node (lf 120407194820755) (lf 3277117) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 126456320278586) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714443) (lf 8121098313))) (node (node (node (lf 1597603) (lf 141303419117745) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 119311441764553)) (node (node (lf 139273) (lf 140754603065534) (lf 139273) (lf 139273)) (node (lf 828755251310133384) (lf 11275395112) (lf 828755251310133384) (lf 828755251310133384)) (lf 945866985711370435) (lf 16980353237)) (node (node (lf 100615985504407) (lf 3277083) (lf 100615985504407) (lf 100615985504407)) (node (lf 7583703081) (lf 119856968712216) (lf 7583703081) (lf 7583703081)) (lf 50032947060803) (lf 6778806309)) (node (node (lf 10805813403) (lf 3342663) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (lf 8855378520966094717072) (lf 68727060930637))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3441023) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341815) (lf 14564270233)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 12913288357382577569822)) (node (node (lf 1261021641035644936) (lf 3260711) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 7449927779)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (node (lf 136901614182553) (lf 136354072559706) (lf 136901614182553) (lf 136901614182553)) (lf 14430134467) (lf 132507057823917))) (node (node (node (lf 368669) (lf 68727732019293) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 12080021509) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 3178761) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3391797) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 102266795671606) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 7584145509)) (node (node (lf 14966841503) (lf 3211615) (lf 14966841503) (lf 14966841503)) (node (lf 94905178124558541550665754) (lf 139654620758136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330785989) (lf 16175194319)))) (node (node (node (node (lf 286739) (lf 7584194609) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 4094124077) (lf 122610110881991)) (node (node (lf 9961593105864873607174) (lf 69826438225983) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288670217) (lf 16643981317) (lf 3288670217) (lf 3288670217)) (lf 5033730115) (lf 12839352759550854397980)) (node (node (lf 47830433718291) (lf 3211543) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 1153043565163184288)) (node (node (lf 981871590655615122) (lf 3440961) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 30239992635415) (lf 139650460008506) (lf 30239992635415) (lf 30239992635415)) (lf 8781650092566125297862) (lf 16040960203))) (node (node (node (lf 172037) (lf 9445818464107209818288) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3187075) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 16711885015)) (node (node (lf 1187977) (lf 141304359002361) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 12214919222) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 136349643374616) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 7315693637)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (node (lf 828762948696850582) (lf 138552693194836) (lf 828762948696850582) (lf 828762948696850582)) (lf 5704933443) (lf 13429734148748914294828))) (node (node (node (lf 40134926082057) (lf 17181909176) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239321546787) (lf 57349) (lf 30239321546787) (lf 30239321546787)) (lf 4228309039) (lf 1794139)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 14967070879)) (node (node (lf 101715094462613) (lf 3424553) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 100067638165556) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 7449927719)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (node (lf 1116994424628641944) (lf 131956697071716) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 8043744303020015894674) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 1711436586065559612) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 12482723845) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 12483436602) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 14967054545)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 119858981978166) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 8121098343)) (node (node (lf 2214830105) (lf 3514795) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 990910679573217476) (lf 132507192058031)))) (node (node (node (node (lf 1204357) (lf 132507192107217) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 118211661586583)) (node (node (lf 1302663) (lf 14093884496544365527102) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 17046683653) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 16980353243)) (node (node (lf 47832446984211) (lf 3408153) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 17046839422) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 6778806339)) (node (node (lf 4093878299) (lf 3391811) (lf 4093878299) (lf 4093878299)) (node (lf 1396146124410372118) (lf 125357748158536) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 114912858317001) (lf 15973843146))) (node (node (node (lf 1220741) (lf 1007699) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 136903762043033)) (node (node (lf 1204243) (lf 17249067257) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 13422878792) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 7895918115861830975622) (lf 3293473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 100066832859176) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 13758980291) (lf 13134568224772871192612)) (node (node (lf 14832345237) (lf 3490127) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 126458199326806) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 16175177901))) (node (node (node (lf 7379382255801213173892) (lf 140754200232120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 139269) (lf 56628540137507) (lf 56628540137507)) (lf 8523341855) (lf 52232909905947)) (node (node (lf 7748434236364146507923) (lf 3326211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 17114587343)) (node (node (lf 119309428007063) (lf 3244331) (lf 119309428007063) (lf 119309428007063)) (node (lf 12282388643) (lf 117659824472116) (lf 12282388643) (lf 12282388643)) (lf 15906480331) (lf 13208364209366475784230)) (node (node (lf 10805829783) (lf 3391835) (lf 10805829783) (lf 10805829783)) (node (lf 33539064487963) (lf 131956831289446) (lf 33539064487963) (lf 33539064487963)) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 141304224653533) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 14227767301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196232862) (lf 999920078253867162)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 14228267092) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 17248805025)) (node (node (lf 10404369013426366930962) (lf 3473719) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103915996995733) (lf 136351656640566) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 8121016361)) (node (node (lf 10805829785) (lf 3424613) (lf 10805829785) (lf 10805829785)) (lf 103916399583387) (lf 990909030104334484) (lf 16040911055)))) (node (node (node (node (lf 1335431) (lf 132507191877809) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 4094074909) (lf 972895731106496662)) (node (node (lf 1695903) (lf 141304358887615) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 1187975) (lf 101716705222793) (lf 101716705222793)) (lf 14161584323) (lf 121510733455517)) (node (node (lf 84023517546408279781031942) (lf 3522841) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719401) (lf 102264782405656) (lf 3288719401) (lf 3288719401)) (lf 972888033719779464) (lf 13060754226330580041762)) (node (node (lf 6241394717) (lf 3342661) (lf 6241394717) (lf 6241394717)) (node (lf 101717107957927) (lf 138551887888456) (lf 101717107957927) (lf 101717107957927)) (lf 14027432137) (lf 15973564586))) (node (node (node (lf 73735) (lf 679987) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913244) (lf 136903762026697)) (node (node (lf 1812127763) (lf 17249050865) (lf 1812127763) (lf 1812127763)) (node (lf 11745452195) (lf 14362402902) (lf 11745452195) (lf 11745452195)) (lf 125907571876035) (lf 69825364451359)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 117659019165736) (lf 3557187619) (lf 3557187619)) (lf 14698537163) (lf 15369535652)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 139652339056726) (lf 136901614297241) (lf 136901614297241)) (lf 14698586323) (lf 16980484301))) (node (node (node (lf 630801) (lf 8523833435) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 10200743941) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 104576584825607806998102042)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 10201735192) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 12819095707) (lf 3195229) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (lf 12544200348022960848916) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 140754468831452) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 14630469637) (lf 1384489) (lf 1384489)) (lf 4228259873) (lf 1810525)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 14630920282) (lf 4228243495) (lf 4228243495)) (lf 8486466157489772093574) (lf 17248788689)) (node (node (lf 102814874558611) (lf 3391803) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 7584129065)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 102816351084699) (lf 1540282755446358086) (lf 140203773452495))))) (node (node (node (node (node (lf 286725) (lf 62129856946225) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 122610110882003)) (node (node (lf 385055) (lf 2089087) (lf 385055) (lf 385055)) (node (lf 3288670247) (lf 15436128358) (lf 3288670247) (lf 3288670247)) (lf 175925887369248) (lf 68725718605853)) (node (node (lf 7822230220957885309060) (lf 3227925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 16107044881) (lf 11879702695) (lf 11879702695)) (lf 12101424440460528091144) (lf 1153043565163249872)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 131953878499386) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 8121098281))) (node (node (node (lf 873787397950718084) (lf 1153054011731837136) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 136903762043093)) (node (node (lf 270353) (lf 140754602934462) (lf 270353) (lf 270353)) (node (lf 828759099802173576) (lf 12080021511) (lf 828759099802173576) (lf 828759099802173576)) (lf 1613893) (lf 14832803997)) (node (node (lf 118208171548823) (lf 3293467) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 125354526933016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081278531) (lf 59930162520133)) (node (node (lf 10537361557) (lf 3375433) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 1728595) (lf 68727060930605))) (node (node (node (lf 1237127) (lf 3080313) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3473791) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 16711884953)) (node (node (lf 10403094675) (lf 3195139) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 15435874311) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 14967070935)) (node (node (lf 1261025489527685128) (lf 3309863) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 6913024071)) (node (node (lf 4228112411) (lf 3539285) (lf 4228112411) (lf 4228112411)) (node (lf 833265998702641304) (lf 138553095848026) (lf 833265998702641304) (lf 833265998702641304)) (lf 14430134419) (lf 139104396091597))) (node (node (node (lf 630813) (lf 68726792364093) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 12080685108) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 3211529) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3424565) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674136125476) (lf 109963377180726) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 6376005711) (lf 8121016421)) (node (node (lf 8191210140627843104918) (lf 3277151) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550600218) (lf 139654889193596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330785941) (lf 16175194287)))) (node (node (node (node (lf 548883) (lf 7583965233) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3482023) (lf 11208532131) (lf 11208532131)) (lf 8389107771) (lf 122610110881943)) (node (node (lf 1302673) (lf 1720444884832075870) (lf 1302673) (lf 1302673)) (node (lf 10920688686960707141640) (lf 16644087928) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 12839492372788972978204)) (node (node (lf 30238650343447) (lf 3227927) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 1153043564894748832)) (node (node (lf 1286173) (lf 3473729) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (lf 1712209) (lf 16040960171))) (node (node (node (lf 303109) (lf 1153054011731607728) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3219847) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 14564384921)) (node (node (lf 1319057) (lf 141304359002353) (lf 1319057) (lf 1319057)) (node (lf 1342097980676988962) (lf 12482723847) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 118209782145171) (lf 3211553) (lf 118209782145171) (lf 118209782145171)) (node (lf 797232803100295312) (lf 138548666662936) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410416455883) (lf 7315693605)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 139652204838996) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933395) (lf 16175177957))) (node (node (node (lf 79791760605864921497911300) (lf 140754200232120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 1105925) (lf 30239724216359) (lf 30239724216359)) (lf 4228309023) (lf 52233044189267)) (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 16643981319) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 14967038159)) (node (node (lf 119307280507029) (lf 3457321) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 102266661453876) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 6375858207) (lf 3490135) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1744981) (lf 9298240007367613317292))) (node (node (node (lf 1417361) (lf 14020088513050138345532) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 12483338298) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 122610245001371)) (node (node (lf 117108257235091) (lf 3244301) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 13422362641) (lf 3288719403) (lf 3288719403)) (lf 127008023060679) (lf 17248805081)) (node (node (lf 50031738707987) (lf 3359031) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387141674136010772) (lf 125356540198966) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449731147) (lf 7584145481)) (node (node (lf 10625473221738958618640) (lf 3309923) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 8117540287063797563540) (lf 140203907735759)))) (node (node (node (node (lf 1335429) (lf 132507192107185) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3473779) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 122609976533143)) (node (node (lf 1433735) (lf 1720444884026638398) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 17046741118) (lf 97318121824393) (lf 97318121824393)) (lf 97322144410151951708749891) (lf 14832853149)) (node (node (lf 47832447049751) (lf 3424537) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (lf 972891882211819716) (lf 6778806307)) (node (node (lf 6241361947) (lf 3424579) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973036613654) (lf 126457259802696) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027448521) (lf 15973843114))) (node (node (node (lf 1351813) (lf 1007667) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 14564368585)) (node (node (lf 1543675923) (lf 17249067249) (lf 1543675923) (lf 1543675923)) (node (lf 11611234467) (lf 14227767303) (lf 11611234467) (lf 11611234467)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 7896026202252887867526) (lf 3178789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (lf 14698520779) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3178833) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 131955757547606) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 16980484325))) (node (node (node (lf 7379454313395251101828) (lf 8523849851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540203047) (lf 1187845) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 104576584825608357357961290)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 17114587295)) (node (node (lf 88520954912905) (lf 3260715) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 119858847760436) (lf 12282388627) (lf 12282388627)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 12819112095) (lf 3440987) (lf 12819112095) (lf 12819112095)) (node (lf 33539064422427) (lf 136354877866086) (lf 33539064422427) (lf 33539064422427)) (lf 1531274456545771588) (lf 69826572574799))) (node (node (node (lf 1679493) (lf 141304224653501) (lf 1679493) (lf 1679493)) (node (lf 8486322021408760414342) (lf 14228168788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1144019320927797406) (lf 999920078253801626)) (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 14362001425) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 14832836817)) (node (node (lf 87421711769747) (lf 3506487) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (lf 100949364644900102929465414) (lf 6912811049)) (node (node (lf 10805813401) (lf 3457381) (lf 10805813401) (lf 10805813401)) (lf 105015911276715) (lf 990910679573102740) (lf 16040911023)))) (node (node (node (node (lf 1597575) (lf 141303419347153) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 8389107765) (lf 999917878962077846)) (node (node (lf 1695919) (lf 141304358756543) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 10200743943) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3162395) (lf 87421443301523) (lf 87421443301523)) (node (lf 7583703087) (lf 109961363914776) (lf 7583703087) (lf 7583703087)) (lf 972891882211819656) (lf 1876069)) (node (node (lf 4093878293) (lf 3162439) (lf 4093878293) (lf 4093878293)) (node (lf 101717107957911) (lf 139651399532616) (lf 101717107957911) (lf 101717107957911)) (lf 132505178579145) (lf 1941613))) (node (node (node (lf 188423) (lf 1666398938913718322) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429847708) (lf 119311307448473)) (node (node (lf 3422773267) (lf 17249018097) (lf 3422773267) (lf 3422773267)) (node (lf 12550791339) (lf 14630469639) (lf 12550791339) (lf 12550791339)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 18143619768341) (lf 3162407) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 119858042454056) (lf 3557187603) (lf 3557187603)) (lf 14698504387) (lf 129757741613220)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (node (lf 101716973658265) (lf 125358956118106) (lf 101716973658265) (lf 101716973658265)) (lf 14295916739) (lf 16980484269))) (node (node (node (lf 237573) (lf 8523833403) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 15503769766)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (node (lf 32439015923739) (lf 138554572243056) (lf 32439015923739) (lf 32439015923739)) (lf 1531274456545656852) (lf 13503521126143398363182))) (node (node (node (lf 918828892453732484) (lf 140754468831420) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 14630821978) (lf 26940786663461) (lf 26940786663461)) (lf 4094042145) (lf 51133398294605)) (node (node (lf 6641530511650192507012) (lf 3293455) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 15301640209) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 17248788641)) (node (node (lf 120407060603027) (lf 3440955) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 117660227125306) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040730831) (lf 8121000009)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 1540282755446358038) (lf 140203773452463))))) (node (node (node (node (node (lf 548869) (lf 7584210993) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 3342703) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 119311441748167)) (node (node (lf 647199) (lf 69827243663455) (lf 647199) (lf 647199)) (node (lf 2751782921) (lf 16107044869) (lf 2751782921) (lf 2751782921)) (lf 1597507) (lf 68725718556749)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 999920078052524192)) (node (node (lf 120409073868947) (lf 3375425) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (lf 16040714439) (lf 7583899689))) (node (node (node (lf 1089541) (lf 1153054011731837104) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3506553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 401425) (lf 1153061708313116862) (lf 401425) (lf 401425)) (node (lf 828759099802157192) (lf 12080701492) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734143692867) (lf 16980353229)) (node (node (lf 118209782161559) (lf 3408159) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (lf 1486230763086635074) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552530086) (lf 131955623329876) (lf 855785096552530086) (lf 855785096552530086)) (lf 5839167571) (lf 68726792429645))) (node (node (node (lf 1368199) (lf 141303956054201) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3506559) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341791) (lf 136903761928345)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 14967070927)) (node (node (lf 1261025489527668744) (lf 3375401) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 6241755205) (lf 6913024039)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (node (lf 1116994424628740264) (lf 139652607492186) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14698569923) (lf 139104396091565))) (node (node (node (lf 630829) (lf 1711436586065690716) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 12214255621) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 14967087321)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 1387141674136125460) (lf 116560447045686) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7449747535) (lf 6913040457)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 140203907735783)))) (node (node (node (node (lf 548899) (lf 13577312605488510795824) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3359091) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 122609976631495)) (node (node (lf 1433745) (lf 1720444884832075838) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 16912449541) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 14832853205)) (node (node (lf 47830836387863) (lf 3277079) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 1153042465383121056)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973036711974) (lf 117661166649416) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 12396576851988690042896) (lf 15906463915))) (node (node (node (lf 565253) (lf 1153054011597390000) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 136903762043081)) (node (node (lf 1450129) (lf 17249067261) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 118209782210711) (lf 3244321) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 139648178307096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893214411) (lf 6778560549)) (node (node (lf 14832378013) (lf 3244363) (lf 14832378013) (lf 14832378013)) (node (lf 855784546461073558) (lf 119861129461846) (lf 855784546461073558) (lf 855784546461073558)) (lf 6107619411) (lf 16980517101))) (node (node (node (lf 110512261243017) (lf 16711876792) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 1089543) (lf 56628540153895) (lf 56628540153895)) (lf 8523341879) (lf 52233044189211)) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 17114587351)) (node (node (lf 88520954929289) (lf 3162411) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 61029808365607)) (node (node (lf 86441664369572614550798358) (lf 3539287) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 1679505) (lf 14020088513050138345532) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 13422362629) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298414) (lf 120410684874907)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 13422960712) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 14967054497)) (node (node (lf 10404224882845128286226) (lf 3408183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 126456051843126) (lf 103916265447603) (lf 103916265447603)) (lf 6375989319) (lf 7584145449)) (node (node (lf 88521357631641) (lf 3375461) (lf 88521357631641) (lf 88521357631641)) (lf 103916399648939) (lf 990910679573217428) (lf 140203907735727)))) (node (node (node (node (lf 1597573) (lf 141303419363537) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3506547) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 999917878962176198)) (node (node (lf 1695879) (lf 14093884496544365527102) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 1187847) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 84022336846697872777953286) (lf 3473689) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 131954818023496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178595529) (lf 130857723052202))) (node (node (node (lf 1613957) (lf 811091) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3473789) (lf 99517413531813) (lf 99517413531813)) (lf 851282596235411612) (lf 16711885013)) (node (node (lf 1812111379) (lf 141304224751857) (lf 1812111379) (lf 1812111379)) (node (lf 12550774955) (lf 14228185172) (lf 12550774955) (lf 12550774955)) (lf 112713432342723) (lf 52232909938719)) (node (node (lf 7896026205551489900678) (lf 3195173) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 109962437656616) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 15839568068)) (node (node (lf 8117414157133615939732) (lf 3211601) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 136353804124246) (lf 101717107875993) (lf 101717107875993)) (lf 6107586579) (lf 15906676941))) (node (node (node (lf 237585) (lf 8389615707) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 1089553) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 104576584825608357357961242)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3309867) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 15973802182)) (node (node (lf 14966595743) (lf 3490139) (lf 14966595743) (lf 14966595743)) (node (lf 67624059232283) (lf 138553901154406) (lf 67624059232283) (lf 67624059232283)) (lf 1531274456545771540) (lf 69826572574767))) (node (node (node (lf 1417373) (lf 141304224522429) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 14362001413) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228358193) (lf 990912328639266970)) (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 14362484822) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 17248788697)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 8121098341)) (node (node (lf 725166411895472272) (lf 3457383) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276699) (lf 1761367) (lf 17114718415)))) (node (node (node (node (lf 1335443) (lf 141303419347121) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3408249) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 999917328870719638)) (node (node (lf 927837191354318982) (lf 140203773386943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 828759099802173604) (lf 10201653272) (lf 828759099802173604) (lf 828759099802173604)) (lf 14161600707) (lf 139103053766813)) (node (node (lf 100615582834835) (lf 3195163) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 116558433779736) (lf 3288703017) (lf 3288703017)) (lf 972891882211803272) (lf 7315693667)) (node (node (lf 6241361941) (lf 3211591) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (lf 16174948557) (lf 68727060930661))) (node (node (node (lf 319495) (lf 1728691) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3383707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1135011022027194524) (lf 136903762026649)) (node (node (lf 5570256915) (lf 1157564759124410608) (lf 5570256915) (lf 5570256915)) (node (lf 12550758563) (lf 14630838362) (lf 12550758563) (lf 12550758563)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 125355600674856) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 129757741613220)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 126458467762266) (lf 136901614280873) (lf 136901614280873)) (lf 14295916691) (lf 139104396091621))) (node (node (node (lf 368645) (lf 8255135803) (lf 368645) (lf 368645)) (node (lf 100616656707747) (lf 11274616837) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (node (lf 67623924883483) (lf 139654083887216) (lf 67623924883483) (lf 67623924883483)) (lf 119311307530437) (lf 16175194343))) (node (node (node (lf 253969) (lf 140754468700348) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 15301640197) (lf 22542605918217) (lf 22542605918217)) (lf 175926021685296) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 3326223) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 15302008932) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 17248755921)) (node (node (lf 120409073885339) (lf 3522875) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 13893198023) (lf 8120999977)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 1540278906820018198) (lf 9372026984762097385646))))) (node (node (node (node (node (lf 286727) (lf 7584194641) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 3408241) (lf 3422904355) (lf 3422904355)) (lf 4094124085) (lf 119311441748119)) (node (node (lf 647215) (lf 69827243532351) (lf 647215) (lf 647215)) (node (lf 3288670245) (lf 16107217008) (lf 3288670245) (lf 3288670245)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 30238247673875) (lf 3162391) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1153043565163249824)) (node (node (lf 837756402579759250) (lf 3408193) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680279) (lf 138550948364346) (lf 34638307680279) (lf 34638307680279)) (lf 16040845519) (lf 8120770601))) (node (node (node (lf 73733) (lf 1085498367919390896) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3539321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 14564384969)) (node (node (lf 663569) (lf 140203706269886) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 12214255623) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 16980353181)) (node (node (lf 100615985488019) (lf 3522847) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 1486237360290627659) (lf 55531981545509)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530070) (lf 136353669906516) (lf 855785096552530070) (lf 855785096552530070)) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 1630343) (lf 17181909208) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 9150562459341049888920)) (node (node (lf 14161191059) (lf 3227907) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 16107044871) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 17114587355)) (node (node (lf 88520954929301) (lf 3408169) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282405043) (lf 139649252048936) (lf 12282405043) (lf 12282405043)) (lf 7315497029) (lf 7449927751)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (node (lf 1116994424628740248) (lf 126459138850916) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14698569875) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 1711436586065690684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 12214902838) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 122610245066955)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 17248805085)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387137825643986964) (lf 117659958689846) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5302214727) (lf 6913040425)) (node (node (lf 2214846489) (lf 3342687) (lf 2214846489) (lf 2214846489)) (lf 94905178124557991190806554) (lf 121510330671253) (lf 132507192058063)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3391859) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 122609976631447)) (node (node (lf 1695889) (lf 1720444884831944766) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 16912523388) (lf 101716168335525) (lf 101716168335525)) (lf 6644359235) (lf 14832853197)) (node (node (lf 47832447000599) (lf 3375385) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 17046683665) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973036711958) (lf 119860189937736) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 12396716465226540220432) (lf 16040681643))) (node (node (node (lf 1122437) (lf 1007715) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 119311441666201)) (node (node (lf 1712273) (lf 141304358969585) (lf 1712273) (lf 1712273)) (node (lf 11745468587) (lf 13422362631) (lf 11745468587) (lf 11745468587)) (lf 55531042054213) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3277089) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 98967321215016) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 125358687682646) (lf 101717107974313) (lf 101717107974313)) (lf 5839151171) (lf 16175177933))) (node (node (node (lf 6198790635083801870468) (lf 140754200232120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724199971) (lf 1106053) (lf 30239724199971) (lf 30239724199971)) (lf 8523341871) (lf 51133398278171)) (node (node (lf 14161240211) (lf 3293443) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 14967038111)) (node (node (lf 101715631349911) (lf 3195179) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (lf 14832738507) (lf 56631493189671)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (lf 51132995624981) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 13422862408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298398) (lf 999920078253867210)) (node (node (lf 117108525670547) (lf 3293453) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 14227767313) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 17248805073)) (node (node (lf 10404368998033204142098) (lf 3424567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973740197) (lf 131953610063926) (lf 101716973740197) (lf 101716973740197)) (lf 7449731143) (lf 8121016393)) (node (node (lf 10805829789) (lf 3391845) (lf 10805829789) (lf 10805829789)) (lf 103916399648923) (lf 972894631594852500) (lf 17114718439)))) (node (node (node (node (lf 1204359) (lf 141303419363505) (lf 1204359) (lf 1204359)) (node (lf 801734203301724323) (lf 3539315) (lf 801734203301724323) (lf 801734203301724323)) (lf 4094074925) (lf 999917878962176150)) (node (node (lf 1433759) (lf 141304358887647) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 1105937) (lf 97318121808009) (lf 97318121808009)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 84023517438318590189256710) (lf 3490073) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 936859236700815496) (lf 6913024035)) (node (node (lf 4093911069) (lf 3227973) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091763) (lf 136352864600136) (lf 105015777091763) (lf 105015777091763)) (lf 16174948559) (lf 15839346858))) (node (node (node (lf 1105927) (lf 811059) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 3506557) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913260) (lf 14564368537)) (node (node (lf 3422724115) (lf 17249050873) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 14362001415) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 69825364451407)) (node (node (lf 7896026205551422750854) (lf 3227941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 116559507521576) (lf 3959857203) (lf 3959857203)) (lf 13893198019) (lf 15839568036)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 138552827412566) (lf 136901614297257) (lf 136901614297257)) (lf 14430150867) (lf 15906676909))) (node (node (node (lf 368657) (lf 8389615675) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 1187973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 104576584816600607743361050)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 10200743953) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 119309428007049) (lf 3457327) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 15973802150)) (node (node (lf 10671579287) (lf 3178845) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 139653412798566) (lf 34638576115739) (lf 34638576115739)) (lf 1531270608053633044) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 139104127525053) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 14362386518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358177) (lf 999919527894007962)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 14630469649) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 14832836769)) (node (node (lf 120407194837147) (lf 3359035) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 109963645616186) (lf 101716973625493) (lf 101716973625493)) (lf 14027448519) (lf 7584129097)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 105015911211163) (lf 52232641470487) (lf 17114718383)))) (node (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3424633) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 14564384981)) (node (node (lf 1187857) (lf 140754603065566) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 11274616839) (lf 792726454291169416) (lf 792726454291169416)) (lf 14161633475) (lf 14832804045)) (node (node (lf 118207768879251) (lf 3244315) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703085) (lf 117657945423896) (lf 7583703085) (lf 7583703085)) (lf 1663051) (lf 6778806341)) (node (node (lf 6241624093) (lf 3227975) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 16174948553) (lf 62129722662957))) (node (node (node (lf 581639) (lf 1720498) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3408255) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 16711885001)) (node (node (lf 82814444134824463330082835) (lf 3162371) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 12913148743045081579550)) (node (node (lf 1261025489527685140) (lf 3227943) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3691405347) (lf 126455112319016) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 1892455)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 131956025983066) (lf 136901614280857) (lf 136901614280857)) (lf 14698602707) (lf 132507057823949))) (node (node (node (lf 630789) (lf 2072701) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3375413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 14966579351) (lf 3162463) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665770) (lf 138555109113976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311307530389) (lf 17114734831))) (node (node (node (lf 385041) (lf 139104060407996) (lf 385041) (lf 385041)) (node (lf 2751782949) (lf 15301910628) (lf 2751782949) (lf 2751782949)) (lf 175926021685280) (lf 51133398294557)) (node (node (lf 7822230218758660702340) (lf 3490067) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 15435874321) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 4899528773) (lf 17248755873)) (node (node (lf 102815008776339) (lf 3178813) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 125356808634426) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972619) (lf 6778593321)) (node (node (lf 6644080675) (lf 3162479) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 1540282755446259734) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x342e46f8d099436210a683ca6514ba091c0828d05805600a4681cced19f934063ef889e99ff14ec33b493f80b62944015802900060004524836b12be237c4bb89c507be0bcc12a893d127e2314464891d11ee05bc651808899e3223c35786b314f2339e346867099b323d44b4c7d901110e2646e8968810f0aa452e82470382041402d8003000229246788a75055229740e08105070a0e241c580871512339c1238cd919ba2a02043c08719a720c4016802919a629c42eb8ccf99ee26ea043cccf010d268e46f8a3b1119021e0f28a81048e05945298a4b00be016c528802d004e000c0008a490eb61d5c26984eb09e61f345368781150a1fa43f2809d15221b3c0f1888d08da28ec1e688df02da268c48d891d0a06230446289b3127a163c0438256999f1d243b4876f150a333c5364cfd94c233ee1b38cf992c233de46a8cf3943a210a667c1e50c4e167c679870b0d9a333a67acccd108533ce4598ccf9086333c5484cf194ca0464484890d118a233448e894102da05bc12a885d05f20bcc6768a61066e0f744af88df12ee3302677c88f152133b61a383af075133ae2eb8ce991b62702673c831005a00ac014862919a6337c5388a610bae0d9c672c9c119c727a44b34ce1946226ea66fc3bd10993376314884d108e1d5c1de88b711621f345308a8d1522223466dc41b18f93366314884d108e0ef445b88bb116229845468a851522106c66bc7cf18fa223266ac8d51376175c5388cd38b6e187c30b86cd0d862a4442c8a7899a3294c52586cd18ca100c0f188a7061a0272667c88d199b286c665ca3d1475331e269875a99771b5c30e495392a605ba65bc8c1129a0aaa154c24703820414016802b00520aa41418cbb021e29946638a89192a29846658cb7106220cc1b3896711b627042eb8a710c6a211c664c8b1116e2a444298a8c996f15841238c9514c20594529805b14a200ac01480250002292465b8a6902da0d3c48e83ad118a10fc23088f51522022417d888d1476237c4af836b080a106c54688b718db21f4200887b0d4e15746364cb7992a298465b833712be259c46f88db12ee27042038cc907bd332e64a8a61195a29a42038cb712c2259c46a88db130e270423e8cc9805a00a421f8447152222c445188470d8e18d453c8a710b5a175a663c2470f061dc45428cb915013316525802519870d4c1a88022997f286449f4cbb8552091c0e0810500b629440008a4914ea329c5448cbb14ca046464a89091216243453088c51192233448e88f7128205b40b7833707ba21744af88df12ee32fc04482f91983101c1ef4cbf848e329c54480031492021c12c876d0ee62a145368cbd8c5a323a65dc247049a2a046468a6d0f0a2a1465cc7dd0ead329e3b88ca7150132de64a83dd14c132d619b8366996705b442e816e99630f7c657c8df12ed32b61a783ad1953294c525845f08ba02721eec33707b700ac014836687b313ac64d43d3898a14721b0c7b310f50aa612381c1020a00ac01482f305520f641ed83d305060f741268a650ee22a2464a8a6106c2258446a898708f9328631c884687bb070417982a907ba0f6402e8003149232a46504cab939228845204ca99502091c0f28a53149600b4013810f14ea329c5448c8d14da1e1454287570eb61f343f287e909a62a4444687e7013a28ec46f89a30a06162c31488bb0d9e1c2a653c787191a29b24cfca19133d32960448c9f11e9328e2d686b109ba17e2650c259127a327e462894f055532762d385d6993716dc310861899331f944154c978d9a1c2a630cc6112c1254e49088cd12a60aaa64ac34707660ea2649c321150a32463148c8f9176211a646c4eb0eb50aa602e805b000600040b682a91242322e500895299130cdc2088362990f156403d4c859162320e321884a99031e843d1806698d7153c6354c7f8b6e188c30b4c7d866a28ec52088df11ae257c4c2896f06ca11fc09d838e98f71ce439b855b0f8201ea63cc7390e6e156c2644c718b0a31c263bc7fb0b0a027263ac2bd0f3131ce3ee879898e30c4c04e4c6f915e227a636c2d900f531ae2a8887898d320f41f7867098cf0ab41ff4c6588ca118c04e4c638fd622ac44f4c619462287262fc113022230224faca0b13e931762e98c5b89461cd262cc0cb107d315e23286e1114d31562de883e98a70ff40f0867098a306143384c4f91b227ca626c10f071d312e126838c9893037c623c5fb0baa311661c89c4988715743c84c4187f220fa61fc8d512c20d9261ec8d51376175261dc0d90ba930e646f89b89837003c1118c1a986f171c2e28022986b1a6c03d4c33885e3052618c35506ae008a617c7930f320b942a8807a985b0c3c10b4c2b848e086410b4c298fee1fd404e4c2791ea30960338c23918a23a2610c8bf001d307e29d8796983b003c60dc067117e28a44734c199436305e51e896a982b1eec3dc807a982714e436d866e9823114c4464c0f8f3a303620d8866981713ac30a4c0984a2094c603c00f0112230c51588f4980b2314601c8f50111300646b8a3297ff125c3c84bfd876a05825fdc5c10b86008a5fcc25f0eb52fde092861897eb09943ad4bf3897e17ba5f8c04d05412fbe11c873897db2d5c3b48b5897d72e8c3b48ba497cf2f9c5f4cbcb17a61d845ec4be797ce2f1c3b48bc897cf1d8c5f2c77517a1) (ReplayFast.packedGroup 6 0x356e45d88b1150a2a446a88d5b14c13546015802908360dac4af89611aa2258a6adc8b1152222ec542816500b629440008a49068e0ecc6ac8405081611ec534816d1952100448e8561054e231447a80890faa223417f8a431416255a6acc8b1152222ec5428d531aaa29c46abc6351099355601680291a81354e4dc89bb137a354646f88d511ae28ec4c38a33111a11f440188669a7f00ac01488b71a962a4469f8d4f14c20d9c1b58333066e10145348c6d94a600946364d4f916e35361d988489a9722dc5298a4b08ce11a404e8d498da2350a678c5f7180a043c5328a53149633c4548846108ce11a4534809d1a8a2a342058843143a287c46a88d7145e2624433847d0f360c5c4048a8511661fac2cb88289a8f08e439b4d458da222b46a1c7f5113d32d6263807a8bef30140828165021e299465a8a910382017c02d8a51005a00ac0148a4919e22a2469d8a611a862a3420d836b12be25844b1896711be235446b88db1476261c51989c1111a223c23e88690bee1aec35982f10bae022434488f31452275a6a1c1051a76298465a8a91005600a469f836b06ce1014203833307fa29a26a0c5a50bad34fe4b388db1382257c46f8a3b116e00b4014888f108e17dc31a8d3d8bae29c269dc34707660e9a678cc0502ca00b401488431436287446f88d5147626ec44785f70d66175c53c8a710b7233c269cc40b10d134de4588a531496228c45086d10da602743fd83110fda2a041d58a85076e1db452e4d2d91b2252a65accb5151222c45298a4b114622843698c289a4720ec4af8a3d141932d665a8a531496228c45086d10da602743fd87ed15021da45424cb5805600a445988ad10862a145468a1d143e235446b8961131232d4534834f074e0ff4202836b08fa298419083af14b932d6015840b191211f4530832119270d1c65a8a5c980b324c53a8087038204146028d2d1511324e649808703ca348a69ac6d51a6714e433b4d23906620c453a81c102ca041402d802d005200045248d33152234446918a710bae26e446f896b071a299408c8461121229a4462885d123a05ba699c85310b22a3453c85bf0d221b0c3384d239a461b3453c88a310aa22b45464d31897617a2692c7c900f5324e6498d2d1a4934be4af88df1476222a696ca751a5a34145484d2d8382016c0008a49088e11340b68119123a28ac4844d259926349453a4d2b8d5e222a694c7e51141349e278861c9a4b2a2404381c1020a3012691ca5314961b5c690c1e31852229a68fca1d19a328c45174c05887e07940158029004e11e423b8843143a288c46a88d912c2252c1b5828b14c229746028a65068e32d61d783a6980b059402d8a5100022924226844108922a44534816d0692334448e85611809325e665895e992729d464b8a89010e0704082805b000229246498a6502322424462891d196a05b268dc623109933161db8cc4996b32d452e8d1f150234661e6802b0052009c6828d1b14c20cdc1b3896111aa251c68c4d1b8c52292c0128347192a0ecc1d3826d04d6346a68fcd05152200ac01486291a3a298419b836712be237c51d8d1f108d34761d9884c996b0edc65a8a81198b09941d48cc509e22fd264ec02d0052327265acd0515220edc1e6802b005218a468e8a61196a257c46f8a3b1096347e45d888d0f9e2a1268ec629076e292c0128347192a0e9c130825d1a3711c4689cbfb0d9e185a649cd1314ba346c5488d1d071a20e4016802b0052009c649828b128a251c46f88d5147626ec2eb8a7118fe1abc4474d1d8056009c4b588df128a346268dc02d0052346c4a2894711be23544b589bb071a20e42eb8d1114e1346e01580271a33324c1454d178b6e186268ac62d108d344e3148d15066a344a68ac02b00520e344b588df12be0d9c689ccdf14c134163148c9b9162211a64bca75010e0704082805b000229246828a650232242448588c51192247447b816d192e326c5404d038b6e223c30f8ca78d5e185a64dcd0314ba326c46f8a3b1496009465387830f0e09ac5428a6d17f613ac3aa861d0f9a1f9435788951521340e1328ced14c20cdc6814d118b6e187c687c6cd0c2d340e015802904ca340a64bcc9714e934363b88a5c992f07943b4876f150a29b4313859f12d22a444598c969937294c525802d005226e43c187710f0e2a145408a6d09d6326c3aa8a710fd21f9c2eb85a7013a168c53c86d90c3925a65288a491086286c46f8a3b111e22342b889689a0b341441c884319df00b40148a1b143a237c46a8a3b1376175c53885b70c3e185c35786cd19dd34161c68ce79a1625aa49fc6df0dc20272154c5b704ab187c30b40878382041412382a914ba021c0878a6504aa24fc6738a89076e0ea41a7884914d2215c42d8a8d115a2a42673c83314ca29741238d0487af16e4673425594ca2974123805b00060004524843f05f2095449e88c5123a05b41eb83cf07560edc544802b19da2984683ccf906c524fe08281c10552021c0878a6514ba091c01580291a0e2a241db8c9507560ea45308333069e2124534840706d624fc4af8a8111be1d5c51d87cd113222345484d07820a07041548087021e299452e8d070666091c02d8a510002292467683ad14c20cdc534816d195a118448e85611522231447a88430112286c17d89a29a0f0aa4043810f1a0d)) (q (ReplayFast.packedGroup 6 0x367468e49ed8836364a001ca75000633246b649418b7e360a001ca750c52000a2fbc8390bad000e00188468717125427b400394ea18a40014087888e11345348c9314c9000e2fb8003038e10fc53a81051496294401280011492111c226844f14d2299408c834f1a760e9c48583ad14c20edc464824714ba23dc043808911be0e2c51d8945150209ac5fd883e919b0cd41b3400394ea18a400185f791622a42001ca7500b604140018a71116e22ec5468a8504b226e446f8a3b139e292c0128d53111e223420586af0f9a29a430b85a30b7e2fec53c8c750cfa147c32b4259805a00a46c2400394ea04145298a4b0052009c0018001149216dc63f86190d5e160c4f68a6d0bee05140dd88bb0dce1b3c54285e9013a125417484f70e7e33745328119198a0f544868a5d195a2334534894104b2346266ec78514ba098c66e45f78bee243a4f6c6af0b6e00b401584eb1502223c51d88df13da22dc45d86e7151a2a142f484c514fa1c3c3ce873099ab10ac43f4cb3830a100a4bfc7bf00f525263d58826928b1f5c44543d594a6292c012826d04d60f5248dca2112910f56689809c87171abc35b8d8f0c2d021e0158029004e25144af828b08ea0daa02ecc0110d1016e0828029004e0704043838b19aa043c5328d7f1966246c460897f02ca20cc02e805b005600a401381451222244c46a88d712c226241b38a611a7610fc23f840507aa29a42128d9b10a62a4266ac38b14ea021c0828831005a00a4013814519aa24426c7c5bf14f10e2e043838b1b1e2a226c0c4c50e6935c63df882c879f1f0c6c0438b810e0e2c0878a65020a35c421f8d3b079e2982600cc0112c50f3e21f81651b2610141e78a691b470d3c1fe4d718716043c5328087038235c26d0cc011379367631a8d999aaa29c26b8c029004e0514487891311be235c51d89891ae235345308d931b3236745484d9f84ca1d5a6cec165080a366c53484071a9a29826cdc34f08c20ff26ccc0270052051448788df1476244c46b89891b3212026b8c16508fe12046cc8a9111522a346b8840b08c229a26ccc05b14a20004524888f111a1aec35982f11ad50e2e0438d8f0715365e36f87f9113d365627587549b1f00a40138d7c923b1e0c52e88c584ca33b21c5c05b03820004524838b070a046448488c5123a05b404381051512363c21f83cf1a7629846c9c02b0052009c0a2836b1b0e24426c7ca8900b607040008a4907160e1408c8909118a24740b68a75010e363a6c8c30f013930e661c8a3a9b1f00a401381451222244c46a88d712c226241ee8a611b1e18a46c64d8f88fe102c45b8a8c9b1b0ecc4254d8b9b0e261a6c4c91711b6289442145658aca222a6c3ca3112c136162eb8c9d0b4629e46c1c6c30c2d36063e2807a9aff2a246bec843028a28946bdc9e9122d0e2e1c58a749af3131439c4d7789d6186a6bac4c10bd135ce4b58a3d1309359646b8a1e9ac72564632ca2912350e2e5328087020a00b40148027028a243c488891711be235446d896b147626ec512838b087e358c4218a8918ca2a44447838d0d5e20e46b24c65887e0e345298a4b005a00a441c833d18c9359e0f0847298cb175c5348a7118ca1b7c63f4d63887e244c46b8989121e237c51d81c11ace2a3421f8a531496016c5288001149211fc240840b05da29a40b6891d118a23d4044856118ca2a44614c88f0ae2223249fc40510f90e2e48b88db144a244c46b8989122223544dd890f11be28ec4b58165020a00b4014838b18522a346b18d731226235c4c4891111aa25845298a4b005600a46b8836b14c211fc2208a69069222844518403061a24fa6b1c105005a00a46b18d7395221134447838d10861abc41c8a891acb175c63f8a709ac7210c4588a88985305946b18c29152211341c68333066a0cf45308cf114d1358e6b18a91089a3594240438b8716359c546891311ae26240b2847f1ae3101420d840b14c229a46b7c34907f9359e48b88db144a244c46b8989121e237c51d8d6710862a246b6c629108d35ae044816f11ea35a6515891c9853294c52588a111461b846144d67890235946b18a909acb223445c88051509358e4548843151132ce02d80011965358613282391502352e3b08a7c9a8b17dc4af4d3790863486666888e980b17e42b7888a92971f4c44545f791be28ec4474087980a043c53281e502ca04145298a4b010e252c5448d450bee2a3442a885314f22a443638d20929734dc6b08d4b12962a4269bc833005600a469b8d3b152229844298367151a22dc6af4d459a8a35865468d5b90ae214c5348461152135165298a4b12962a4423384691953351404e494b90b621645348a7919521a4436285390ce517de419802b005217dc67e8347074e0ebc52e87830efa2a1453e87bd10f60dcc39b45f7906600ac01488ad10862a4450e885b11aa29a44b0834f07fa0d9c2158a60810f30140878a65010e04142fb847908ee252a69fc28b14b933c621583fc929710fc0158029004e252c4218a891a7629841b589611abe2354458894715220a2c2238a5d14d20edc649c34f074d252e21f802b0052009c50e8a2311aa23644b0894b06d60a2c6498a608bef17dc602810f14ca021c0e08165005600a46788a891a7e2a346ad8d4d14c2357c20d836a9abf259c46d89c11aaa29c46aec635108d) (ReplayFast.packedGroup 6 0x16e43384dc190fa21ec35583ce9b7f214c4348a2d11be28ec6084d718b3a35c26dec265054536ee2ab85530e6936e6134875a9b6f1fa46dac2690ead36ce635853c9a1b13cc6864db18ab213226d7c5c109e236bc3aa861d0fd21f9c096809c9b5f008427887550eb61fa41374dad8c522eba6d5c63f0c522e326d4c559099d369e6c18da7166a1de45c84da78f0a1ddc59e4da58fd220aa6cec0ab015e2bd4314870a9b331f945804d839b062f226c9c033006a29bc3bf8d8f8e7229fa6c2c0490289360e5ca877f168135fe6b08b930efe2cfa6b0c7650ece2cd261ac69d1869357e320870a9ab713a43aa4d178c4a345a6acc0f50d4617ca6a9c7dd0ea90f561ea8a649aa321644f74d4f905a34fe18388229a7b096c1504d1984ba0ea24d3ca0b134d344e2748d0d8fce1d52681c79b0e6933f61a4883e99df091c3af4cdd84d60ea2669c4d30ebd332626285f2998b0bc42404cad99c22872654c2e100f531be226888c98db091c3ab4087810e2a240018a5918de31b2649c3bf109531b64198831005a00ac0148c8314c20d9c4b388db108e27046364c83877e2122637ca891992021a636c63d1a7927ce43289a3999628b2483c7cf1345021e5448087000629644838a6113e629d4641802b00520ee4532833506ce259c46d89c1108e18f46cc4bfb8fbe31ba528c59f0fba208a4f9c00314b218c442340879512241c530810513e622dc45d88b1151a2a145488d51087e021a4b0c8d512c232224f9c00314b2241c530802b00520ee41e08a6514ba0cd41b3896111aa261c45b88bb11622a345428a9108360c84226847c93df11344474977995617e24b4ca211391251e62285f8923b28f44e2490780062964464c3bf0acb190c426405f877e016e318884c8007017c0878a6500062a24082802b0052016c4198cfd10861594548813914a6292c50e88d51376355453888c91ab611a42338ca915191596419882f005600a442d885310b229a45468a7919fa00b4015842b1086287446a89bb13de3554538869710fe1e6c3d9873114f9016e02f810f14ca000c544805b020a15944838a90922f1eb443c4907827200ac01480271086286c50e8a2511be235446d897712c226ec4f78a2f122e35540a28a7103ca241c4648a6106ce0dac1ee8333106e101420d8a69151a22b44a3490794a6292c234846108ce29a404e86d1120e227c2bd87090cf21a8469c8a8c920f10fc4568899151a102c43383e311b31e6c2c7c2a70f2515960018a8900be00ac01480271086286c50e8a2511be235446d8a3b12c226ec48b8d55028a29c42c7836706d60ccc23b85648b1f000c544805f1086287446a89bb1aaa29c450d88df1476043c5328139020a29841a3858f11930d1c5298a4b004a0e9c1d78a5d009e1e0c3c3877d150a29b453e86330b3e0f4a2c7c43f0acb223c3598a7908f316e441f405f94ea017c082800319a62a2202fc10500062a2453a805f005600a40138843143a289446a88db12c2245c1b58367028a11dc41c8cee87ab00ac014833519f5096611c81198f561cda02fc003151229d40828029004e017c08c8a911b1205140f289f28233017c0018a8914c211e4532834714ea04140168029004e00045248843143628745118a2511be235446c88db147626ec4d38917028a07940dd81191216232447b896915020f5453885db04b2175c64e86790c4e168c53c8a6d0d86324a02fc003151211e45328a61020a017c54888b3150a1da448e8a8080bf000c5448a6108f229941a38a75020a017c528802d0052009c0008a491086286c50e8a23144a237c46a88d911b628ec4dd89a7122e05140dd8119120e242c46088c9136623dc4b48a8107aa29c412c85d70c4e1bac2d18a6d0c3a134c281856518da163a2b2c5630ac90f562db8d030c3e10fc30b83ad0d960f524b4c34712d210fc1d383af1a1911e608280031512042c23c8bfa93e7210c6888a710d9a00b40148027143a288c46a88d91376269c65689f293bf28a44ef4bfb94ea00b40148027108628745118a2511aa236446d89bb134e245c0a281e517f62a443668d1113e629c4656c6270bae176c53685a30cf2324e30e870909a6162c2814bfb9086287446a89bb1436237c51d896b14ea11346778d03107229c464e8bfa98db13ac3c08a6c88f3000c0858105151229d401680291086286c50e88df11aa25ac51d89bb08f2187c3138a7114da175c64e883917f62a44459878115092fee5288a49089a2234447838d0ae21afc17d88fd93ce234e04488d311f911e65448843143a23544dd8a1b11be28ec53a89f31522113423c49f39a220964538447984b2340c5384003820a000c087847914ca27cc5308cc9106600ac0148d5f06cd27ce69d8d5b1a9e2a324f6c41107c111e60828003021e299423c8847005600a431a8a711a9a29846aa89bf1382236446d89f312ce0dac1b384050836101c1998837151a29a44a3ca53005a00ac0128c6d10f621f40d3879b0aba01ec39887c914f911e6532802b004e22dc45d88b1151a2a1454889ed08f2298469d8c95068e0ecc68e843f048e18d45388d591aaa101423d89bb06f623544a3828b1ac2297223cc02b0052009c20d836b1aa2258421f844708f223545348947069e0e9c1d683b7048e34fa4f6c8b7151a00a40138145122223544dd89ed14c2))) (q (q (ReplayFast.packedGroup 6 0x1f3473dc8651346222a414ce7b160a1b3473e8b0d1622214c3578679015e02b450d8a1d11be235451d8a2f111621943e6879b0dce20a273dc6cd1cfa2c347438b091622196c357867910a616dc7458a2d11be28ec44587cf160239ec746c78115d93a2e6e78e429d0f196c3118e871d131b9c4254e878cb61b345888e7d161a214c2db86af0cf20ecc570841b10d228b446f8a3b111e111c742cae91d070d3c41f4e81815602a40928e7f8772058273ec6a10cb539ee31085b7015e02a454c8a5709d60f6428a812b096e008c73cc351107d39de19a83629ceb0f241bf4e47878a03dc1e4465b8cb61b347234e738c62324a738c8310ba9368e5748da315c939be05780ad116a20aa736c7cd111539ae2758b009cd302bc0548e6789d618b428d4e658c5a2132731c0df06cd391e37286e71c8e211c5844e61889a27bc72fc38d1cbb290472dca2112dd391e7238b109cb3037c72bcccf0ba939564e78a3b1ca7194c4458e518a3e393e3e687909c8f196c3618af910b22bc42d38e470d5e19e468488df139e28ec32a865313de222c44781650a3e2b943e6843f088e2ba41a783fd10ee1e42726cd091c97237c51d89ee9c9333c45744e478cb601b403486c30d5939164e589e912e5388e4e38a31141d387e2d284d9095e31162fc8c450ba5235e45487611c3e2c1232dc65b15e22bd42d286af0cf202ac05486e511ae388c58488431436287446f88d5138a26ec70580d302b62b6471780df15ca390e5708e41868e20fa71fc82b105a1f943de8b010ec62bf2712c40510d1388e37388469c43251c7054d0b84420daa624c5a51891235e0828af115ea169435788d7161231262fd88db9a16271246bcaf10cf21abc37388d715c2041457a85a511b6312456c48db95c202ac054806914ae236c08e83b90202058a46dc10515e22bd42d280ab0152022c54c8ae5026e0cd4060816307822b74710897311b6272c2fd4e2187220e3c126843f089a2c045888c478fde228246bc0ab0152022c54c88d7188e2c246c68135077e058a623c10515ea169405780ab0152022c54c85fb138a237c4dc85d30946311c09a816307763882623c4a3188e0d347118e2515da12bc57e837f047238e63c38adc9c4b02bc054851c9c4702bc05483af1c432b743c3851d15d9311e05580a901162a6409881370762058a46bc10515ea034c2d28c468cb72bc457a85a50d5e19e405780ab0152023c0458a9900da01a452b865b0d5a1b8c71188ad0dca235c7128105019a04dc7148023093a126428a8aed1c420ec40b180d3188d388605580a91c42058c1da83b915ba1e1c5844e2b923a286a712caf1107a389405780ab01522a6452b8e2b15b2056c0638e210046324c1dd849d09322c2456e85150f0e2bb2715caf1107a38947158e0b01a6037c5708e39070138f64e5810f08820cf446d8973071d38e643d806b14ae387c3d98b0515fa08fc1de8e2d8eea2c22715caf1107a38943578e2b1372237c4e28e2c9c5726e446f89c50d5e227457885a5015e02a42fd85f9021e134c572839d0ebe38aa712c0ab0152212c0b08b0915b238946678e0a9c4b034c06f837d15c1235e32d806d00d21b94356808b011e1b8c4568e23107a2bc457a86af0cf221dc46b8e251c722b6271dc73515f938e60478dc91c5a271446f89b91c7237545704e39811a01ac71c4e2d9c5a228271cc42b1c6f0afc3cb4e358f062c12716c5a51c5938ce04580691c63033c0c44e2f821e17ea716c0af015217e426987ef1c572c0426c851b15d938a60458a99019a04c2712caf1015e02ac054808b153201ac52b8e251c42056c0b180cd026e008c1da83b9093a126411e8b090a2a1cec576877b15f9389657a80ab0152022c54c8e2502b6058c06683b1026d38962d280ab0152034c71248d795e22bd42d286af015602a446b8ad91c52034c7108e259c160dd44dc816111be04147124e29815602a40458a9902b6058c1cf80cd026d38860348a57018e040246bc06b00d2235c5848e2115c210d406f84611c162b94713c9b9021e237c712c9c50bf5235e202843f11ad3846708836491af210c50d8a1d143e237c46a88d7138a26ec4c485fb1c1604ec23f4e238042007432d86cd0b913886046808b085636342354e1f815e02b43ef87ad105138760828d3b15c9386e3e688269c331b1c3844e178b4a174a70ac0ad0152384e1db8dbc9c2324744af4e0f8b8e061a706c3bd1091382e2d285d49c1309ac3af4e0784d61d6a702c77b15d9380e348887c9c0322ac43d498d948e11fc46ec8dd131937fe19e838e9bfb0ecc1a3837a9bf716bc4604df9821e37de220838e9beb22e443c4df38b5216ac60e4df186960d34011496b92d628f44874def952a294c04f80d701ba30726f6c44d072514062fe8501028137ae0f480db027d230e51588c2984f309c0444de989a617f26f3c10f0bf9379616682c90905378e19a838e9a83037c6a04de1880e11fa6efc337080e0d8a64cc0af015a22ac64c4ddd84ca0eb26edc8e700cd376635787089baf1cb42eb4dd58b4a308606f85d4918323046104dd389b217e26e8c775160928de51b8ce90ba9373e20d88689b9b037c1b24d358b7e34d26e5c0890fb623ec4f28a029b9320fc24f8db30cc221e26e3c4471121371651489a88873125c2a684ce886f10e403a84369b87) (ReplayFast.packedGroup 6 0x28c45178dce9c731dbc76a4c31961216dc58686150c2e13ac5768c311c722b82618c5b70c2a13c467b8c309dbf288450f88429863295c54c8e9d15d230c441f4e39820a2c345848edf1c713b865188a2f1a7233f45744edf815a02a411c8737054a0a7c3cd83af048e21945728a331dbb396c6f6496f8b6e02bc055870b117625bc63f4edb8f9a22324b7cb0510aa3b6c574896f1b9e33f4570496f820a2c1442a896f1d062b924b7ca2d147a28ec5198a2112de11341c9888d048e1f343e7875716013b6e08284471a7228cc5168a21147a25bc51d888d0f9a1f3c5808757109a091c1d0839315c9237e32d80af0ace02ac034806d19c61c2c35688df1c672c4445888b316123b5c58248df95f2159c034806d19c61ab433c88df1c65272651089c90bf1237e2028af50d66220c2d68b0d10aa01ac0348869146628b45108a3d1392273c51d8655111e222c0b2843f0f9a0f4c5768edb161210ec21e88df069e20a469d8e29107d3b6e2fc876f1db3134c3aa8b009daf1e0476ac3d315d938ce57a8af90d66220c2d6806900da338c3568b0d10aa19e47198a41147e28845188a1f145e274432a816511be34e4574834f1b9e2b8474783b306fa178c41f4da3887e11342238da29c672be45868855111e27bc21f844715ca2ba41a78e3307f939ae05780a90ed239ac28d4ed38f022c22768c4f10c290f4e05780a907a53b3626985f899c7338c7664a0994162822767c8b70e153b36047806d0f661e4429e8ecb892e1cd2671c56719c62c24764c8b7108d39be61882be99c71ecc6718b050ace2be405780a90cf23b245808e6f16221a8457885a70e6a128c3c08aed0a36134c2758af50d663112656ccad0ba539be2b3865b015602bc7374ec999c6159c32d80af01560234047873f0ffa39be456870a9cdb0d3441f4ce38ace196c05780ab11721c2a46bc5b70c29159e32d806900da1bd42b38af51b3a187c58486ad0dea189c576877b11ae2bf24e0c9c119c60d9246bc8e7015e02b43de882c90ef111c44645678dea2be432d806900da19e42d68567161218d431f8af10d5a2bb443b8afd095e174c4dc8a3d1476235c58888590d6639b47378ebd8eee2c1246bc89f0fde235c5804e9b8f9e1364745c977111539260878e2f089a3206722838e90ef159c584806d00d218d4356863f15da190c56c8af115f216b437a808d011619e443b8b1110b21acc6408ae11a9a2b94239810f1c5e11344e389cb146227a44e889730caa0e3c0b28333067a3922640c0df1c1626e451e89c5147617e426984d9160239b43aa48778dea01b40348567161218d4356865b114610fc3218ad915e219e443b8ae908c22b946408ae11c6f10ac1b04dc9803a00842e44c81821e037c19a8e0b071e26ee60b89b890ef196c451808d011619e41e6846b10ee382c4e089e912ce35345708407066e0d9243bc08d00d6023c06980df15c20ecc1a3837d06fe21dc1198dc91c6d159e57c86f50cb601a403685670d662c444dd86ad1d9238fc3b48b0498bf0e3c62f838c91ef23dc04449bb95f2159c3598b110dea18cc47449a98fbe2292474c0af015a3a6c47448f5821e13642fe48e995da239e3c08b048acf2be42d686f5152a027c52986790ace2c4442c8843143a287c50d8a31144228f44dd8a2f13a229044e286530caa222c44785f90bf60bf42b781c7091a022447a8a2b11d226ac4738af10d422c34745886510d22c140c88c8091cf174c2a085248acf2be42d686791086287451889bb0ace1a8457885d30946239c3208ebd15d9239e50d8a3d138a17e426988410bea02bc05485170c8d159e57c85ad143628f44e285f9143a28c44e88a2f013e294c33c8b0d10aa219443486530caa150c0c882d10ace123403388e7145226a42924d9990561dbc6cc4ec996023b1e3f7889e9c7f02bc0568e3e9d8b22ac6804ec3891a1492760ce5d071d3af63b78781160232645824eab866a3a8e673838e91ab3aac44c8679011e01b40348b0d1d7a2be4356885511622c244218a1d11aa28bc4328dcf0f362b843c883491d453afe2db8c0a9d7b3aac44c8a9914ae3af43308c75186d3af632d8a9914ae20fc61883f519fd3aee4c3847e9d5722c47554eb984321ce2755c65b1d56196c75bc8a7160a2c243f78eb58ed22c02759c83d0a76307c1fc86769d630af42014eaf99ee21a2756c78f08053aae3ef88a69c6738cc41f4ea981a60d9232dc6e70cb520a605580a9077e18f4748465b90522c246ae865a9d4f16b47174ea58b4620fa74fc79b0e6d39f642a8e24913b04ec1b2482999ee39f458688290cb619e4047806d1a722ba474f88651b9e21a43cd8ae1080a0d2423c889d0f223a8e29e8ea18b7620fa44ec349113a20fc7198d6e9d3f20a473e8b0d10aa1b1c57c4d3990ae34e274ec8571b9d33de67b8a2e9d371f7c41548299052196c047808b0d1a1b8a414c6e710522b943668e7d161a2c4432d86af0cf23a6458486e51d162c143ba8e9b15f93a2e42980af015a3a2a74dc8531c96214c05780ad015228b4432879b105a2c143c083d315d93a6631188469d2f28e41c483629d2b1ff43c848df95ca2c44429808d011611cc4f78a3b11be28b443484050836102c5708d6f15d13a4e5808e6915d93a4607b81629d0f268c434482990523a1c747c84316113a2e416882b0f36)) (q (ReplayFast.packedGroup 6 0xd3c7a74fbf8f6a1cda7dec07908793eee279875e9f7314e43c84fb7904a15ec4164fb58a721fc43c84fb3809a146a7d8c5390b113e867d088429f5f01340b14fad848e331a7d5c78b0e6d3ea61b189639442258a7d3c6b3173d3e96261873c9f471ed43c8854d0e693e865178a1c9f3f076c1fe4f9d8b5a2e727cdc7af0f6201ea7cccc1510f53e5e15a83fa9f2b067443448f391e602227c9c6cd11453e4621188689f1f0bf417d838c9f1b06741b248ef80ce27944774f8b8d6616b42fc4f89907a0ff27c3c8250aae20aa722c335021e0e4472285fe9f0b214c43348c39186003a611c0671846256a4cbca19132d3e0e17782ed07193e0615d83fa9eff20e4717499594562652427c645109d3df606181a302013dee10682429ef301340ac4f77842608441fd4f7589a61d527b9c04d0c8a05827b8c10f16393dbe026851c945f28c451788669edb19144264f6b8fde229a7b4c7cd0ea93d9e2cc87049ecb0af41fd4f6389c618627b0c4b90e693d7e27186149ebb214c3ce88669eb716b45cf4f598f5e1e427abc4c30e693d5620183fb034a30ba7a9c7b30f253d463cd879292ff1f044bf499b9452266a7a7c26507493d3619e845307c13d2e13583ac9e9316e434b887d1b863d1e33782e5034a31ac03d4f4589d21d6a7a1cc811bcd11be0ee81e118fd11b6237809708d93d0622d8f3f8d7a223a79ec321088e11f2718c34f107e0fec200845f1c613cee27a85770b0a209a79cc45f18e1341e4198d069e6f1aac354807a9e6b1a94353807a9e6701dc03c84349e6307842384f2f86fe0dec0d780fc98f331e4796c0350e713cae19e8f2988820e32507ca0f10753c9e11687369b2301146c84f1d8fbe3c723f6c7ed08c62282792c3270fda20aa791c031006a17ba790c46911453c7e16e84349e3b22bc78dc6cd113d3c6619b833516c13c5e2db86230bd93c5623486e111453c4e0ee861c9e23069433a48f3945223ca711c83b1c4617e2787c031006a17c246acb011e1e2c446188afd06de2c2432d80af015a023404587750efa2c1456e87e51056229c3ab826511a93c3e5808c31161a0dbc5848afd0cf2214c3ba8b051c663c3667b886493ff28a44ff4f098112045447c8a0112193c1619b83629d9f11841d64d9d9152227a620c8af108d30de429886494770ddc39c436f86de2c0432d80af015630dc385863f15da28ec580876515fa02bc05687ab105930de50f836f160217d405780a91532023c37a88bb160a30dc5768c410ec22bf2620c51d0a3612e427d4c3786de2c0451dc76b160927164dc810f147a27142fe4949815e02b43ee8948937b18e41e9436f8ace287c32d80af0152295c03686790d221a345868af10b4a3c145888853137a2bb431f851b0a3a139425184cf109a3c241b749bd943e196c2b38f0516221a4458688530d1a2bc42d285f5011a01ac54c808f0cf213f462087cd0fba2c147858afd1d9e1bd4426836f146628b45108a3d137a28ec61b888d15b211346ce436f94ae2a641b74ecf90a602bc0558a5715321c2c3218ad9109230dc4de8a2114660dbe432879b0e6e0dbc7674c3794ae2a642ea85d301be128c61b8ae09e171e7425788651e1336842e94f07944226f2620c75509ea00842e2853b0f3219dc62082be9e0b22c476349f1944227c261bc73906df0dbc1198c37107d36761dc8ae4922728844894a1f8ace1a446ce8a1f161218a457a4f03889a390a46ac8d508d53bfe23f8d73071d3b8619084809b3b196c57a8a1f1612159c2df8617020a18546ce8ae5161a02bc05586790e1622ec4588b1110a611347218ae11dfe22347708a3e9dff2c142df87cf160213c46f84e43866a3c046e74d9d95ea287c58485670b7e196c33c868d0c5236745788e8111622b645888b0d1c86214c20d80df1b9e28cc51089bd12c60d9441c85d4934b28844d24a1f95ea30c450f4ebf8c423afa50fc843161a287c77f8b1110a619e450e8a31145e159c6e78ae10b7e390250fcae51dfe2c442268a1e9cdf252457e4a1f9dfe2c4458688530ace16fc046806b14ae2a6433c8843143a287c5188a21145e2904432888d0f361f347374f019466396c1c74975931e25d2737c83f0f221e4c29d82151cdd3bfe77b8b050cb63bf64598d009c731d8c3b78afd15da188471c4efb8f663aca77cc83f1987295c54c8cc29def237c77ac6271d193bce00f84f1025e1872778c5bf107d3bbe19a80df1ddb106c1b24eeb8f9a1e4a774c4af0bb537c652b8a991be220fa773c333107d3b3e6e78ae09cd70e3c419888c9c5b11345724c318d22159a46fc7811cd62bb22b3c65b015e02ac034806d0ace237c57e8c310d5a1c2c45c8ecf1c5a2c12618c6a118613b963f2889e9d2714f43c84c318cb602bc2b380ab0e16237c57c867918623b945844c3195fa22ec6188b0515ea1ddc3b08e929dcb196c057856701561c2c57c8b0d10aa237c57e80a90cf21dec3ba876315da2c14580851b1166134c2758b1115ea1acc2d68e3310ca27264e48a329cab056c56c4e33815e02b43cd8ce38fba209a618c5ad161a215457e806b00da22ec4588b050f962c443ce86b310ca28b451e8e5492df097c3ab48df8ace196c05780ab00d201b467186ad0e1638cc2b38ce300d201b43568af9161a215446f865b0cf225bc5848c311c722c02771ca1d1dab) (q (ReplayFast.packedGroup 6 0x416e39c873520b30b8c11e5057968641145ec5055824a0e9a206c40d20a7087c1b150518f66414479b8878a0a31f2443d82e105ae1cec3c98797097e16046d9504f8bae0d9c75cc4a31d714136137904b8042082c63c50499956222a823c8dd148d4116190847ca087240c48f504188a60e3a81fc9b1207b28fc445503b8b0a13d281cc7b30e6940de2dd84bf094140d622b8455184d40ce67c8aa081cb03944658904a0630cf480b502f95422d1a816c3b9109540ae0b58c1ca05315246ed502788822dd257ccaf90036005c00c89d8a04b24046844a4b8642292a007c4b3001e2662811c337136140864218bc0a02340440b6501f8772212280ec85b10ba2f12485c90b11ed406e1a88270a0333f7480bc9b1147d405619b883b07122a82809c4b10ba535162238d45154140466b48c02a01f210c806ca1b19963f8a805d0091fbd2a862038aa0a013216c42c8b7ca00f216c7ef5005867a0e32801c6df0dc2006a2bcc5790b06146a800c441081611f27ffc2bd1ea93ff608785fe9ff7076c0c44ff9979e3fde3be8b469feb131c39d4ff3861a0c4410b4ff184d21d7a7f7c2bd1f361e4a7f6cf9b0f213fae3cc8a7b057d3fa602380430c313f9e58c8fdd162d3f962c184fa9fbf3f7c7f1c447111d3f860ed81869fbf27bc5b04f2d80663cb27eec453111d3f6e019803106fd3f6642b885317113f5e0ef81309fab077c09b4fd38ef21e0c5e54fd1869620fa029c0a900a53f3e590810f16d13f3601082150a7a1e627e1c5ef036217a262ac34d18a93dee09583a69de7215442b8b7c9d270b4c3c94ad5892e12ec55e4aad803a0d345564ad190ae3a744328acd8f3a2d52564c41110ae1e7455a8c0110cd2b16019803107052b0602380450ebd2af63c88a7b0f95293e1068a4e95731e4c39b8215149d2ad61108c8895632dac1dc8b22955b03c4554c37f06fa0b8411f4aa58b7214ec299865d099617a2550c337153b08841b14a99888211f254bc53b09412a3e31c884c94f71e4416c8798949f0b5411e4a4b867a1104126838d147b35cc23e4a3197fe131c7494a2b8b823bca011ca870045286653b8a18942f29cc50b4a1594ce2852509ca8f142528465458a10941f2a4c5074a0d94de2832505ca631415280652d8a0093f32a0c4fc49eb94fe27aa4f4ca5f13d1279653589e493b329ec4ec409d94ae02724eaca5713a9274652a89d0808300bc0204037949a00da4c1c025130528a60198f7a94430c047e14053805e014a027c02f009d014601780508097028401c804a813b293c04e401b8036027200cc0190139005e00b809c80472b240114a199572008a50bcab500452856554802294272b440114a11959a008a507cad500452836558802294172a940114a01953a008a4fccac5004527ae560802293d32a8401149e5955a008a4eccabd0045275654c802293a32a5c01140938126008a048c0910045011e0238022808b011401140418082008a01bc0370045260e5258022812b025401140438086008a033c98300cd003e4c1800e8113279404448cf93ca233a498c9e51261248e4f2892291db280447648d194022342465ca0111952576500895c918f28644634937943224da485ca191215240e50c890291cb286447249cf945627e24e5ca2b13b126ae51589aa929f28ac4a74935945624d24a6ca29129924ee514893a924b288449248fb944223ea4d8ca31141d124e5188492932728c44e84979946225e2480ca3d1201263e51e89ce839b263c0e640bf931e02fa4bec98f12f924664c789188ae727a42b948f193d223c24c8c9e913a9255e4f489ca85ff282c17f483b942e20ea493ca1510752496508883a9203283441d48ff942620ea38cc9eb0e3115ce4d885728927264424948fb9326124a17fc95705fd073649381cc91f324940e640bf920202fa478c8ff017d022647d808891db23e4044406791e2019a475c8eb00cd23464768066801f234400748cf919e003a465c8cb001d231e463800e9f971da43b88b4104721dbc6bc8b949b5f006c6d74c09807a302279dc0471e753bce00d8ef2917f00ac45f4dc790b6371a427c3c1109d3ce60238f389e970d447a54f7387823dca678c34919e138fe4558e3e98ef011c63b41178076045a191c0a5064507ae05181ea81cb00a40724c1190b63042112c02b0449089e0158226822b00ec08a4257807a095a26fc03f09bd12ce01684b28b1b029c2c6404b804e012a071c02901c53f264298c0c9f8f214c4464f7b85aa3dea7e1c0ad1f853a063188e808717011c1c54db1806a36c26d4c0351b5113ee02384fa89eb011c27a44f9808e13e227bc04709ed133601a84cc80a7010402945a1815e168207dc03101f503fe01880fe81fb00c407e410180620402196c0ad06590cae056832a866302b419841f5815607d2027c041009d0146020805098e3011c638412f808604ba098c043026104d602181348267010c0994275808a09d2137c04504dd04de0218136899300d426441038062040a197c0ad065d0916019824484e701141394277808a09da138c04504e1133e01a84ce899700d426544d1806a1342121c033048508fe019823e848300cc120423d806608f27bec0311ef910e601a84389f8b0e4c1c78247107237a66f4875c917f1c3c38a8717001e089c45f8a2912653f0e169832e9f83) (ReplayFast.packedGroup 6 0x332c7828365081a0f848d2821b031e41fa85bc337158e2a1458184071d92190c31a8629164e2e945d98dcd0d6642da8d8c6910e0e21e443e81ab05ca10d28d7c4950995463e8c78c02a35b16e434685eca143037c85051ab91fa1afa8c7d0bb120135168ba8d45232a2f6a6a2d1951a89460624d902d8afa13d26a2c8b710b60cdc1e68447080e35144478bc91482291c4b18e5b11ba3c141b2847d04f640145b7902d0c8618d48c7502d950e2c148168b2701be2e947889050a2eb216c8c08b4516862d042238cf5111a1f343ba9175167946a611381eb126224e28d3c6cf0d9642028c5d18b2275469642d8455233b1f544464d258f8e349232dc65b2339468e018803514e61a842f9465b815602bc32d870ca31f2c9c06f8ba4a31b1a848c2c5b70bd946068c09185231a111c8c7505d90b6111c4478a41148e258c82e51a18a7a2af28cfc033006a41d28cec0ab015e1c2a8cdc03f007617f28ccc8ed1806278c35f85a7184a12b433d85d2a32f237489e519590b6111c89d9047111d464e3c38b94a32314cc2d0518f9b0e261c8c7518da30a111c42d918d111a291c46e918f8f06415a8c6d1850f9a1e0c55091751795462e4c48987130a258c4bc8ccb081a3c148aac3e122aa0f7a8c4c8dd2275461e5508bbaa30b2f642238843143a289c6c3905d91ba41728c1c6330d1a16e486f4c0b8c4e302a82bc40720ad46065ef878317b5446e1a8911aa2ff104c8bec7a310cd45ee1678866940b28143ed4115822a17ea8bcc62f20cd45de1269004a2eb1ecc896d12d0f2545ce2f49171892e1534265516fa23217c28b6c2ab07bd45ae0828df6a2d3086484c51678b4e174a8b2c0d321d1458e26a914aa2c3034c2f8515f8b6e18842f4515d8c4a17b288fd11f03d5456e49089550e6e08641b480d90b9e05bc492808322b3082415550ef866e19e43268f1707c2034c877515792c60d92867c221219e42ea8aacc29111a086c0e282f71949454e668896ca2a3300474e514f98020d928a6c4c50bdd452e2d785f8a29333446535147941220328a2c9fb0f51450e0829088a28316942fc4e7f824a18c473f448f891e137a89fc62d181544f6223913b880e411289cc70f124944de31c90dea24344843375135898a44ce3d58734a2631cec897ca4f0f2d44b65278736a257171c1a9883ea2531da459f505d880e4172893c4531899449608a8600a247091c669512183b619d288fc8ed125d4476136875ea237099c1d251198346030c07d5117834617c288ac979130d444e6c38ca6881f0cdc2074d6b866e0d941f083df01b207146b54f8d8f6621fa207c40f1f1944462a48c24a21f101c1f0510d9086037c50e8d8720c53f8e42d8fe2a217001c15551098826219c16383dea0830cf4820510781de06d2882c3df07c60d140b7510395c2005c00d801914152ae655c883ea203210c50e90ff99a234e287ec5b70bdd43ee4d1888ea1f3070405c816ea1ef083c41f50f585ea0aaa879cd6902dd43c619b84111d3a219c2a48cb121d6064c0ce83e121df0d94876c96312f543ae34488d113b543a667c8364a1cf00644f450e580322842871c843159532c619b8cb0a1c307ec16282aa804f034c78b40038052009c0018140a0ff41fc60150df898a17a286ec21b1839436e2d880b90bf5436625f85e8a1af0cdc206836511a202d4490816ea1ab361c869cea90bd9434667c840ca19f03641b450c9866e10448668c29148228fc4b18cd112f242142068e9d07c21a148648c651bb5433619b841111da23cc49090cd1d3a219c34286871bb632c620682c71962257a866c337146628b44b18caf21920f82775c2a71dd5432e2df863120cd432619b908506ca03640b74c3b8b5630ea602c6bb1809431e2b785f8a18b1aec4bb8944a17b23cc85e8c02a1872d643e78b56a18303740a250bf90fa21ec3e48c34a17b376c25388c2a1771c4c38888c2a01f1abc80750b9843242b285bc407088e216c19b895f12ce361c6578ccb19d2261c1f083df111a223c23f847d038a0bdc2b8818d063a23cc60188d31252376c6b489e703d605bc35f80df0b62382c2a285d6a16b16a42d588c2a167128c39c50b18eaa13c463c50af84220afa653c96d147e0e3c4478105194d42b63d98736a15716945dc50a98c6240b2853c125214b18bc2758618a14709ac2799080a14312bc2eb509f87c242760b28670a13716ac06c8e56894f16a425385d292170e3c7c7890b022d4266251873aa12f2b9456c8e8115e942568448af4a1271cec53f50918f6621e2847c645108d42366c58364a1170acc3c950898b4a17ea843c5a51249421619b840f210703841b250818036005c02250598e721cd41059058a0ff35a44a782ab07ca02d40b7507d8f6e1cea7f0c7b3179d35ae17b8d6a9e8f21f443c8f470ce13c4634b88790f663c427a4d07707c13c4634b887d10f20b942dc8f0f1e923c440d7807b18d619d40618fe09e230b942dc86971e1e17b42f886390ab6132c03d84971e2141ee170823ca0f319ec809507792fa291a83ac7b30e75103619b840c934f1f3c6084915934e2452839c20d0e7541c62d485ab118141be357810518fd16d62da88c6a0db1aac60a506b95fe2b0c61350698f0e2e42833c1250c2d41962d989b0a0c7101c1b250618c4a17a282fc2190e6d41766ef828708f9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c3cd88af0e76008c3ce8a7ea4431e6c3ce9092a43f2404516521d8afe19d290dc34724330d3c21a521783b211aa90ac7f71141484e41e86231e45483e4548a6b14ce0ccc00a80130022110490786af24221b3450c521194ae00540098011021e0e3c4b989571c5e42242d68a171e222762907ca6714d61104454884b0666367431486350c7e29dc5398a6f0b4a043c1c7897312ae379c26c87ef150548360fa86ed03a6228a8c2c61f2309482e3db87b500f548261df920781ee0df2902c4050701480e24e857709f5480626d84dd180d47fe218843300f5321e43d8879086210cc6434ca990f621e439b81b3195147f64dc89c3182e24641c78477027d47e6216842f23f147ee4ba883aa3f33cdc03d855b10f147de788869710fa21e4216842f0ab601ea8f4c2e123d147d62d280df1382175a8f9c59f0a3547c624a84faa3df167c38651ed8b5a24928f5c7cd104947a60d2843ca3cf043c59651e5871e30fe61f896ca3c70ff416b8402a3c3102c5254f01821e3c028efc44d066a3c047e451dd883e07a424151db871e470422588f2a3b320dc1b14aa58b7246b434691190ce22a9433a41d58e061c340ea81f4a3af11841fd51d58e260ce44924c1b843a306a8e9c4210f4e219a8e8c713067226c28e7c3b30749473601f8c252385472e208867d23930d9467285d4a38f1b7c3fc88a6a38b075c09751c38ada072c60151c1871e0be41c851bf8b5e13542fe51bd84ca0edc15051bb81aa0cec1b24cb58bda17bc0d98cb4a36f13048af51b38032006c02151b18d6e25128cbc031006a17ca8adc6190b060e2a896c4c70e69442e3598baea1e3169c32a50ef818203ea86bc8b910f9327e350868d17852ae664f8ac91682111c55c50d1a1c20f7a55cca9f15b6104442d83371572434444791a5111a30a43e690d70822216c433879b0f3a44b459e50d194ba2b6c2088337148228fc4b18cd112f23a74433917f07be0f8433e86850d0e1e6c3ce88d111de456c59e4f4981be43a255cca9f14ba2b6c208885b066e2cdc7a490d1147e46944468c290f9a2ae486bca33145a258c65783df07c20714044895521c2322255cca9f14ba2b6c208885b10ce435c3cd879d16762cf42dc8ab89e93297456d841110b60cdc4478a41147e258c66889791d3a219c8bf83df07c21e843ce819311de43ac49c864f124a082411383629d171f4c26b8e8a99631dd459e4ca583fe089a564cc9f194a3d2465884471591433e8678c02a1a3104442d833719a225e474e886722fe435c1f087a1219b064c8754ac9959243bc86890f1219a261489e50cd9d3a1a1c42d917f0d0a23bc4aa84110cfa0cdc6578ccb219a0f7c8d2910aa1a343c456490d0a1e30cdc8db83da95932b24208885b15f644f44c4898712c6334464488671d3f086474f50d1a1a243be8cb8a38a1a3104442d8e9d21e21acc86b8ab321de2ada82ec0df028132c67a4844716062a14563905d0822216c19b90d10822216c19b8e9d10ce1a143438cb111de30944fd87a9156a257c6578ccb07be0f844468c2922ab071417b8c02a0bb2c0c563841110b60cdc82e90d1946628b44b18caf199632242069154a0bb2e945818a850822216c74e90f10d6643bc5d94f49a32a3d2282bc71512493d26208885b066e2a145818447111e290451f8cd112f23a74433910907c2064c2a488ef13f6258c55a87a8994b327c82e90d1194a3d243c18447160e2b2c5448411066e1acc86b8bb5146618ac30f8963165237345d34f498f06111c5838acb15123d2451690cd23622e9a7a4c783088e2c1c5658a890822216c19b8e9d21e21a1c34290cd12be37347a48b290d7a18ac5da4ca5888e43443c18b0715962a24208885b066e415c35b86b921ae28cc5168963195e332c644840d07be469410d8ca4a1af1ae435b841110b60cdc74e917f0c9a1a0434183e1184a25f46018a472349415e8688783160e2b2c5448411066e2f0482b8a33145a258c8668365174e432606991aca0af43443c18b0715962a2442d90f1219a261482b4f498822216c19b90c921ae3d248d250cd8822216c19b8caf19960f848d28c29038a4332775c3df1dd622328d8c6330f0a2e5a868c41110b62f645428b030efa210c8688a1d19a2361c74e8867081e45d62a4914591de451208ac5a501b2045285bc6810d0640d283fca2d131e194a6a2c97d1471327e1e691751a8a2d145a088b720fe1abc64f86290c7e2ce435991bb167542a66748926993f1abc45b8a9f15b6216c19b83cd2362111c2038b3b0d6e1ae43598b3923662cdc2d390a912be361c6578ccb1202261c1ef91a5041211f4601831f193d42a659c8407088e2a7c56d885b066e0d9484280df01b22c4c8548b31216e396c485838f111a045c523890d11ba23b48c5c31b08f942de2238989148211fc8d2911ea0ff216c19b8447080e223c52089631d92190c31a8b131b9a2cda6a2d17510b60cdc6a2907f159e2c2c5ed8447080e462a83fc6af066e0f3445b90b71d92190c31a86290c7e46ec83f8b9d163e101c89e8d8b1b9946ee348887910fa3ccc1728435034a06ac8dcc6730e1215d42d051b79b0e46d64c3913ca36722dc350918d18fe46cc0a38706a36722dc350918d18fe1c1c06081a901f541fe42d83370d7a1aec3598abb15ee111c203913b1312261c4c2896312f2) (ReplayFast.packedGroup 6 0xe242eb872d06cd4a5601a803125271a5c948c5b90be126064688980a51f00d401792451b254a3600880150026285c31b91a2a5171acc4b989571c5d4a263118f238b6e3c8a943c0150026004431486430c7e29dc5008a6f095e47d2942c0150026004450b863523454a0e3428864a5030aec04e4c81990238ba8e5c5a7239549fe2dc8f0e9d5b060c7568672a4fb012c0a0527b806a00cc3b18d8ea397037c8e54e259c4a0e02196c3070659418e06f9062a4f3005400980110cf21a444ec92778b4e175293ac7d30d76224a0cbc481032e11f2939c8ad113d49c6937847f03320654705526f833e066c705526d8c5e185a935c7cd112549a61f682be9d171aec74552678d8e228a932c40b10cd0db62088fa080e70054009801100e6008c1b6925f9422493e3ba924aa44303641b25155806a00cc9104073802a004c008807322aa22e4509515580e620f401a8031002a004c0089155142e3c8c37a85f0a2ab49949278a2711ba286c60b8ccb143a25e46c38cd124be2a4c4298015002600441998a55149a00948aa89e506920d3c5058a670836491c7e4844d071e0e341b1847f03321a144468c2903760bec1678c26a2ab214c52a8a4d004a111c20588771a72442461483e107be11fc0cc8685184a4552932d24f1436332c92f8a9310a60054009801113de223c931ca15088e0d3c4f2526188b23e3c446525f916601ca92dc2bb0f25495e33c8ee39dc6210a039d25724b62a4c450889f03c2005403986c70da2027429e925d86161e6292dd257249e286c60b8015002600441b68a1106663cb453f87630efa2a0c52f87571b3e091c5339259889a0e3292bd24f002a004c00887df15261f3450d8ccb10ee27941a78a67089a3f1c5098015002600441b68a11006a00cc3ee89f90f5a1d8c849487790b621da928ccd124a2219292ac5d106cd494e3ee8d94a4a333844d887230ba5493e00a801300220db4926c8431421492e7968a7ea493092c601524790a6373a922c59f0a39490e0f081db07fd4906369809c9dff00c4017816302be07940828efea47f11fc54ecedf13110db61b68629153948f63aa875b0fd209ba54eca9d14c60d1c533834914d611041b68333107a005400980111e5a211c53f88b1116e22ec5498a130046214c205879d145e329a914c7110e26230254ec0110026005454e8a13116e48a291dc071005e00cc91bc2a1054a0c0c19752299ada0db2911c3c11095484e6688ac5883621ba54ecf2d14fe0db49098a73006a00bc00a801300222a743168519108e213427589f9158a037c52d83c11dd92b1600a801300222b14776c76713d12b161b6921314e60ccc41e8015002600441e083b708360d944b18a33244619e433e89d90d8619c48e28940953b3cb453f836d242629cc53784af153a259c6748ac51b26297c77692118c522132776c36d242629cc41e8015002600441e083b70bb619e433e89d90d8619c431491c50c2d2b161b6921314e60054009801101be296c318884d0782364c4f44a9d9e5a29fc1b6921314e60ccc00a801300222b1406f8a5b0c6221341e089e908362a72562c3331dd90db619980150026004453b836d142648445398ac5141648a45008f2d14fe48dc54388bb108e18fc53784af2473106c8fa52378026004400a8ac51416484453992291402037c1b68a1314ee0ccc3ce923723ea0d942578963141a28cc31f88471162219c4298a92a46f004400a801306da284c562841b141548a632188470026004400a8565078227a445d921b8046483e796877914fd2b161b68ac52452296a562ca77068e299c1a48a6b242229cc0088013002a0db4509833300e201bc087920f116222ec549843b0046114c2058ac5071e0ef472d89e9131248661908a98a42320f431a8f22a41f0ccc53b834714ce043c1a48a6b109211041c7897312ae0ef42d285fd09a6211c00a8013002227a431f8a6f0ee62a0c454c7550eb61fcc13746e5924e255c6f3436d94ee01c403780150026004445b86e510fa0db44258643140222a490d8a14915321f42028333107a00540098011070a043c4548a63069229ac9078441152648441c786b310b61abc4b689d912f219c40b28f4c91530e14202883d1e1e29cc1998015002600441ad8e1106b21abc63488a913b2467e3598a9286db22dc372887d080a20f47878a7314ee0ccc00a801300220db4505921914ce467c3578e11246b296c919c643108d38462d280df1c2238ba8cfc011002622dc372887d06da48641ac8015233e31a44ec521986da01c40379218a33f004c0088015116e1b9443e836d14160ccc202883d1e1e29cc53b919f14fe48cc4f4822106c6257c6658a6706b222a45498d518d663542919c5a5066600540098011076e0f045338359140222a454986b31c911b9645b8015002600443728a0d1b3b18fc42346e58d4229cc53b88b700220054009869113b248c48cf8a7f0b4a19e419984af0ba626e460b891d108e190c3728a011b3a1acc54988a3087e0e5c6268a66a46322dc4244d9d802a004c0088e2f1ba617e450a8a8309a60e643ad48a99152228c6ce831308ca48be3fa809ca45b0bf4613522b8f3a008a672cce50ba548a6038806f06920efc21d8ac4a44f12c42558c1ca44b0c844f45223806a00540098011006634e44f283491416373c20d885310de)) (q (ReplayFast.packedGroup 6 0x944b68e5b19a2361c4c48a411f92491c1b192bb08fe223c4468c29059e15240cc82f1037e309a49fc93f08fd363e00880150026363c45b924ea48b0c243c94d8f802200540098c8114b6172450c862b006a00cc4238a11248a363a93cc205246b32fc12b4fd585761e62401c31308e517266408a5b0b92200c7ea8a92a3fb299c039806f002a004c008843f0882228c45089e50da21b4c36392789ff701cc03780150026004436886d30d8e3fec04e89d910ba2794867c2bb08c6100a7eac64319353c3e33c870690073f5400a80130022320452d85c90bea190c8fe83c113d23c3c53985a514ce0cd422692351426214c961888d18523d0440192c50719200e52a8a4d1806273c429841b004a25b472d8cd11b0e26c44c48fc910d20d8c86792bb10060b3c34287a8a58b005400980111902296c2fa91fd078227a4533824d1506091c429844d258622343e68756a587106c22683351482291c4b18e5b11ba0d8c1c692c184f64aea957c8530cfa1acc87d9246a46b172445b8c8124693f5600a80130022320452d85c90bea190c8fe83c113d2299c19a84490632092c1c68e5b13123f5454992bb14264b044ec8691255e11f2960c011002600545338c8114b617d48fe83c113d20cd412592bf90b21acc73052bb883611f27eac0111902296c2e485f50c860ba4018802f11624aec0ad81371faa077445152bb916207c46a4809c8b93320452d80150026004450885c90c824aea95ec3350896044c1c750dd843e4372841c41921054aee53792b9806a00cc3bd8d8ea56b0c5c123802f00660a0c14f8a5ea55b1aec26b85f8a49f4ad450845c99e1e005400980111422299c2fa8c8114b60cd41ad8031005e00cc8fe83c5255a17249278a93089a210c50d8a27182e23741c7838d020a091c0ad81e509020c5c14f524f86b6299c039807100de005400980110d8e493c21f84411146229c4f288ad087a0ff41fd8183245d493e6408a5b06b601c40378031005e00540098011257222b44218a13087a286c513841b182e237423f924f03ca056a95cca671902296c19a8031005e005400980111086286c5138c1711ba0e3c082815b03ca11fc202841b1c06284a6f0c4411bc148be186922ea55b01cc41f524f94ce17d419a8073002a004c0088105026e075c1c781dd08820ff44f25245802a004c008924f0ef62a1c5068035005e4912787cc8114b6005400980110b9618dc9468a13232e1a344ec88550b5a465c33c8a67066a3c3a8fec031005e00440af81632387074409b4f0f883600d40198dcf1466258c49283630e42363a640ca67190219e4008801500260cd48fe8a11255a284c9068a170bd629dc087841b14aa29340128843143a286c6c38c17123a46ec1b1838f23820e440fc8f0f0b46465c2fe8e2f0c66470c53791bf11853c3e33c8f0e8bd700d4018861f0b6e17aa95bc4ab118d4ab600880150026299c8fe8a11190219e4956840510fa4ad645c92b3a49e008a958c88f185246aa956c33514aa29340188015002600940088f49142e465c78791850c66168c53b884314de043c50e8a1b1b0e305c48e91bb06c60e3c8e083910bfa46fc71781f91186470a640c015002600448fe8a11190229cc06f92ad13b2169c72b52ad8022004c00a8a67066a47f45088c8114e64834509869101be04e44218f491cae287420285a30b4a338450c86c30ce247149568a0d0c4e2502956cee91f1a29fa906c41b1e91320600a8013002200d40188c8113b216e434685f09903299c640844d1526004400a80130882279421f91fd142204e41ad920d2346284c955c8551dc54836324801100e601bc36886d31ff60274791c2bb0805320653383351e464aac549920d0d9a29dc08785ad19014aae00a8013002247f45088a6710b23932791c01500260044357920d15261acc50c861f1e45483653380150026004409c835b2346284c42a8e43020a043c6888a18a347172c038806f0d42468c456887d113e10d490688a30e12118c232857b013949e67fd809d061a100a8feca67066a00540098011255629dc08792ad116e4a1406f91fd1c2227041b285010d5e19e44b38a0d1af618fc09f81e50e0d47f69558a77255a4a1406f8a67021e0cd495791fd24f14ab653392ab14ee043c19a801500260044509841b255a18d431f8a7314de140606f85a523ea0d944af8967123a35ec28052ad8022004c00a8a13083601c4037835b087a299c9558a77021e0cd40398031255a19e44e08a17235a276442a8e43087e110422689e515260ff44588ffb1145270606f89c11ba94ab620d8a67255629dc0878335006a00c42f98a7301be38441b286af12be259c60b8d7b071e04fc22681e5152622c438352ab8c523c8c53992ab0cf2037c5338335002a004c00892ad255e0d946c38847116e22c45098a93089a214c65352af802a004c00884050836284c45b887ca55b18a47918a732556005400980110b7e276433e8ec914254aae0088013002a4a9c509841b0c52299c19a80df06ca258c51988471162491c54952a98f3a21ba953c6291d91389e2d38dd50d66389a952c14112d60e42722c24d09b23912951d14f10cd4a861378756a53f116c1c781c9111d4a7605a816ca2fb10848be529b88b6042c1c74e2b908638ac2fe5299806a00bc2cf86270a394a5e493883b19d2) (q (ReplayFast.packedGroup 6 0x214c9238fc923a619e43d291970c6629bc96d927f13b14b6e52a8a4d004a16b496b8683255a113c96cc451184d467e00a8013002228447ed8a771086286c48e8ccb190200c4039929513b216b496283a7020a3f5c2fd91a3233d4b16008801500264a544ec8031087e4b5c54984692346119c96252d790b21acc44752d5887e0e9a969c8ab11454a367968a7f006201cc3b1877d15063d3c52f4c818c6e004c00880151fb6282c2e591970cf2210c946868d143a284c4ec8cd119013f6e0398fdaa5a300c4017803323794b362d285fca4bf19bc2c38790a4971fd436d88a6a48b06f40df888ea0531fbc3af4fc5860a0cba756c2710622491273ac30f04e1324e23e886714cf33444c342f9857e1e62176c2f905d9172610181f906c50bb6176847c8063492c00a801300223f145088ead14ce1724531802f0066210c50d8a27182e237492f847d062e4b4c50692d914ee00c496a82a5048e0eec96640319d5a005400980111f8a28446498843144e237492f847f25a6283496c8a771436305c96b847d1cea0b2c48e8a1d19c227a4018831914e64b44814864114b540a62d28ead14ce29545268025021e079c71783930bfa15b412488f3205242f296cc62719254b5e7568a67002a004c0088c9306820e3c083811114b618bc50c52d1802a004c0088fc51422324c4218a2711ba28746708ead24e2189c50c52b5868216ac4d84e75802a00440098ead1f8a28444218a2711ba497c23e92b525a100c67e28c930b92298c0398031006618ec73a52d5805e00cc14f52d3802a004c0088fc50ef62842968ca67002a004c0088fc51422210c50d8c171d5a1724531838d200a20cc4f28fa125a2284a92fc5c914c601cc0188033240948be0598c1ca3fb129460e5155848e0e4a756c5c914c601cc0188033240a3ab45438a67089a2a4c21f87df1ff722cc4504ead802a004c0088fc51422299c2e48a63088227949688a1310862874668844d152610fc8fe867922aa3e8442a89d91ff6229c03987f50fee3ab404e51fda2aa21ba87ec691122d424e08790889f8b005400880130b92298c039803100660dfc1de89e9192618fc6c94dd983ca3762712ce5b12d23f12649c011002600542e48a6314ce43f419e89e525a2284c4198073006200cc1bf8381080a38940118c9322aa219a649ca6719262a4c22685c914c628cc51c8d6511ba210c23e8a8b06420ef452f4e258b92298c039803100660e042028a670022004c00a90fd067a27949688a13106638944348a331aca210c6478a8a9c4b17245318073006200cc1c0840506fe004400980151c4a2a2c1de928f13d138960088013002a17245318a6721fa0cf44f292d1142619e48cb8a730d0a1a1c6498a93089a20cc52a8a4d004a210c50e8a1b144e334466588dd10ce2234614888f08fe11f417881bf0596309a649c011002600542e48a6314ce43f419e89e525a2284c0378e250cf2465c539867d245e276436392d5080a324c5088843144e2374849925f150e22cc8fe525fa1fa004400980150b92298c533833d13ca4b445098e250cf2465c539922f0cfa276496a840500de1b1c6498a111086289c46e925f2125324e4588c9311461c1c23281f4a127004400980150b92298c533833d13ca4b44509883310ce1e6c363803500664b4c84952d58b92298c039803100660e02969c011002600542e48a6314ce0cf44f292d1142620cc433847f0f3a079454388b30e0d4b46039803100664b3e2158380a59b2804965c10f0725389687e88330b92298c0398031006648bc71252c58da20272917ca331472359446e884315164b1491752c98956174a87eca6721fa11345498011002a004c96488b30046497e00a801300224b1492f52c9a1fa299c22691fd15254b16533844d152622c48fe52418da2490287ec5c914c601cc01880150026004401992c51cb625d44c48a27108643f454552c5802a004c00892c5131235949268a67071a091c1c785c914c601cc018801500260044019837f077a0efc4f48a01049a043c5418a19191a364a963c67d10aa21a2962ca67071a17245318073006200cc1c08405256a11f2927c5a70cfa1752917c5c914c601cc01880150026004401990fd86fe0e041de840513d211f41908c8f150d414e20b90529dff105c1b182c9859211f2721c2630eb902fe06c80be9b1f189487e4c8190aa373a52bc937044d1726038806f06b6363c21e924f1526004400a80130b9228643668c8114b6390c52b8a6700e600540098011087e11044f283fb245e229a721c62b006200bc0f8812302b5295e00880150026172450c924f15261b346c78a130836320452d862b14ce0cd452b8eff1c8621544ec85bf128218540828123029e0e3c4b68e5b12ea33444c48a2708fa4b1443792c7113e31c47c952c7802a004c00888b31012008a962c6790e0e210c4588a8a9c87299c19a8011002600546c78a130836320452d85c9143218ac77f924f15261b349628105029e0e3c72189750cf2289c38388b124994b1620d862b006200bc00a80130022056c688894103ca29cc4ec847f0cfa3b5676a8986a49f004400980151b1e284c20d8c8114b6172450c862b14ce0cd452a8a4d006200bc2268853249e0e3c082815b03ca11fc4c4898512c6332c1b2888d18524a7c059890aa49f214c20d8a55149a) (ReplayFast.packedGroup 6 0x2a2c31c92aa951700447968045008e1d6c4fc89eb0eca2832541c55b09950dc6008837113aa30540088371107a2a2c2f4855b1e5a132c2f68047008206bc43e851b06e2206c01188b715062842796c7b306e1376642c86b311152a2e008837113aa41b21b8c6a110f222dc008809310fe3764545883d012a28441b885f10f2e3bb62a6853c9bb30b5c9344c1b85ba0cba541c011008a011c3b48a8286e333e41b84a8b802221e443f8a8b004602446ec86af149a1bac50791ad14ee306c1b88c9711250dc6202833301a60dc41b28a0a9bb320f43388c691b2706940c34c1b889a498a549c2d70f2d2a2e3508df4950f0b5415f4a77802229da541c75b13f129fe0d3818894d729ac50887ad00461ecc3ba89ea94ef1f343e78ac113f129be1be8381077a08fa535c0110f76275460a8433116e3cd443e4a638b4a392252dc20104ad295635e845111252936456887893d312c42558c1a937f004402280470ec627e43aec7dd0eb115b62fe856d0bf504fe2fd8dd9027d02760f2870880e70044022804306660cd419b8a151d9e2792038c21d06720d9a037c10f027d00c63d68822805f04b41d34025876e214200ad1511911004e3f9925a8023004400a80131e5a29fc018809d004a296c1da89e907721df45084025806202747968a7f002a004c008802514c60ecc1d78a110efa27a2012c011002a004c0128a17027200bc509806f1aca4a14926406f9482004400a8013004a285c09c802f14260d6c0188073107e16dc53b806f00e24b141d640718022004c00a8139004a285c0178a1306b63bb4541809d0062099494283ca80df004400a8013004a285c0398139005e284c41f85b714ee0d6c7eb806f250a2a2a037c10500220054009929513b2210c50d891d2346467c549403583ae04c2019c8110e1100be1ad8eed150602740178035146600ca01aceed1506005400980111aca00d4543924d002a004c00892d113d2364c31c928e806b3bb45418f2d14fe005400980110eea2a2c9689240806701c4037835b10be10f40188073002a004c0088c0d1f92215442b8a9313b227942308d9b23ae492c0c19280805f3cb453f80310f361e7454387dd1b3e1f740188071002a0f2c9448d530eae09b419588270b3e3cea012c0df1e5a29fc1ad8139013a00d401780150026004401292b31b0e28743ae89e907961dfc506863f0a3a167c90d402581be3cb453f835b0272027452a801500260094008803304f208841e58a6b137e270c627838906ce0dac41b84050832106c5098a4d1e5a29fc39887790f362a1c45a887a94d73bb454180df006602741ad813904f20f2c535920f0bad29ae7968a7f002a004c00885a5143229ac3bf8a6ea41f3cb453f8033013a0d6c09c8279079600540098011095e283431f8f2d14fe00cc00a8011002612bc5068035005e1474907859f150d29ce3e68c6c94d700d401784eb0c5a146252fc8b71b392936258928680673bb4541809d00620054009801114be0edc508875d143a28946bd80328ebb00540098011006202741db924c8067297c06f8f2d14fe00d40178015002600446708d8714e60d9c841821d006612c425784ab141a293450c84eb14d500ce670803104ca3cb453f8035005e005400980110066175c2d2877b14321dd450684eb053e145c54388190eb929ce06f8f2d14fe295401288390bae12c425784ab14e623846ed804b03d20512526ca55149a00946ed8c251182238c084927ca567105c111836a9ddb3cb453f801500260044018809d1dda0edc955c76314213bb67968a7f002a004c0088eeca53304141d6428182860a04240528d8dea19c2943c4ab14e6376a93fc12d0759036e21180db06d549ee3488878928b1aec4a2523b8ec2008a8cfc5ad24753f6e18b882694e72934012833b0672230204ec015002600448cf8a11013a4aca535c6270a31027604e8013002200548cf8a11251a29ac0098011002a3f6c5058407233e28447968a7f005e00cc21f88430efa289c52f88dd054a17ae18b847c813b00540098011013a28642f59299141917ae00a80130022467c95c8a10813b004c0088015233e28447968a7f24fe17ac5398015002600448cf8a111086286c48e85a5006201cc94384d30bfa49ec0828a83074e0ea413684e908be0272943c035005e167c28b527f8ef629ba91dc6b30bf5467e00a80130022467c9188a12a33f004c00880151e5a29fc8cf88bb004648ec920c77913d1467e00a80130022467c506863f10a1467e2f58a73233e2a4c0098011002a3f6c505841b1e5a29fc257884b250e190c41c8a0101be175c4e18f07071228cc1b5872b1f91467e0098011002a3f6c505841b1e5a29fc458919f14d60cdc9438850a33f00c4039846111420e944518311248117ae6ab85eaa32f041496a4c81922e284a2f5c013002200547ed8a0b142232042f586790d421a3450992ab13b1320600a8011002628446408a011e5a29fc7ed8a0b0b9629540128a771086287450d8cd11996467c509841b232e10fc91f81e924fe2a4c42992471f924b5c8e987a521d549fe7968a7f006211a42308467013a29ac92087f510ae227c60788b3150d465e00a801300223cb45088a77108628746688a1b123a332c0188073232e2a4c1d38fd71146229c45987ef17cd465e0098011002a3f6c5058f2d14fe)))) (q (q (ReplayFast.packedGroup 6 0x46a619092ed111d237e6188878910b02ac61880af113a1abc3828b1111be2bc431b8dc30c3e16e40b2866f1086287450d89791996305c3d98f8d0a7610148d487cd110a22243c982a707e20f8c57451a995b22bd4588808d0116023c43b8ae907d606141f8813113aa1e4c3fe8f4b15ca11340878e6a91bf2274582864918622c4454a809f011a022c04787b31f1a101446f8ae5089a210c50e8a1b144e33846c38ccb182e237423e847f06360c7c19081bf15ba46a42b888d313ce1afc6a39323263e440a8d4c44d080a1c6c046808b011e21dc4468ae9106610ac92c91030b924c7c68390832351237e6188f8d0f6602ac05786af0e0a2c44046808b00d601a446f8ae9086a11c4223885b264a4c9e67a888ca64b0d1c046808b00d61f343e7879316020afc8578e41003a3d2c2df83a502a204c246fcc311f1a10143d9808d0116023c46f53238d761af454a809f11121f5423f9271223d4c8649481ea913b2c446188b05011a022c0478dd115fa2274226844715ca2ba43d98f8d080a237e2159103108628746c388dea63b02bc055931d0e094c7e06f931322d20daa46fc7690f021e0c39b8b0115da2b7410c8d81260e0dac57880df15b122765888dd115fa2c1444e88df15b14c7636185ff15e9237e46f8af50bfe3a363208e8c91bf18ac46f489d815e02ac046808b011e227457a8a1f1dea1c143618af910b234da44ec08d0116023c2ff86f51086287450d8a271b0e332c48e88dd111e20c4419885b1f1a17ec5748405085611fc44e9102a637332c60b888f1066313298cc2bd13a94c5e19e8df6a62b0dfc0608f2ca6273d242fbc0df0bed4c46165847ca61f22b443e530d830a10027cacd8719a2108c1b58d071f294c2669c8ae8a1d30234045808f0cfa1b1c57c4ed794ce11fa72ac1850ce938fe314865a9c6b16b480b92d698b3033462c43d387a62b742ff8b110cb622cc71a4c9981a6395a1e9c08f011a022c2fa838526120eec88183350bfe2c4405580a907a604140ad80d31caa2bc464c8b0d083643a264ccc991c7e2c1476b8afc9cab210c50e8ce11b0e39541b384a30e5a086439c8afca61302ac054808b25f90f4e2ff8b11015e02a4046808b011e0eec8819309160a1dd43c08afd15da0f4c28d8af109a64c2e2d28e2aa61302bc05687e51932209c586879b08363e844188e2b09a6354a983c0ad015209941da82a284930cfc1249258a60b247466592ad0fa620c444553038b76436297fc4f50ea9395605580a90b4a175c06980df1ca9330e251885319854bf60b18161018204da716c4a31987340c43245ff8bfe2bb497e8b010ef61e0457e8949160917fe97e92ff11aa4c0457e8b01015e02a4036851b0a3a134c24a84cf1086286c665891d0bf217fc41881051116223c3e6843f1c5a2b647fe8ae519860eb4132877d15b938b605580a902b603ac9348e2ca60302bc05586af0e094bfe05780a907a6146c28e8af109a6128c46d85a5015e02ac2fc86af0e0a19e466785d2a5fb17d439f80af0152023c3b792f715d94bee07b85eca5f3097c14f52f78a3647c428e52f58f6a12f43c8858509414bce2058b60a5e30edc42452ef88560d241fd4887910e1b02976ca4725d7237423e52e9875239d41d352e7803e03f288ac441067a2a6488a83dea5cb0af43cb52dd86fe0dec0d792dca5c70d241bd92e1884e10a403d52df86960dfc1bd87370e7206bc2ad92dd85ca01ea616c78905c630b47aa52db86aa0d5c50a466b880219ac3cb42ef85de467220ac86510d21e8420a8dda983b0ef41df804e8ba31c943d441fd894a17441b58365059e07f419d8c1c9323264452252d58b6e188c2f445b58aba06cc03d45b38b6616d2968c99310b2194c878888f0ad6070c05a818f05fa23b447b8c031242231c85d816d068626c2962d2c50d4e3cd41e7842d10f5404632c86530386064c80852c590fa21e421783cea5733054219887ca557167c3198702a52b098c3ab528f95ca006400b801b14294a264468c29248a0bc4601528790b6287450d8a2719a225e466588dd10d2442443383df07c230a423f847d0a92309417581b918054a165c38f2916e54a061a6834b15820d247f5927d89361d52934c7570eaa13941358046a4c74ad419f88c6a49b1c948ec524188a630441c687cd19dd48762dc921d1b853f5e0668fd6a4372b6400c801b002e2802907c3350719482e41e83a50752077409852038a3a480c28c51ff818e03fa8fcd177071a0e3c126810f164945de5d8917716f547de1bf80c71e5938fe71f8dd0a3af0c7c613514b9d422752643c487229500460088c86a36700448fb51a7802247e28d1c01123fd454600891a6a17f00448d94d2580223492851c01124153e660088f98995300446544cb5802232d27a3c0111e8d420600890bea0db00448515051802242027ffc01120a13fbe0088fee9fdb00447ff40938022024a7f4c0111fd90246008809080870044021409580220252022c01100893e6e0088fe8808f00440234ac180222b0279bc0111e6d25fe008897e9e6b004479a4f5580223d52797c0111f353cb60088f2e9b8300446e043cf80220f3a61ac011186931ee0088c7a80f7004403d4c2f802230ba60ac011182930ce0088c329c3302bc0558e18951706cc0d383fe86e3004402280471e5a27ac1b8875b13f2) (ReplayFast.packedGroup 6 0x3b8623a847b108628946bd8145247e037c2058ae115d20ebc23083a698a307f44428b0d15b2210c51388dd144a35ec50d891d108223f4045808d011e05c433e8af90d0a1a1c33c85a50bea172c05780ab013e294c62888b30d8e2c14382864709fa4a1c61288e324d204340f385fb0286072c770804aa50f10743d18fa0a4d3220c4f086c10bf2134c3c18add0ed22fd45804c5183fa22145868ad91086289c46e8a1b123a332c42088fd0116023404781710cfa2be433c85a50bea172c54a809f162217fc86386eb0c8e4a1c7198d2b18063f1c58082f10f9a11f4934840b0b8e3144574528790822b644428b0d108622f450e8d8711fa05c43428687013e02340458a53011e309420e8fa11e1a1e9c1678afd12922c043b88add1a8e440c916c0df06d5431e08686bd0bf507360fe8885161a2b644218a1b123a23f42d2920d15c207342b68105180a2c444598b050f062b7467682651d6937c626e8b010f06231456e4c5b8ae2431a602c91d199630120e6c1fd15b22214586920d15c2210c47e8a1b19962104045808d011e05c433e8af90d0a1a1c33c85f50b96027c52981cd162222f42ff86eb0c8e316c5748df1083a30947198fc7111e1f3435e8d2b160249a4727c5c718a138ce54a809f089e11446014df183fa221458688431436332c47e81710d0a1a1c54a80af015a027c5298fa11e1a209c3e68fc714aa113c6018c250f4e2bf46a3894915ba1dc45804c5b952a027c529840b088e4a1a0e6cad9110a2c349068ae1068e23f4045808d011e05c433e8af90b9601ac03488b3160a0734574843b08163e843ce8afd1c82171c2e280fd13aa31161198380839b07f42fa8171011602340478885161a19f457c8ad9241a2b8442188fd1436305c0e683471c82171c2e28e2913aa0eb415e8f77080610143368f0d0f2d23f6045808d011e221458681710cfa2be40fe88fd15b1221e4198a95013e221a0b8c1fd15b22214586808d0116023c62d8af902e223f6419885310ae2c4457488b30d8e22c458488431436305c0e68eb6910f043c71791c1189a15b40e588fd110d073621f8461189a2b920b8cc5b03fa169456c8885161a027c5298c45160a22ec4598b091622210c72b8a1d1436289c06b80dd19c2334466585d310d2219469c854705a22344612892102e207346958e33160134ae54a809f128a300c22787d91f8d073608686bd248a11440e64c459be2311458888b11d1d31166f88d2b15da07f42d280af0152210c584836f0c7e4c0428e851b0946134c6224d2b811602340478c5b15f207f42d28ad9110a2c342e584fd0f023c2c5848afd06de38b4695886514663c1c2e98dd509462b8439c82391c7f1e1456e4d2b80da1e6c39a84c90b8a14ec3378e4f1a5537c60fe85a5110a2c3450e8ce119a2174c43284a30f361e7471d4c5b910a2c3442a8c5b162222cc4588b0516121dd44218afd143a3344432879b265d316e05586490ace02bc0fe85f5011e022c44186e30e0a1acc4428b0d10aa169462d8afd1be22c2431f88bb15da3c2c5824df1952a027c529922c98b722145868ad903fa4c4c57080ab0c92159c05785f5011e022c44186e30e0a1acc42a85a51be22c2445e8843143a33842e987ab18b537c60fe85a50bea2214586808f0c7e22ec5768b051d362c0471689ef11162b943e683470eaa20fc24e84f483fb2b644428b0d015e02ac046808b011e2bd450f81fd161218a471f870511621abc3618b1115f219f42d38df115fa169c33e931315c2214c42683b315ca27bc716ca41147e3c1c6688e2d0ba5340e2518d02a62719f406f92471c0b36849274df1910a2c3471f88b11622214c45d8b050ec22c047348f0b15d907f60fe8afd15ea22145868a95013e02340458a53011e38146f886af0d9a1b0c5888af90cfa169c916c8431cae287450d8ce11996174c44584ab25a137c650f8af5015e02ac6f84e05943e2bd44428b0d015e02ac046808b011e215457c86c31be3381438241fd943e2bd456c8885161a0234045808f03fa20cc42a8af90d8616fc337853b1be2483488141fd95b2287c57a8885161a2a5405780ab013e02340458a53011e07f431387050d5e1b343618b1115f219f42d388431cae287450d80dd19c233444c98ccb0ba64b1c43290f10ca6222c4478541245907f60fe8aec9deb14ec98c41fd95b2022c046808f1dea2bd4996933115f216fc50f8885161a07f49958ae083fb210c50e8d8719a2338454a809f14a6106c9898dcf181a12b434381fca6632214586932f8b4e19f44218a1d19c23172996c885161a2a5404f808d0116294c04786af0d9a1b0c5888af90cfa169c4218e57143a286c06e8ce119a2264c66585d3258e219487886531116223c256922d85a2070c2b5922ca65719bc29d8df09e1b1e6c4428fa116193bde33e8f0c9deb3bd43d58b049deb3bdc57a4dd186aa2752618c85724c9237e41e85c301fa0e0244ec41d08f9221646f88b9160a22dc58488ad015630c4057889d0d5e1c144428ef515e9221646f88b7161222b445c889d011602340478b110d662be44428dd115f94ca65729325889a3132806c53b0cdd237e99288de9c0b189c7024ebd9086216c80648df9d7a2c2457e88df0eea1eb458253258f66237a991c32109054c7e6e4883e9d7b196c31f8aed11be1ecc57e87ad1d79)) (q (ReplayFast.packedGroup 6 0x1e9c3d1844f15fa2c147e389490fb22c0270ac17103fa2c441b78b091bde221458688530272027c52989291bb607ac20e88431f42289c16588dd0905368e34284ad0ba5287e0fe8b1106de2c244428b0d10a605c42e580af015602a4046808b00d601a404785ff15ea287c98e870515f21abc33e85a71c2a38744f7888f15ca04941d8815b087a3df46d14e1d86de33d45844e15815602a464c816286df07f45888171110a2c342e580af015602a4045808f06de190c38286af1c3a0efc0b180e91c2a10fc226844715ca2ba47408347074a1b8c41f86690b8a100c10889d49bdf07f45888451110a2c344298e15161237bc69b4e15815605c432180a9110a2c342e581fd16220dbc05787050d5e38741df8161020a214c4478a41147e25a484a899319a2385270ec853011a022c04791031c3a0ee41e08ae515ba4b0c4f74e1d815602a4034816302c203040804e198772213270ac0ab06de02bc0b886430e0a1abc0fe8b11110a2c34429808d0116023c74086c308e62be433e92c71b9e34e4878840515c22ba40b28d6e9be333d47e34def83fa2c440b8808d0116023c35e86b915ea287c57c862b263923f60f5848091ab0c6c8eb43d3874e406c1d541fd83fa05c446a88b1161222cc58288fd1d6a0f4c5728783260e2b7247ec17103fa22c458488b31d1a2c12474c247241d235657a862b05dd221e6678e1685df02bc0558af5143e1b3438241fd82e2196c321864111d22c220e6c65310ca147c3cd879082e30bbc74781cd162205c432d81fd0b4a2b644428b0d015e02ac046808b011e0dbc31f87091c322bb435790e915f2215444389c71c5e17ec572810511aa28cc7838dd51a9a2b8246acdcf1a722b8457484611a75221e42a85a519c233442e98865094612bc3cd8e3a85df05c405780ab05de1abc384836f110a2c340b881cd1622287466882ef0d5e02bc05587090cf2159c46a8ae503fa16946708ad90ba6286c48e88fd0bfa121c2ea80dd0c92305c32d85f50b96027c529864709fa221c43488650a8e0b440338def13320cfc695d251096523f608788d515c90bbe50d891d143a33440e68b1102e207f42d28ad9110a2c3405780ab1c5e2b9417787090cf22356451846126110bbe4c98cd1039a2c444428b0d011a022c04786c721d22be442a90f1258e05942028d9b261107360b88885161a02bc05680ab10a6073458282ef0e121abc46a888b0f9a20aa46ac1fd015e02ac0b882ef0e121abc0e68b050cb6169452089691aca17e42698e8f0c7e2bb46e98d5316010bbe0b8836f039a2c144428b0d1d1e19e405780ad143a334461b879b105907364428b0d10a607f40b885a515b202bc055809f14a607345848843143a286c6708cd119962474863928711aa1abc384867905de30dc4348b010f42107c6128d2a91ab222c2fc87cd0f9e3b62177c73f0cf2235461b82819a06174a0e6c885161a07f40b8865b015e02ac1b7863f0e122b642d2885315da1abc74d8b01011e022c2e5808d039a440c4718ae51c2a38fa0e6c6af110617d456c808d011607345748471088e223c52089691c5e38742fd41cd811e022c371808d00d20d2441f85c70b8a38a433480fd13aa13d40e6837f07661d6c2398211080507361a4808d011608341058403192a11ca0b8c1fd0b4a2b644428b0d0b9602340458069011e05c4343867d0d0a2be447e81cd161222c445d8b11160a0bbc572847311c62b84140840508162ba41a483fd07f6061407e8381041a2754628c5c5107d0a06226810f152a027c529828119a2219c3cd879d0f462bf46128d4715ba0c8423e8989130a396c4b48c050726431c9244281889a043c488896d130e271c51f839308fa38bc2fe856d111a0bb418f87cf0501238e06f841b066a30fc99242ef839a2c2445d8b0511622c4447e808b011a023c4428b0d02e219f457c86850d0e19e40fe85a515b2238c5808e1515ba37c488180df08362ae4574834f18a23f245198a35145a1e144b189691412332c602836b218e087c1774c51910a2c344588b111176023c046808b22062ae4574806900d610f45828add015e02ac3cd879d15fa314439b8845149e19ac3824df1839a2c2445d8b0511c62c0470a8add07663146426863f0f0a2bb2471c1cd161222ec58288e30eda2b72471c3b7109a18fc3b58aec839b23f44428b0d02e21a1433e868703fa169456c8a95013e294c4218a1d143628945138ccb182e24746bd88dd039a2b940878e2f0bfa15b4471841d00ce376c47589e723b620dc93184db0502020c22486c107260bec7e34281813e2a545298ddb23b60cfc4778943184a4734601839303ce0a0412b49b78faa11647e342ef952a027c5298067184a26dc601858d0faa0bbc40648e39086286c48e810f0ada38bc4428b0d1f42210c51388dd1436332c04f8a5311c60b2c0338c2513ce314436081e7089648fa628ca95013e1134944847e91c72a5404f847d0892113422588d313ce1b020e6c1fd110a2c3456c8843144e237450d891d108223f4045808d011e05c433e8af90d0a1a1c33c85a50bea172c05780ab013e294c0e68c510ada30140828b1111661b1c5828705250e191c61288e31dc237c423e843f1d6d37c650d891d0ada041462d8a231412106c4318ae1101a37c42b185f89dc313f4199832115ba012c77088091f41) (q (ReplayFast.packedGroup 6 0x28c6109826e943f102c6188a672431275624d8fea937b084c13b49a590ae303a4c0c20d047d10964c08424910b0af43c9480b8b7e32ea2ffc25d0749159e00e810086df0eec31d80f71f5d0bbe00e820b1e5905c619a8390827b1f943ab40af866a3132056c01f01f502ae743888c81530b2c1688482813f0ee4098408f868e473a045c34f1de101b624d84f680d7170c41f4069815e02ac4428b0d02e22bc42b3836f00d22bb431987050d5e01ac58488b1117626f45888b0515fa214c0368ae513de28fc3bc8cd115ba303c66f8ae080db05c457880ab0ace02bc0348aed0c661c141b7806b161222c4047808b137a2bf445d8b050ec22c0473486e30b7202a428e84b71df101ae0b88af100d22bb43198567015602bc382806b011e022c588931d0dc601b42758e39160101b60b88af100d22bb431980af0152146a035c0af02e22bc40348aed0c6602a428e836f116602ac2b380af02e22bc40348aed0c661c143638897110a023c03684c5096e4682034c885161a01a45748857081604f4584809f1622210c7868fa1143a361c035409f827a2c244428b0d00d22ba4205885702e22bc404f8a53088e0bbc0568af485df05c4578806915d204f45848885161a215c2b380af0156187c8078704811b066423f406b85de2b944428b0d00d22ba4205836f0ace05c457880af015622cc582879d15fa01ac382808d0e7608647828ae118aa0d1c119914a811b177425f8ef880d70dbc0b88af1011a01ac04788970d8e1e4c5189073057d0bbe09e8b09110a2c340348ae905de2a7480042ef80d22ba419e8441027a2c244428b0d0816215c04f8a5305de2bd47d088430596287450d8cd112f2305c69c83e1189a15240c988d1125e48fc0dc81ea85df01a4574833d088204f45848885161a215c1b7856702e22bc405780ab013e02340458a53011e17d430f85b705de1c1458888bd0d5e1b0c7ee8ca70ffe2be45208cd112f2396c69c91091f061e1c340868318460c8a09ec885161a01a4574840b10ae0dbc2b3817115e202bc0558635116222ec3828b11160a1abc22385ff15ea4b542db84a313aa2b947ee833d1482291c4b18e5b134a23748008e29071e11fc082813d0c32134c405850293ab01a4574836f11622c4422380ab0ace02bc0b88af10c6a1c1435788bb160a2214586840b10ae27548d48adc8bff01a4574836f11622c4422380ab0ace02bc0b88af10c6a1c1435788bb160a2214586840b10ae223c52388dd0bfe27548228adc93ab05c457888e78c6a20a61db884c8bff01a4574836f11622c4422380ab0ace02bc0b88af10c6a1c143578885161a215c4478a411cb6258c047808b0bea1b8c8d680d308160234572833d0bfe0d9488145ff95ca20a49928ad8815b17fc31b923f1f42210c56c81e9143a286c5138cd11996237469c92d708fa152416590ea80d30dbc0348b1111622c2445988e680d302ac2b380af02e22bc450f8b090c6a1c143578885161a214c44180ad0116023c03489d515ea1b8c2dc888b1482396c70e49d58156159c057817115e2287c58486350e0a1abc4428b0d10a602b4046808b011e3c5c069888b1482258c4ea8ae51b3205c457885b719f927560b88af10cd716dc74140698156159c057817115e218d438286af110a2c34429888b110a2c34047808d011605c45788ad91052440c20d806900d610f41b788bb160a02ac2b380af0c6a1c144298883148228fc4b18cd1181e3f2457e879b1c5217d437185b9235a17a406980eb097e0d944ea8333057a19aa714c08f011a022c0b88af115b220a4881856715ea425c78b83351d51287e4428b0d10a602b42b3817115e202bc0558a1f15ea187c3828dd18d5e33d44454d99a206361620d8a95866a0d9250fc36f1106221442088bd0ffe2c3442980ad0ace05c45788a95013e0234045808f0bfe18dc3758ad91086287450d8a25144e33446658c171af623744458fc714aa366435d86b3087e113c71988f315f2272c4ac85b90cde37447148a1f10d21524344806123ba06740cc8d85064538a60b88af10ace0dbc3758dd10b7219bc4428b0d1436332c7e3843f10a63e8450fc4051dea0fea056c7cd143e0dbc45d8b09015e02b43bd8e6e9c3b366441f4e158b5a1acc6e94dd1830a370a6ccc333069e4ca250fc36f160a287c58888b11da5287e3e6836f0ace05c45788885015e02ac045808f110622f431a8705143e1b8c2dc91ad0bd220fc06289491ba1287e0558567015e1c140b88af10b6e1b0c50f883e95ab1a0c3408c24943f159c0b88af1110a023c0368fcd06ae17a44ea8949897e2b5232dc7fd0f250dbe4428b0d015e02ac2b3870906de1b1c588885302e22bc42dc865b0c6a2c2435788431436332c44789ef088e3a14572436f82e22bc432d8635161218cc57688e702e22bc432d861f0116023c05780ab0ace1c243718635161218cc1b78aec8acf05c4578868d0acd0dbe05780ad1b3107f644781c70bf505c64428b0d03fa2c444298171143e18ac3208af515da16941b78a1d19a237bc6708da3129137be20f8cc58d0e21a24a4c36f144e23740b88a1f0c562bd42d281fd162222145868853143630146658def02722a5404f8a531c2a25244688c2511e624bc71981eb198a3f1a1b7c36f1d1d252620e8853152a027c50e8a1b19a2332c602886711e6) (ReplayFast.packedGroup 6 0x4f6e43e8879085e34929e6c5b70f024f327fac07b1a4a3fd29ecceed0e694f5e2268b66a7ab31d43c98c3305ca15443e553d38ef62e32615cc2b07194f463ba8bb29c8f0dec7238380a58b22e496253cf8b6e4f245d885bd0b762864105825f16721df43c38baf279b35e45c653cb857a085a9e4c5b70b7a16ec50c876f0ee21d8c5c68b39175e4c461168d789b9722346148dca859b0b4498842c9859a0b229e3cc1510fd4f161fb937ca7874f0c59e8771178d4f0e3b1877d167d16d65e6877d168901a603485b4983b01a460e52dd80d24b72971c06925c54b1603492c4a5bf01a496f401180d200428d9c0692365469e03491a6a34701a48d1515180d24542692c0691a49428e03490a29f3301a47cc4ca980d232a265ac06919693d1e0348f46a10301a48404f1180d23c42836c06920d93ffe0348ffe9fdf01a47f74fed80d23fb27f4c0691fd100660348018802f01a400b401b80d2006a801c06920053cde0348f3692ff01a44bf4f3980d23ce279ac0691e693d560348f549e5f01a47974daf80d236ba6e0c0691b810f3e03483ce986b01a461a4c7780d231da63dc06918f5013e034804e80a301a40284c7180d231c203dc06900f530be0348c2e982b01a460a4c3380d230ca53fc40107f6076453f50258b4a40929e0c7e7277f13a43ac53bd97864b5c5f153bb8f5a1e529dcc0690d321a5403d53b781ee06ac0d69207107a17b29dac2e104854ece1da9054a76322cc7c953af85c60e02872c069003643929d6c8a122960eb29d5c0690472351c39c855b25b94ea62268bdc8aab1c1c38585550b414e9e03486cd1f26227c2328c710c2a186c2e1812ea74b33d496b52e180d24b829d1c2e1036610ea9d0ca67186132de4218441196d4e7e0348c150f254e7630a861d0c5e04ba9cdc069085e10b41f5807b186a14cc3394033901e00ca873c0690036439a8acc06907521d6c8ac8756a733069c9095397a72a185c2db85c301f94e56060812e9f3f07847cf4d0f8c52343a9c9c5ed0be218cc265539180d21a7c351807aa15f20cc857538f8d2a19d29c6c44d11254e2e9c485c70b8a284c4298a0ea7134e1c5f1885517894e1e429885917854e165ed885317b94e0e3cb8791061a0afa9bfc06910f64dfc95c538180d2006400b801b13c94dee03492b926f64dfe2188f34a6fb0c2c15f537b80d24ae43538f98a6f301a434d869d23463e6295cc069257221e29bbc069098a437c39a87391f861574171807aa6eb15f424d853ca6e701a4299807b0d2605dc338537182560eb29b7c22d1fe54db61ab835514154dae04b809b09ea4da600f8130a6cf1fec45353658e0e1c2431385a0a427075c909481b8e0e206c3824147828e4d8e0d481f4a6c30c4c1858792a6bf19f461b535d82fa10029adc2b50f254d663b18b56a6af139c30a5355809a4bf249dc93b12654d4e234846722054d4620e831f08f932de51388dd1436305c50e897919a2215c205833d1a7230c4807900507c20f7c2a481931bb60bb41008cb6a53b195c32981c525394d3e36887eb113d4d360948090a69728cc7838e16a69307740685347a5ee0a660348299009d4d161e08faea68726c46535341947e30421cac453067a0e5299fc5a51e154cf608d80909cf7214c73d4aed90a62bb461b533b8ec22d6299cc2d306554cde05d816ca66b1d845ab533390ee4cc64d18c30a65f097c150532d8c521852995c26d0ead4ca605888c0a63b081c1554c2d80d214ec299817d030a01ec6168092a6332d2c989cc312613268c7f153079996263c447888b0ca60bf42b58dcaa60314e429d84f4a5eb18fc289529996960cf45a45269a43e2192931cb7f04422cca924c1dd08d549065668b58a42b2e0c3ce8b7ea42703240c3520180d2228c8ac889ea3bb1d943b08b94a3af2d645ab876b169942fe0348017217d472e13083a4a38b06bc21e51b1876e100c1088270a353119c90a51a18dbe350a09fc3350b4a043c06f8c4d12da25cc6708d7b12ae175433c813e987f30fc626518d80d2006400d8017142545fe28c851b0aa6133a8acc1dd18e1452e1888ea8a21304b430b4ea980d23aa2874c33d24812b2613c8ac891bf16dc46f4e11866a38427bdc3531ef542c603481a300f542be41b9262822b037c08a49e9805627a284bc03f24012ae61ad8ab8a12b215c88445298a524bd2839c337239541ae6ca90b0a0a32a048355007879a401a80dc7bf2259403e42b917e95d3215c5744feb8fd24a527eec85923613f3642d8fdc9e9b216c7a64f0d8c3e4632163c2c722b13be618490ae80db15f40364a87841a2a1a77ac0c923893b8628c85770a393b660348019002e006c4fc4ed39e162d8a6adcd5b1d6d00d606480349d6f01a400b801b00322b0275acb4304ca2f4a6c8c0691b213aa600c90509d1f08f439d4e8d9232270a742c3b91ed93a0622990049cdf4a642fe4e69803a08cc7964e4b883639da71fc355107d38ee2db883e9c73338470b4e3381aa0d9a714c605108d38761a3812507620ea26ccc01d01f532ee1a38f2d262a00749744c23a42628721b6c85706d92c4642b841125452c362059218961331f44f74b0590862874580ccd118192bf607b8af587760dfa578c41b1d2d2bb67258a2c95d310444334ae588163e82570c63d15bb0f044264ad986ae20fa529c44d241d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf2a6ec0170045536e2e285c7012953660d29212a97f030ca5f54d78b8a171c04954d580ee01e421d54d388362d52722cbd116822e545b78b271c8a2eca304c60909e953460f081d91b85533e1aa830f299b0adc10b54cb88c6119400c54c98efa2ce2a63cfd910b62e1aa62cac916b5530e0f081d90ce553062348467003152fe0d1818693db0cdc4f654bd82be05840d48100a9772e942d28bb2a9732dec2d28b78a96f1b6c33954b5877a0deaa59cbcd17aa1d9c5a254b1968e2f3c3b38bd6a95f2f4426c8b94a95b10bc03d450f8a1e52ae2a984c8a95342dc86f54a782fa06bc20054a598120e32a51ca171e92486a91dd23b13d5528603d85331fd1527e1a487930f5e3cbc9aed2e126b952760ee81d70805526e1878472a9332f5433e8bbca92f0d5c201500d8b8a4032a4ac6cf0d96513600c944c8f8b10c43e2887aa59f0d249675165a2ca17c2a49c6972121524670b85d30b4e2eb2a47c22b265d357e2cf8d5ea91b18cc9bb548b907e0d2c1a68046a9131fbc6ca5487845a31e2a42c34d0696518aa41d0b72903189497d547f846a0e0a815c6150c2e13cc09190be839b33444c981cc9b1f03dc6c7416782ce40aaa3ecebf07b21b8436f90be8f8722ac3e1547b86a60d441b8547988d21b4c453545f8dc21b7ca3c826d28be0d44a31875ea8bf09b41d6945f0c263fc2a3cc353002e09b49b8547787461d7aa3acd4507c151ce1a88090a6af18849ab547184c20eb2a37c46708d2006a07dc5ef1f8603eaa36c2610755052e2f8814b0bd151a63759468a8d713945fa5465876a5192a34c6e70bd1519e3689272a77f1fe49df546588d204841d5546389e2011aa30c12d2829517e93f83ad26e25054a288042a4ff11a493f545da8861d5aa2dc41b08fd51661da805302b5515e2798f3908ba117c75b5455a2961d6aa29c75f0fce1fa400c545189e21d7aa27c5a10e19513600b801b141d512e2c381e106260062860c1e92181512609585c30c39511e1d494430ebd51162e185c1141d510e3f987f1217d51063f387e9217d50fe415882305be0caaa1ec93711d5347e68f92c6a0071b840968469012e3d2c3a990030c3a170c048543b8a764e0aa1cc32125d74bac51c5437868e0ebc7a7543589e213cc00b8046a86706ac0fa4a198036005c00c8a18a86309b4836861ca85f1b7ca14509d9a720f8433c909ca85b013c28d542b85460a8416d832ea8531fd44535427868e0ebc8e5542580f6131c2f4542180ee06a4a105423835606cca10c5a10e09507e79680fd283b01d411f541b8eae09b46ad45778aee13d279dc32b1e75506631b93910bd9505e119837ea82b1fe43fd90bea007400c2e0861ca827139c30d541188c2229a9b9c6c926e524ee3f182f3864e209a162c1f905e60b1449d540f8426083c14f540d869a0d2c507540b8b4a388aa04c7ed11421fac85f540784ca0ea2a02c67d0cad500e78b92d5035e156c03d53ffa7fe19c2a00c5b91b864ffe337817d0a6601ea917c41b05da11f41b18eff04f624ee12b893b044d1d36429844d0e9a1c5491751118836214c4c48a3314824aec23f8fc91b9e0b2c944819922213c3e20d8989146611fc6e781e51e1d4ff63cc8a7b1df1362e23e8d8b06c54fee1dc83b7009d4fce31188d69f2f10b47cb530f8d424c3a9f8c8ad1f254f3e31c88289b83482c12e80448f8737043e1926590f621e435491a2a45f106c19a888d148228fc52389631cb6334446e838d071e373c6068eff06ca17240ce8549245d48261168738a05b111c2db85b9175a217485b8bb50b7a16ec50c883d0b464f3c5db840b27e6499444687cd205a4fec5d987cf27e22ec419e833727b22d9c5a8826b0766482c547920901ee2a0c17280690be54fee2db90b7191e2ed29f8c79b175a217444786b9111a1f346148af3156e29d48d287cf18062ec49ec8baf10ce4fc451983e1124a05ac85d53d98f6a1d543ab937504221e62816c5b70b722eb442e9265111a4f3c5db840b27e642dc5da902d10ba223461493d9191e2eca9ecc7cd10ba2bcc55b8a7527e2163e2c783dea05b1f342db90b7176a16f42dd8a19067a0cdc5b38b510766363445d8bb30f9e2ec43c8826b151e40b43af52658b4616e42db93cf176e102c5d6885d27e642dc5da85bd0b7628640fb8a3f19a249943cd886927b20cf419b8b671a3a2d42932ca3f19a249929eccbad0d061a0451f897919a2290442e8af3156e29d41ef83e1124a4254153816b11d6231c3cb87930e2216049ec8baea7f30f7c1538796a7ef15343cb53f590fa21e43e1c7c323454fce2db90b70c6a2ed29e7c5b7216e2ed445b86350b6e42dc4238bb4a0771d5c81d875aa79b08cc39d53c990ba102c2238d39186211fc23e86810d060b346129288a16f16dc9e68bb327922ec49e78cb895ab217450e8a1b19a2332c8d28ad5216e1f4c35b888aa16f115c807885d216e23cc20a4ad59436332c8d28a1d19a2403c42e888f18521ae44798c0315aa10529f8c85d12f225f451f8a39234a223c80788690d721a043418c26a79b16dc2de85bb14321dd43c18baf167208b49e653ef8f363e829f6c2b900314fae1538216a7d3079423f53e78ff622827fad3e7086210cc7fa53e7907a0e049f285e31a4a21fa9f2c83d01f20e029f1c73b098e17849f0c87f27bf10bc9eec42d00f5) (ReplayFast.packedGroup 6 0xb843d98233234614cc9c1566790ee2de2b32c8771695598e5b79045166159865c18c1116dd597e3de86911be9597634386851bb5596e33b81a7214554bea978792acb30474021565795e62adc8d556558f3630c2b26c7cf16d954c608290409d5b3ab4b2682672a61594e3cd964e98df332c6375651a9ae39028bac19d22e9593e4bd8a411dd559260e49648ac9b0844756564b88220cdc1ef5649837e050ab23c1e9184d59169ff8673107a1e342005643ac824e144298bd516e61f3c9c65641911e222cafb87cf2be9582eb058be0ac7f4ee46e1563d9cb6483ab1dc45f08ba0062986c357261958e666a823b1869242e94f890aac6f1714b1956358b8e2842b19c53b09421e442c295eaac634b9415e82170a721e4c18887fcac5f27cc446562d8b8a19c4337817d0a5e01eab15c1851c9e478ca9150e5802e4392b14c83d08054b6e1a792daa4b71f8c92d4f81a6c23e02a91c68f2a45589e29c87e10f21589634685e8ac470b8421e42b18b7e19dc0c282b1055a011c27696218b8a006c0c18676ac3f443458f561d88362d6ab0dc447204d5736ae68be08cc720f433191e2ac334b841a495d0ac2f2cdc1268b64ac1b54141a482d52c1958565bb8b351726570c5b156138d8a1b2400d555192c637326c9cd932aa158462a48866ac1f11045bf53dd90fe12ec9ee560da5c20feab05c44d16e158264f78b6aac0f098418a56058b4a374ab01c5c52242497cabb801a9ecb0d547b2465b8126196a758c3551d6158060c18402abff0d54a6695fd84d20062afdc2b1042d57e65eb8b470ee62e6aaa2d545168957de9d48b6eabeb11345b655f3907a006412d94ccabe3006413394ccabdf060c3648672a99b533400c55eda5ca0254af5c7912aee1ff21f8c67307e21e5aad6d5ad026157a62dc95530bd9579e0498095012248eaaf2c76116fd578e8f08be2abc309b41d255dfa2e2554aaeec767168d576e5c48bd717ba2d1c5258b74abb305244254e95aaee497c74a51e197122f5c5ee8b4723c22dd2aebc5b91c812a865e38b3f15422d5aaeacb3d23c22daa722ce4516b1574e2058a4b16c957461c0837b077e03f2933c8b124cd4c269848d38ab9f3f6443455cd970a572e69c89a310ed572627b861aab8f1f3c43b55c59fb221a42058b89248e2d2aae1c24d1e555706205841b16954d2e33c934b1a7156fe09090beab7b16fc361866ea8f751ec41f55bb8f9a21daadcc3a502920eb2adbc63725f556d675490bf075556ce2c184f6ab632e0c55c8b58819303240215027a04e2e22ad7c447170156b60ef81d70ce542ae8558baaab5755cc44555a99996569e43b955b111956963648673039e1c22ad1c0f50bd9568603d959f81ea506292fc53924bd0e6e1cd883eab3b4e047f1944cab370d1c1d7837aab33103c8755597a8320f22ab2c5bf0132559436c8670ab2b14e4362866eab270f7c0e1816eab232ec47178b24ab1f20f41d68ea92b0a0112991cb2716de52bc6f350f5a6462cfa1f2c3e521ea0f82ac6c78f056619cc0bb807aaab3215caac42af802e05ec157807aab170f6c530558996f62d9c2209176ab0f2d8c6e98b6cab0b20f413383acab072e145a18bd317b247845b84225a87a0892ac0c44116dd55fe2208b64aafb0c8459e557b867a2dc27f8ceb71fe22b02724c33d1c9155e60608042aaef1e441868796aaeb2dfc6088b6aaae755c43e78b6f1f9a2e0aab8cb811f9a2db291dc0171db2006491d556f84b6085aab6c36516a955aeaaa8092aad32edc5d48b5d1a822caaab3c229042d559604b87fd2115558e04b87fc855f1fdc1578792aac30604048547386a651caaafcb6b0ec22dbaaaec2d70701556e2268b60aab310441f255578c3203047cd5555a7da1e4a845c1770302422c03d55538cde552c33a508ba1160242aa8d4bf07014a6678c9298aa9f0e9c1d2804304ce42faaa6c45316c9552e0ed94bea3872e1c2298b72955b058c55691c302bd55262238b7eaa8f111c5c3554584422d72aa1c68d1b515506185830505cd54fe15a8796aa7b20fc1ab83551f3554ee2dc8e82aa733bd430d5537976e2d745b980af165554d63ef8792aa0b0d24a825533a6c20ad4a98c7930f2e54be29c87fcaa5b077485f552ba9e62ee2a94c65d0f22161c3fe4d339a66005aa84c5c52a11549e41f8fd1069a0242a84c01f0a765422a92cdcd1659548e349807aaa432ea42d28bb6aa3f0d2c1a68f9aaa3b2de45d58ab9169d546e0d881b30701539e1d794e6aa332dec0878b18aa2f0c4c44f55158762539aa89d36108e13a760ee81d901220d4c0684d4588223a7442b8d4507bd54465ea8bdf0ee22d12a87cd3916fd5436132875eaa170d441a98094aa1319dc0d381d9030d541e1fa883ea7ef3e34216842f07d24fdc03d5505a5c20e02a81cb6f16824b0c5ac550183b202442e38670a9ff455c5204e558b8e39522e4c5c9245d53165c28be1298a2d0aa7bd4f7170d53f62a68497099153ee5c087cf170553e65c38be329ef2d145648b5ca2ef2d9c8bb8b38a9eb2e145ad833707c153ce5bd8ab916a153c65d994af0c0153be1a39315075153b60018a58a21f0cdc88743dd87ba29a2a75cbab17122d7c5968be1066e4832a74c09b08d5539e1a3837ea4c7498c5a554e58c3e538e30b88d7217e04ac2768046a9c3125427a54df8776)) (q (ReplayFast.packedGroup 6 0x1d9458d57a591762122bd1cba317425e863b28b8aa19b425486683e0af3f0cf48fd95c2af3b5b1c5d0579b924a4442bccd1111cb637dabcbc0df22af455c8885795867a26c44b69324af271694bc8cfe3204628fab9ac0fd06fa0dfca6a9734af1f0b8403d520b9c823cb61a385c70b8a482cba88f2c81fb030c0d180fcaf1b18c456e578b950e1e5abc4c77316795e1e5aa8779165d424645b86912121420684096d123455e1643b9783880e31f2bc0d0a90ba540563879014ab4b22dc3488e0310f2468c2a885572b4a5c1a9bcc8b726f1227644e9680aeff2dfcbbec76716655dee45a87c5186a4fd2bbcc3211b155dde5868b6c947b28f490756f1ade2227abadc8a3113e46a4234975aaeeb08744a956f18fea5bc2bb8c7f51431512630e944900855776bb997572ee257745e75773ab622f72bb8c7612edf2ae45aa576d97b61f3c5f1576b97921f3c5e755638132558ab82d70516555da65cd933f17715d9e5d58bb913822cb283ec23b20f95756aea8b7eaecb16e434697638c6a17a2ae9d5d316f1537600c94dcaec315d42a585a09cd30d2c73456fd8f9e4ccab1bc73b2c6e08ec11993830a725bf4a6b8e6d01255bf63fe96fcaebf12bc5cd4f5f9ebe20fabaec2db05ba0e027a1c4d91646043c7a14e0f80ee01e4299868f2e46383aa89c7612eb1473e1a38ead192a473c0ee9512adef005cb7b575b8fea4e02baccb4116de5c2c4b695c2aba72e94ae98b36aeaf57945c1568996ae2bfc5618a81170256bcb448aa0955b03dc1df863d15595d563bf8b388dcb0cf437257539b1a0ecc72086430b8e1714ba98cba82031a4c0805753a4165d461058044ae9f007c097554daa9a2de29ccc6290b7e250430a806d273114ae04c80770d1e14ac707574d97325d2e3b98b44ae932e2c3b98b36ae8f16e434b8f46ada31f1cb685725ab7a5c949ccc66f273219dab42c3432d095b7e07096dea3cb044406c91e4ae8b25ec1f04c438cc2310c55e5475867a215c2058c31088251d2b7cd4792df2229a843d08717695d0e3e482310e755d065e8973f96de570c5a0573d9a4a21fc39d82e108695cee11c94e6a9d30264a74573988ce229ab9bcf8d0ce25cd61709733834a01eab98d1031bbe4e02b97c7891499254e23e847f05d606e44a9572d89a62a5ab95cb550e1e2d5ab94c441251d5c9e2c2858109420252b90d0a30f121a4cb9057258dea25027dcc7f51f715c8ea9193730cdd5c860bb8672ae3f07cc382571d85aa307ab2dc53b201a596ca1d42afaaaa0abc049571b84660242b8cc53914f55c5e11b907cade3228c18996f0ae2b14e455e5713985e0b5c21d571183a607740b0570f8f3a30c2909c6710e0a484c0f98ef4ae1b2194434840b242948ae00b8019245627aab85d4bb28122dba621c53318855c266188b82ae0f01dc2ae8e0eae0b2ea45db8dd516b95beeb7d8bd2ae071194b478090adeb2e045b6840b2de95c063ef87ab2dfd592e42b964aadff4d84b7ec793150e1ceaa00c53928015beeae18b7091b3102c42b8cd112f230c446c83deadf3119c8725409867a26c29d6c34f08c250249d656f78032006c4f556f5867a0f82b79c46711415bc6234918caddf118c7f680929ac705bc6b18322add7005c00d96eaac0714ecb0156ed8b8e2b62b75d6a114255ba636b889e952f171454b56e78dba5402b72c4652996006c00b8a16adc7047c02153c591364f1433b56e1856a5b5c60f8a0eadbf03644f45553837607aa948d55325215b765208e5b26495b6e60a869d186621f2b6cc44b18bd5b5e15a930cadab1a6c9ef887aa07b216c811903cada7061404a502390b6408ab68c69b10f15b3e3578fe2ad9b03d48d6564f90b6111c20383372c9d3ebe32083bb01e607cc7d756cb90fe537c0798c14a6f34de495c540194f65002b64ce2f16e9571e10c8d0693bb019c4ee868a9b8317142e38dc0aa3f2f6cae38b869ebf3d7ca8f56c78ec22e92b62c76117655b0e3d7969cabf70d54afd56c189b6124ab5fc35508015af618583fc9c1f19bc7078672ad771a5c48b56b98b4a2d92b5bc40708f95ad65bd833716a117fe1a885fead673f8c5a54ffd89b23ff2b58c3bb165137ce2ed85d301c237cab48c7b12d215abe2dc85e8ad5b07cc03d56abac4e5aa6b548018a8770084a1d56a98fc65552b53c53b14f55a960e291aaad4734e45c056a19a722792b4fc17d2a4659140d58708ad3b14cc972562b836201ea9a4c3572c564d2400b569b8a76589c92d9620ad3301dca50569780f64b840d88382ad2b4d742998796a6bb0d249ae807aad271984a9f56798b3a59e2b48c42706520ad411a82e69a6b06141ab962b1a6a100c36c82bb002d3fb61aa8fecad1f0d5cb15568d90a628cc888968b889e4b62b44c96322214c7622f845d21c90f8e1f1931d07c150069dc9400ad0f0d24970967ead0b0d1484b56838146029424050e7802e439aa56d67f1f2e52b2b40d1a310fd59fe1fe83fb02fa59eab3ec7a7083a3e12b3dc2b500f559e63d785330d1e157a046ca2711ba2874668841f011a21a2b3bcc3527fd59d63ec9673889e2232b38ce4116d52276299855e863b0c7444e4cc588463312b12c5b90c6658924c0c2d513014b666f792d8a4df1a1c9378868acdf073cb36c1a103e959ae34692aa98c331846ef5669acd208ec61a8f8cacd3) (q (ReplayFast.packedGroup 6 0x4d4c7ec8a4b1b7e5e8c47d8b1914d22b9c5c08b7915562e245a58b83083628045198a412222491c8be8945089e1a1496c4a0181be3c1c4b18d411d720daa47dc40b26a605545258dbf2f465e648958a0116ae2d645a78a6115462b7c5af8b150f9e169443b93332b9629043cd87a10f4619e43438f070e6a1cdc6ed900d0946282c2eb81f7041a035c460879709b61c5428f88fa940344ac6df833728de2ae41db8dc1109a212441f86f506a2403450b965b140151be19b8bab2cb62cb26dfc6431c31292ebcc93531fb2055494c8a4b14d22b9c5c08aab29722e245a58b61089a51ba525c40b1b7e292c53a8bb315e62adc5b38b5117721f3c220933322221e6c4b1975b8e6e4ca610c8e769b7f102c94c8a8115862bfc5d18b5717ae2db4baa95af15722c94aee91110c860f0408289631cee0d9410c80d30e6e05740f990a29497102c94c8fd90c9236fc2d2975b16b229845518adf16be2d243e78a4b10ee4cccae58b2f14821e6c3d087a30cf21a1c4928737201a376c38a8717045a4ca4505575b8c9236fc2d2840b2532596c8f0509f90ee572c51f867912f2427a8f0cfd923c2111c55c95132aff2c5c52c8a9b15ae51be8888e5b124a1d3490751e1a3c2544c5964dbf881629c45778ab317562d3c5b2957f174a1f3c6df9111266615244b187a32b314d4e45881552f16211c933889f062611a4321975b2ee211a444f831308161fd4895935328de486ca6083372cb6285ab36c7092cda19cabc5c8b1108e18fc933889f062611acb9087350e6e53f4bc5579982aa22ecb7a979925e244babd1cb9d16f629d45798ab716a22ee4baa8b1ea25f1eac39a873729fa44babccd6f52f3145de94c8b9d16f629d45798ab716ce2d445dc840b08825e5c8888b1f1cb6190c9119176aeab111cbaa57999176212442386432d4a0f0ab7ac8bb1b395b1e3d587350e6e53f411d823327055a963d587350e6e53f411b822d27055a26a7e8734acb7037c681d1f51a062c42ab2c2392ac9594e1198c78aacb4eac6a38c79107a1edcb2d5347a9fa48aeabb978aa4170f044244f43877e3db2787d4e9114d0f8e1e08f6c82ab0f8c0aa8629179a2f5464786e482ab0f8c5ea8bcd02aa1b963b08bda82ab2f345ea86e5117618fc4288155268d1b963b28b9887c73c3c86586e50b7e585442b8f4314fa2f1c5e48afb1742102c5e7976b2a92572c99988770cf21a1c342879b0f4628fc80695951c1e23bc4bc9565245619c44aa82e902ca0f8a865c5bf0c52185c99688b124013d0e78793991e1e16fc3148617265a17d4372864909c63d0c5e88ba30f3a30c45168ccb195e35b44588bd72b5e482c865812b164a27e457f8ac315025d547e88b56a4172f5cad78bd115fe2b0c42b96432dea469461496a49e873c3c2df86290c2e04143728f4311625b1cb29876117ba2a145638b0316de56049058b272bba2d641df884cabbb0cf4bcc520b96062b1c542975516b2337c3b38b409e8735b4787c6e51e86482c5e38bc9175e3c3c31f876b17213c3e2d28bc716fe102c3728bc910ae2bec53e86491e1e22c45e7976b2a92223499995cb148228fc3d087a30d0e25e446888ef12422554aea965316d5575672d833d1e9a24941ef90f9058e094c1ca4f0f96fe102c3728bc910ae2f1c42895d5070a3534aee8ab116aa499c19b8dcd087e258c78755d596fe215c5b595d5067a583c1e083bd16462d546268e5b1e1d482e372920b2c2b5d5c5c0520b8dca482cb0a8bd10eee2e4ab0ad20b0dca4772a89c64315b9482e372863f2416544c5e88e190f3a30c451c88dd0c7e2db45868add167d544e905863f1c32482c31f86e515ba1c3c42b9512a41718fc42b8f430dca58545408ac315fe2f445d88b250f3a102c4338a3312c6396c6fc8b6d2d1222c45eb95af2eaa2d5c1d9920aaeab102c19b9796ad1321446c683b7154137e619e8df8ac2b18fc3729615108e22c4b29c84d2bbb0edc1d995dcac2b1b94b62870f0c7e215c7a186e5108e22c4b0a8cdf2a2558562d28857253224945198c310f3a2f745938b6f11c62d627a1c6e51ac35e745d146e5917635b4bd286e5076e0ee46b08b7f16661dfc7a14d61af4a1b941d9840b070a5e8c6b08a7d157e2bec5588b55066e2fec5e795492f2d358645d88472f4a1b941db863f1afd1b96bd297a30dca2dfca5c8b611ac2190c1e081552a872ccc3bf8b769ac32dec5c08b191ac23d0e5bb863f268d358625784d90ee6379c59989c7077a33846a08b4a8dcb5e943728b6d1762110419e8d61189a2c941df83c12d122fec5eb4d618816215c4b68e5b19a22fec5eb96531f091b96bd297a30dca29f455f8afb16d6110419e8d61077e0f045aa8b3d2b86396c8888bfb179d35865d785a51abe2c8c0878c4d12e6255c2fe84d9268e2e426afc63f0c863d0c5c846e5af4a35843728d5f07820554baa8b8c9abf4d1c3b28b8c8dcb1c3c42b97a30b4a1b941df83c1253226c44b681550eca58520aac8bb0b3e357c38181550a3a146c24a95428dcb1c3c42b8c41268e1b94bd353479176167c3858703035a548c0fa8099268e1ec44164d61af4a5e8c6b087651b55358631f88570c865e9c3878bfb0dcb1b9422397a925320ef46b057a98b4a1c3c4d8896d189a1d945b157a39176211c31f97a28dcb42ac5cd8bb9165a2dd426c86e4af4f) (ReplayFast.packedGroup 6 0x5314b9b822d2c691b0608a869102aa2e145da8ba70b4a2f4c3608bcb2cbe2f643d98a4d17c2408c3e78751947e21da360c11502aa2e145da8ba717a61c6c5f38691080e0cdc2d288b92f161d944808b9712be167c6e687030c822ca208ac155022a1b045ef47438d26428a360c15517a61c5c38a870f170a215c5da8ba70b4a2b2c5838a890c921d445ec856301c21a1c51b8dee8ac71c5c38a88570b4a241c3d1831f201e28cc51a8a2d12d2282465787430bfa17e42b196fd0d81158e2b8856310191b060e486c113c2279c6b488d321f2110c887490790ae101c19b89f50d0a23fc4cb895f088e241a4fac857080e0cdc2d28dcf146628b47838969195e30ec463891f12a20f9487c816f038a17ea4cbc857080e0cdc2d288ff11a2376c4af8963124225344608caf123a28cc1f290f921b615b4bd6475182aa2f2c5c28857176a2e9c2d28bd315962c1c54487ab0ea22f84862964f1e0e258c4cb89f501c21a1c2ea49f5880e0cdc47f86852b9630ec98487d90d7a42f24cbc7ab02aa2e143a88be12c9e258c5d38b0715122b2cbaa8b2921fa0cdc1ad82c120a650ec5a184fb213e25f6320859f1f6523fe6ed922111811d463d588b30fbe229441187912dfe167ca7e411582aa2e9c5c28bdf10ae0cdc5da85a51362271c47f89f5107625f44808a2d124a101c5e98acb160e2a2432488671a7237bc3cd85492f2e303c8be8c2511a2376c4758909124225344cb964f022a5eb426e85710ada1d4487c955904020f9208ac3370b4a26c44e38dd302295eb6203885710ce34e42a483372f5a0714bd8c445221d045619b85a51362271c41d897d120226e4711908909b643e4259910f0bae11142208114af2f05545c2840710ae2e9c5da85a5066e240451688671a7215246f7892514822f4c5ec9797080e215c2d28337120228b44338d390a9237bc4af8b07151245141678f04af5b1b044f089e7184a234c2219094af2f215c5658b0715121e9c6128efd17c221dc7f187d90d7a4314601503d8f9e40f2bcacbdf2ee22f2aaeac4532ba94b462d392d0add3106cbcb4415a01e1052a49c85b2f294fde3d993f69c6b216471a4c3f866a30fa796c5bf1e59517e233945ea80b169ca0240bf867602faa01c06928054dc61a993709fff524c7ff53f58fde5ba46238d97113e1b84bd647c591721f1479a93f4af5f1fbc458889f0d8e1b4445081e12f5b36443af8eb706161e649b0855126e952961c7811302225292968c02925a135ae2b88d6aa60f2164983568b90a65a2a525c8531495577622695dc882b215c20a5349830a4d223a6c03d0e994a260529288ad3f01d4b4f4d45866e3512982c6bb26095eae31a8ec8a18b1374862507790b641daa71c5b729c553962db94e4a477006c91d545f8ff6517a9eac2bd27a950860d89420985b1e346164ac986b62b22b90c6c92e41583603c960caa030784a8055f186a257c2a66c35529995e960109486a8b351640ae540590aa5012bd1c02111512c4619b8b10af330cd46fb40bf8b5602fab66c6372d995bbe3fb96eeaab30cdcaac5509aa1240324f6c85713d9500e1729402a6af16dc9ab54838bea520a9c7c5b9271d4bd62cf92f4a0db09b4836561b879a586a865c6c321955abe3639272a98f1a5cb5746098b061822a4ac6cd2929505e1a59416a6db220ca634fd786924db2307c60f1fad3bb624b8eec80d30b94034578b90b63b145f056278146029424155a58f7a21e287ec7ab2c4d05560aa90fd116e1a44ad28e0310f23ccc60a81a50356211c33987090c7e14e42d057718f665d9e39a9347a68e1cdabacc4071ced5d2e3d996690e6d41de223887720ee443ab9fc5c518f15cd64398fa523455646ac88b6cade32e7458e8df916c94e665dc8b89165a42ac5ba833d23f637e2909d76716bd43f60aa8f71916a43f27afc4af16ed23ee7b88b9c82ab23ec2df862902aa3d7c9cc415591f618a442685bf0c2e0e6c47d85bf0c52185c0aa932d273220fc0658359041e1ce439b85050f6e548c9095353883609349a2c32114794b7e96f87730ed62d0296fcb950eda2cd26fdc2392b3516c62d88dfaa3d708cc96f51e584724eac39c84b928192776ab4854513b930fe06f8c3e941719149a248fb82aa23ec5c38bd5176e47945058be326a65db443b8a411cb65a948f58b72ad4b37e4ae18b2b168a55963218cdea6a72f5445d96f51a9a320c5cc80511b825d2a8f2c8fb17aa2edc5d48b8716ba0cdc203979923ca36fc5958dcd12be332c9a9951f17c54d4e45896f0a3cb2e1c5ae8407066e2ea42d28bd5159e05545b9978b088247945f194c72a3e2b245208a4712c6249446e8f051dfe22fa84fd6a5225d23ee47d909f23d70ecc1a38d4d1b7e3cb442697352519427e0aa88fb23d6427c5c08b8326a648963b68b32a13f055447d8a0b23d63f649a995e3088e427c5b68bd1167e0cf45868987130a236476dcccb1db5427e223840b2eb2427c2e385c52aca111c205887726662904523879b1cb6237439b973f08fa08cc9125759888e20dc19e975916621f3c19092ed10ed427e223909f2acb1f343e788d912da5cfa84fc40b213d4d4e1de956525b318fc66f51ebadea5b1a6e0c239077a4b7c15282a1064e09da525c447081626245198a4108fa30c444683170f3647aa505c8b11a9a5e2a47dc1552f32)))) (q (q (ReplayFast.packedGroup 6 0x1e743d38ddb17a222ec3f196ab2c0645a40499753016248a47f249e18b524de40aa86c70d8a1b2435789e117722edc5d78a1926263f8cb62879b148222ec72d87e322d25d4c59c95c316cd27860aa86c71a9e427c35786490b4a278441b870f179a2f3c57d8a7d08164c2498984471fc61a14343879b148228fc6688979212a0f7c6ed82a718ca25343cb95d50cce59c26a7c85710b62f8a4f0d09f0b4a055436386c50d921abc6a78f7121fa3f8c5208969076648ec4f0830f2286325287ec1550d8e43365e7876117b93dc67b890cd20321d845b550cd97c62f3c5ba840b0f3a0cf490f88669a9f427c0aa86c70d8a1b2435788bb1a9e4bc4ba94d4fac3643342d2888f203229049478b7312d24c4cb02879b1a9e2d8a866c8bb19064e6284fd37902aa1b2436289f50d8e2eac3578ba92f3a4c4c45d87e30f3645a46a797488b53055436386c50d921abc5308adf16ae2d3c8818b5f05d2216c223909f106e1c3c38b972b212216a45ae8b592186102c98493131b8e1e8c3428687147e376c4bc894d22d9427e0aa86c716be1b24362910305d22d445ab86af169e169456f8a612d6640645208b4912d258145a68e85162a216c4b489250bf2431cb42501990b60cf480c5031847247ac15282a1060609da7f2cb8116da40c4ab84f7197ba216cb20970b147d388e5918b6b156338f471749e1a236594208ac369022a1b1c5f08b85066e2e9c5da85a517a61abc20389e10e1e1c5438b8bcb1562217c348965f0f665e54b0188791fca1bac3778ab92c9e146c7838963009a1b045944ab197c2111c203833715962c1c5448bdf26264c247f185490d0e290451f896319a225e484a88fe93c35e445f04527876a51b21b4c1150d5e1b2436286c70a4e20bc41b836917024e0438787150e2e2dfc8488b8717122de45738a6915560d6c2d48b830f9e222c5208a3f12c6334420d8fc91bde373c8be854911fd16a62d489e0909f1c3c41a882f1ee22eba1b4c8370d8e1b14357835b06d21a4445b8e0310f210141728f33086a06ac48b8ab117462f5c7f18ab91482258c6e68b250c86213ca274ab1916e20dc3878fe11562388c2d0870d0c8647bc3d9870f106a20bc7b8cbc91d362e42711cfe1116e388c3d9976b1b8e290455c8963109e4882558c7b317410da641b882f0d8e1b1436486af0c9243341b48a8115fe3b645eb8bd505d256bc9849313111e1a143438a3f19a225e484a964b0ac723bc4aa82c686d3192435786c7219a20bc362835b0e1e0da44f085631fc62ac452089691ee22edcb028b989ee33f8c51f8cd118621e6c39a8ad1a9fa57aa2b1d0cd105e2ee45698bdd15222c3c5f18b9b2c0a158c4e38cd11bdd27864f0909f156355245d78b911497223c505ccab2c09278684f8bce86d31c3c32486af0d8e43341ad8437106e20d441786c50d9218fc4f08a0b1fc62ae45208a3f12c633444bc8a4b0de21b9c3778ab106d2101c6e68b2b1d0a0f049aa4369882230c43cd87350e6e130c8f884b9043208dc116851b06d201ec02080d302f606d2558c7170e2a1c3c41b882f06b62f34aa48afb157e29f45e48ad10822331484a868511fd292e4b1863f06b6214442783b72c36292c5589177176d2ac687e8411140255fa525cbcd08224882505cbb917c62f3c203946f2cb63a148f049e18c7e1c3c1ad88bb10a2265c4f087ab0c7e22ec428859f1a9e20b439b801905b60a5411e49e18e1e20dc5e68afb157e29f4baa8a4b1562396c3a6c74d24b1265ea268bcf0b531eac6a74527822a1b1c357852717462ec45c0979317ad149e08a86c70d8a1b2435785a916f652e49c08b8916f20d6c32485270d2222dc43c887d05ca10d40d5899716ee1eb44d7c76b1705265e45b8e2317061eccaf2452785d22b9c5348aab170e4db44cb8b7709b25814a0590c5138e25a419c833b19c229046d1888f08a2234c60189af1186149c2528492932f2e1c20d936d06b6265c5c197570f9e222c5208925253236fc5008b18932f18fc5c3936d06b622ec6a7879b10a23f24519892525320edc3d5977e8b53045436386c50d5e16a445b869110f221f41728405066e0d6c7998435035606bc7b88a0b14be1684386864323de278442d8b9b132e54928f7c33717722ecc58f87cf1b9a325c6e34a0b97562e9442d84470f9e22545208a471cb6237489e8b37141640f63b58b8a9417282c97896f09c4718fc8f745a9822a1b1c36286c90d5e16a24f0c3370b4a388c26c94af207a2e6a2d4c3370c9243344f08af3177229d455b8bb710b64c2422384070d0a1a1c7f18a41147e258c4928cd112f216ac2d485cf212a0f7c1b488eb03f6231a4f0c5a5066e27842088857124e24044d88957145a257c51f9605186256743cd96351a9e5e445ee879d1b9a2f3c5968e852eb62dd26a7c8bb0b3e353ab1acfe3173548866e68b22a2d30c9c41250cd866e2bbc5388bab1752101c42d9309088e4c4c7f18549147e33444bc90cca1fb2cac5b984071c21436e6ea8b2ca0a7268c7e64fb3ad922cb24fac017003627d251bc0170036006450649f58032285a072ce7706ca08740724907920e27024f3c7ab26c127865db979317c5265e4af891d2c09241e33c891686b3007c01083588d83037c6a0916906d104560aa8bd306b6045434886c10e1e2f2cb2f87b3215a3e348068a4d1e66) (ReplayFast.packedGroup 6 0x45dc33985390b422834bdb843f2936200c23982bb26c2535cb5e82170f36428c202822d03561c1432195f92e9a502c4298f85145a28e466588dd2f73491423f57b788061e3439a4a0daf6e58ec4fcca0d00461dac4fc57b79d62595e021958e8cb7403472795950ce24ffc71f883f07f21edc32d4e718e720b8c39a4c43acae026404b87fd22ee43f4bd98e712f5a310c34786932a4638fc15a95e7261a4d249708102af5b43f40c18e4f298619c4a80874f107a4f542004e71a2ee5ecc87e96572dda56b4aaf8099012e1ff432191910cf2310ca918e3f056a579c986934901d210140698e70a323074c04c94c323221c12b76cbd523ba2f32738cd612dda28cc78391d71ce25c5aaafd55f16d95c5e19a964eaddb21a4429938525522f3ab2bd1772b5a5eb404c80970ffa060c0db946f21fa1324b8b82752f6610fca0596ed0121502eafc864906aa0af4a0587930802085c3cd840504325d344298f85146628b451c896319962374b20888d185211f486182f11cee595cbdacb6514022c5aba6d74d17a95ece87e81832d1e3ac40485717a1fa31e4b8b822d2a46393c04850fd812e026487e57ad8c8607c404c80970ffa51bc2d087050d26548c851935aab5b060c04b834f08be40f420191e32d1e0484a91874f2b5945de45b86911c0645dc21793df0aae31ac38487032bde190c0fa579d97ba1e745e7579b80ee01d43e54c2794fa2afc57d8c26af2f011c021861caf2b09147f9579396ba2dcc19a8b5d1cc62caabbacf051dfe443cbba83deacbf04941dc965f20a956d623895b4af230c9c13082a2ab872e1c5a295c316e55e2e5ea876517995af6b5e8400aeef20b4411830706555d6e09690be9ec73e6c0978f62aea70c9c151574981be0512ba0cb1d1752336c5a7572b866a5ba2b85d74117055c0e0d78f8caae711341c75007aae6401caad8892adff0ef481856ef9bc62d3a69dcc951b2234eab72cea928555b6e96f8bd1167e1e145c951cb869e11748e556d590fe157c9ef56d1846e1cf2952c0df25495b2622e845f24755b1e1708244ad8b0af475692e50f26479429c83130ff95b0e1718244ad8316fc30a806d0cdd5aae42f88531d0e590ab52c30705455a16172843c9a33049468c567185c23e02b2fcd910751596e0218045075159462268e5e9d2b3a54b1b8674a6f34de4a9f4e5f9cbe2232b27d14f10d142a68548c20ac7314e4a6d8674ac6b3c1c6ea546fac6a51bab1bc17d214551be3da853328de536caf556358f6a5a72a5ac23929694ade78389250ba60d0419f92b6ac430d04463549f86920af4aea949f0fc200640c184012d864b82710c5a51c41046e074811b01a157563f182bb293d450e86780192996450a84cc79b2131574e3df8f56aaff0d2411993caaae305f4b22552980ea08ec63d54af877e513aa37c7b50a6655dcaf58e952a5214a433b81852bd951b61de93aaa89f0d2497092e306fa08ec079807aa8170d2411982bd2c621edc9e2c7b526b94e663d996390e6d4de633283fe9d9f3aa400d90bf251e4b6c7675355ad121e4299dc79929b64f128f8c3c3109147be224831b090147961a783a4a3c305f4201474d866a1d344cb51cfada24f7a8d8d6db22ef5b5443c516d96ae4cec5aa50fb88ca450a867d0fb06ae0614867514383063ac404b86dd2e0643f629d9620a1f71fdc15d96ef213f14ec3cc508188c65b9281ec34f074e46c41d64fe5911e222c21f8ad18f9a3fb24cbc853066a1134bcd492390a643ec606474f8a760af40484563ad8a2eba1cac1550d8e1b24357839516f62e045a594b916f22e243a7856326da248c5c187cf111629044b4960516ee265c4f0c3b31ee1265e3578b7b17061f3c4458a4112d258145bb863f1cb62d847178b19077e320c37892fd132e013441b8b33049a49624cbc92506664eac912492382aa43f43a7c1550d8a2e045bf9757213e16a63b28b76872b055436386af0b5227842b18d4f072a2f5c5ea84472626223c3cd8a4711ba450c5e8873704722cfc8e797768ac722dc84043959fca2b448a181550d5e265c3638fe3147e25e46688a411cb620dc6a786c50d92586c8b6839515e629d45db8a191a7230c42058def212a0ba4342856307bd0e5635786c71fc6290472d8d4f0d8a0e54b528b72872b586c3578fe3147e29044b48e5b12f2334441b9095106a1abc3248d391862102c6f788d90cf21a143cd83df07c21ff4b0195eb0e6e059417486670a6608ec11982c700f6024c4aa894d01da02c41a680d1124604140b7860100fa1d3c6ed839514c92b464cb81550d8e1b1435791431fc6290451f896919a245dc1d98f71207a4784b028ad1176d47865cc8ad198621e6c5689636a07b40f45d25177a286055435789970d8e3f8c5208e5b0d8a45b48bb8bb716ce4c4cae1879b1a8e2ce28bbc5a51fc628fc6688d4f20325c2c4d88a6515c62a9c5b98345068634e46188def201e1a143cd88eb0e6a57ac46384a30a3e5b028b6cba92de25594ae9514382aa43f636296c7213f22ec31f859f10a2307497b499782aa1b1c36286c9132e3f94af183bd206247944648050932f1c6c4cb96c69fcb0ecc7208f2d9b7e3cb27b8c63f109927862d489e11ee24de45ea4f7197462f1c0aa86c717ae216c5d885a50d921b1476c8aff15022b0c3579309262619e434286870f36)) (q (ReplayFast.packedGroup 6 0x1b24bd944cd9d0a18fc026920b0782133404b92fd0de25a3c09b94bc899b50ac13b822d1eee306c152429590820a541b442ad9afe0ab45c84395854e0c5214ac395052a575426643eba5c20fac03485510ce52a5e1a48d6f07f605f40c289812ba10ab6bc48bc6852b13341ca87e3099a0e5414a82ad060a22ec7c4465f880a196e429888f13463e1227cc2bb1ea90ab6266809b09f20e5432d82bb0f261ebc79784d102fa525ca4f4295899a026c27c8295072a196c45d865f0b3a13441568305061e209479787b1152e1a4c2e393fe952f025c04d8a970f62024c12294cc855b197c2ce91f1258a22ec15686f3108d0ab61568fb702fa01ec1928825062a5a147bb8272a93f3fb454b80928cbf025c45d882b060a0c94a91865ea3e3025c96288bb069e407c22e968f02620eb4184830307f6100c412865d82fa5a12266c2950cb61974266516985c65862897ce4f2bde1d3c3c94f8797362f3c3bf8b468cbf197c32187028cbb1b1436490e72dee1d9c76c44cd8cb60e5445d912f1a9a197423990fd293e1334a8080912cf2548c97096d68cbb0e5445d912f06920a5432e8f872f661f844fc4f879f0e5a1a897c295072a22ec89791f1072a196c14a88bb2b5a45a42cb87e1287d58365e68b992b1b1dfc5a25169a1ce5bdc3bf8a36a25f0e544dec8bb246502ae42980aa8cbb0cac16982dd07f50a561ca92c511764bc49058051052a1abc36286c90cba0c9c4de83bd10a20a8c3748311105526f61ca92c511764bc490582950d5e1b14364865d064e014432d89bd10063e2641586e9108d292e47d91de937b0c9c36486c5258a22ec42386e9105620b48a589bd053e0d544fac2e3048519768c68a19146e27d476c944d251e11344298a4a852b0e5445d920b00a24bc414a8097064e19741de82a3054a526c12d82352d1e024c633d5232c5919761ca8295064e025c45d920b00a24bc432d92c518ce10fc401949b22d23e1c14f82e32a4601ec0be93ff2c8a168c202865d108d319e1ca82951176482c02892c5108e319c0be8f2f11761f8c8b44c679f123edca91806918cd3ede15696290ce13e2619388bb22d220b418689bd0de631a41ff49bd812e026c186914b08060fec14f817d2c450a561ca88bb1c1a0e5445d920b00a24bc4962829508e6213c2cb865f0d26548c1948fb705b20b8cb42829f137a0fea14ac3952f66074c21f81831176482c978865b258a0a543d895232e461c1cb2285a31f110a56bd990fd072a22ec90592f10cb64b144238849225e0ca414a82912a465c8c72795ef2a0220f43a78216a25f43f42669679087e060c45d8825105a1bcc33895012b1a168c41e84011f13101432ec65d1abf2eac5dc8b752f822d7a32ec65d1ae2357c5d18a7115de2acc5d08b4f0e1e265a6afcd5f14ea2bcc55b8b512e562c7a6afcd5f066a2d345ab876516a9357e4298d5f15022b0c57f8b572dd22c926afcd5f2f525e9a6b8cbb717522d7469fcc3f165519765b68b630eca2daa32dc3951176196c32e86c50d923e2489789f92d3634fc4018305061635c441287c126b934feb64817d01fa25fcb06807b0b3a34fc6b856c9869235bc20192e1060235c2b4dc8bb23e144be7c483951176320c89751d78042416a7c4c395258a196c32e86c90d8a22ec90580512dfe3e244274e1197562ee45ba8b5f1c222cb27c4c7ab24b5197e384966f03ea19c40d58f888cbb0e5432e865e855b393c15b82ad2c5a024a4fcca371db21dcc873484fa31a28644fa944d251e486c47191028cbf22ec89987ab29fa5a6c6d884c90b3a1c0c321966c8cbb44cc87e97b329fa36c4a61465b872a22ec9788d4d225d0e56420865b06d30da41ca465b8cb61b2436286af13f219e432f86912a46197491d96ed23ae5b24b55884f080a0d24b5e56c9869e5b248f1465d93f2548c32d86930cba283615a90a30f2d27e632d86af13f228348d88d612dda475c42785630b4a557cb218a4112d238bc4649636a3af2f5c5cd876b17b9213eaaf8d612c86158c4298a41147e169466891d7066a24944278bc7181e2f428d8c8b723615f0661f8b2c93f3196c3648a0d13f1473e45b91cf10f927e6be0883f1c7e3a541ab853b13f15f062e285c70cd2199c4fc8c7510063ac2506c65b0d921b141a78e83225631443348a0caf7f39c439a855100f55ae6b5c8b66af6f214cb1745638ac62ec2b93c3351b9958de5928b270ec22c8a8f2d00d1c9e57b4b1b86729e5b08ecb0c4c6faa464ffa621c53b201a548c034953e8cb7310c8bb865b1e5a557cb7691e5107a17142e395e7057a31bc40184730f324f5433696bc98df171c2e28eb11fda3d9433687cd080a57b43cd97bd10a63e146378a2ca3cb38fc56c95e70a76403434784d1157a2a5cb9384f8813f0d3c20182b7042240f404f91e49e5b0d3c8bb865b2dda3144b4985c72bce0af4bdb843f2d9214e4af687990f361f34bde8f2d2f755ef65eb8b9b0eca2f3abddc853111a28fc6688c0d23ad5ede2e395e71d623d940be866d2bda5a14796c3b31e595a4e1a78c511c7e579c0c2968f0cee14e4b64565788362d7aaa7c83d2a9e563c1dc8034a8171714a6d96568cb7196c349952321465a4ca9f82b52a6638fc29c853b0f265a3c04987fc8cb7393c806865b281605f433690a32bd9502e32d883d28de40342648e4f1886) (q (ReplayFast.packedGroup 6 0x198e5198c0e899b01e434793fe823b027c36181550b7e324467e811c85633cbc3ca411d813e1b0c0aa85bf0c52185c996811d1ac245b415884e709c604142df8e3f2d26579cabc955f1a6a0d5c0c2811f26920cd421f96bd071e10144b68d8706d35c9cb1b42b1813e1b0c0aa85bf265a01b433b81850c525b04a9182b122ee047471f96932bce557c60f87990f361f3414a97bd089a5eea14ad78b173104762df86c3265a38fc08e84e315b2011a08ec5bf0d864cb431496c100da525a04fc84106d20a5431f8c8f013e1d0c08e91b10cc613343a792e10f9601d4b6b91688e9f1a3c29995ef100649742394663a8de13343db952326ba0aec3c695ef08e513369b09533099a5a5423995230b8e1d3caf7411d8e86198c04f884f152e101421592e1084e1a3ca5985331caa27743cd8ead2abe214c226811d10ce1abc516962d1996579c568888c93bb14cc72a969d2c06579a427c09f28de5a1a3a1c09f13c20a52331c09f25b20a52266d3612a6611cca9186c927fd0476226865a813f0a5404f8663023a213c4ee843f2362557c6b08e952962158c42985a5188627cc6b884cd2186303419a841b1466258c72d89251cee1d0c3878221167d35c63cd936093e71abc2d294b110a610fc23980990ffa5eb433c9523056a3d442668c37218628cc51c83351e06106c78389631cb6237495183630076385c3a196832dbd04764ee8663013e10fc14a8649023a19747088d7129a6106c99a8b5893bb198c04f843f239e27cc74a89dd17ae2f745ba8b5f26a62d1a4eec43f10a62774189830b26c21e643cd87b7214614eca91817d1abe101432d8f850d5e28cc5168a3927fe258c66588dd29ae2234a6790c304323aca4eec853087e11cc13a80990d92060c87e87fd13ba1e6c3db95232e464794b229501107a1e3420282171f0a08645198a2d1472258c66588dd111a430c759ce7725762dbc1908b309d2b2f545ed876d168938465d58bb916ea2d7c5968c51883630fa4f9c649013e10fc33191cf052a213c32e89f306260c2c9b087990f361edc851853b2a4605f462886710d5e357c202865b1c21357eb5e930d06aa024a628c0970136535c11695f293e7192404f843f0cc6473c14a884f0cba11cc04c86c9030643f43fe89dd0f361edca9197232bde5404b22883d0f1a08b42028217048e357c4298f85146628b472d8ccb111a430c90797b516cd277636495332a4644ba32ecbb7151a2f8c5858b7316ba2cac32e80af0832105c4b68ce113ba5c12427c63f009a0f04b888473013627ca331c09f052a18fc22f845d1052213c08e8e9524761b1422f845d24760d3c21f8c512d2614e433185c729b60e74af682bd2d86085a74ac2950c7e20a404f845d08be0d3c628912b1d2a1edca918eb30d8a14e48f24eb39db20064873876d00453a5639b95ed149e54ba427ce850529198eb49853929b631d4b6287cd0f3652cca5884cd90a6223451f8cd11f0a106cbc38b5884830cd480b409f899a027c3318295023a3584aaf8ead1ae210142b185a504820aec42786af1eca4c34b2195e7148228fc60f896919a21e6c7178e9516553ab68668bd693771d845e7484f852a198c08e968f04820aec04f84cd2abe158c6b884051eca0fecaf38333201a3acc33c879b109e2cacb8289bb264935c62b1955f1ac258dc2268c3f22d9198e12080970136027c266829523623584aaf89f3296652c422685630b4a310c35786629887557ca59844d2c862904a818e5b0e861e743b0865b08362d5a3a1cbc714fa2afc57d874d16a9198e15d88532d1e198c7b283fb2bce14ec8068eb30f3219e43cd87cd2c5d198eb4782bb1886548c0348663183e1d0a621d68f201a31a404991e11fe63fb24f9c63f009a482c1e092f70e024bf232ec44d1ae1090614a8241023a13347c4923b0d8a14e4b4789f32bce3d94758865d25c927ce29c86c5052a047404f84cd201a310c33c868f2a4659fca9f83330f360cc44278b5f0836484a427d55f0ac658dc2268f01186d0cc65ea86e51799090604f84cd052a46c4aaf83e304ea52cca58844d06623e2491d86c52d1e09041aa8f65057a478410b42418b261b1442995e7048213848068fb1188619e4a9187cd056a0b9c446879b13e5027e2668295013e025c04d834f0576314420181852a9e1d0e71f8092823b18fc45b869110fa10bc9ef859903a9027e31f8829069e027c8d8884f24761b142c9968f026240f41d6817d2cde09c47bb843d0e0a198c71f409f8c7e20a41a7901f077222dc1d283a7109e09c47bb811d013e05f4b428eac899b0a548e78743099a025caea484f8d9256b2266c743099a473ca378f89109e3a0c1a785c7281659fc04f91e102fa428cb184743852a1d0c8f84e959f922d245a8909316291d0e15d949f29ae1d0c65980928e8714ec25c96330e863a52a4fc35526de3fb28f8c2950c7e20a426691cf109f3e24a4f884e899b473c14a84cd1f1247c4aeac09b0576575418896192c5232ce1ab8cb2ac3358647b25629a0b612e404955d585763d541ab95d4ac330d548f094ccabab0aec7f6879920b6125c04951f1a3e2423a8e7c691239d47c674288b71f1247c4a4fc6c50a724794a4bc693141a548a8f0ca4f23c2588a8f8c01b0032440ca268ed9231a005c94790e710a6008c2268335049a3ede3e78e5e9f13) (ReplayFast.packedGroup 6 0x52ca28ac3272c0d061e363818107ae18cc0c380c32359061e36383d70302460ca8085b90d1a304c806818728aa1454a688f6b030251548c18be68a2b3aa400c804720522f9a0c3c0970fee14540c3560f809a4bdaab6c77d16811b5e36b8b54a75f01a49d7556b878e0a720c3c097219e061a28ac07700ea2af43e5853b2ad5054e2c9857d0e0a054c28a4efd8a121d6a56cd56d1701284627284a08daf2dacb078ad88a2f2d643ba8b54855f013c28b41818d1a1b1c77e94550b720abc0c094551dfa1b5c5cb8bd30db71d945e542af8d8e16e436d8e0f0d1a304ca2a8efd2a022f7c1eb8165201a2e1487287f72df22dc4157879b28e90606806866f0ce214cc0bb818100f6428caf78a108db73bf4a2a90cf0db65a4e87d90e49dfb1b1c77e86d72c8b58a4b22568f97b659fe3b48bd4aabb2a1caae508ba01a19bc338853302ee3cbc845567997261dec5e3566d87161cd22d8c5b1136159165c9878117a157ce6688d872be532de5e88b81196e2db2b21d5ed0ede1dc43d58d47166958ce18b8482ac63403c5339350ac5b0ec41d356298ed21dbc5ca561996e25bec6fc96b1168558061948235054957ce6188e9f191157be1188736abdb1d8c3b78b90abab349403d887f05c21cdaad6c329054a0b8c413557d87764eaa65bca8115fe32dc5ea556d96ae10445ea46d7aada1b5c3468f6b0b72304c33881d91ea155b62dc868d0d8e0f5c609900d1ed6076427a8d912051553e3c08b90aa671ddc5e5552f97b6541e3ba8bccaa0322b4ba354cb897e38fc41f83571e0152ce5e694d32ad952c63bd877d1669527e272851285ab0d24a82842705aa1002787c7f91e1d525e132942aa803106cb8b514f88362b1419a914e8db71b6c3fa9400a1ab19e486a5381ae524e02a37d6e522965a92a2ac8b11ab9507e07585eea81728bc4b653ff8c724dda9eac76b00450e5e1cb883ea6f318f41e153678ee62dda9aed1710f314d4e31e9222a6930e3c6b9945a95432a845c051b3a366531a99ac4bf20b54c363f99294a4cf1fc4b8a525d89ea3142920cc7920b608f403c84c8a47709941db91591e9d484e5a58b7916c2238c58c51f196ee2e0c8f2c785166545a6a0f8aa89a671fcc3cc469b823a19a434d86dd08ca3daa34dc6691a661b6c08e869b22d2433c00b469b86aa0064a6587fb0d3545a63348d330db60474867801b1e0134ce334811d239e34cc8b451e18fde3ada699c11d0cd2473c2e381851a65473e2319366a2d345a400c903d02394646abe847ca2d319a408e8f0122d23d449b3801aa2d31fe42778754a25f5ebc08e50fd9cb6378a86dcdb700313a1e4298e87111532ce2268b72986b2f745e78777173519a661a8101023a43f441e86691966436c00c82b71ea2100a87ece3f1965436e0f08eb0a19721a43ce94d29967047461a81010d9231447a890cb0fe60aec3cc8cb30a76011a865c6c92c263d7600b8f009c230c1c18187568dd31ba4377884698cf0c241868756986b047408081558b06161c3aa4101823a05540804ad9975e2dac0578b22909f2ee45af8b75015e2cb232ec4f326590d7e4f8873106be2492266cbab21b62ee20aad03d0a721fc4b8c94db2a4619ba080c11d020222ec3ee8d5307d631bc63385bf02a90fae15a87b10f250556423863f09e9040608e9177099a30d415e835515b216fc7a8845f0306100420290cb0f9a213c08083eb2d3a4b82080c11d1ea2074c0ee843f00420074324810102aa19747088b5f1eba2d52708ce111eba43365ee8779168d3d76429888d147e540c6688f5c9c232f3c5b58b3d10a6420232ecbdb16e62d145ae8bcd2a8a0cd4bbc415584be3dcc10b865d04323844429888d148228fc4b18cd11f0a49041b18e55066a1e745b7410183a6077421f811d02aa014c8668643232204040ad50cdac1a3844429888d147e540c6688f850f3a2e845d78b5516d630fc591484f823a30d47a881d30b7e008400e884f2e4218fc97287370e6a198410587050a0a1d6a865c2bd06aa30d47a881830802074c2df802118ea1d543ab93d50cc213d410587390c7e31a62828704986b5ecc6344ad99c7e13368bb811d1eee13346378ad91ea25a3c61a8f010f6e14ec00d87f315792b6608e8f7721fa2b640484fbd80ee3ef2840d2c3111940f629c87f118e93ec62c0857d1c113e268228b469eef17142e38f009ea331446c88c710ead3cb6b5e93489e030114023875a9d67006c00c97969cab2d5419a8b6a986b5a3cbd98013003600640238c3498d33fb43f98018986b51547f8469d89ca5e8a34dc75704d20844b008eb687e30fc434d93df186a1a7460a82b526f10fc6634883d295a1ee429983f110fd31a641f967718d235c63dd887e9a6b0edc7e04c518eb6452c3aa415589ea2fe40aa4c438fe2356a427c4f5109e31e2568c5810afa1d5254bc7570b0a1d6a4fccf8d0e6a130c9ef484faea21d6a0aac4f5008a1d6a08ec11d1162367408e86c702aa213c458889f24ce1fd42328463146e5bdc4eec7651db1213e427811d0d8e0554933846508c2118c458889f13e60144b7f89f90b0215ecb3689dd0d1e1a4ca9185c71e5927ce1df8c84909f0474363815522ee499c458889f2196326c32187f5109d2776a838676909f1194231843f22064204767918d1432314490d474f9176482a3a1c3b72395))))) (q (q (q (ReplayFast.packedGroup 6 0x46a481c201115a1b745c28b71067a11045ef818111662f6436380970fee229c46c8d91060a25b44c38b0d1686240c680916b12a534065b88b85176a04546fc8b5b1652597411c8be692071b1cb5246dd8402433cb4942018d8e240c6a1890304021b746808ec48dbb1b1c8d486dd113e1f7c99d4d018d8e3b1c81e880b030234049424e938f623a4c4125285974a2c0c5638a8517662f445c18b6f2b02215c19e92849d8b1b1c4818ec5040234045ed503d8d8e340481e4201920608027c9c23b0e6d202e36385bf1f26545c75981dd03b2202a100cec529ba1b1c7638649040246a436e94c29017250440586770c4e01b2a6ec7ff20793b163638ec52fa2228c794933b0d8e5abcbe887ef11463ca4a61c7691db13ca634896af2e5e530a481c8b3115a240c6308f2917062f6c67b8fb8a4971b1c2df97249f733ee46184f298ed23ca27dcc79b1f713ca64818c610d8e22cc4568f2929ba026c04c87f5249611ac2958b812a160cdc5ab8d939b265c52a85c90318c22e043fa924b087e5ce442154dd8136318404c87f5249611ac6cf8d5b2f593ca6456809b18c20264925846b1e5259fa6c9cc610d8e1fd492595092a1614e404c8e411f725c64be085c70e66548c6c94f298fea5f5a630c5390fea1b1c63a94db18de19dcb5396d29207060445688b30d8e240c794909d2dae43d46308bb317062f6c5d28bd110ae102c99d8fa129ba1e6c19b8b592db22f9aa6ec40b10ae2a145638b0310863e848128a1d0f361c3c38a871719a2361c5e48d392db21a145ac8363059e5f6299dc01b29b931864818c6121eb1b1cb6b909d0b7e254c0968eb298c31b1c4818f2926765c6c3b48c60a01f42fc75496c898c31b1cb6b909d03022e8c76c8bb10b4a210c50e8c6119a20cdc6188b570f361e74b6c8bc698c306dc57f8a810816215c50e8a2719a226c446e8c31201e4a0c6f7879b0f3a30944758bc7125624dcb6c8b5718c248340ff822703d609e487a571b8d8e22b484e967eadb339042e285c72e361cda99dd0fb213b3dac23397b29e531b1c867933a9207060445688b3207a240c7948b8317b62e945818ac7150a2f445b7958110ae0cf484e8bb3250b210c50e8a1b011a33444bc8c17123a34e484a86852db1450e33c90fe9e5322cc456903d0c9208024a9c6c71282202c31386f5201a13da100d67f04021da45b6420184020cf487d42019086289c46e8a1b182e28744bc90fb10ae102c22096311e5237dc04683df07c2080405c8952a1f71da45c04903916622b481e86c71ed61fbc21f890317062f6cbe28b6e92071b1c48185bf181643ec891c78116c543ee459903d0b7e3b9c87d86c71ed610fc3f7928503021b1c2df8c0b21f6448c7b59509087e210c50d8c17071a0e3c1238105205225043158b19241a522c5a551238f022e2a87dc6c70b7e302c45687811731240e45988ad207a1b1c7b5843f0fde43ec4818b610816210c50e8a2719a2236446e8c312532598c3cd879d1a8e2daa481c8ad116640f487d86c71ed610fc3f78181228620cc41c833d066a0d0419f929916f229a45558ae716f6210c9438a1d1436289c0468ce119a2305c46e9283224630946ed88eb0226043c49588c1120607ac07184810bae0c8425184ab16662fbc5bf528591b225b46369004a2871b1c7b5843f0fde210c50d8c172fa543ee3f78b73170e0cf44218a1b182e31b4942503d8d8e433c81e914321f6006c00b97e19db25f7e3b48022831b06e40c6911eafbb2c64b938b4aae8f1b1cba34f0f81321b1c7878e41068e44aca6d82331f62364a941c7a12505448e715912307255f6e1198736afb3101c84288feafaf367c3c18b44afab0c84125911f09015f4e636838cafa31b1cb5783131145545ea8b8f92af9f0ce4be6c22706d542762df8cf31706560466889790d8e2e0c84e8b6eadb3169481287150e2e5ed404296d8ae0f2e94790c77517411b7636e8f20aba32de400a8b4ea4cf3dacbd984690a723ed4b839266aa37546cae857cb893613d2821d04301c55f264bc910eaf8f1f0441356efadde2d9209ec25f027949b6091926cacbb0eec14e4eb3802e3aca20ad00f2cba1052be2c843067a5ce2a5bc21104dd364e6c994b6af871e6477c8756aeb30864bac4c6197022d5c6308842af673dac3f784691d6d4cee1c2846124965ecc767503d9ed61fbc232889f1d6e14e481e971926755ed64758ddb118e5ed408891c0af83390439c823329b55eee1dd9030ac5b0cd48125465868e58b263bcbf504ca367ca328c76ac5b0484b1652cd807e00ec9668ab6af6b23cc46081110ad95eb63c0878316695ea606992ceaadb32c45ec956d179132c67e98cb116855e9ea998bd92a9f2f243bd8b94aa67553ca998b96af132e5c2578bcaa73b007c9ce509d867a4272ba3ccd112f24276205909caa9f1dd4aa7539d89c64e72b9cc8d914395c8e63d96ed846e01eab6bc7f72e711026b4188d5184a102423e56c9a20633b487356c59d5240a2784c03b1e115b0e90c88d9130d5ac66188b78acf357b4b3c566b91b617e2819d033166d0e561908b44830f0c5c1ca41818302061c36388b32cd55a9604b809b1ea23daab4dc81d06030c043c9510782f6441ab0cc14315ad581eb0c8b84aa0309741d653bf84ca4efaa68c2632967013414f5455876a0134bc84c139caa) (ReplayFast.packedGroup 6 0x1cec549c559092e2a4c03d4d2b8b7612fc2f880690e750d7657b8115161d02de6688ce110aa169c96388650ba60b440cd85471bb623440338905133227f4c0080b701c60d7496089b0816f002c05b8d2ab00333842d385d30a8e5ffe25787a8affb15a429257fb90aa2dd408a8b68aff31d542788d9520d6082c1479240afef18d48d657f595c629945538b650d365d545b057f395c629945538b1716922d94baa80df2426493c34d8b689583223c4458fdf087e1f341a48fed1d42315456057f197121a6c5e257ef9aa61f74bf6d3750f2138e671c89c6a5ff4f0485f527da4fa2b4497f57eb8f9a3dd2bf4c347247545a62e28f7704d640ea060caa9018245a2bf3c5c50b8e3c0412f903a9eff3dfc99257e5804240eaaadc9ef16cd48f645d8d4d1c1a556c010923d09361f743ab826f18ce1e62855d0ab022a3d6abf1c79b1f094bce9798b72afb31694a49555b9176383464888470c7e556c6a9575f88020fec0ec8802ac3710fc1fd9026aab713d42bb809b2ebd3d6e7ad916b1739409e813961b2ab55f5e802951907255f4e7e78bacafa3493c2eb97c5973212bc5e657c196ca23ec1c957b38cfa58babccc59d2eed5e262268b68aebf1f9ca1f5725ae4a08cc08c572591765c927add16b1eb55c96b928e0d1a9a48f424a9132a50b4a145db5747ac364012b92cf01069a51b4b9288bb1a9a211c91e863f0aee13d4ba3826f152d5d1e7088da4ae731d543f38c509dbb569c76e8a40ae4b5c94780572f8d9e18a430b57258b8639b20f6c12103da03cc0ac571da2b60e2c04c9394a11b0cd4846571b88364a8a8e2d1e3238a0ff2b8cc9ef089a5be687e8a40adcf2d7c5ba8d8517c55b6645b8e98ada7261466589891cb63f7c8379572acff16dc30c861503be59fab52d6a527294236203908d1bc15b26b5e8472ad5f57dc5ac8de316dd456e31185b722b631fab52c09903be0e2c9f9567fa72a04bc2f6801f0d52132aad9c5b70bde03ec060801f18fe56cc30c565d979e5974b3f884ca83f18f42de941ea3db2f149c491ecacff17dc5e7896307820ee45a38b75044239dc202841b17c659fcb49c87b10fa1eec79b567f92c62f3c1e08b4704420ee45ba8e77083622dc5f145f7979e17dcb2ec77b17c117de2fb84fd1869549643e87bb1e6917deb2e84fd03022eac2fb874f1f0d17de4b18f07165a17dca92565d8836101c5f192c51711591e3db9390ac0f0494a5e5581847601eaa85c20b207554261328c8ca9bb131431c85f301a61ce4a61c21906d542ce4b18f0717565c9c6e680df16ea20e419b836b171208643348bc50c7e504c5a38221179e3b245f1867d21661762a09c63f105150363659412a76f22dc9bfc87b10f210b479a52c1a4521ea28abc41b22ad4a360349264a50b2d9ca3a8b7aa4cf11f423f83192c8d492e5d590ab0bad485e03d8d251ead128641e84a0a2d7169c2d28baca1eb008411591eb1a7a006487a84e722fd44be5198f07292143d60218137219f08ac12e82a0a07b007c09b4fb98fe23142719c33b1c6521ae4358639098a35e47e18233141d21ae07c8075207a18d4435838104664e447dc4a0f8b76283a7dcc5f30bda12fc507c5bd141d21ae7dc8b2d0c6a34745ba80f900ea01dc20291a325c206cc65a8be31712409c7ec8f170b4616ec2de85b9067a2ee45078bc5189a08cc4b68ab10e6e33444bc879b07c21934435503d81f201d441e940d097e4e442f84fb995c2014c794c0f9077e18f49db81629e1f169c5e24ed5916e4dfa759c61702463aca762c84d1c170edc7628669204e0ef45af8b7517560f045968b89080e30fc7058bb89d8b0ef45af8bab076e2dd41e08b2d01be2f147648be32712106c33e97169c172d7c5ba8335165a2eac3348b89080e37344af8c172f3204144a04df793d2175a6c9cfdf134657126a1c41b06423b5423e4d018836113492391111472258c72d88dd06c64b0492c49c1883619f44e04c61889a4c9457ace5b2221254e109883d152e1d5c3f9878922420062481c8971132078a44ec7f50fde13da405d0a30e7608ec11993830a9e01ea37ad30f149a06bc69246dd8bca068c88c8c1511391b1e45c92aa8a575c74a1d4201837a06ec1c7418197565d7c5e7411baf122e9a08ac181225e1b1c0c082010236026404d87f50a723184b5788a70a56227c459924b08d61b7408a8d9316b51b76100811b18c22e143fa96af17be1b1c04d889f1f7228e446e88a7013211ac4598bd9087e499c6cf97191686548c89d8f0f16b5046e100811b0d8e3b1c4058181113e228c3fb87df21ca11942348f29022a2f7c5ad8d012b05046e10086dd030222cc363811b2df24274b6b90f521ca04545ad8be72e425b6208dc201115a2f7c36e8b8510ae2dc4220833d02361bd42df89532e8e04144b68df68deb22cc10088ad0dba2f7c08d95830d8e240c8728b8516e20cf42208181174e2ed408a8b5b1a02229c46c9509242e49240e9896d1bf2581c59486f50ce25b9c41e822b06f62bd40d797128deb2ed44568bdf0cf21bd469c815d1466034c7838e0a9a032f9cb908d468237240c36e86c71ed6485c924811b0b7e4a344a0411b840222b436e8b8517be22cc5ec8b71067a11043f788d9130e2c345a1896d12061b1c7b592172a1243945da8df916521d5c123825f241e3ddc5608b5b069a)) (q (ReplayFast.packedGroup 6 0x23469d91f31db21f6450d8ccb0f9a5a4463792d713b25a64b434eb7923a305c626810f10720d0419f90970bf931be1f8918d10a6318450d8ccb111e1abc6148a1d19a2338400c801b002e011c4e88983006e42fc50c8ce50c365e5c51b861f0b7e285c57c935f258e1ae416891988bd70fc48c68c611aca006c00c801713a2260c01b90bf1d520eac1d7911122050fc685f801b00323aa400b83f1142a17ac21f84471e3a27922f5c019002e006c2f5802307e228546308a1b1996011c85f8ea91d6e1d7c76c87cf22ee223443b86af10b227944ec92db26a63e5cac78c6ea6a71a4444184710032006c00b80471d521d7c76c87cf22ee1abc9cd887f182a1eecab84eb78032005c00d85eb11063c043fe45eb98c2286c665801b0032005c75b85eb0f9a4d4a75bc447302517ae45c801b18c2289c46e87ad0bd6605a1f8cc611436305c665844d07e23b6475b933b0f8a440c907874926a517ae45c86911102209420285eaa6a7006c00c801710ee604a75bc5530ed243921f8cc611436332c75b8883070a11cc226801b0032005c3e6887722ee22344f286af10b20fc44ec51f38032006c00b80471d521d728d8c2d3053d45de44190bf0036006475480172b3a224c21f844d2093285478ed2db075934ee2a98df121c933962a990e50032006c00b804700823aa43138c8d1db247ccbef4c618aa6210c8724891986654922a9d0bf1122440c69d8019002e006c2a98023008e318487388a91e39318644891030aa6006c00c801700820ef4b72489191222864824944d0036006400b89d10082260c01b90bf19ca22dc8c69177271a4a3c19a982318c2034c90d83c10c86057a8bbd049289a339445b918d10a6006400b801b0aa6008c85f8ea921ce2ae419089e522ee11349618a77111945de4298a1525b60eb453b843f111a411c95d4ce591222864824944d0032005c00d8553004642fc754935321ce339450a95b514ee0ee490d91b110ee279496d83ad087e4b5c446889313b2214c3579177142546c650a8023064229045238f0711ba44f44f292db075a10fc95d847d1426101443e97ab0cf2375450b4ce58032005c00d855300464124a268a77236233929a9d38d251e0d6c824944d0032005c00d85530046010485f8a772362486c1e093530c8652f28d8c3352092513422688911432006c00c801713a2260c01b810f015e31844b98e5b1426255c520919f182227648d889e4a71b41241db95b4a093326c31f89dd0032006c00b8a370aa64f527cdc7b3276e5dc278ec76d1db123e642e816903ce111435a810d2f9223e2478c3370b5a05ac08480d5237623c44b34dc1a33e1acc8244c818b5a21643598e9a93bb478476c48918c52006400d8017008e42fc30d86cd0036005c00c8f9b0b7e2be4a2688590aa6008c53b8047217e186c3578c81142a563c21f89dd1121320600c80170036154c011944d14ee011c85f861b0d5e4e344eec01b002e00647cd85bf15f2513442c85a31902285c2a98f011d924634af3867d1c59241ec0e88468aa7006400d8017008e010478e80170032006c2a98c811432370490d890721ce1dcc76c80471aa5241e4ee944d0aa6241c947801b0032005cad28a13116a5aec57c85ad0d662ac4c0955a593ba51342a98907251e006c00c801713a2260c01b88bb0c6a21441de91031ebb0cd46304dc19176154c31e884693bb154c31a8c408aa7006c00c80170aa627ac7ae89dc99cb48cc90d455389fa44cc00c801b002e011cb9c8ce5220601044838dc10992154c2ad807911765dda672c0190036005c0239739023a2be450b8ce50cf219f450988b52b49339600c801b002e339450988b50f7a21e46d8913299cb006400d8017142e011cb9c811d15f2169c483928f083631e410c91331cee128c67258218b4e2402483c907275b22ec6ae4c818c466082483c8bb0032006c00b8a17120e56d41db8c811432345400c801b21ce42fc7548c95146e1dfc92096f69ebb006400d8f5c9903006400d8017142e241cc12921b217e3aa464a9103008e5ce4a2680190036005c50b8ed9023a2be43598c8101be006400d8017008e010471084d91e3b3c7451b4c81823a2be400c801b002e285c33c867d19013c7631f91f2920f42fc7548c952206609490d801b0032005c08a88af275a01cc57c89e520e6101c5098f1d120e2862c12c3b9190a56d2b2dc8b90d42245aadac01b0032005cb2d834f2b69608e226833522ad60862db8f9aa68b113420d9344b03f396c4c48480b03b1bbc28d581ba61e1a841728a4cb0331a842f658179b661e424dfc01b0032005c3ba89bf2675605603a82b5273d4d6e3db935ab0274b144f258118bde156478b580f820a1abcb8c4d778c4e35dac06c1b30d59602e2a985590e1145fe31b90d89ecf1a7c7b350f589d645fc01084990eaa1d6c605831122a1047e317804d0776048c08f90f5008d60261a393aab00f048c08f90db008560166d08dceaef7184c0ef8c50a883055462881df0c314b4642c92d111154e869d09000a6e308e4399936f809e14728edd0a51b2a048ca20500797ea13c41328a971b3e4dc478083511e964dbcbad470b9fbe401c804977b26d907d697b80990af206b6381870b035a07d2112cddb23b6112419a833f0726092c1125803a16e17b2549c06903662a4ac00c0690366) (q (ReplayFast.packedGroup 6 0xd9c2eb81f9044e27a425781111b8a28da0dfc023289a045457c80e30cfe006c00c80171306274433d83710aa643940cd8843143a361c51388dd00e63bfc612892b1436305c6f1867d142622b433c80df2aa624fa0cdc023289a045457c85a70aa643941b882790036006400b8037217e3aa450a8ecf13ca403c676885d00e6101c4218a1d144e361c4d888dd2e620d9477f91e101b231ba071c023289a045457c85a70aa643941b882790036006400b89d1130600dc85f8ea90336038c50a8ecf13ca403c676885d00e6101c72b884301c228745138ce11b0e264c4d888dd0ba65cc477f8653091607fc2a088fe81c7006c00b801901c6279419e8023289a045457c885d0aa643940cd85a706e227444c180371086287450d8ce119a2264c4d88c170ba65bac32a865323c2122c802851f0a823b64102870f02ce5bdc16087b32705038e2a990e50336008ca26811515f2169c13c801b0032005c4c18037079a06fc419807306820cfc72b884301a628745128ce119a2264c6bd85d3049e195432989eb031e122425790af1196230448f890511c205b4071804b03ce07040a141bf803606fc7eb91030aa643940cd8023289a045457c85a70032005c72b884301a6287450d8ce119a224742e9824f13d612bc51b846b142610aca6f921b1c5e3712235c5a710aa4942127c01b1fae440c011944d022a2be411c92cf070239f48c641bf8aa64394011944d022a2be400c801b002e011c754824f10aa284c81481bf2fc1093e2a990e5049e3b8c8c6424f804651344ee8023289a154c872801b0032005cbef81bf91561f7c08a87ad114236cc70083e92775066e011944d022a2be42d3855321ca0dc413c801b0032005c02090bf0336285476789e5201e01cc2038f491cae210c90d80d3144e0ed446e93e902b1066e00c801b002e29ac5098023289a045457c85a70aa643941b889d113060e1472b8843143a286c6708c170ba6066c4f2846b10ba4c5c19e9005039202cc4d891e109163b6460486b127e228620cdc55321ca210c51388dd1436305c50e8d870046513408a8af90b4e395c00c801b002e29ac5098371079a066c23f847d032a06fc253824f05920c7c73b933b0f8a440a127c023289a045457c85a719c2174c4c983710036006400b89d1130600dc256824f1bb623ac63288f3253a3e0c24490ae895b008ca26811515f2169c00d8019002e27444c186b10ad2286494e892119ca23442568a36894f154c8728843144e23741b8847d062e11fc011944d022a2be42d38e5703ca286c60b8a1d1b0e034c00c801b002e010485f8ea910660e3c09d921b02b20eec881836304320a7a0cdc3cd0aa643944218a1b182e28746708023289a045457c85a71cae006400d801714d6284c1b8804713a2260c01b8ea90336129c69d8833071a0e3c0e480b320523b641298251217a1ac450c876f19ca28da69dc023289a045457c85a70aa6439472b819b1086287467085d31436305c53583710036006400b89d1130600dc69d84ad049e28dc3588dc599ca2862253c4050046513416088ad1e6a21f2127c5a719c2174c4c984a70a82195c94e80b5038a247c6b488c7180642bc127838c9a77395c0cd8843143a33842e98a1b182e27444c18037084a376c039920f213626c4102848b118129ae011944d022a2be42d3855321ca006c00c801713a2260c42a8843143a33846688993249e174c6f78d3910ca21a416885471bb631946e2929d09125ff21b8c023289a045457c855321ca006c00c801713a2260c01b843f14d6463442a8843143a3384668899306e2285c2d3867d258e37bc77196a110ca174c202841d22063b3c2a38d6f1bb61124225816511e643c42b4940486e3008ca26837114ef286485f8d1094d7008ca268371143210fc9f84371887e008ca26811504f2006c00c801714ee284c1b88a6b201e4e02535d1030036006400b8cf114d606240d38cd486e3008ca2680190036005c53b8a1306e22794456889191224dfa1b8c023289a006c00c801700e6154c8728a77142610fc85f8ea92e52101c1d583ad076a0dc4a514a778046513408a8af90b5a10fc13c855321ca006c00c8017006e42fc7548855108628746688d8714ee27949c0840b18620eac676900f076a5cc4039921b059e26c48dd91e118df22fc76c4a778046513421f8ecf0892112c2a990e5004651344218a1b123a28744c98d8719a2045457c88550b5a006400d8017008e27444c180371d5240a476c8ca311e627648818a77080a107420f8d6f1bb605943408c618cae150c4324a77802e006400d855321ca008ca26811515f2210c50e8cd11b0e2764881885513a2260c4348fa10d061a043cd8ddb0f4e351cb7b49d990aa27444c18dcf00e6106c60686830d020d8c1678dda8047006c00c8017217e3aa401189d7887e111c226904913c917e64eb85491bb61a24167922c8bd716b435990111d8617e2011c3f1231a006400d80171a7617ac53b80228bd7006c00c8017006e260c4e88c611aca0fc48c69111110609e42f5900f08e517ae1f8918d1a7647cc76c87d910a6318450d8ccb1852223c51388dd182e28744bc8cd10036006400b89d1130600dc2f5928f13b2279419e840b27924a7c23f83e123563adc0c649d998c2359400d8019002e27444c1803707e24634888910310a6) (ReplayFast.packedGroup 6 0x2f7285ec2bf17750be604d87f105f1011e2a89375008d414e7798866a01f077c97e4f778fe23c4e3f980169def19f45d64293a8c61d7c1498d9095cb171c2e2809092ef402444542bf8eea2efa149c1e11e25024e2d6897681230244049428d923a332c96b8fcf0bf90256a99954e812702540498016825330dc3599052808f1e243aa40458fba2f841468045008e1ebc2ce8826808f2f8414688b9008a2f8c7f58cb904be2b943cd87b1025242f4023412997c63ddc9c58a0f178a3bdc5d540479f322dd445c8be31972091c0228feb04be2b943cd909b17121ec479787dd0eaa0afc00b84732b2a13bc023817906ae04a414942bfa01e0afa84dd7472093454c61842bf9ae607bc12f8799057e05d41494d7382ee19d2572c7dd104e1be43778597002e5fbc7bb908a904319f4a484293908628746688be3178a4e247d08c0d10ca10145af867d036a03e45d5412997c61bec0d581a12b2a0ff49c48ae51711011645c8821103a0c9c19487dd209201ec02280170a5a3fa2022c7dd0eae0ca43ee904929422f1403d8327062e3e645ba8be3048e097c1498d730f222e242a68531008a05fc1ab8755008a02644218a1d19c24394a2291510252185c068861f01a6426a872c4d3177213d42d6851d0c82479c715509ba49e2eaa824c32917c61f7403b909b21ca1e4c3c882bd2091439618b8f9916ea2e246b990bf848e32e284dc327002e3ed403b97ee903f19f4771428d9f322dd43ee8be121360c5c1948327215e01ec40f801708e6165c411879b0f5a2f8c9d08b89217e210c50e8a2719a2237487287090d8a160c9c4875d181a0a4414692e316bd43960f281f3286659bc2418d6f2cad42fe5f190bd99ee42d240fc7dd103e1d5a85ac6792a464e2443250af8f5e1674411481f9f32426c19383290fba097c148828d0526207c3d68f350f261e4441188811df2152c9ef481f97c20c5c5ba82470fba2f8c6b98b891086287450d8cd11b0e305c857879b0f5e3cbc40f81ef217a2d7c85a8ac5177219e48a88708a17b07bc21492812d2e3e7c38450b596ea2d7cb73817101a604140878159165942be3ee87911046152c8244d73a00235ccba3509ba1362f82824d0491aa5426e3ee88251056167c3d58bcf0ef62e6a824d3751eee403e9b993749faf3be465c4f9984ca32e27c1cbab1e3b19f45e24f018fd21f9c00b4ee9a2a2187276cc6b317853b3e42d885d177204545d64ec397022db46fc8b249d6f2f7c7438be09d532eec3bc8b3a9cfb2f343bc8b449c471b7c37084eb1c86005a700d4b32ad537165bd833d16cd36ce72e92d69a930ec482a4d3b8c66437a676c2471cbd33963f28d948f7b1ef46a34ca3841609ba637c0f7181318dcc0c4af9a5ae29fe655919e92ef1acc4bb92d694ef07c4382411f89c6047a537c8c3216a121c2eb4a6b88ce11a49df801694770eec02682392afa47ac8188739069a12e47804a379b3e401c1328bf518e207741d484f128e5286608a8a190f261e449be807926e9286608a87b50f6e4dd49be8798942f4ee494840fb907a12fc07d4a15807600f40b88aa69427222c17e888e93d7352400b49e5916e23fa4eec6cf025d27669bf8d250d4e10bc43e49d796ea37645b349d196ea4bcc81392ed2b4d26fe3598ac093072a3c2628ca1183a147437c8a3b0be524fe58b841b06b618a431a8b6716ca5fd4bf98b691e0e28cc96349059e32569c64b836291ff1ecc43c87350ab232a2465ca5f116e150420288911e3237344b38ce912be305c06f88cb16ee2d8c6fc8dab1d91232e2e588b7095e3ba433c85d70eee245c95394ba8ad311a400b454190fa1a9c7cc44ada30e2cea253c9171e6a1eb443d82d72a6912265d78e2316fd038e45b80e288d7026c23943f1895e2c6a1b8c3b306f9093e5cf8ba516ca23ec42c87cf1b81070639985f2837f17a42f6855b2161038e215887d037e038c08a86970cd106fe215887d1c6e0d2400e8f9900ea06c453740e3885621ec43e855d1c6e0d2453f82d91e6e01eca8d81b1041a29ba020d03b093a1d6a011c6cd2a2d005e020944d0032006c00b804700465b1476c40418032006c00b90bf1d52275c0204073a5063092020c01b002e00642a990e507e246344218a1b1996214c0118ed9008e22343e68ff08047154c87280230ee2439a01bc7b32261008e00c801b002e011c754875b1db201041b88023289a006c00c801700e6154c8728843144e237450e8d871dfe25e41ad811515f209e401b80e30b5a06fc76789e52e622174203910f13620d9405a88be81c7006400d801701c6285c0118a77289906fe50d8c1700820dc49078253123a28746c38cd10046513400d8019002e06fcb7b80e3142e045457c89d1006e4af465188f313b2284c4568ffe80833aa400c801b002e011c3ad8ed90aa643944218a2711ba286c60b81c1251e06fcb7b91030472006400d801701c6285c1b88023289a27440208983217e3aa4150829f07760c5c90d848103ce344450c810f1d6e094c1c941c184f2403a0dfc553137e43920cdc21d0b6626c2071c023289a006400d8017022a2be4071867d142622b433c819b2572440a0cdc55321ca066c4218a2711ba286c60b8a1d1b0e3384011944d022a2be4071867f0cf6169c1b882790036006400b89d1130600dc039920f1bc63bfc4758937037e)))) (q (q (ReplayFast.packedGroup 6 0x60c6aa18b7e8de71eb4379582f888e2df2c16d2d716a160ae0688090b0532d84bee8b78a21716a45c0412797120cdc5af4043824e010a787cf0f175522d65d886b3177921ee8858bba8de722d443c887b0366211c352807b05ba1bcc416582796be2c545a98b4b16a22d24c12c6b3156160761888303104944fe31684eb227e161c8fb5817880a4bac963581395722cca1f8c3f116395ff63598fe2afeb3cc423887050132168276aced500d24ae2898c8b722615fbe2028540a2633b5489882e50a813c568d091a91e2a005abf0c8b7006f00dc65457df80a248de1de82391a8e0a9416f9236af933fb4a395237847248daa45c4f12915594e01096529323264432957979b923f42b98c2db06555ca61958826adef0d2cb75c34d01215b96b72843108663494b6e56e79e6a3e32b72c8ad06c138de0798e36adbb3cd45264e3787620df2405ce370f664ae41b080110366202ab62c0ed012152ae3e48f928da71414a5546d18da21b4ab5fd05b10920f0c84788a9248213bca7055818c7e22c43148b8b175632045ce5383adba2232818d58106f53f86a398cfc9abf40c442687390a220142654c7b3195100de3dc887918d6156401b449f8042127c9c146d38da6005a10acd5f2d7a08541abc35701213d4e2c181df002d3a5e0228bd694cf299c2414a0f9d2e2d1c4238a0f27fe2e6c45d878517b93a5e5078b891d2e1cd439b84c7097e086411b822d00f6024407785ed0cf21aac00a8be29d2f2e2438d879b1fc21edc5f18ae91466396c4b18be315c2355c5c48411066e0d6c1db8365204e034c42793911e2d283e5c485b90b6e283c80e8bb91d2e2b841168b2d215a1cdc39c8be30f36177420896c5105228cc5ba8e5b1bf13a5e5c485b9203a0cdc1ad8f5317c61044b5d879b2d7e1ce410c8e972d8b219c5f156bf8f562f745a384c50f0a2e6ab5dc7350e6e48ac52796a19dda16043c94f538f6642b439a922b149e3bb42c08f5281f70d6c5e780fb2cc216e450796972d323f845f1569986b659842dc8a0f2d2e2f1442a9686ad2f0af439a95171dda4b92b43c41b0f361eac8518bdd181a28e446e8f89087e3d94a05c1a51d6103ee1ad8bcf15c20edc596940b1c7e20fc1ab80910c6a03eaa05cb75107a16e42db8a0f17720af4116810f215a1cdc10b8be327121e6c123841b281605c2b30ce3f107e416c1ab84bf01215976a65905aa3af2a5c3ad903b29c2475ab2bc021003a5d4439b55e78fc21f8c00b55cda6e6448220cd2b306ce01c41b5833b0832489aadac8b7203d569645b8878aae3074c0e883acaad741fc43255678e1e1c4c12b4073931228cc9a88def00e508963ce8a41147e27c472d896919a231342b690c71bde4a0cb3e8837067e0d04612922718060894398554f964e2dbc5d99535821e2be2235c09908d54cc65a98b5f16922d445a786b30cfa2bb24facfcf23be2da2254c8c309523092019c7ab0f5a1f8c3c587e10fba203c40987890fbe005c0ec9535266200cc5e68bd52ace11b49a7840104ee27d41ab876701222d1414e956b2a9d559e236815786921002019c7df0fba1eb43d587e30fc2005c998803308da1eb43d587e30f161f7440788130fbe1f8400b81d90f1254d4998956717ae2f3c0f0879b269e100413b883d06920d5c33b89f501224e243b38b4702ae55ae286884682af0a7c5af83c71c0230340ab8b9b2cba28caab3cbcf08da4d3c2008277069221244fa8be1053a3fda019c7e30fc2005c0e981e10f9a1e6c21f8853006514361e0829f00a2143428884a0a00b0cf48fd9004a663203cab3956b26622f5cab88bceaad7117cab58b88ab3b28fc6688fc8aae3203cab393310ece2d1c978876317c14cc622f8fd90f9a1e6c21f9331111955ae22f8fd903a607843e6879b087e00ceb1786790065559e5e68bd52a9e1d9c9788b44aa9f1d8c5ef553583a607840348032aa4b1d8c5ea551b8ec62f5aa8bc7930b021e5a7ddc7f11f754e5e9cb834901360aec1fd8313107e52f62e085bf0aa31e4c3cc85510a794e5e1a494bd06f60df44c083fb080207649cb8016a97b0d241d994a1057a528ea39883ea9430fec20093e903b23bd400b86df0fea4684422861b0afa1e629cbc0c3034603f40c485b70c461b547209396848309044f754738b861704048522d883648b2791c45d1e4551be07a81b30bd9511631e83bf01ee057aa20c4f302aa4fcaa12c099013611c2a02c8451c1501ae1ab806aa7e3399402853e988020fec0ec8472a7cf1f3c6ec53d586aa4c7a9dfc46508c6005a6cbcd9711464f9c9ddc6e1002d436631a91f30bda43649dbc0ef01214e6e19a8e629c9f40347278090a71b3df48e24607876647ac11c9381068e4ba468e81310c0e39029c5ce0526bd4e061a383b325d2025c0ee8271011d4d4e39c87370ab64b728fec5a7249e174c6d180dd01ae47f267fc5c519fd4d3e15e96bea6771f6422a888ca0cb1c54832531191664d3a97ed42b012e51ba96dc5bd0b764c4404851b1845246c4ab352cf89ca4a4625b8512a51f57345ef4315802e09a49f687f306294a061348ff30ead4946278921ba88218528fbc6192ef618528f9d3912849479e0e88704a3c3461c8ccd0a3231b1cdc39a823b098e01ea8c3c0f922ef1a8c2f651319e6a4ae211fc2e3047d440e0aa8c50a1cf20f48fb50e5acc2) (ReplayFast.packedGroup 6 0x1d9c5e452fb866a4beaa81c6451935312e72e8c4a8cd319a45ed54bdad2610b46198f3710f1518e42c82408cd31914764405b80b623245ac4085810602143ed405b86b65ebc5ee805b1766518c5d28669177e190c7648dbf17b657dc9574669af5e19a45ee546386b65ebc5ee805b176618f4570884d077257dca5e8ec917b6540ca3192d7177d52f6bd79772a8c718f4bd78bdd16062b1c54285b9235a034cc118e8316dd19a6321866915ba56c297dc2212861412e80f88472416423c31e8c832d7e412c8eb4ced88360cd402e405b80b64fd4458805a8df70efc31892fb0df63a4202dc05f00b5017602e836280b718c442683c10526016c3188ceca863444420d8fa899db2f74ad8827f2a7933766e798230cf2009a13fc02109e222a202dc2930c62016c1df8b6f19362d6419a85bf177e1cfc5ee93a910b209fc638c4eb1b2a1d6c3e68cec85270ee40928293107a3374a394293877218c48338bf705263deca3142938c622fdc279906703c2597c638835106a60a4a1d1cf51152e05541d19430a8c7518c3098f4aa94307847a8548789d6381ca39913ea37b08648de4923889a248aa17cf010eb1471e1db91c6a74f0a8c15097e50652090a994c44d16bd44fe89f8d94a4930edc7328e7900a2471e8de8dbd05b6090a148c757052220aa578caf11819468631f8050a23f0d2cc1b4c8589e21d521bcc1af05c20de421a490b88ca005a308c30f04e91556011978d004618c4764890b0c22008c31885b70b7e17046488b59177e2a145638b03174a2f6c5a0867d0c1e2f7436688b10aaa3212756c0170246186a485c611120a32445b74905804651cc41e83b9120a34640294663916e48ca308c61104fd155644f86cd234222742aa814f0c351846a3985c10b6e1ffc8e345c38bee198c5e7427f80465e34953802300a6241431881390b6e16fc2e185c128e620f413f8b5316ae2cbc5ae89bd16b20c8464d8855169e19f45518adf16922d7c3088869186e5714202879d274e2d52308c44d145a28e466588dd13de30a44468481032e1ae43ea911e84ff008c0298905027216dc2df85f504fe2cc454f8b3715b62cec5a283350cfa26f4308841b10aa2d045a392c72c9e11345198a2d01b202ac72d8ccb0fa6242a13fc02300a624142db85bf0b861704a39883d137a3ab413f8b6516d22dcc5b6867d10aa1de43088d4316d610fc81393a718f2588c10681a5080509fe0118053120a26f475692491106008c02989050b6e1704a39883d064209fca7c93290c1a10147b282bd284711acbaf94bca74f31e4ba8820d2ebe1d5a994c219044231e45e6427f889a0c8420d860d04fe28f2924c5b70b7e1704308938917562f145f1867d08361de46e78bcf146631e44b193289d5b16dc2df8bbf150a2b1c5818ba517b62dbc308867d0c1e2f72482c6310b6e170c1dc96068c2318c464d460f866a3402306c335089a362a302d47317f218144264603977e2c9c5ac907317050cbe55c8b80804718a401185b70b7e170c2e094730b460cbc306860f0d9e1b2c64892a72206213430186112491180e2db85c128e6521c1db86028c230f0cb1d958e8c07008c756955f2c6e45b42db8d610b7e4e242d18602865f008c308832f0c5216dc2df85c128e6168c64892a7108e21349c483c3290e50146b0916d2c6e557c301c603089a2414872d473107a223415e87cd297a11ac7aa46039ac258dc8b680df2abe4e248138905216a106c3019716a16b547c5ea490581be290463e8f0708365f445e1432fa8e61844314884d0786097c3ab87cd0b6e211c0119405107a01448d897a5254e32442e190b50b7e168c986832f053e086410690e52942586c9c4890516562d745c3978516e543967de94232c45241694c8905274e55d433e95c5285e28b466590e4aaeb29e455d8af72dd22d4a482cb4f08362412a17d5c52ba228cc51693a71e0e332c61095750eee2d3285ac09930811846a1794c128e609ac31480230b6e16fc2e08c91254e381c54b8757271218447a5843f1ea2515c18981d329f242d45938b1d16422c5458995c98cfa350a85acda7087e53e40fb8c792d760864118879b0f6a5fd433c90b5146628e4783896311ba5a0cae48aa314c22d645a98b4f169a4d448fe55c9a45a00545bc54c1907a48eaa17c6291ada22ec41496da987b430433f8c3d12214926a7c951d2492180cae28a33145a3c1c6658c2116be2d2c8618876a74f2c8458a8b190cfa00528f4d1e90805492658a8b2d15722c6244cc77f1799180e33e8a7915762bdc5a98bc52eaa2df2011c5c128e6226430188b10c521b34011889f249253042c2942ea4931b349d3924929d25722a17c61b073e212a8e3c76b25be4774a438b908c0750bc30188b11145180e30188470dc2225c7f8d47327da52f26cbc7f50fee005a44cc8991b2e471c7b585c30b82183437088971fe12266a3993f5113261144b7983eb08b53042798e08b07f4fd444c983f30870f0c426584189e604bc30d583f8c0a1d52714d4731c522fe27b1c5c10042007c732862d09c60edc30a861903be3d8ac1ec3bd301160ee069973aa7e35e34b7f83bd27e160e612f8c8cb06f0d1c1a69463115160d6185911d2f9634ca493c337124d42868508b12a00b1104802567f8c2a1864b3f81df272a17baaa6d54d175560ce5a985a7169d)) (q (ReplayFast.packedGroup 6 0x40d63c28b8e8cbf4e241d990272bc639747bd8fb70cbe19f45df876d1675197eb0b865e9f6f52645d14f7b90ca58bc5198a391cb62374b8587cf17022db45868b3e9e331f3c45a4e4997c62e1c5b98bb71c922caa72ecbd52b86397485a4e6daa9e2efa69ecef11fa25baa077d12b01dd1bb629c82f887af4c34621439584ca4c34a15417b9ef617fc04840ef9cf2024200cc7ab01fe00641a691831cda03bc5e9876b172d03be3db9523069a1ecc78c90a301a20e5469e809102f603bc1eb91ad0dda10dc8834d3d8f6e548c1a685b92b2a3cb400b8f190f56428c07f801923065b347368fb7041e34f27dbc479069934f602883512f5a0f1c69e4f2daa46573278cc7b701a20d346dac3950b7231546da4e6da3062f64b148bd09b6b3f440484d4f8ed22ec24a9c76917ad0d361a680ff022a00643d987ab01a21bc4851818b0f36254c5428ac716062f6c5ee8ba517b22f445c18cf710ce30dc20986851bb6210c50d8ccb26762ecc79490351e7e23ca634c17b0121254e00c80ff12a62f4c67b80190f662f5406896551701254e07f80d112a61da45c24953822a03fc4a9876917c1254e3cd87b301fe5bf44a94a17a3d65b141be49538ed22f7a378cd4f1fb22e1a32fcb79174a2eacaa68b651746353c19e8fb68b8f57047d0434d81fe1edca91811521461ed43d987ab0b7e1b0caca8671034222f49b242b9845a55ba00cc34d003214e43c485c700321e2432f834d00421edca9190a303de1b243ab820b18f21ce43aa85050a0e1c1200cc34d0f6e034415c97c3069a1fc4b90801885730ae4699465f869a1edca9190a30b72565432f8d73026b04d400c465f8f6e548c2dc9595069a4dcc3c485c79b6a00621a6c7b72a460344851834d0b72460caca8395012205ec0778675230a4dcc92e43958b7214ec25f8a16869b1edca91834d01224034b09853b07290d363db95230b8e5654851817b01fe19d43c487ab01a205eca9185c70ce21b2436186af002e04542e3883f18a24a541a684d3298a5474a95860d8b4a59aa07fc7b72a46034485187b301fe007400f85c702f619c4aca90d90d861b2408e8e6d24ba20fc6ce80c50de210dc0da40ff8f6e548c07f80910b8a403429d961321b204741cacc671a6503fe068811521461ed41ca80ff069608cc96e83bf076611b4306811d01f25fda306c233069620fc9408ef10b721834b9f8133188607bc0f143958f6e548c06890a30f6a42c40bb97f7023a254c41f866d072a1fc49fe8a9681ff1edca9190a301fe16e42df811d0c1a19cc29c878924fa1d5c3aa8db50c7e082c00c873903de31a2306c6c90d8a199c1cac553026b4fb469940ff8f6e548c85186750ce256549b987890d5e1b0c00b8e791b6a0474b6697f701a61edca91959501a204543d987ab0f3603fc89b97650c6a53843aa8101026a4c645ae4135a6da56ac78c902714825c6c72d95368203283c5af40d181a23cb434d40d182021abc851817d022a1edc3d586c32a461b24362801705764b7c333853b0f120d5c7aa8f23294e36441ca8bdd17c22ee4306809101a2041409a8c49278a2eaa306d4cd045a1e0c5a3439582021b2436290a302fa1edca91801725be14ec1ab82bb0f123d546c88215080a529c79186670d864e143d987ab0d5e197c5ed8b5d17be2dcca0680d10122533410c822d072a1832a06cbb7020a04d46248ba9278b18dc8d652dfa412535c33a52099d62512c63a465f8f3614ec3c683570806100421f865e9e5b428c0be87b70b724ee4287c6750a76142e1ab883e8203428c0be8f2d1d624d3c0d986730a7258ec3c481150f661eac3db963f02021ed445e81ab080a33fc9c2879b2d3e1c1c2d0850b0a1e48243aa87392a22086496f885317c2341c5af52df9f422d6c5b8833515e13cb6851817d19fe0d5c3db8e4f25be024403481b10b8e3cb29c2d0a302fa1edc3da92e1278a4d3c3c693850cee33fc2e38090a70b428c0be87b525c24d3c1a496bd1f3e4e1400b53c5a78a5a529c2c34929b620fa96fce4f29b614e433b81a7030a01ec2948090a4031b0c2df95bd0ce259bc38485750a964d92794c5a518093a46342841b144e237450e8d871aca5a3447980a9125217e40f5435786aa0d5a739c4052985363e25c949e9887310c00b4d0f8c4e50324f9c7c7098e1aa42af46fb8df62f72334c6431d92016c6c7811d177e19a45ca8bd11a1e271c4f98bb31c2a326c5ee49f380be2d644f98e729a1f338402d8d8f023a2efc5d28bdb0cfa169c09c8b03158e2a1474849f38cd227cc45886cd0aaa18549008d0e9d2302dc2ea4a0b8d66282c96b4e7397ba016c6c7811d177e2e945ed867d0b4e19a45e88b03158e2a149238a331cb625a43a68b6f077239cc21f844717060d3c1d39055020a2ecc35994f09ce72a145818bdb158e2f746c78ba500b604745df85a717a219f49238a331cb61d345b78a2d19960d6c5568669255e223c5d986af120a419a6c7c66915c2016c96f8bd0955b2f6c42a93850df704545df413781ee0efc31e80531e523a44a2281d11b1e1bec09b8aad069a131c903978f06fd1bee2db86fb1ce5363ea2283bf0c7a3a440e8941f1b1e04daabac0f72a29540e8b8894915061e42334c3e32a062d0402d8bd11b7e2dbc126866916062b1c5428bdd2bee2bd47a18b5895eb2bd4907551f97a2) (q (ReplayFast.packedGroup 6 0x93c7ad89c50cfa24c44328b5f14663c1c26649c596a6106c6068a01146524c633e86b3271638b406f90c31115093e5a88bad1772508c58f4209a71208245d58ba3049e2e72104c20912622eb458f938b01be2d42498cf5b1bf9180e3598b6884133d6c5eb8bc5177219f44e2413f8f361eac3d990a303160064076806b020227747ad87b5193622c462a93850c7e190c978843f29d24a642d0813f1de657048298a33145a28e4783891312c6396c4928caf11ba53b4c1496f107c20f7cb41847f08fa180c10481b906360c7c1558955126223bc0f58da31b9a2d3209fcb5d17522edc5b9813f165527165af8b7517362cb426684d913893c665d48855173d2776035978d020209e4076801921461ecc3d5879b0e3634143149389242220a470589dd107a51cc0fb822d216a3c64a7882bd2816567487254f1a7123c6494c90272b82414c5788a33145a28e44b18e5b1996237477f8a1508fe11f41138935251142d65ae8bd516e65db45958cb3066a5944446824718fa085c20382bd170d27760358d050c5220a408087b30f564844705978d01da27747b1850b204e53c45c390b516ba2dccbc18b2aa9e303b4035862910525e344ee8f630a164a640808d050f661eac9088e0b00321e6ca78802b27123c6481395c10cb6414c3578a331472334430b89631cb62374653810530525bbc50a96832eaa2c5aa78c79b0f560064076810100d634143d993890c5220a490894f11c1527760358629020234143d987ab2422382c414801927125e3407687b50f36277439c821929f653c678c94f1107d53ee5ae8b73175232ccbc99113866a444aa78c33315e13c669e28f189ab35e4c5d449dd8c52132400f8495265a277430c410180d603b48518c5902025e3431195b31052456c35196a5230904060358ae129e201ac62c80ed00321edc85187b30f561e6c351863528da17b40df88291936034c0d7934f271244dc94c81012e3650346ac85ad16a153c603585bd0b76024411687390bba326c03585bd0b76024411687390bba21344148ae10b6e168c62c80ed00321ecc3d5879b0e364e2489b8d5916be4ffe07d81009ab337f45a88b67176611346ac4dfd9bfa1acc4fa8b529bfb590452089691abd316696d93fe80d7428c035865f0d4637f462c85b71a75536e4458fe329f5535e0d581a1269d197e3d987ab1d2a03b43d5865f25172d645ab876d165d197e32f806b00321eac3cd8dfd1d0a4a2ca6d94d7164e508c5df54db977a508c59254d79d0a00643d987ab0f362ae4a6b876d16764dcc589867d1466037c20d8f0712c60dac75c85d8a9af168c2d38e8316f9508e06f938aa5171eac5d28ba30eda2cda7bdc669164d197e32f87ab1ef62f72507c019178a1ecc5f193890f364a2c31c9699141d4a2e7428b2d17c62eac33e8865083642cc519512b9eb62f0c5b9953716564a2c5db4f1996a6430cbd98b4e9c4f19f4713406b8f5601acb6d4d599f92477c20d8a2d020a196c66586af111a31fc78c406b8f56197c3d980ed21463564a4c912b00d532ce6598be2a2573dec89595f4a78b4ca45a4512b889a3e263b68b309ef72f5c3b68b4680d71eac3d980ed0cbe428c6ac949900324e243cd8e9500d64f149988bc5168e57245d5406b8f561ecc076865f1d2a428c6ac94990f3600647bd942309720d5c399938900d620fc0488f89057a10148955499950a2b1c5818bdb17ba19a45ac8b2716de4ea4a4c54238f361eac3d9801901da197c8518d591ef6416c39c820f041a502c74a9423150a2b1c5818bdd0cd22d645938b6f29335cac5d254238f561ecc076865f21461e6c00c8d591ef6416c39c820f041a502c74a9389293220fc7c4840528463d927c4c867145a28e466588dd21ca3e22a05c43f2816586aa4cc79b0f561ecc00c8f7b27123a549e2968726613dee7bd97729ab3131454786391ab20f0a7bdd5e31cba570481393892a3a219c7bd9499145a1f3cad454cda482126482d54c383ca120aa57cdc91cf1529e41f8e7906a64cd4048549f9ba62e3aa0fc1751d6150365a98b1116f931667428639098a013c90193fe826731640994d5fab22561c2fd8dd3021e2c6a4f5d1a908d227aa32fc8b10f56503442340ed8f5603b432f83471abe507aa36c6a321b1507e64d940d8c7e5b6a9c2c8b118aa119423189eaa16308cc10b465f8cbe51b46fec7ab2db5315645888a311421fde3fb86d08cbf03b4303c63f1935070662a8ea1012103b685187b50cbe0d2497094af03820ecc6fe837d01da181a0e0c65f069251b43da94af009e4b8400c87b721461ecc3d5879b25be3f840e0940d087e586c6b782bb216205d400b95050e66507cafc9789270a4f5e35993d6a88b1c144228708a70b5034afb936527124e14b20541f8c7e3b82a06d3891cda4f145f18bd716ea2eac5e28b47165a2ee4087824d0cfa0e4c8a98864a78b4d943e7888d270b28fc668876d26e72d1459b935f16754d965ea8b6d1746526445a8aec9cdb39b45ee5319834207bcb6441c181f21a8c31a81c12a094b7e1a482bd046644ae7b294cf27d1197e32f87ab22564b7631a8d1ca25718d44c18d5f2db5197e3d980190f561e6c89583470cbe357e1de82390aca357a895c7b300321eac3cd912aa26f2f6c5f18bb717aa2f0c6408b98a25751b432fc65f1ee25b6a883cbbf1676) (ReplayFast.packedGroup 6 0x308458c9513203e2ccc02988b106422e2424193e703ca39fc5bd52018b52177408e8b7d16f21bcc5c38ca90cfa22ec6488dbf1a9a2dec58c8b4b300a37524d7cc9b171116a64d795130b522cca4d7cb8116ee48043148c8f135d335e6478b83163229445c08b4b108e22dc4588cd72b822e1a900cb6116322ddc2ee8b7900a22e0408e8b7d0b4e02fc5bd951909b21dcc2fe8b33138e2734b7f8d87123225d45a597dd015e037c23b806ea217086408c50a9820a18024f5c9eb18a917765c085dd166642a43b68b82a15322ec5c085dd166632849b34cd997122d845348ae71556409c57a45dda1522dec2ee8c911705177666c83bd169642a45bd96d9170e570474c8ca90bba0f0458c8b811162335e5b08b89204e335a854c5dd19b20ef494c83c116322e045b093ad1706294431a8c9b1712409c3e7938299b3212445d8a8f16ee26bc5c045dd817e20a42ee80f1097e03b439a45dd817e040439a85dd107d22be45792f098835a4c94692b88b534d9c5c041078b7246b4bb2868d2bbd02fe05f8635191e585205fc0bf16c22e045bf85a90c7e2dfc414977c817f2e0408e8b7d22162e24804920116fe2de458c83850b4e1c3c5348ae7155602fcbab86f3170e19f462088651bde59f43d288eb184a4adc5208fdd0e16569c35c8cd8817f0e145c085a70e1e2b9c5558b4b253242a406f8925120220ec33e867f148226e44af8b8727361bcc6fb95ab020e193405f50a996964a6485452019702544cbbf510b8c0e442c5bf4f5fafc23c4645b92f094a32944654cb870de204547794a519e223d7c5c488ad094e2e0c5288b8510f25ebc3528b8119525792528cf5f171222b408a8f1124023cd43528a5116fe0d849b682d705c21fd43cb98010a7948067af8b891e2229327afcf1120121a447af887f24022d2c919974b16fd48ce80486911e225694b0d520186b63ccc9494f5f9e2249ec8044f118f763cd43d98b7f0f5a20cc91991a917124024b148b85116e56d4788854126f62c649008b79080a2d2c5bd8d9d1ebe47d2b14c7b314a22dfa919c7b316fe48ccb0dca51170948ce60a87b316fe1eb45c188b70a824dec0d78b4b246631545c490090ef25fdc5998b791196482c58c5233a46611b29b6c1151de62e1c9b687b3246704547798b8723522dfc9bd8b4b14a22e149198b192f56232c5bc536d8a825b7416b879294a31dd43b1877b17062e045bb88b90f5a2942949d36d20121a4442d95a5170a5a045a5929316fe22e4a63c77517054a4e34890ad1f1a08642028d068dbb216c5c1900926da16e434b961b10fe21e436e9607215a131cb9b83790dd6606236ec6970b724a4ca6394690c6e1bf436e8670ac370064b03c77516fd57e61328353075957462b882f111e54bd6b7b8380a1eb51cc70e952b04c24542766c62d19be013c68a8e6709d6146487a86ef27e531065bc867d0b4e28cc78389690ba6128c2578b77188232f497a8ecd16f5310665e863f16f631043598b88ab9b08dc79a4ff59fea08cc0c455c98d9e048c6bb55c38d0e037606e8e56ab7b034cc1555b3908628746688685110e151c61b4f3f88a23cfaad4c7d52ce502de67080b7249d567619d80d906cd46a645689eb2352564636888a2ab1f250c12b558796d61dd45b755578d664c22aa7c04302e660aaaa6c6370bda4c0c075552b8c56419a842c189107d35ae8428d6aa9f70e14b694d939fb2364a960c8832d5530f606e8c3c800b00149604edd870a3b729a4c335269153360c494cc9abf17d46af46dd8d2e1b72a78c1152dc151b6078883e9dd351cc77450d98312436204ac841012951ae1c29746a8470624a365127867a449a99dc85b26753b1608a8ec4a2d316fc8b4540b8b7e5f9a9cec3072d354d962e0939c9a330d4468c5251ac8658a2897d4732aad3bee77d8356a1630d2c8584e37868e38da872c5c124a11b1e35086c68deb1a8437a409f822a027a791c34f1e4535261a38d488b7b1fbc3c84353a8d603c20c4c5bb06a503c61a88188812303c4048417982f202420b9c173012105fe0bf8090825704ac04840e781ce0242075c0eb012103a60748090830b061404840c5818a0242067c0cf0121032e0658090818f031c04843538b7a0242061c0c3012106261a98090819b033404840b18162024200fc01f0311007600e8188825f00740974131803a04c285acb450f0e2e627b9cb1d16424b1c5954e05967637f633e8b3699db381496346e18c36186437086df1fe1332606f914e97fb07943824a4b8ed21dc45a049dda7122f8cbb68cb311192716119947292631ecc0768bdf0f565a3a266c0f50d463322104c04d17f903b600c90a30f661eac3cd80ed00d604044ee813f271208245ae8bd517862ea45db8be32eda1acc6ec8a4112d258145cc863f105232cc5b99719225604140f98f7284134e2410486691b7e4cc426682190e72128c4988bc5175619f48978c0c92634e249b287cf181a28b4665888d089a275cbc444cda712093c9b287cf181a28cc51689631996392c4eb8b68849f2f145ba8bab0cfa33b2104d389041218fc41494992662093c2668bc516ea2ee45968335138113369b287cf181a28cc5168f071996223422697f316cd093e5d58a4b16c908269c4820925e220a41278ba5174656045cf424f849e13347bd8b2d16362c946408b20899b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x409c58c813716f216a469e8e2d2b4e1f343ab906b2ff208e48f84d3d826e2de405f8a6915ce2aac2d188390b4e5ba45be8b4b077a09fc69e4cc9963226fc5c1813716f216a405f8b7f242a33245a58ecd0eee2dda112cd0500e702fcbd7813716f226bc58c8b7b2a320e14a5c89bf1b6a32a45c38b830b5229a45738aab1712409c03982251c5a2dfa6dac9af16320e1409b8b791d9222dc31f97710a822dfc4658ed5169526be4d788c9169526be4d78663170d26be19a835b137e2e0c09b8b790b522b9c555885f195226bc5bf92152b82303c3bc914f00ba28cc6688b332dbe36d4a5c872106bd36d61e08ca9066a0e1405f86310c0a5ebc5c49027194d26be42f8ca9066a0d6c09b8b790b525704434805d146608647838739094626bc3188e1716f526be56e89af166526fe647863f0c861bcc5c3813716f216a405f8b1900a248f43148b4b16f637544e18389137e60c4ae0922d237a60a24dfc0bf247a2d2c2d48b19026e2de43148b7b1baa3c1c51989c307121bcc6548b872b8248b474f886c826f4eb46da8137169616a431a8c9b2f562e245c392472b8228cc4b189bf098a5374837ce71272126fe8f897ab137d364e96d9376937f04dc5a58b87195226fc58c85a914d22b9c5558d929b6b26fc58c8137169616a45348ae7155636d4bd58b871952364e31a8c9b10522e245b08f5d1b263c0c8378b7a9c33471ca608e789b6b2ccc5bf87791b6a3284aa14db591762e0a4dfc63d1c3226fa6bcc2191af126fe5b08ae1166618f409b8b4b135e3b245c349af8b5229a45738aab0c1e26ba09bd2dd137e2b847a18136937f02fc91e9225077a43f491987b725ba48941de80bf247a43f4919928d0e72131c31a8c9b171229445b08db500f62df48c385b716f654644df528d8c6a0ddc11d873324f74e442f952338e6e463411d8233284543f659990fd1705489605f8a8f247a18d466f91f09ebf0ecc1a3826b074a325453fc1dd026116a62d48b790c6a29fc68e8f5ea4030d1c71d4f5f8b522de431a8a7f10522ccc6478b830cf248047af877916f62dfc2db9213a60651b2900c5a92f562de27afc5a916f229fc5c395c1017e18d46478b4b1706294433c8a6915ce2aac3bc8b7f2606326c5c48f5f2b523cfc9008b7d0b7203ba900c6790d061a046ec87cd0fa61d5c601826b184a0b0486c4f5f8b522de431a8c8f170619e4520896329ba1e145bb4a7f8b522de433c8a6915ce2aac5b08f5f116e22c45c38b89204e29fc5a5982301a64444bfb91851cb62df45bd8de325ae54649618ae11665479631a89831d9929fe2d48b790c6a337c5998c8f170629fc4c190fd8ef22dfa7d6cfd1012129fe2d48b790c6a337c64791f0937f29fc4df4f5f8b5235745bc4ef18c7a02b2746c20b047939fe2df913e98730d4c91d45a98b9602fc52885a9247a2e0c61c8f430c7e3b2468e8c9b170e2d848138b890cfa2df42ee8b7b297254640398a411cb625a4beb8fad0bf901ce5b080bf14d22b9c5558f3f2b52569c93a8c030f9a38940394cd9adee3bc261cc0bf0b5219e461c8cdf077a383432186eb116e01445c3948f0cfa2df4572900d19af5bdc41f4c39817e16a491e91f097e301cc601494b8212035c32fc5d71d1a05022d4cb4b017e29a45738aab0b522dec3148d05254e43945c48b870cfa2df44a081050cbe2d8481390fd2221197e05f812b025a09aca2e45a99296190c58c85a916ee2d2c528865f170e22dc4248bf1076e2d8494c810f2fde14025f8c8b7006e60c232fcb19169601445bb85a50b9602fc5348ae7155619f4343868516fa04545c4921322d2197c51991111f922fc4b4588ef180a3a2c4fd89b92ffe35025f8c11517123f243cd82c1287603ba32fcb4b017e258c32f91bd2459252e2d48b770b4a17d45a58a51017e29a45738aab1d922e1c33e86870d0a2df408a8b89129636fc5b09027253233648889431048e07e44b18e5b12d21d5c81d92bd0f9a1214bda888d208e3bfa4a5cec9170e16945a58a510b9629a45738aab1632484c4268847076e22ec32f8b8314664444745917d2d1516a605f863f1d922e1c33e8b7d022a2e242ee8b7b0d0a2d2c5288a6915ce2aac2d48dbf1632367441488bb1706197c5198a41222245f4b45884b8d76252a32fcb4b1e0e258c6a0922d0946086439c92628bbb13ac2df86c30c2916a633e8b7d022a2e245a580bf14d22b9c5558b61204e4a6457a94312dd2091c10c8b190eae1f3444692c316660f045f840bf817e17745bc811d16fa16a433e89e5170d16a642585a9170218fc32f876d19be2cca32fc5a90c7e326c5c48b811096197c58c85dd023a2df45bc8b4b18722dec7328cd7076e489261ccdd518724f9a32fc5a92a26197c7a18b4a8cbf02fc2ee811d06b6197cb5d484b97065bd42d4c5a916ee177408e8b7d16f202fc5c09201170639fc33e8b871ebe22dc1d996e5109539fe9008b830b522ddc2ee811d16fa2de405f8b811cfe0ecc91991e5080a4b1c5c396e5116e212e5c4884b190218a45bd51e58b5239fc1a3920117062ddc05f94b523c948ce9008b8316ee48cc5c488b11c1a4792919ca2d199616a49008b8316ee177408e8b7d17024f9c5bd86291052479273fca5124022e0c2d485dd16f204745be85a7017e2e045a58f5f170e57046e78a33145a28e47838ccb11ba) (ReplayFast.packedGroup 6 0x4c341cd8bfb1d3204fc86692d5092a22dc09f91dd1d8653e28eec5b70c5254f2761cec300e50e6e02f91850b6e18a499686190d9e4e541cd884ca1ff1d843bc8b3ea19b43345e750f7815a36648974bfb97f63a6287ad3952e9e132c2f74bfb8c5216dc02f8bfb265a186436786e7230a34749ca4bfb916e18a402f813f1a3a337c87a8bfb21ee19e434f90ff25c24e5a87fd55f0b6e01cc81395e31cba0cf487f8ca6a1ef4b54b8e9184a1eb18a487296f71c75017e02f814e9f37346487a4ecf916e22425fdc629027e2fec9c44ec395723cf26d8d3892e31053e0a7978d1b4d36b63b68bc698ab4394a9e414f8aaa19a4314813f15ba4a9c42688471b7e5b6c90d90e509e6202c62a93891b5a053c33c86e72722185c08281232dc6005caf782310f364a04aff83331d8636c401480731d9e2d1c56d8a9f168a57745984ecfa04e01cc6a1913b17c653ec5b9414fa54e04fc314884d21ca31549c48555243613cc6df8add1e2e053c06980f501d61b3c8f980172bde08c43cd92812bfe0ccc6d88ec3969a38f63c28b2e9b63409c039971b17c62d145b994fb227536b63148add2db643942aa924121ee31e2675c1af07fd053e3148617029e511262ac6290d8625040a78149288a46b4a918db11ce12fee36196c10d1a047256cc68311d5287e189952c93d75d3c27b48a19672287c5d9489f9142227c23186d09223227cb7986d0827f326cbd7813e91eb20fc55490e7018e50749734821a9c21ce2405cdbb0b4104fe9c28073110618a431a90ab0c7e190c08a813f171a2eb45ce8b1f17623b3c4108b5120e6037c5db88b1101636b2458c70f095e33ac49348218c5204fc31f8b8d11622ec47068773167104fe45889eb270a01cc62a843f110618a431a90ab0c7e190c4588115104204fc488896d138e357c4058ad9067a23d470695371d865bc46fc94ed1de656d456b8b210d6219f4a528715094a5e0247ac88321562fec59a8b1311ea2cfa5fdc073067a47e256cc11516c62db456c877316612b6613c9542901718fc31a8f9a827f20849c280730c6a18fc08a8cd1027e2d945b486c11f362dca360c67d1a7104fe9c28073067a202c4108c550c7e190c458813f26c23b0c3688e5b17f626245e886c1167e00dc586974c8d8304fc3218b250c6a2e8c6c38ce1270a18fc4588e0d1f362b643608b56901720849c2807318aa18d431f86431162045409f8e3d26c22c6c6fc86d11cb62fec4c48b95101638347cd95b51731202e59a8b0d173200de40580369c7b20843148c55110618d4855863f0c8604fc9b086d117f638f43b593229c7b3154410813f26c21b445fd938500e627344ba8df90ed63dea410c629270a01cc4418635215618fc321882117222f1c5b58b2309b238f46f348218c524e1403988830c6a42ac31f8643116204548ee86f325721c3cb178ce12812586c5b28b6916e612bc410561b8c5218d4321863f23ba22c495c870f110642acb0d9628a8132e3c5b1885d281158be44190ab2c5d4ae644190ab022a2e4c5d18b25095e4ae4b17c9c72c532fec3578d5ea3bb18a49c286350c7e190c458811523ba2e4c5d18b25095e4ae44b68ec2a5732e8c67094911a8219e47db92b916ad477631f91dcac3727344ba89c7270a01cc44186290c6a42ac3218115067a26c442e8df916414c8e9918bb2ac2b475c826809b012e09a492e8c512bcb125482d504da09a475aadacb8f169a2e2c8398b1aa3fb19f48fe55ab9642037c5cf554396e62c5c5b48b65166241cc7068b489e7b2d545ac879d186228e446e83cd16b23cf4597549dab6201cc44194f92ede1e7461880732b622ae45978a3911ba3cf6ae08f3ca74f0d3c741801303124b9415e8fb12c76005ca4e8f4a921748f41db8265274d20b648588a28533167c31f882d10a207d614c81f4aa3316b435a810d0bf502de33e80b6a6db49149b654b5809a433c2cf864112fa147424a80e92cb2057a948c4e32521517633c8704a6af1b2c9ab51098d9e4422a1dc4512f71481e1d892069daf3b5c43453bb81d6057a36fc6df27754aae9c892aa9f231a0c7c84d23866a348cb93538391661fb4368889ea6db0c8c24053678b0615f43374ee99c123214095875904da3ba296ec843199a3762949c6d90daa005a931c7cd1b8149568f88618a2d30ed48b45249a3e21864912c6150246440a8f8cbf928e546f627884f3300d45a60928bf5280e453e27880f083fb1af40fe41d7a29e075c00e514f8192075c00f50fd96ca4d7c5b44ed58c3e13cc30a45598ab2132a4dfd15907491c9e3158bf68c0f113488845a98d721144447413788364b1a05fc72724a901ce09b8ed5170e16a46548607137e48544328a3312c601cc5b080bf1d0a2c645bc863f105234745a5926324593b5652f80be8c0f279405f8ed50c0e2e2276ac88319522e1c05f807316c23a1458c813716f216a431f8d1d16965704ae280df1466593c7838963107236d62ec8eb9245934f6bf4924899930edc51b4395887e401a05fc07316c226fc05f8dbf00a233241db8394999326fc8f849afa2d214ae00c80ef0a561cda112d23b187236fc1a8834700a2471a039c9af070a16a405f8db5170e01cc1128b89204e332469e84eb1b2a44fc3ad87cd28e65edc3cd96569a7b36d44d78b87195226fc0398cc9044a484405f8b89070a)) (q (ReplayFast.packedGroup 6 0x19a498f875720b203ec7ea807329f24a648138ab908162cbcb618b489fab1a6c9ea8eed1faa09ba98fd6731d0a59547dc821309ca19a432287cd0fe6005c0f895fd0d364c7c28555fd81f601cca7c840b2bf94c7e6e480c720b64cf4284815a842722a43ad875518a2084cb2b9721263d3ee66ca84eb2b923ee2b39c06b023a59ae39b8735149e130c25c962eacab5954bf0565fa15a1ecc52787352d421e5ab2ac0e32e96038cb28d0ad0f6648ac39a8eed098612e404d8a872c5d590e572883ea27f16dc89f469d868e1a74b7b56419a561e4aa04c23100f54f762dd85ed0bd203d460a93dca1eb50247ec50cda0b2475a1c1c0f7070517de2fb8a329f0f01cc37884112c9d0dc69638371249d0e662db862327e618640ef90f481f743345ee93ad219a2f7464780fb17362d1c1cc877317ad0e665a380fb1736190c59680490c5242ac5dc8bab219a2f7445d923d16be3e1c06f884923ae4164251865f021e2dd41358399299a20fab1fcb5f179e4ffc42652a1897e142a676cbab0d36037c6768bc4806f22dc01b50cd81f62e6c3c28b4691eb0ecc1a38f5f11e93c765d5869b1e3a4cfa73fc71b17360aec9ae87f30eca2f5a507c1d9003927361a481c1049f0af4617934e81f7367407d8bd7168e22ec3b68bdc81f703ec1274975869e11e2127d6f5219903ee5a396f517ba0c8431f8ec917c603ec5af8d1d13062dd4127879b0f6a4e8403992e106924b7ca96878b18ce4a82127cbab16ea3d0c59687350e6e128c11988a909a613ac5dc90ab021e17f44e389cd19c225d42e98df90cfa5fc207dc63f1d922f8c20d80fb1d0a283c59687351b021cdc85984a317560864519922d258e259c5e28ce91cfe35045dc40fb8c7e3b245f1841b168e5bd45ee832116ea03ec19a8073204e4e8474f8d8a81f75bd431f8ec917c62dd41ad90cd0e36213407d83c317561a6c9c48bc5049e19f410c94010e6e1ce40699687214612e445481f30a161424066815aac5f1e4c3cb85810a7958a609f97ab2711586e1a78e831d42062497282bd2a2e14f47de94a4abfb111c43b8ab9148e2cbc46e9044abc719f4adac6b31d0d550e3ad8211115154b61fd975f27d20c3c3ab51b3a3660472a52c3fb08be117400b541d8136025c3714c4b91060e145ab8b5116a64f145978c4b25ad502634d9388a7eb1d845eb4995932a12ca9e4d3c90ead29ae53594369c7338e48a053c98c724ddc262818904161ce29cbcb8d176e2e747858baea72b51cc3aa875709e657f29c2ccd1258d32ae79f8cab218d4ce609d945aa64711440f3945aa5cf134c7c54a2b94560ecc5ac52b9aeda2f522e0c6290b824cb430c86cf2e9d0dc6069840506e134f63ee87929993332469e5225ad8a60aa74bc71b10823fe43b18e9698a7314cb5e86710cea15fc00b4c538306314a8bdc42122f647628fec83d0bd132d688c91c4945704fc039833706b6217c5568b03150a2b1c7bd8bdd088e2ae4baa911122ae0edc5d28e5b16de5abc893813b176653ec6f0438386fe08ec65a85ef06fa12fcb7b437f86fe28ac1c146b58d621ad447b447988f21a6a852c88325ae1acc7f290269a57319c99c882686e30d1c1b84a2b9a565bda355cf3708621aac79b8d25047628ac1c096f719f312fc39d4a2b9e6e08ec3558d250bce1cea455ccf906d5224e03c87c71d1d1b86852862f244914865978e6b16b60aa43b88b56855339ac5ad8b1516922cbc56f8a611546224c95c88ab16ba21544218a1d1436289c6708cd11326332c46e92e716a21b845af93c504924f244f785a91852023418e86af055204141c7839310720d0412588ed1806248461288c302da1a04290865685532b7c5308aa31aee2d348fe82a9169d1b865a48b151cd62d6c44992b911562d7442192e716a2287466886e11696570498b92c7020a34445a746e1962a39ac5ad889311562d745a492b910864b9c5a886cd144e237450e8ce10dc2041499146e1a39e2c545978adf14c22a8c3f78f6b18ae10fc00b8a2b063a3eec279835704de1b8471d81f70c4e2d3c8fe8b4ca647473c3f78f6b18ae10fc00b8393048e3eea973ca1b123a043c2d68e2b1d4e467c26986af16be4b9c21f8f6aa5cf043c973839291574ae44498b15169222ac5a8810f1bf22d2c9918b5f278a2be2991c8ad113e1fe43fd882d8da220b2973c247205122ae7358b5b11562d648eec783165d22ae7358b5b165e477445593f4a57339ac6738b5a912739ac5ad8b2f16a64ae46738b49162a043c5ad811516be224c3e693c5264a0e4c41c82471086286c48e8de8a5732d4c5a88e6b16b62cbc08a91dd96be224c3e687871b2a2d328d7c69b00e539ae1e191af23ba39aa8fcc67d1e15477658a91dd1aae2d3a8eecb49021e172c2d2813f16be4f1457c8b530d3601cc42d931712e6396c4ab8a410bfa5fac44651af878646bc7b88b4ca35f2d5c3b98b2e9cd748445a8489391064f149938b4911064f143b88b57162a20cc429885910b62d745a98b4b1086286c6658c171cd6224c62681050d5e2d442df861d2cee13c4c0a82b5085a0d5cbaf4ec38462014409780990716213439b83c305be503c12f91b097f708dc14f439b8b6e017c3148bfb1d320e6c373869f0d4631fc9f990ef235e17ba1cdcbfb0b6e017c96a91850736125426580771b3255e48ad972f286a) (ReplayFast.packedGroup 6 0x1826af984ad1b0e3344208811501f64a047b98ec51756269465c860904be2b924d2c9a5179d182608a80fb261a3e1c7cc87dd1aa62dd49b39727289a2cb4890908b0c8a14ec3044f73895a3e1c6c38411066e3dca940c4ad1f0e361c2088337023a3dce2dc92de934b26945ee415582aa52826e3c2191c9516c6041816e895b25e46688857066e3f2422392470f36592c4f682a70b62371c38d84ad1a7a3dcc5d1811d0e1e4a045cf52df8c6a434a7b9d3ad0b6112b66c38cd108220cdc2e58dcd258e12b469e811c895b361c668841110be12b43a78f729b8f16c43ff8cd1248e25e422389ed03263f242a48337212a417c6c383db228916c6668924712f2111c4f681931f921524b258337212a417c6c3885708220d9401480b511de376c49c895518ca16c496f8c0f1e0a07ec6e38226a5bf2e946e68f7a9b8f491c0c9844706b60f3413c95b1227643844c280830faa332c0b7864d1b8d16c66688fc9248e15244bc844713da064c19b909520be104442b8d872c960d9401488ef1272376c06986791e2e32240fd8ac9044e1c943ce8ac70b622eca942c13f161d4a0632789b0a0bf016402a807f0102015c03e95f3184e361c6688ae90e563222652c79b1b0e417c64447258e4a3292853d473214d41561a38e1d1cea41527c3c68d022a03ec7628bab1f0e2f745f88bcf0cf21a4431f862917c61624bb44f87822a03ec33c868d023a48f47628643022a2d7c3798be30d36049c5d58b2d01be3e1a8ffcea1012146be1da8034a1fb1e0c5ee4bf1822a2fc43488be297e3045433c952300321cdcaf7821904760b84a788bf0869b04545ba91af17c219e4a9186910d1a43f45f18bab16be0cd49068b2d069a2d1c3c38b9b0c8217747388bb90946221a8d7c11501f60d36a91868d046e0d3439b50fdaa4608ec7664f438026005a77bc83d188a51ca766c0190e6d39b63898343120135ce57281b3035e35cc29d982a9c0b04941d68f4b04da381400b4e39abc256fc1d34dc38d1a060c3648dc29c0b18aca39910897e32e2400a8b5e93c30084b17494785c206bc03d47018a5603ec4a38f4313c23b343808bdb02e657dc5b7869b00e6180c19e896d1cb6236452095ba8e03251c2958f431d9a013c4f08d9d0d3a18fc70287cd0eae2fc434d964308da20fc099826927fa310c21c866d0cce147438081e297e303ec70287d30faa1f344a3852b1e863b344f0858917e22cac6598b73176e54d45e14bf19cda3d6c7128bf1148228fc4b48cd110f61e749af8ea89c4b2ebc3bc8b3897e31d5c79f8bf10d6638e43ce960897e32aecbc48b692fa6389453c8af717e138e6359867d214a3f7cab5826f0a3e0aec6994e05928e14ac7a18ecd13c2162407d8a011c0a392471c8e6d966e1de45d04e499116084c4464e39948228fc4b48cd110f61e743bc937290f721ec5918b6b21262eba702c0fb1402162434d8073204e569c51f8a4719a22374b87840b232128062c48b2b19662dcc5db888d021e29046e08e5b178627466fc91ae928f14ac4a3951f168127263b38bd0928f14ac4a38b3f0ef22f1a4a3c52b0ec21db459e490790f61d8445a4589a7121a6c378452b8b12033c2958e650786521cb39466193464d7a295c907019e1624b2a8947023a1a6c00c852b086e1cdc39a91ff15ca293c118922b09861e4c03d866d0cc21fcc0da81ef1885251e067965501f6251c03994f92a3a53cc55c8b530cfa555a4a3d6552712241c1c28589019e03ec741834f1b9259ac82d879b01da428c25184b902f202c40668f23188606dc22f840307fa1e2c20281ab0eaa078c26986af1eb627244a38b5d16a22d4c33e8e38928f3d6c4e8888b1426251a4e4cba9173a27244334947928e219c519896914022b5c58f8b270c021f4c7844a019e0e037c5008ef70bb1251e5db8b2b128e35024e8ca41147e33444338f73175228045db4907819e16241e18f708c072c9c5b78df91765084e9eb978882e757dc73640cfacaa27844e8869d0b12013c07d863f019e1bc4813817304661cdc940879b01fe310c04c86030eb61d5410989070c36091c3e681051dba2dbc5b98b3125e650e487e460384661cdc07f84eb2f2d05ceb2a89e1019e409c0398589009e18fc7d389d11ee2367434e80fb2c8622a427284eb09d24dd47248fd50702381411d816500f605cc00b87f318ce1d5c3c982470f364a143018bc316e60cf495f4603a136180c9894fd586ee5b1485187369c0b013c7d3869d1c0939267ad80fb080a0dccc0687390e6e1b4c3cd90a303565114357865b1c9138161c0823b245601ec9b886f90e0206d2067c589009e18fc7d3965513c2274407d869b19fa168c97092df11523f8426984e5018e033c7024fa78b32130c28e4e05a7121a7497082d52a5a5af41fe807b04de10fc98c8757036a1f343c586790e6a128c4468a4112d23c1c70294911cbb3e9c5ce4e05a9222e7458e8b65021e18024e8c06b0e6e1cd411d82331c0a130c03d84b908d6274497081791add27462c4965500d61cdc39a823b0466381402789d10f2616142bd863f0a35381608e8eed2bd52746039811d01f60a9c77c937d011e397420589d12e162e945df938512d927469c4840b13a22cfc70287cf2b95274619091152c9a27422c4cf432ce63f542c9815515a213a43f885889fab59cc74296551f72))) (q (q (ReplayFast.packedGroup 6 0x91c57183330eae2a5c3ad94a51e7247a22e8c7ab1a79170e2e18afb0f661744a5585dd1e6a33522fbcef7107d177685685dd29561ecc39a922b2ca21534a7e8f372d0117769cc96688ba309e42e18afb0f661cd48568adf2cbe293c3248fb50f261e5c1ae87dd0fe61534564801715ce1a443648efb27ee52b22e1c5c30ef22c0a2e1c6f30b631df4583456585ae3cd2280cecf15cd111625b85ee85f320fca39849d09ea15f453d82f8881f5794bd1440d9576376455b43db9f162eca17acbc31f162eda163ce970eea2f720fdc6c90ce1060629d96032a7e548a07fc07b272235d207dc0ff0c7e07ec07d8a5f17c6060420d8bab1d8a2f149638a3321662b7459641fb81f603fc52f8be30302106c1ad863f04f22a4456993ad279e2f745ba8c59066a2f3c3ce8add165a07ec60692a31466034c06a8e5b235a0b1c5eb913f1772213c08791ed08920e4485d893d2acd0b1e07d80ff275a2f7462c89ba83f703ec07f8a5f17c64eb45ee8c59179e3f649c4868d0b7256546e18553261a4fd20c0c0fb01fe18fc66f8b5e81ff03ec0c081fb117603fc5af823791925f7a07fc1fb01fe03eca0282370aca2cb211bc1fb030227945f1841b06b603fc07d940524222ee45d580df19da2e240938d0283f721240c080fb25e22dd49058b2d01fe08dc3148bb9021e27945f18bab17360ef45af8335083614020c0c0ff175603ec0c081fb077a0f0470583b716be2cb43148b75066a2ee48fa841b080e2f8c7678b8883f703ecbde80ff03022eac9188be3058e2f7445d874f1c1a07ec7cc8b2d16be18a45ba833524722ee2163c2c705ea2d7a163cbe301fe16245e7879d058e014407d97bd0ffe08945ba930d1736337c314942b1772091c78e909b17110bd607f8b9b17c616242e142c781f603fc5cd864319be2d7c2fb8c0c846f269407d41fb81f622ec4d241c381be22c20aec7350e6e131c1168237284601ea07fcd5d116e2f8c07f93ad2c522f7431a80fb19be21345af815d181e4ffc5e7415d81f618d442683b716ea337c5af8d5d116e2f8c9d6815d1466258c72582190e6e4eb461a415d82ba1c6c61a415d8c6a2f3c851886b2c7d03fe0ae8bcf01fe03ec3468737033708b411b90d882bb5d942dc868d0c6a1c6c8b895952bd2448473f8552828f189c2ee40bd92fe1f04acf4005805623bc4fd8ddb043641c406c89b1000a4372003c147017a001c6c38411066e0d944b08b47081a2ad401582c720be334442b8ae922ea21a2003c279000e361c66888570822103c43440bd99a22ba442b841110d215244b082cf00560b1c82f8979066e111cb2589ed03f6064c47789fb02ba26c432780bc82bb0b3c2e840bd92c2334457482cf10ae1044434854920be00ac477895511a224844bc833707ca02f40b7808303864d9a003c857066e417c4b0802b19a210444348ae90a923e1c4d882cf11de25544bc8d8706ca173c875815d0c9e001c1f2415d92c2334457482cf10ae104443485490056417c0cd8ad882b305640ae864100a50b1e6c384111e0a0b1c4bc8cd108223dcc0a387ff10ae45f44348ae90a92417c341802b11de255417a864f12720cdc1ad83cd13621c9413c878329890b1e16385cb19a2215c208886915d215248be905f1b0e25840159598858f0f6c66881470ffe2ba43ce885722fa1044434897912c20b1c5d58ac9088a064caac82f503f6295c4a8444580563344574879d10ae1044434854922fa417c4bc833711a223bc7c38921127225544d8822705ea02f422242c792c200ac668841120be25e46c38337082a31944a682f5058e0d92222c1fb2b250b1e6688857198a10444348ae912f20cdc2e780d9136205bc0e1964b13da16c416343db99a2215c20881470ffe21a4574854922fa417c6c392c70d062eac5388ab311d62b24782819b99a2215c20888690d062ba42a4905f12f20cdc8459318828f417c4bc8d8719a2215c2088337022a051c57488690a9232941ed8c8906ca103c16788d111de248449c8955033627f417a80b5088a05bc327931f13611116041844526cf4384b2549fd977e4b1c5d2419b9b0e0cdc668814707b6215c2088869081e417c574854919120b3c03389fd11d6172c8759367158e066c3d4536799a2215c20888691b0e103c82f833707b62ba42a48c89059e23bc4aa897926ce0bd642b8411066e0f84aac82f521c14d9e42b8cd115d2361c64482cf082221a4207833707b6152482f85cb21d6193c4d884111b0e3344652885715d232241678869081e0cdc1ed854920be23bc49c931f8f061c92652ccd1028e3dcc5748bd90f3a32945e553199f0e26c2926d2c71565051e0a38cd110ae10444348ae90a921ffc82f8d87066e26c41ed840f22f649348a2414799a2215c208886915d2152482f89791b0e0cdc0a38ddf07b60d9420782cf0b9e43ac4758ab32115051e6688857082221a433c88b30b964c64366861f1a221c1c0e8814723094c666688857082221a4574854920be25e46c383371bbe0f6c20782cf21d623ac2d68ab721154b7e5d0867d17754a063878bae980f2b2c5448c06a2c34e448b0508b8c9e16cc0fd95588337361c42b8411066e377c926819a9ee704fc7b94f87859e50f43924f738c1257cc2568cd1179e2ba43ce93ad17b9182630484ad19a2104409f8bc5258e2eaa4d2ce0b10a1) (ReplayFast.packedGroup 6 0x2c1c0a1811d2eca128cbfb80d30b621404579807d00fe015c040805500b2414405080a3014e13640a28502814b16c409c80a5161601f403f80570102015402c814320a214045798031160e033c56d813f161e1acc3f686350c7e2bbc57580510cfa13646408e1f1c422c0c57d80df11764bc4b7f8ade90d700c46478b068fdb00c458380cf15b61fb44148ae28fdb16c42808af300622c1c09f8b0f0f83043c2268af88b6300c458380cf15b6544c56b450180622c1c0678adb014616c41de83c1076e2b7c56b8ae30f822c2cb6c8aef01be423428047c1819e2b6c0188b070b620ef456f83b715c60cd41e08ad7083624e44c4898712c633441b28dcd01a62bbc78b867910d2491c3e045b1806248445834307984e1d84581414380622c1c0678adb02862b7c91e8b0319be020403f807d00b2015402b86430c7e5f7c5758777184d050e0678adb00622c1c0a18ae3076e20a413288490c8618fc45d80511c260c1ca15414382861fb457980a5161600c458380cf15b6028c226945b2692261c4c2810f095a332c56b8ae725ae2b842d847ed828602945858853019e2b6c0188b070c5220a466f8ae315be0cd43f68aef0b6e24e462a94fa8fdb050c0188b07019e2b6c314882915c6337c56f80a51616220c05185cb0fda19f457b89410d36041481393488fdb00c458380cf15b618a466f8adf10522b8c0a180a51616214cbc68ad701be5002052c031160e02949184307860e367a0a2c915028902960a180cf15b600c458380a50142028c1de83c1076e2b7c56b8ae3089a0cd424089891226396c9928af32db224f20a1c031250a2c1a018c0311616015c02c807d00fe020402a886b184e1dec57587751606167c0a18ae3014a1fb44f28b0f11661fac4118ae70f364e82018c05700b201f403f808100aa21ac613877b15d61dd4581859f11721fb4018486b82862b8c0678adb13f6351c56f89fd048e210c50d8a27182e23744358f2b12722c3c5738955161527ee5338b0313fa033c56d80a5014e1e6c55a8adf13f62bfc13188431446289c50488dd101a1f344358939161e2c2c368927295b351cc370c4eb0dc127ee53389fa956b27f4123814315c602940518ab515ce1104c0f8f2a956b033c56d82390f661ed400c8b0b2a0a2ad457b80d315de169c33e8e56956b033c56d823914ce2c0c39c84c50f022baa533c7ab13fa091c0a18ae3014a028c56c8b0f156a10fc24089891cb63cac5334ad9819e2b6c4358d4715bd2ad6459981d2b2121ae4fe824702862b8c435844d2c7a262254ed65728e5299e3f58ae690d7050c4354a078d5617c426384bf23464bd24fec9fd0fdb1fb457f87ef13ca2c3a4fec7ed0eae2bfa4f2c14315c611344f247ed93f61fb458588b90ec623fc57d482d9172129a3f6ca9d13f91fae45993830fda1fac41649fd82862b8c05280a30902400421f844d15ce2c3c45987ed2b2127ee3b48b0293db001c67949e5953a5a0a4eac17900f52556456937e82870294051814315be210c5128a271af62374b138481080e10fc573834f13aa033c56d80a101460e941d683b512a927564f289d5160527960a18adf1086289c46e9627080e2b9c49c92c51615275603e807f00ae020402a8059019e2b6c132876920a112d61d291af0759050e0678adb075e12d40a149bb89ce4c5430a822b28e5050e56b80cf15b60284051814315f65cec0698d7c82872b5c05080a3137604146c481429377033c56d808100fe01f402c805500ae23143b1905093170ebcc044961934a258228cc9d501e112d60678adb1c8212d44c58641009a433c0748499093a14624c5c0cf13162b6a4d2cafd045606224c5c98b30122bea25ac0cf15b6020403f807d00b2015402b973b184e262c25a951493171dec57544b5846a08ac320804d1f5e057c03d96590b3212d428e496181ee2bf411a9418923703c425b91fc819f01f403f80570102015402c80cf20a2246c3b88b0692ab0414b0c491b92362c0c03e807f00ae020402a8059019e1db4828493dae922bba49cc41b2c4d246e03e807f00ae020402a8059019e41443b996f515d522c625b85e88e4b13c42e045c399424f244078d808b631a6c57b435d820a0f62067c5c30e4a2c2c0678b070b622bec3c18b030f5644cc39b84a304661e1c5759253097236045798aef110e210c33e8a2715ee0d7446e8ae501de21aeb41844d15c516c606785b08f8321541ae40cf8e4a09e409f923d16061de43c28afb15d6033c31f89828e4b020403f807d00b2015402b87c116061c943bc8c268e4b1c942e18b0b014a028c43584050e6e1e6c00c8af710aa299c433486b90d61f0458187250b862c2c56f80a5014e22c439b87cd0fde1e6c00c9389101a2c0450348b18e4a1cdc00c80470f3121ae3e08b030e4a2b7c2e18b0b04f202940518c6711621d5c108826f0836120c4c3905f0f061e145738b0715d621ac9e48d9b0a5522c63928faa90d71d5443590a302f205d4277801690d71cf43c884950a9a06149ba47c18e4a1f0408c8afa8f832b7c2e18b0b1972091c3e0841b1a5a262cb1347c184420294050828a8e4b09e4040807f00fa016402a8057149e1c94613824505c61de469e8b028e4b09e452782190b862c2c56f80a50142028c20d85d116061e0c2418b071312261c48d89631ee60a2c725836315ce)) (q (ReplayFast.packedGroup 6 0x2b2c46d92cc804f07d4557813f0c7e3b245698acf108a4eb4563802705162afa207cded154d009e0458ac303ea2abc422813f15a6103c665802723064f243e6840c908b009c207891d259a2aca207c40f154e022c56181f5155e009c09f863f1d922b4c5678845154648f466f8ac7153e1c044c18779157d2116018844d10a62adc4c28a2d007a00ec5248a532e32491c7e4934912e61acc0cc82cd0a92255c96690ea881f28b40fa8aaf081e04fc31f8ec915a634744148acf15465bd42958fc9158e1e7455f440f83ea2abc9e786391a3a2a8c0fa8aaf153e257c516813f2dea297c5698ac7159e1de420d9247157e19e4a6e41f5881e18d409f8ad3108a1ddc3c297ab157e2a7c567815d0f3607d2422c40f275a2b1a207c40f1536211455f877f0eee2a7c3a78ac6908b103c54d802701162b0c8258a67081e2a6c4228aa3007a04fc32186631b7e2b4c56e8acf154e4d1454f4845881e232454d440f89fa04e40288027156e2acc0458ac3081e2afc4228aa32e4a48dc5638785153d21162d280390076037c0a0890f123a466a207c027156e2acc2d2808b158600e401d84af0cbe037c551923d0eee2b1a013c027157e103c68a8aaf108a241454d808b1586103c01e8039007638347148cc915463a645538ad7156524162078d15155e009c55f8631244621163bf8a9e881f009c55f813f117622dc3148ad3158e2b3c145c79d03ea1de454f41f5807620a466f8aa723be2a8a013c08b158648440139487076624146b688452212439490d83a320da03c43ab94430759009e01392a7159d009e0fa8abb154e21541458aa3142a25b46688d8710aa373c09b8d850cf2009c559428b851604fc569428ba4220ef454f808b15865c945638321077e00f401c803b089a0e4c4b88e5b1a5a2904145888d0f0a08643e68aaf23ca41aa0facaa72422022c561803d0076045456992a7159e214c20783bd03ea447c23c8edc881f022c56192a7159e04545698aa3142a25b47b9807308f21a6c1ab835513f6103a0fac7cd190a3362045c1f5156e25040458e99156600f401c803b1a2a211c55786310ee62a6c54f92f11c1a2a9c5518ad7866a4a924a0cad715362b2c0fa8ab712822b4c0458763157e210c56f8f15154d2b7e50d8c170e7e00f401d83850ede1dc40b88aaf153e2a8c56dc04d2f752b5e0fa8ab7159625045698ad727622b2c045894115a62b5c09c8115157607d455b843f15b62a9c234846108ce2aac36f801718c62b3c2058597035a187c4218d1f15652b6e01d8acb007a2b6a56bc769158d250601e8941154e00ec56f4ab58d9654aa4a0cab503ea2adc4a081250c5e343c3b88a9f041207c456b801695c70ed468c4ad78ed21dc45639455153d25064a08771153d250654d8941154600e401d876310862afc5128d7b0ed2050456380df0f562acc6c08ab58ede2aba4a0c843144a35ec01c803b0ec60504c1d8abe8f7b1efc7d2408b81162a8c4a08acb156a2b3c3b18abf0ed21dc456387bd153d2ad64a08acb0ec62afc56b8aa7156a022c551834703ea2adc4a08acb0ede1dc45578a9f0c4e08e41d78f9b23d653bc873931504c2454430b4ad7956a2acc4a08acb007a00ec56b8ad315bf113456dcce707252b5e08a8abb0cfa169c42a89411596022c5518771153e08e44218a1d19c233442e9909910c92ad64a08acb01162a8c0fa803b216e2b5c50d8c17156a2a9c98b8cfd15552ad64a08acb03ea42dc0458e411545022e55a8adb158e22e40454adb92821da4565408b83ea2adc567841b15ae287466880071556022c7418abb0b6e493256bc94121c52ad64a08acb0ec62afc5538a1512da361c3b48ac70f5622e439b8dc7159d25064a08abf11761d845634a6791762b1a4fecc2f057a5c4a4a0c941153e22ec3b68ac6928307d455b873f12822a8cc1e93f0928307d455b92a7159e2504569873f13f62acc08e8abb0cfa4a9c567885300763c0c5538629105127ee9538acf10a600ec31185b710522a9c50a83351e0625b420d90d4928307d46828ab683eb07d4569813f1596250455d85ad0e7b00ec01f8e2a802308e4008873c83eb250455d85ad007600fc359860112ae2894871803f12822aec2d6803b0d6618044b48a410bea10344a085f50e7e1f343e78ac71176255455f87650ece2abc54f863f0b3e1d3c42881f51055255645d80ed2266208c2cb8eed0f2125064a08acb007600fc3b78aaf12aa4c2c559495592822b2c8c18763157d250639f811d0b7218d4346894112aa2b1a4f2c11d0c6a22dc8d949558ec21dac55f90df155d25069d6811c86df03dc1b78961009a0eec0f896f7068e40f40af493d899a428a49cc4eb1b2a1d6c2898739041615eca3991f6922b0cfcb10486b9b4a0c14694438780622474844811119963ca44478a13070e463a3f6d42508e20c4cc1a45b1868e0994a1b83af22b1140e779885d1785140639a8be6860f0af415a817f02ea14c403d4145812e0264a5293e882872efc3798bc0819f4dd455e40a79db22eda052c7552e2a5f2c55e405980b22dca051c0a1181e4b7a050d0cb186d0206724869b2b4d01fe39c849518f101f620d92a880b33b4c5b540578dbe40aa02ac685202500c602b805500b201f403f808100622c1c0a19051014a2bdc08e863501422bac8c1886b060d02860528af70062) (q (ReplayFast.packedGroup 6 0xe84c154f0380ea5f1c16d8c7a9df717cc9bb85b917864f243e6883d227e2edc6c08bdb16ba1c6c85187ef2c7e06bc0d18dd90802291caa39189170d3bde11c8cdf077a2fbc2f2837e8ad35b8c0ad446788ce15a2773c0f921453b669e681889da73434780932b002d3b1607883a89d375acc5af4e978c7617ca3dec239075e1ef4971419fa5c25af20a8c19f156d05260a881490bdd35ce0c191e307fa35cc21e4e91aa362f3a73fc5b92541392657281850ce938a648789009c175b8c30b4df7a93e2ef26f9cb510b5a2d4a6f6d28117611d365738e5b0e99376e4608aaa92ab1f344aa48fb91f62be26e5c44d021e238c57c8b529b8f29c458e8c25169d366e07d844d304e30fc5908a0b163536263bb8bba9afb4e241c38e9a9ad723cc5554d3d97aa2edc6598bc31732282c5d44d2d94ea2edc62f8b509a3f57d459f8bbd25864b5a48acb3f0ec22cf21c3c5630d66241c5df4027804e2452018c027070d001601380310009301e0188c069a3300c47c34d1580624512303c0270062181a35ac02700621ad205bc027006202da682c02700624ac2681c031004e3a42680c031004e5742676c031004e4bea57ac02700622bd2672c031004e50c2307c0270062183a66ec02700623372537c02714dd12a6018802709513366018802721b91066018802708313326013803125a117ae01880270bd532a60138031244d329601880271bed317e013803130453166013803122ad17e601885f8986b009c0189266984b00c40138f5c831b009c018818c9807009c01897b48813009c2044b0f8062009cbea441580621052585c0311e11039601380e4801f009c0074b07804e00c4b744b03804e00c4aee4aff804e4ada4cbc031004e265a3a6c02700621d3246ac0270062235257ec02700625d5257dc0270062317a57bc02700625a32579c031004e46aa577c02700625a2a575c031004e37ca574c031004e372a0b3c0270062059a573c031004e444256fc02724512b56018802715a92b5e0138031260d1096018842495a7009c01890108b67009c2d94acf804e4a224f4c027006227a2565c031212d2b1e01891cc9587009c8384abf804e42ea55dc031004e35aa55bc03121d5233e01388ce9187009c46148c7804e231a460c02711812ace0138031180523de013803111ed23ce018802711e5234e013803111a523b6013803111d9022601380310111234601888d091df00c447740678062019a475c03111d52abe0188c24955700c46ed48bf804e22fa553d5e71fd12a8e26c8e20813f1a3404f4a9f8062009c53a8b5116722edc3078b66953700c40138b4d173229b459a860f16c529fe018802716aa2dac72a8a7d167a34045e64a67a96241a459e4a49a5ca153c4f042af8c820aba4a0c94117a5285e1d48a7f074924463ef8910942b4e448c249fb992a023c80f8a7e92e33dec5df85ad304925065c28b432f3e2dc2487d57b170924165f08b8517a62f2c5b8870f203122763cc857f0aa11cf6be48cfc8a073eec78944458a0632a2207c77117a110360eb8618873f268426f428b977e19f45d2425596721e0c5d9419187be0f9c0c890f883eb2cdc3c18ba48117214cbfd403dadee20f431d80f7088900ee36586cf002d00e6b7b8a16804f009c04581f4804f009c5658ce700722a9c01e803b1dce0e4201cc1f50072022e0138acb216e168c39e403f8c6e22b4c0d86a1261e31bc2f4946f234e10d201cc03915a6045455d803f156e16b4013873d159500fe01c8ad301162b0c0fa86cd1daa427201cc1f5004e2b2c01c8a9f007e2adc85b890503ea187c0138acb26ee227201fc027159600e454f889d03ea00ec1458aaf0c6613148c18739157600fc42c9262807f07d40458ac326ee1d5c1058188807300e40138d09159500e601c803f0bea022c5618d9f0f9a07d46658877081a54ec555403f804e2b2c0458ac304ca2a5c0fa8ab7216e28dc803839f2942095201cc02715962afc01c877b155d00e60458ac304ca0d4c207890f09d200e454d83b522b238e201ccab7004e2b2c0fa8039007600fc42186331436289448e8d7b1f1605048648aba921f022c5fa8ac2881f022ca848ac283eb009c565808b158600e401d8ab312e22a7c2078a9b1086286c512891d1af64b340a0894101a62a8c0fa8aa704ca5cec1d78347118a2afc0968a15155e13aca2341f5804e2b2c0fa8ad31086286c60b803d121d103e4fd8971153e07d45698ab301162b0c01e803b1436305c48e92cd22d2103a50ac0270ef62b2a4fdc02721c525c60138acb1a12009c5658783158e1e1c5578ab301162b0c48e92532599250601c803b20b9243e01d8dec920b1e1c557489d8efa2afa1d1c4eb1b2a1fe43ad900318a10a2e0138787159507d61458a9f004e2b2c0fa8ab701162b0c3c38aaf19ca1e0c563428b9566022c56181f5156e1b3446d828b1546241427883a328e6097c44e87568747022c56186cd11b62abc48783a31535243e315805708d31fec94a43a3822a2aec2d3808b158600e401d80df0cbe0504257890f157e305c50a900708d20e8a482c08b15861b3401c803b23e218543158a9b01be05044878c1717ea285246dc4eb23e2302a422c4eb0c5e4922145c1f5156e022c561948901162b0c0138acb155e1dec3c08abf158e08e43f2807f0ea907d62fa8ab3004e) (ReplayFast.packedGroup 6 0x16946028d651dc62b9c7e4844f1a05053645c8bc3029a2e7cb7a8bc10b3e19041da804d12fa5154104851d03e607c425180170b0a139c27495ad175a2ef403d88871f4e1d8c96f414d824a5bd45e08b9f175a3d6c082859f0c82210c6248e2b143a1abc2698ce10a26146c251814d28ba174a649c679110d27d63f2886b287d246644f93889217102c14c4851876622ec91e8a17190632ea14cc79d0642324a0a2c63100de0a647548bbe803f0d241be837b1302055c0a280fd0346007400f80e8853301bc59d863117761dfc66d414381f64e24767900882171f4c559407d9da2142a037c84100de050c3188ec90c7e36245c7406f8c622eec14c8bbf00de2d4c66f863f0eee2e3a037d51305322efc3188bbb178601f4037813f21ea303c51c88dd145a332c51989631e0e106c1ad879d02162ef407d8b9f0d0e2c84ad591bb245a5c9c991940d13d22da469a8d412b5210fc682429982162ef403e813f01f62f0c5cf8631247a1d3c5a98b21053218a431f8bad00a2242c4718b688533042c5de923d16a61d3c45d813f01f62f0c4148cd916d1042e03e813f01f62f0c5cf8631177629e43b08bbf11761d3c7068b2116a6037c14c8bad0c5221441db810a853304fc07d8bc30c622eec3b08bbf117638345a9874f0e7e17d448c8b8f0c7e0a64428879b076e27d248cc6310eca2eea03ec07d15c22c82457d2d521923c5a23bd4c11cf23fa2085cc5f16d101f609c8631177604fc31a80fb1aba22ec45b8bbf17864e243ce8cdf10522d4c5b49789083627d48ef8c7d021656a4682406f80de2e7c6ae88bb00fa22dc5e1407d977e18c423b8b5300de2e7c5dd8a790f3a2b84590807d1472237409f863501f620a45b4978918be4ce48ef4477877a01bc6ab8b9e80df01bca898b2080df01bc5a983bd08ee48c45e1447780de2d4c23b92d9171d11de0378b5308ee2efc45d8e0c88ef11dc42f8631177604fc3149389267e2eb223bc06f19be2d4a037c8af178635b44dc89c3182e24641c492a7175a01bc7888b6880df037c03780af08ee5c9a6b6c8af178637549538bac915f037c45785d5106220e420d964e915f270c7838389146601f4923841b01f65c9c4578b6880fb18c45dd807d177d244e22c919c89db126c2764631806e04fc07d44a586ae421201bc037094a22ec5df44a58c6212944898bc314f21f343e78bbd11921d5c6df8b53048e2da4bc48af48c63244c3188b3b094a2f0c4419389119236fc5a98b692f124202489c631167600dc45d8bbf12261db45de4cdd917614ac31c84c52132147437c92d4922700dc44188bb177e244c3188b3b0a5640d2489c037117618c44898d81220d244e31a884d0c62129444193890f36244c5b483c313064a3439c84c723321edc351918701f2508c78b80412a0a4f64be982470f9a3b72489c635109a18c459d803711762efc02784a517860ecc5a9841b1f9228cc51c896311ba44f40398e831f4a1314a6e86f90a3901ae035961a8c6318c44898b53047233740288119246d3376489956516a5244ea898913173e18c45c784a5178600dc53c8b2100a256ac62f8b6911760edc5df8afd00e61d0ca4b876b1779244e473863115c212945e188832712244c77b8b5292272c845b4978914f20d6c19a8c25175a008c31188ffa2923372318c4a5178629e41f192d916a6504c5b49789066a317c6728d792b55129645b803685ff014497e4037908204fc07d8037070a113431888ff177a244c0a182ff094a1f3c9538e0d111a5f4cb7c8b52922723fc5de8631006e04fc07d8bc312262efc4248cd916a60ef459d877319b75bd45c74cd9964229e46128c5f175a3a64ad54913827e03ec5e1938911fe2ef401b8631164211343e7888d0eda2cec7068cdb16a523fe3188b21006e04fc07d8849108e35b45d68d9d0c6a2e3c5cf88ff1786372c91e83bd122518c666c8631177933668478b8f24161dcc59d44a5967621043b68142806f2da497884a5006e2f0a650c0cd0a1512965b492f1027e1294650910692272cec3c28bbe894b04fc07d92f1167629e480f8d4d16422d4c20d96f5275a32445c78b9f1eb62eb40248afd00e6412c5198f071226258c6a08da3218246ec91684a519b1412e09f80fb173e2d4c4298fc9248e37bc2a487ff0e3629e468a811905824f5411e4631908e18c482550dd9d8e05546234ca1994214aa276c4ed2bd50bfe5e0813f1122402407d420789420d5a101c203040e0bfa86ac1f1267a056a867d50b0e6d1f9e6ca8ebf07b21f9cbbd50cb9cb6449a864d6a522b52666a20825f04c6454400b934d18fd019e0338998a1773f448ff4a178c6a22ec6c6435186a2285a859c0f102564ba284ec45d22354266262920326ed425e1a482bd2109422e31e83bf070542264568c40a0e316dc8ae506b8456539a834c347240d417e1dd947ea0bb02442f65051848e3caa1c1c0f70706505c0c44f5f9c823d7c0c4503da9c239c2815c7f10f31404e04d809724b9404643895a318293fa68e393cf00a118960c48cd680af189402b4fd98be617bc79b97430311269641e89a49f6b43fc4e4c9c916813e960c485b704d601021bfc0f7077608e41bf4f9b9e1206227c3c2cd1a293d763e68d9e9e3b185ca1090ee9e2b2e343b98bb09e272cbc5a6878516b12fee16f8bfa9e13097cbf243a181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f541258e5e83cf04fc5b98b2b19662f8c40585891752037c4d786490d3601cc647840717b630fc63e95a9211a079c68249af806e202c5d48b7316560cd406f835b027e32cc5f197c50b12051489585a70046175c6708ca6925f14e400b480ba75a0cc21bbc79b274d0cc601b833106ee44fc1cd45c39d7e1ba4733447991da24ba1bbc5c306620ddc4058f5f08f1202e2e18b4517b60c84198813f19662dcc1bb8b2b0c6a2edc5f1884d0786202c1a4809f212e029ca96931b080a261423e480b827e32cc5b98be306ee2cac03986f11bf2396c52092d715824ef464f86af0b725fdc8068fac8b8718d45db833106ee2cac09f8be319be20a45ae8b7319660cd4057896d1cb6361c52092d7277a327c2dc90d3013e3372198c03706610dde570837688f300dc09f8be3293a0d3c9d3979b2d0a421423c82bd1c610dde31e8847019622ec5ed40cb806e39f204fd7650d1a16e46e195950a1612546284037827e2f8c01b80cb176e027c1bb93ad17b6170c4648dbf15c22d748eb905916e632cc5a28335048e12fc19092bf147a404c5e18407146211e45c345c386ee4eb45ed80371732170c4054975803248ca2e1c0cb176e2cac1bb8635109a04fc5f1815d076e2dcc659810f15f200645e14377813e00dc2e1869b135e25d41bb8bdb006e2e640658e75101525d62e1869b06ee04fc464864315ba53e22e1c5c301962edc5d4809f027e2f8c05393bd1482396c4b4914109a61d6c3aa82470f9a25d45b98a01241e23245ae4975806e2e640658bb7175204fc5f180a706ee170c9de8a4112d245042698bdb013e2fd440545c386ee2f6c01b8b99013e04fc5f1843f2a8e32cc69a880a86ef00dc0658bb7013e04fc5f1923d137a0ddc21f9547196634d44ba91d7028a09ac82c9241094612540e8956886ef027c45d89bd165648f45ae8ba901962edc01b83770d3601cc2038337187e47d45b984a325e243321bbc09f137a48f445d8037019604fc2c48be322564bc48eb826b20b2490425184952ad21d5476d89b8813f04fc2e18be3019600dc04f811d1a79027e076813f01964eb4505809f2fee16e4b018ecd1aae0ddc41f815d06ae53e2505c037275a04fc06591368b8700dc065813f0b86282c9d68635105253e46ae9136941704fc5f185c32a8e00dc0658bd5176e2e645d4811d141605122e1c0cb027e346c5f180a70b85346ea9d811c8b870d3c2e18a41107e04fc5f180cb006e346c2c4811d1116255489b4d1b819600dc09f93ad0b7244da2e1cbd501962edc01b8b9912d23a946e941d18eaa26e43e68ccb1bb1032e64880cb17b600dc5cc805f0c52170c8728c7904320744405c7851689074609f8589006e2f8c41497a519be2dcc6598d5928e6444c5ae40cb8b6e032c73c80cb006e017c68d8623115e31fc9f9812f013207442e1880b288a4e4473895ef1d86179c66f911f275d22be74c8d1b00a21b9c36586cf115e005c6338e1104d242c41e1940f0571032e74c862301961b9c78b93031b63031484240cb9a3631fc06583b707664cd409540cba7e631fc0828623027e2f8c5b98cb30b8643949a69579019650d48d69185142a319c9c486a31b62290472d8de316ba4ebc9194db1911a1f3485187928b872f6c01b8b990ed62f5201bc5c30c5a00dc2db9376806f04fc2e1862d2dea399438d8be3151a2ea42c4852b04f20f8c1db83bd16e632cc5ae8335028e00dc74a85a70cfe19ec6d8898512be3bfcbc988eb126e089c0fb81ff28e64d0a0a3c14702393a562e18e652dea04fc29583b7077a2d745f18ba907c62cac06f8589006e169c6d889b912be176475c97929b632f8c6598ccb13ba22345ea87cd1b29170eb7a813f0b8636c429583e31ceb2cac5d48b73027e2f8c5db8cb30a222d748958c3f0d36337620380728b87337431c85c3098a364c7388739168a260c73a4db199ba3dc41db83b3168a36c431c85c3098a39c439c8e75a722293c77d4db19ee20edc09f96f50a5533766d8813f1ee218fc1db93fb19ba211a6d8cdb107c65bd474a4db196e62edc595810f027e2f8c31f8c8f257228044c1918316ba029c6d84ddb822a1fbc3ab875509d213942a88da3861252da138c20b04e131162308fec86970d2c6224d899c7e59726bcc1a503ad144611c8cdf246e1ce428882369adb03640708dda9abb575c08e4d03986251d451986511249233e467958e99b714cc9fe473d943a286c8328c1715f5164680e900917110b6e02692f885431aa479b8697056627820d0c15b034260aa144c4e90b2a146a0e4c04d076a072403d8ee1096e0a0c12e965927750a0e15082db0545072626085910a39007e39e885f27122f140a28bc11086289c46e8a1b182e332c2289245111e12040e4801f05060e4a00fc1451782210c51388dd178a114453c885f2712286c6658f3f248a11fc2058b7d080a120444786af1aca2b9c5a98bad144a35ec2e5827916d2007c1448b20803f0d2431581251a920ec470e861b28ae0dec73a8233003d0a2614496488e7b05145e0884310be4e245e28a1b19962eb439e8af32cea113c5de888d0f9a365466cc787171d1cf60a28bc11086217c9c48bc51436332c53c8fe3111e222c5098b7d0f9a33645a9843f0e7933664218a1d19a237bc7718d031f9132ee20e80a91f4108264218a1b19963cfc50e8cd11bde) (ReplayFast.packedGroup 6 0x217c2e582752dea18fc4d7869b028a19f42c489e5133a2774500c34f140126764ce8b58940304fc07d85cb0d36051433e85a710be16240508a2d1996263c71286b325ae37643298655087e1f3428f81650f220ff4bcd968493cb04fc07d885f0b9609d4b7a863f135e1a6c0a285890cd23a144eec67d014228b4665885f153e29fc359877913de2cc24d7ccdf0e01267609f80fb248e28cc7838963133a37549168baf04422ce24cecf7b16261de45914275997a217c2e5899b0d36051433e863f027e03ec4ce827522da491c20d8a3312c60da2308c335089a329a1b4c8292f1a0da4aaf42758c7e13ac87291f10a1509ce13982750c220c447f6499d90be172c4cd899d09d6521c7328d950eb60f0c3f895c92295267642f85cb13361a6c0a2867d027e03ec8b692471466258c4ce8669164e2f245a082212459267648a90ff1b59266e31f813f19be32f438049739fc20af4abf8793062209d24b5c02d00521762465d69728e512ce7b282bd141e1002033c06709651446b928510916f517c36f480b916e202c45348b78ff21feca308467002e3d2c801947324fe453c30e480b88ce1f06c2284f328e651dc30e464d969a037c58d4645816a063c0b6462d986e1e6c729416f82de35a455943d1947e33444348a41079a0f44b5191392a1d070e06f80b681df1a6c00c9766814f0b4468a406f806e029c316806f03865eac45b80ef26f62d32077c13f01f601cc223885b0cc622dc8988a61162a2d3c3268b55254e2d442d28cab1d1603bc0a286b325ae10945208a471e0e23742a08645080a1b9646a847c81df198c58a8073116e1bcc34889e51c0656947998c15034a06ac07791b915ca1b143648667026903be7a386750d5e14ec55880ef169119363319131027e22dc8489833254e609c9788e3c838701bc01b88b70de64dec5ac406f8c5a00dc053806f2f565dc2037c62d006e029c37297ab027e03ec0398407066e0d6c223885b0cc6014445b81c316462e8491080df12be361c6658c17195e261c887913d167a193403789e51c324a9c36b464d8b4e4bc48e4864d2c11070e09f80fb00e61bcc95387c11016070c1128ab88387101c19b813f01f6111c42d866313ca05148b588cb171a2c7c0e18bb0919738d496b870f14825544592480b80e6101c1ad8663027e232c58b8b1f0b4a202c4f28d9b1649202e379813f01f62ae445b8541066e0d6c42d866300a24c347848c1b276a0a7c1238e61257e1abc037869128163d1a3e0d2a7027e03ec2038337088e216c33186f3163a2e2c5ce8ab90f820894b788b6512da25cc72d810f1b0e25e46bd898915f237ac8dd97748f8304fc07d89e5174632040a2479fa1422cd2372c62d00e6101c19b8037014e22dc3798bc91ef62e54bd58ba5095e232c8fa8bb30efe18a40128b408c5b3b3c01b435f871e25ac0a041e78c5204fc07d932d0c321abc0828ec11129032e4dc895f209d029e52f803783ce5bd40f380a70c5a032c41481e7014e18b40658cdf16ba202c5d4813f028e05142d38589006e2f345f18b7319660cd41af8c7117a90d7e387901713b9032e0658bda814f202c053869b027e2f8c5db81e7006e0d7c372870129f11b96405869b027e2f8c8e18b7303ce18fc0398ba919be0f8c5ae84071a7d0d7e34d84d10e025272101c9c712d233845208e170baa12ac66440a7827e2f8c0538bb7040604fc0a28be303ce202c2c4803713de3f8c6ec888f16e62e1c3e692b9087e30e41a78fe50e023da499584e5019e356c7de82f582fe0ff2101cbb717b604fc01b8be3148225a417a82030fa613745ea8e7d03ce202c09f8be318720f8c5004203806e2f344058ba9176e04fc0a28a411e0e19142c4952117c6029c212896905ea134c5218a0917b6079c27e8a8d04062abc3cf831f0dca2f541af84df133626cc7b4858d10190d7e09f8be312d20bd4783880b2a42079c2c48ba9006e2f34546800b001a12ac388835f14dd080e01b8bcd10162ea45db813f028a290478386450b1254845f180a7084a25a417a8bdb03ce13f44ce82030f3e1b9426f84ab0e22175c1afc35f1cfa4b645ae4645896219ec70b4425947e264c5208f070cfe17540c7865484072edc09f814517c629044b4919f148e237452180a7101654845ed8589175200dc5e68a8d1556080c595864516e632cc088811315be235480c9463084a11f2101caab1e0e32ac08488d515662b7c3ea844f124a080c65485d702761202322cbdb03ce00dc32288291cf90a562d48a131565079e50589af1732202c5d48295176e282c09f87c1028a169c0f3803717c62f6c1128d7d17a90a56505978d0529282e01b960c935f1d3c14ac1e7006e2e6402882952c1a3864bc5489984ba4f2a14ac1e7006e0d1c14a923d2476369a3e0c037179a2e6440581e72b1a1346112811c83cf00dc5e68b992b1a1f0444c81e716e600dc405813f17c618a44d78bc30d36502c039883f067a2cac5db810f2a422ea4be2931714c625b44b986af19c2255c70795691bce1344b9696f6935f2cac5b98bb7021e04fc5f18cb315f11f0644c81e716e6202c08e86290f822eda44cc64303cf079c44c8add1689226601b8899173111e623c81ea852b00dc14a41e7806e2e645e681e70eca2f523e0c13f028a2cac3e08be283cf00dc0f38b5d247a337c73e8bda8497)) (q (ReplayFast.packedGroup 6 0x320c70680a1027e03ec6a682910f360c0441242918cfa169c9af8a331e0e25a42e9887b095e2cd43b38b92851f126c3cc427583e204840b041478d96197206bc0a1027e03ec42f80d7051e09d40a285a70cfa0d640a382911645051e1ac8275028a169c17c814711764bc414780a106d228cc78389630f3e08843bf922d16350da60a2867d027e491c07d435985f2051c45d92f101ae02845aa8b4d0efe2cba13ac2f9117602842e5827485f3035c09f80fb0b96217c17c83590d3652721acc0d701420a3c09f80fb028a0d645ca864d17221e749c54359828a19f42d382f9051e035c050885f0b9604fc2c480fb06b219f42d38b551e162d621acc5cb1b06028c7858a3316463c1c61042f981420a3c028814701ae04fc07d85cb10be134470c81452c6e45b42d3867d0523037c4f297d0851f051c32188290142051c80f88bb00be19a406b813f01f6217c500949c84eb047434d8c8f0c521f7465c8d531d263be49808c72828f028442f85cb027e162407d814711760a3c423862904ea051408e88490fba354c1e18e930522548c374900d0aed0a3e4de8147828e035c050885f0b9604fc2c480fb29320a3c321805f05f21a6c0a28add13b90be606b8147051e190c09f8add04490a3e42f813f0b9652642c480fb051e047434d80732532409c304896d147e0be41c68a7318210be65b58b170f3a037cb8d428f8142217c2e5813f0b1203ec0a280a30b4e19f413a8cd10c5215543088058828f035c050885f0b9604fc2c48b55169a2d240a3949922da1e7414780730d360514c1991f8851f04fc07d933314e6426a0a3c9bd028e1f3445d80a110be172c09f858901f639ac423862904ea051408e869b2816354c7848e9305f23cb4376835924b9051e45d813f01f62d249e2885f0b9616244468a411cb626f458a88470c5209d45a889d10289035e0a380d701420da43148c8f00be155414781450cfa217c2e5813f0b1203ec07684ed0e6e01ccae29299204e086400a8cd1194e2d220a3c3690c52172c316884d01425e942aa90e52436051c3a98503269a5cba316c0a106d218a4647805f01ae610a276c629191e04fc076850b09da17021b4c0d7051e051433e85a70142217c2e5813f0b1203ec505961506d2323c32188cb0d66357c4e3896919a2264c520862c9197172c05080d7051e051450596151e2a2ce21b4c0d7051e051450583691195282e42f85cb027e162407d951304e90da606b828f0142172cb0a83689197051433e885f027e2a7c07d4369828a028409f80fb0d660da43348e4486d302840a2867d10be04fc07d83691196320454d48cb827e03ec68f8b6c86d32d346408b5681af0a3c0a2867d014204fc07d80d70c521554648882906d22cbc5ac83211d0601ccae295c1088e4baa1b4cc91027e18a441480fb03a32ae4741807281af36fc1c2828f028a028442f85cb027e162407d80d706d219f497888bb1416028409f80fb169a2d4464086b316ae4c2491d834f00e5035e14781450cfa169c050885f0b9604fc2c480fb11962d345978b51162a01243598cab187a4c240e880d7146226e45168cc31c2d28c63598ccb131e301414a86551ad205b20e8c6b30b4e2a8c71085d516ae134c0e848cb828a028442f85cb027e162407d83698cfa169c09b8a33145a3c1c4b48ccb0b52308433e85a7163e2c6c95792ad233e30ec2278b0a851f02842e580ee828f1d5c3aa828f00fd028642f85cb027e162407d863f01422134647852b10520f8c4d78369028a047434d814700e6232c0408a41147e396c3048b51162a37e45a448cb8f9a1d5c00c828f0e6d0da642f863f027e028464785cb135e14ac41480fb07c61624324867d04ea3d8c1b4813f01f6217c2e58589014218fc647852b105226bc324867d07c609d47b188cb293228c4226813f0c7e028464785cb0a560f8c07d885f0b1220a44d782751ec6192433e88cb1466258c78385a7162e28f606f8db4946328b46658a3312c6223c44686af0f9e236c5b68eef1649232e9e28369145a332c447888d0d5e236c8614369ab8a30dc285879b119509d6324827516a22c546e58b4884eb09d458f8b17089a4aba13ac67d01be04dca008a332c6a2d9a050d6f5027e028403980fb14622ae40508a310b9609d40a3814510be04fc31f89af2b824b1c5168ccb1466258c2c4836900e60cdc31f813f01f6236c42288290d5e37347f34a318b9609d40a3814510be04fc31f89af0142570407d92c719a201cc2c48f3d22da20a4275844725322d248f88ca684eb217c2e5813f0c7e26bc05080730b1203ecae0827522da2d545ac8b510f3a5c3c2239333262628cc3e686b31cb60a640a28b2f0eae13441238e81169109d642f85cb027e18fc4d780a12b8201cc1128add04ea172c3048a3f130e04fc07d885f0b1228c459188290f3a111c58b91a528ea30a40c6945a946304fc07d899d866e2bf401691f514e909d609f80fb150a19a457e8b26844b01cc55c80fa8143217c2e5813f0c7e09d4b7a89af0d36051433e858901f6267450580a1146628b47838963199628c456e8225028928c60a2867d141604fc2e58b5510521e7499842258836089458f88292e4e2d9a112c67d10be172c09f858901f61acc6ea89ef2c6e089458b4a0b827e03ec5d98b590cd22c9c6ea89e59b42491a4cec13f01f6) (q (ReplayFast.packedGroup 6 0x21c5e38a8101822db46478c5f17a2034c3ce91ad23be248c08286af18fe22d2060c0d7010e2f1c0128635018220a487f96f517a103060438a8101ae04fc07d802506b60d640a280c100e656bc7b98a3f25ae2ec41cd88bb25e22a844b18ae68183009406b8359028a021c5408bc7083604fc07d863510a60f341a78ea10182323c1db8bd107361e7460789070ac628cc516865b0b5a25a48ea8ccb131e10fc2278fe511160e9c05887d3020a2b4c14a8601091a230a060c0d70559021e0128635191e0c0409f80fb01ae009431a837103a2557c060868d010d074609f80fb06022ae403980d7004a0d6c42f81d10b720624b0d82bd2f365a1471841d1827e03ec18081d086e304fc07d8ab900e618d42db8371069e3a84a3643718b6e214caaf8335089a0304653867919a2491a180c13f01f6035c20d80250c6a214c647830110520f8caaf9637066a113463e888d2ed61f3c3878a85132e30942d188ff0ac50c060128635191e035c18088292abd0da652089691c290d6634697652fee16e4a9d95de86030e6c09f80fb0c6a0d6c043868d154a023c6a58668810f03ec226856310a621040a283870b5a5c64043874c81af009406b82918202057206bc025275a04fc07d835b10be035c55c8073050201aa145d5f32369035e01293ad027e03ec4298ab900e60a0406b8bd115022cfcafa8b6d18be350c68f80d30cf246145d842819cfe5d9206bc13f01f600949d68ab900e6106c31a835b10be18c406b86790d3e1a8c9c892c10d5e1acc54f88d726ea283206bc0fb01823e245b740c188360cd4226808f00562a14bbc8a5c811f113462f874d01a6168c2f64025827e03ec02c8a71023a2e8c04780250182035c0b9cb652c2e03be2268af481af030402c8b37173e36fc06b8ba52dea1dcc5c540d780b204fc07d835b0ffe14aca8e8b8b069e320441f80231739030602c8b9f027e03ec060828b0f9e035c5b292f12b0220a206bc05914e2214c1ad885f089a1d344468f5b2f1a5d02060c13f01f60d6c02c88bb191e1d3c9788c91127e371c5ce4025811e04fc07d8059174604745cf841b14e2214c5d08d610e1e03043a78b1d004a2d944cb844d0c962c22012c8bb004a18fcbd040c180b235845d096f51afd02862d48fdd11e5023e02c8ba3011e1c6c6b096f52f41023e09f80fb248e28b466580591746214c5d080a1171618fc6478ba50a561f3c414808f1119028602c8ba1027e03ec9238a2d199628cc4b48ba3023a2e7c1ad84fd0142323c5d287cf27ce572c5ce80730aaa017c74184ec814304fc07d86291c2a2e72047c44d16c9016606b80a10182016431480ef19be369a02cc0ef0182028402c8bb3175e1ddc5c6405981ae01641d9834701de02842e58173087e0e9c0828281011e0512140c13f01f6467c18089c682e7016409f80fb02e6051496b8301147d05ce02c80ef01ae02842e5808f823a1a6c268808e825f198496b408f80a60ecc09f808f11ea190c13a408f868e1fb4b21826b011d016606b88c900b102065d7890b16710166097813f01de028442f85cb0b1203ec04081451eb619f49cb80590d6611344478af91482043c7838b2307e25242040c13f0b961a6c8138073014204bc077885f0b1203ec0408b6b14ca2d8c58b8b672d724bccb87933f1d1632ac51c86870d0a237437240818b961a6c039811d025e03bc06080a110be02043e680a58eae336c0524081867a04fc42f85cb0b1203ec040933314821e7472d8b23264a2eba097c13f0182217c2e5858901f619a45938b6f2bee05cc5d9869b021e01cc820833d12da396c46c8a410f9a0202077c0c101ae028409f85cb046e0da41ac88c9025e0a0407781728503035c05085cb2ca6447ca51412f81ae02841b483590b96217c06082372ca604fc2c480fb025e18a4a3980ef028a169c33e8c5500e6409c148833d194e3384668828126bd04be05080d7018208dc09783d1171904be05085cb025e03bc0a2412f8b4a04fc1b480a101ae0d6442f85cb018208dcb2988a90b1203ec324867d025e1acc716834920150da606b88c901ae0ecc05085cb018208dc426921106e205147ad8369176636ac1e8c78516710dc61d98e69068e590a1b4c0d707660d1c42f85cb027e162407d867d06021acc71689c7111e465c8cf435981ae028406082372db50c2618883091ea90c0606b8ce119a20dc217cc0ed12e50a465b182718f0a2cc2097c13f0b96035c050965310be030411b858901f6169c33e8e2d01021f343ab826f061e0c2404d8f5529c201cc813873525ae1e6c4508b668183035c42f85cb027e162407d88bb247a04740a285a70cfa030464786291a9a38b44aa8080818304bc06b88bb1906383491e85cb191e18a41488851068e0ecc1388c9513f60302148c13f01ae48f431485cb023a051433e88bb1906383405080fb10be0a443cd830105f201cc69c930914661acc72d9588860301e4bcc42f98692169c70685cb0b1203ec97093e913020ad4a82832b01a62094be887cd1372332c040412f812e579c04b809b01ae48f445d8c8301420be43148d8d025e51cc18086af265a27ac30b4301827e035c07d830119fa1c2a180c5cb023a051433e85a701ae217c09f8589147e264c32a8cfd07a201ca097c0970136008409784f71fe2186217cc5cb01ae48f408e81451176) (ReplayFast.packedGroup 6 0x5021a6c685110e210c2a38c22850b236c5c7427d828a1dd45e041cb828a1e0c5e041c184e655fc0e04141977604545e740cb9086286c4298c052b6635aa05fc33510a6210c50d8c171996498450e8d8719a226c48bd8cc507220e3c05f8b1f2b6638ac5638c48817f210c5128d7b143a361c19a80df2736395c0a0827d017d003615484fd17561b9406590ab0019032e1a68d9509d616fc3ad83112526187477a8670801b2dd45968bb9021e2d7c06f83350e7e032c60b891d109e0e442688fb30ada17f40e588f7197e267c26f800d090e095c142865e8dcb2d7c1548bab165a037c07d8be116ea0cd4548873f09fa2f1478786e5019624743748bb9021e3ecca8c84d10ada17f435a8ab3133e137c005800d199e29ba374c2a917560cd406f86e51b2a13ac3ad824706220e4408294951aed1b9660b80ca8cc70d549e545e3976a2e745a8961f16f5177e5b28b49162e44345b043f1b07213aca39861c86631fbc1eb87570eaa119412f8a18865b0d4c41f41559e021d5a06dc0db02aa1a7441f42a981b652320aac4c50e72416c107883f01b7131473880db0c6649ea06dcd8107e220f46c092db098a39c439c86631d1a1d5c2ef815501b61b940698a4f0b6e16e40c4804f1b32446428e81af0802162c15497ab07950aa63e6879b0fde0f2c07d8331028a01cc5158b110bc22d446ec8321228e290a0aac4c512fe204407a936e81b7177c96d84c50e72198c527883d0432360419684af01b644640aa84030dea4a6415480d319f65312196c4c51ce24b6c39c86631d1a1d5c19680d31e8a16e40c4883d1b021e6c0aa8ddb2712428c18a80f5283e4a64a7c971b055105562ef85e325b6131473887390cc63a343ab8f451b0205547a886e90a3a0fc402746e983a6076450f8a4f1b76251c3838401120611b2372c9bf098a39c439c826504d63a340c48e408cc713140c482330e7119363cb87932ac616048a5464b845a4cba316c8bd0c6a06246d885ec8bc32ae459745af83be479a254c1890bd217b426093b700f50f0e0c4905c8783013414f94d104be005c07590d48503370cb018357030a100c90e82bb002d09c67fa8a070bca1cea0a7c8b321b9051e340862c81b70f0c54740c181b603045b18b6f013e09c2060c06f00b22d9431a8b6f0182027c5988a8f0786260c3bc8b6a81b71bcc5b98059275a2d9204fc14f00de01645b293ad028e0a0489f806f00b22d9431a8cdf169204fc5ba80c1162e4eb45b7808b028e2dac6078a3911ba4c8c5168ccb16ce56a44258ab300de01645b293ad16de18d466f8b490116051c5b58c0f145a332c09f8b7516ce212c037805916ca18d466f8b490836030458b93ad16de022c0a38b6b181e28cc4b191bb14ca2afc4d5813f16ea28b466595a916ce28e446e8281131e25a44f8879d013e2bc406d873119120ce425184a92c4a01949a885eb16d1027e037814f00b22d9431a8cdf1692106c0608b17275a2dbc045814716d6303c51989632376299455f813f16ea28b46658b67043a230c2d7892506664a6404f8145214a4212140cb6f16d61ddc5b14147829e01bc02c8b650c6a337c9d680c11b2601440ae82810e4a16dc0a3899917f64e4450a90d9115e3c72140c14f00de01645b2863519be2d2409f8b7501822c5c045815d0f36303451c88dd264628b46658a3312c6364c5b1841b275a2dbc13c8b671e123e6cad49305156624d4b23871b0c6a434c86c85ed06720b0406997cc829f053c037863519be021c5a440c1829e18f4060884c829f2d9402c806e81830f0459883bf169218f4423866316e6030408a8b7511762dbc3bc8b6b05160a0403940c18c7a0f04598864b16de1de45b58c9b018224f432640c187822cc41df8b490cc62dcc045864b16de1de45b5863d16d213b464d8b75051601cc0609303029e475c5b3901304de42948678a3f0f362c02060c63d272239c42f385e1018119762f685e901ea131caea464d9b0214aa1acc8591b9e300420d805d002a0dac41c83390caa194c743818f0ad60d62325c6f316e601645b2863d191d019e4218bde8003002c00080668c5b21544e98a3318c1112612984490719112e22586810cfa29c4557444b94f22e7c3428aae8403289c46e8a1b182e112c100847e8ac705145e0885f10c618b43258b9f0d0e29e434287a3155e24ac430814517821e0c59d879d17761e6c6a38b53028a2f043c08809171e19345b483351c963d246c58d870896261c2b1464d828a2f0453c95091b3e2eb43f782091789192e3ce8e9f177506f623e81bd090518c60a28bc10fde18b63b48fb68c13217c300d38911661f7c48c4367973e1a1c3428cd114f226c468c8866817f1a1c3428d8719c2175c1b38365017e07fc2108a5711d5155631385548b1317443ee8d2a8aef289c46e8a1b19962874668885315de2aac557888d1a0224ac47e4571973e217c2b887d10fa615bc7db8f830c1a3dac3668bac8ac707ac241455589d6381c872947302561862281cb2116fa449c229833d25363412276c08700dd134619a91c0895f349407a8fd887e303d485143d1a7be3e34ae690ac870f2b8ca3943718c4252a21acd247145a263c429888f08a2284c20d829511ee35a42d986550c8a593c19d816c860324bc3ca41d1857a3d947de89e081832fcc2854087804a18d409f80fb01ae)))) (q (q (ReplayFast.packedGroup 6 0xa361f5939084db1df459d41cb8b3e22cc4fa418f977e0aa444d418785522eec5b4827d177e134401f8ebf175a18cc53c9789090e286c6b28ccb182e181c4468b530f9a0dbc59097d3264a0e4c41c824719a60a3201fc1451782210c35787f704da184c01f8bc5030e1344435818f177a1bb45dd859f028a50745d681cb143a286c6688ccb2cfa3f8c4f78f3f14262df45b4834f0eee2e7c31992cf1aa6160c7a980171e960eb41d395f903b622840c483a0914303ac04883ca8eef05145e08bad14f245ac6f780ca8ddb05145e08bad05521dda0c7c14517821abc309818709a200fc5e286ed0ee2063a3dec18911620f0a376cb690dda27ba0c7c18f16a621ac3098b3b028a2f0401f8bc50d5e210c50d8ccb1fc62df43de87631775063e59d886b0c26061c2688145178200fc5e2826d175a29e41048b9f0c661d8c0c7486b828a2f045c7884f007e2f140c3814517822e3c42186af0c26134450d8ccb13de2da44358f99167521ae0a28787178121864698a04909f1dbc5de4187978600fc5e286130d5e121c50d8ccb1fc6236201fc1451782210c50d891d007e061c5e1403f84da2eb44308b8f109e2da430988b303961abc6948bbd1bee3ff401f8b2090c305145e086d10c2622cc4354187828a184c2688bc1109e2da436881cb0fee210c0c388518fd62df20c3ca2711ba286c60b8a1d12f211040c3484f8c261d3e45989108ddf1e045c746138c262efc5e286d10fee1d3a309cbbf028a2f0445a814517822efc1368bad0fee1abc30986ef109e1dde3bb8b9e909f25bc0c447779eea1832377c14510a22f02309c613178605145e0826d175a1fdc35784871436332c60b8fe316fa1bbc5cf860d09a63a0c5b489ef106633bc92c46ef8d5e332c7f18b7d0fee605479a81cb1fda09b45d688911d061bac5b4978930324c6c59093dd01d5184e0a28bc11086214c0a28bc1177e09b45d681cb0fee1abc53c8a1d143633446658fe3111e212c5be9789069e3fb441f8189173e56cc9438aee84db00ec1368bbf028a2f043c187690eee213a136c861028a2f043668bc5270e1abc1368e4d16d1182e193879b04f720943778826830f0cf42058f2b20020f7c123818684db05145e086cd178a1abc454803b03960d3c3058145178251c41d68b3b04da09ea305c6cb0076072c3fb81451782184c30588f511423ba415b8bbb177a04ac3b78b8f0b3e12e428948f5869e52946bc8402912f1f145a9486190c2225c5a980b311b34b145be48978f8a21863668bc50076072c3578bbf10c22df47f180b314822d4c72d889716d23cac123884e912f05145e0942710a31e0c59d41cb912e2efc42887f70396236459d403f8b4600fc7ad48d9828a2f0494a88b58ed22ef20e5c1cb177d226e3ba8bba912f21440a28bc1112e226c45a8b8f10d7167c792886b119709ec59d48b5828a2f0442889e7115f1dec5dd48978d5e05145e08bc5112e22a675e8b7c912f05145e08bc50d5e4b1421f93871a6d21460f0843f0d5e1b447988bc508e6214444b8bbe914305145e0877d0ec62ceca868bbc912f4b149c38d21090d21460a28bc10fee1e0c3b48b3b1b3e2ef23fbc8510fee2f1243dd6e513b2218e5a980b316f921460a28bc10f9a1abc4288cf512ed172620d8af5066a1722428c7cd0d5e21449c386ed11152146448889710a24e2445c859110c32efc0a28bc10f061e0485e8b3b07a22e3c3d98f5690a31f340a28bc1112e37445e2484f977e05145e087810ed22e3c6468bbc908301e403b863727221c142a591f325ca0622408d67b2c5d1f4618981e10b0e005a3cfc33524c10c1e15d82b5060e005c296853713a91d3e0a28bc10ffe1da43a787830eef2ef41318b3a8e9f05145e08bbf0ed21d5c5de470b828a2f043c387710efa2e3c5de82a917751bd63d28aae8ddb2904374cd65090d140e5be8c171996140c19e92608dcb062469883c28cbf469420ac8f308291826c048a3a85d704445654287a46a23da0c7cd93177502ce2438a1d1b0e377c10c8007178602cc13e90ad177502ce20383cd177e02cc5e28591305e06e443b8fe3185205bc23f847d248a0bc447689e3090e1b9435f416f880e0cdc4c4898712c625e41b283df221e0bdc0e280b5031e05ba0dcc407066e290451f8a4712c625e446e8ddf06ca0f7c887847f1dfe11f4143819505d606e405a8d6281672efc1e68145178202cc36686e9175909ee3b88bbc81672efc2038337079a1bb43048b690882121c50e8a1b144e1b941008d87182e23746ef83651e564c5c77f847d05da09ec059813b0cbd18260a28bc10c1227b45e146ed828a2f044218a1d144e001c46e8bc31bc218245b446e990861b9637286e90dd91bce4ac83228ddb2df419b8407143a361c1b28a2711ba286c6658979178a1644c1786bd08fa11fc8878195159e02d487946e996fa2874003882d17851b965be8a1d000e2f0c50d8ccb1fc620b45e2465f822e0c8c4ae890c8c134b4c63184668bef05145e0877d0ec62cec7cc8bbc89bf0b3c68a44d18c123bca243c14520410e460a28bc119ee05145e0868507222d4c7718ac5108620c42a38cac872305145e086851a722df41a48843143a33841c88bc5186e151c75285d2872305145e08843143a338434284871cae034c1c8448786923a921c8c8830a7e4b841a480550bee) (ReplayFast.packedGroup 6 0x2ce7b28eb103b6069400e403f8f36351a00fd4850c29001600f8005007e05145e087830ed21e0459d82851779007e00281451782061c5e180b316a609f45dd87831676007c3e48d46803f02cc5a981871786007c29f91a304fa5b9c5dd401f828a2f0400287ff217a02cc5a9818717865b945e2801f028a2f040a88bad000a29e44218a1d1436289c6708ccb11ba49d493887b3029a235423e84051f1a19e479a8887094641f20a6cf3f14aa16443e68cd5302a3cd2059c1871786007c0a28bc102a22eb48b5800514f202cc4218b7d143a286c5138ce11996247446e9271041209f45dd814d13b21a943e388ad10fe2f142029275247e11f446a86bd037617ea13ec14517821dd40024209828a2f0400287ff0a7e42f40a6c0b316fa061c5e193df029a2da41a78f8d0f661a9c79a8811056a283429b94a4829b05145e08151003e00145d68843143a338451388dd24e2286c60b8ccb030e2f0c0598b7d257a02bc907814d0a7e4f7c16f8361115a2f1493a8b0f07a22cea0a6c151028a2f040028bad108628746c38a2711ba007c19a8eff1436305c05792bd19c249c4665818717861ffc53c8aaf125607ac24088d524ea2f14456814c830f061c0a28bc1000a09f45dd803f0f061da43c08b3b177a2e3c1988f6a830f001400f8145178205445d68843144e23749a88a1b19962874668885f178a4e2479f95a90eed007e00f80050ffe05140c388bd178210fc01f87690951061e00f843f115a2f14bc4982f069e061c7cb8f34830f007c4568bc5305e05145e080050ffe061c216842f217a00140a28bc10f02485c5c741879f1a05145e0889b0009007e00f8bc3030e082479a842d0862218a104c43f007e08244518bc48413007c5e18145178200143ff982f27b642f20c3c01f0a822f0a0a6c87b2179007e0a88145178200145d68843143a334421f85cb007e29e400f8405083e107420d847516a6053433c87830ac61a142258b3b136a061c3e68571114a2bbc5e24187943624745118a09028a2f040a88bad22d600143ff803f101a162c85e87810e0608e45c7858d0c82566c7e7856c829b217c0a881451782210c50e8cd1087e00fc443814d10ca228c9c4414d894600143cd879d0e6a2eea00fc85f02a205145e08005175a210c50e8cd10ffe00fc00f888710d221bc25193890f363b1c280401f800a054442f85cb0ac6219c82993890c622462002cbbf000a2da400f874f178902761c3952a803f007c3748a32803f2efc0028b69013a2eec0c38bbd0f56007c268814502a2172c01f8bc114f237bc15f8d4716a6106c10492471f922eb433c86851a2a0b3c3b78b8f0b3e189c381814d2b5622aa15fc00516d205145e08bbf013a2eec46581878f561f747cc87550b121674bf6409d977e00142fb8b68803f2f0c15f8bbe800b2efc0028b53003e1f145e1401f977e00145a9809d089a05145e081511086289c46e8a1b182e332c50e8cd10b9629e42688def1f8e27bc6148187083a007c2fa8f412b661ddc2bb82fb2595007e0a28bc102a2172c5df800516a6210c50e8cd11436332c51388dd013a11342688def030e107461489ef110629e45d6801f07222aac55789df12b61afc041936c830f11fc7c2847d10d20b342258ace813b2f1404e8b8f116605145e0803f0ede3b945de409d978a1f145e188b3028a2f044218a2711ba2874668803f0b3e21442058d39088211fc33c809c800b2efc0598b7d000a4b145e14005977e134420d8335028a2f040a885cb10863b8c7d08a1d0d0e1a146c38d851cee173c167800506cd05460a88bc5030e2d4c0598b7d0c261fac5df44a99ed62ef20c3c187171e05145e086ed028a2f044218151178a214450e8cd10dde05445e287c5178622cc01f8a79081634e4254843f13511bbe0c38b8f028a2f044578151178a061c5c7814517825b945e184d10ddb1e045df46c79fda4212309c1451782061c3774151830e2e3c0a28bc10f020542281c61f23e505465df815116d2140c59d81451782061c5c78f99109d140e0a28bc1030e33621c1c63707620e0a243cfb120550e861a78fa5107d0dfe03b863701ea17cc9ee84ca82a3061c5c7814517821e045df815117860afe9628b7d0166225a0a8cbbf089a05145e08187171e2e7c53c84d1057e0e842438a1d1aca33445738b5306920dfc0a88c370f361dec28187371775160e1c0837d069608e40c4959682a310742028b9f030e2e3c53c81510a7e01ec07c83810a0705145e0877b0e162eec11c8b3a86ff113453c837f0953287451384a919a2237416688668743061c5c78b9f16fa02cc2058b53028a2f043bd870b17762cec9f78d46857f0afc20583a116f90afe15f82c109a205145e0844d14f2210c254ca1d011a3344b088ab687430e1444183a0857f13441c28883057e0dfc1d0c40508362d4c1a483eb056a5d7a1bfc1451d5e2f0215fc1451782061c5c78b9f16fa02cc69c8b53145a1dec385850317760dfc59d426da722063e0c488b10951061e0c3818f177e2ef40a287691781063e5cf818f226a2eea0c7c1451782061c3b18bbc830f061c0c78f9904d9063e0c78b9e830f05145e08b9f05522eec0c382be831f05140c78bc085bf09f45dd4187973e00fc2cf86c7178609b40c38bc511661f9441192ab05be20aa136c145173e2f04154826d1775)) (q (ReplayFast.packedGroup 6 0xcc035850b1d420d2406b878b0f120ffc1728069186604cc25d84bf00f61f2c12181af18e61f8c40788130bda09dc424850d26f104ce2f885e9035e3bc206bc50b1d4204cc14080d709760fbc03d42818a1604cc7508349040f034c0568ea10692030c06787cd00d6030409f97ab0302052607d8d2d00b70014bd5813f271203ec3598d2f000a04fc07d806f0c7a0d24199806b0182361402d8add1895016e09f80fb00de4eb4570805b1b122b341dc41338066033c2858ea1066638fc06187cd00d603040a481af036203d40d483ff050221fc09982bb0f1e001401b885507ea12542f2813f01f606fc00b81e30d5e323caf5888b1482396c92c82470eb506fe2c3857b0e09052631a9176818701ac2db80c30a1616dc3118fc300ea01dc25b84bf092a567c1cc40c38b6e142c2db81bf018601ec23b8ea1097614c41a482070e6a02b427184f12f1a0ab2061c1bf0b6e38fc3118033056a05242f48f1701860fbe1ab84972a7d052601985b70c4606fc0eb806b07de478c1ab953f1526126c30c86150b82052474443ef806616dc31181bf03ae0fbc750953c83af0ad41fd83ff06ae54fc60f849b081906fe2db8e3f0c46033c019806b01821e2c3c49403210a33f428583ff01b6305479790a3006e075c33c81bf040e17bc27880d3027e03ec8b688532801075e31185b70bd206fe25b839a81b701d454581be819f033c06d835700663fb415a818903ae1e445ff853100f60fd631a8fc283af036c1ab81d7092a00cc7f681892ec6033c15a939083af033c3c680db06ae40dc25084b700de217c9d6950281c7248c8b640db80661b1a067c0331fda033c06d909f06ad036e75081850805033e0198fed01b6033c061cea10186100a067c0cf01b600cc7f6818906920d5c3cc84970bd218f4056911919d5033e06d80d3000a00cc03580c10cf22a2c1fa807b0f260b9460a8f2f21460fec1ff80370692075c88c813f0f32033c68b80fb0a1e4ca42b640db81c6036c1fac55d0a9e1e5206dc03301c62a2c06d40e380663fb40c485ed0be218e4950935c81b700cc7f6818900f6142c9cf83eb1292035e31a85ee806700cc1fa908500660fdc71f85b907ea3a840ec806b08ea154409f846a8067035c23782bd269e129401989e125ca22149b095170a96512c00b81d308f500ce237934f1866038cb4281af29ae3ef406b84a5057a0084035813f0c6a11ac2f9853d0aa2482423a803308f6558cbcd85a10a0a2fe406d44a5857a01a4524446f81c601ac0c484a51d420fcc259862308de11d43cc849709364b547e185ef27e6186487b86e72bb112cebd584a51d420fcc0c4843f00d600dc25987990f2e1f3423a879b006602640e981e108ca03ec31a97b70cf217a425b84bb0b4211ea259c037094a3a840c480e301ae10fc03580c1092e14dc25980fb0c6a47f42f7867901a615b628f800510aa143c5a88df30d66264496b450f90aa5002259c46508c6154a23bc6233021038e06b800501c600dc42a843f00d633f40c49097269e10149708429139a1f34a25847503a6119407d888d147e334423b8a4925ca152c23dc6350e0911debf1803688eb365c40140d78b72370c08a806b1006143c2dc93b92d4e142a035c0d72a7604fc035443d836610f20e8d68503a10dde570847680d701ac03743598cc65b1c6b88244852716dc1a78ea11c7e04aa080c1891d0501ae06b8635052601ac9d681011a3a11ec5e4410181ae18d441482a91a3a3e94b30406b81ae18d442f8359105201ac06b8635191e035c1a78101212e421432690b086b3035c04382930c6a34745aa42938e36035c42f800501f621641a78293096615b42c093ad00b62a145d98b411ebe1acc5ac822108360ddc606865b08ea28b421f8ccb131e37641ac87cd0cf23fb4750862c86ef0ddc06b45818ada13b42c08b570ece2cba2c0c56d01ae285c7da456d91ce035a259c7ff0e36035c31a84b309da34748b644b38e36035c31a8d1d08f71ffc42f80d7069e4e9c41f979b03125a1425943b99bb228fc6688fc92f0d0a4e33580d788f600dc02c856d01ae16045a740d78ada0ee434d8293295e035c1d9938105de4da46504581810e00da2b6c13f08f600dc34d8293295e016406b8b37069e20fc2b6923d0fba0fac11e811917421dfcb7a8b8a8adb00dc02c8b37174a16041d9856d0ef214ac5d04581806e01645d28b37109a18fc2bbc78517150ee623d803700b2035c59b83b91eda2e2c4de85718f0a2e922b6c059166e1de4a668ba0852711ec01b8629069e016468e8b4f09da0a4ca438023107d158e0438b4e876f1a6c9ea4237966e1d9c5d040d788f6035c45d92f081af035c01b80590e860edc6b08829292e36fc8d040d78e8620a4978803700b218fc45d80d7046e2d3a06bc82925e20edc6df863f1176035c028949689a30cdc0b489252e8912a6014802b06d511ee42f806e88eb212442383b70c72369a225c07317090e4607d8be0870f3cdc0c743679f021e5c3c993e90b025292177c34707520bbc97442df8be2281c26387332d010b0ea7e8790857f111c567847b1ad22abc161910485430ec41a391a31c6e40c2142c26b155251cc69380e884fb2654559420981ee537a0ddc33b118d064652d8190830f4d94b714151a8e60af4a8b414d857a4bba0a2c7b3054208ccb4084c720e9) (q (ReplayFast.packedGroup 6 0x4ccc32d87cd014a3972024c06f00b204fc07d811d1746001466f86290c7e2e740248b8a80d7017c0378059006629c4276806b2a262c72035c06f004601cc09f80fb095a261c4b6840b088e04e423e847f062e01ac04f88292342384a035d0410276317a02fc02300e604fc07d806f00b200cc59b805f169e12b44c3913d174a01ac4de8b1c80d701bc02c8033004601cc59b805f169e04fc07d84ad130e44f45d296f51716111c205847d063211fc51f89c7066e29c442b932319222e746148ce518b223dc10d80d5027646fc463405f806601bc02c8b3710be017c4cd8b8b0ae2324402fc06f00b200cc59b813f10be017c91e8ba50e0215da02fc03300de016459b805f018223241d98b9d027e008c03980fb088e04741778005020a2be202fc03300de016409f802300e603ec464833d070a2e74205844714e2215cb788b1d12da396c6688979131229046188d39212a30a479f80b2806718d464780328093136404940338c6a008c039806f10ae04fc07d80330092017c035882915c203048139299010253ec80083171b260144043872502ba26645fd829f2722066a043c033052201ae019804900be008c039806f10ae04fc07d806b06ee2b840609027253240b4040839b09d636543e681e6810301bc01195c110be04fc07d807314ea2d4458f8d2d095a2c0c09d8eba80bf18d466f40498c6a00cc66f8033027e03ec037802300e60124035837715c20304813929900be2b8431a85b9235a1a3488c8aa503f60f5a024c0330c6a04fc07d806f004601cc4148ae10182409c94c804900bf001496b8a41147e396c2568c4d16290126346819b1d9900ce31a813f01f6008c039808100660124ad885e100be16e48d6868d1d9a4c0c41f820f0189017e190813f01f6008c039806f0816111c05140498066008c039813f01f6111c040805f0c6a030c0438f7b172a01240678d1d0181033e7bd813f01f618d40118073067a25c408791ad01a60d7a061d08b027e03ec0118073088e18d45898d1d0182043c57c80050b724782043c6351a3a021a051c00525da4b5a043c02300e601bc205813f01f6111c0609219130a332c96b8975000900ce0438635004601cc0378857027e03ecad8803316722cbc05185b7095a184406040a38c6a2ce459785b709da442490d944120da154c3f987568067008c039806f027e03ec040805f051600cc5a840878c6a008c039813f01f640b48c391990103020402f839b004601cc0378857027e03ec223840b010e00140518b3905322eba051c40b088e1acc96b9313148e1e7446e9190810f008c02f8635020d020602f839b0c6a04fc07d80230cd2028c68e95b080bf18d4426802300e601bc02f840b0101017e04383b3183a0efc02f8bc90146170c4e440b38a9230d2051c02300e601bc2058a85027e03ec060902710ae2ecc301896d1cb633444bc8989148230c4b868a9908fe3cfc96b854903320afa040c13f0046021c1d9902701820efc02f807300de215c07d80b301460202059c02300e6021c1d980c1067a307402f806f10ae04fc07d85c329f62c3448a40a381462c4c59e912722a65c3a051c85705322c3459190cb1311021e02f806f027e03ec01180732b8256c41128857165e2d54223829880d701bc043916c80bf18d403789830552021c9454033992216dc314839b23c200ca02dc267007500ce0118073027e03ec55c8f12804b0cd407240238066009402d80a300de016409f80fb0d36050c767800500d6030422680c3004614ac4d783e3169e371c19a8c711739008e03580c100661a6c00280c3004a016c05180b300be439462a8c79138a008a059c02500b601ac06080330d360014061884d027e03ec226806f008e1cfc38d805914e22e741db92d71482291c4b188dd0b922d3c67e83bd0165030e09f80fb089a01bc02c86290185028e3ee87ab117644cc6ce82c280b7009403580c1027e03ec037805900661a6c0a18ba300b62cdcb0b80a305f2397422689ef1482396cbe0876d0c86323c5d240a3806601bc02c856280b70094076806f00b200cc6a38562804b01bc02c803300b6028c6b08025117638345a740a380d6030409f80fb00de0164019805b089a29c434d8143019e2d3c57a82470eae1f3465c888d174a28fc66880a2819f01bc02c803300d6030409f80fb089a1a6c0028cfd077a337c30280c38c8623ec5ce40b384de010202dc06f00b200cc5d08b3700d61a6c0598ba300b61de45d2405b8fba22ec857875500b61d5a059c06f00b200cc11b405b9b464dd43cc40478576004c0238d32806f249432b81ff0922231a019c033006e062475885b91eca069400e81cf094a02cc31a97ab0e0a016c97085570a964b9202dceb11eca06940e840378a16035c0198ea107f200dc3cb849700b62a2c88b405b81ae3a841fc80370f2e125c1a48635040e17ba01bc0d71d420fe406180cf0f9a00cc035879b00b62a2c60a80db006e19e409f97f701f639ec10997b681b700cc06b8ea107f2016c5458349182a030c06787cd00d6030406980ad0bce04fcbb2814880b73a841a480d700b617c42f481a31de1016e3cd8ea1069212fc06d8c151e5e18d42f680d3015a0d2401b8e3f0186033c3e6806b018204fc07d8d2d00b6370c7279595002e1abc3f980e281b7035c1fc80330c6a036a06bce3f019e) (ReplayFast.packedGroup 6 0x3b60118be681cb08acab740e38ca6195c0e2933681b7149432b40d7831202441e185590bdd03462d69268818f1c848ec401b8fbe20b47fd87eb0046045400280c70fbe22cc78d874f29d2033c5d885ad17022db419e8bd300362f1c5ea8a81003210fc20580d1002e06dc4218fa1143a286c04687a70f4a305c48e89b101ab1c443898c0281a3031c3ef88b30e9e53a40678b8117aa102c01180c717a62f5400c93ef26c1033e08a8ec703c21b446c8830b205234cc24d8550818f008c3ef88b31e361d3c00d8115000a1cfc98893bf094e0064061859f018e2dc44878bb5170a2f2c2d6870f136225044b68df9018a2ca2063c7df00361d3c4599311277e129c061859f0ec6208c4158bcd16fe2dac3cd831727410316026864125ed030e01195ed0db62e5a045ca1d0e7e0cd439e8ded1361006e45987df0f561e4408a88230b2e3bb400d89e7002e1194b80401ba2661f7c3d58791022a3bb42bf94288033008c00c8005271221545ef801b0fde1f7c5ea87691559019e1ab82f48037022c00d40478f260c1c3c8401b80324e2445380230032011c3c884450f260aec9c48465002e14b429b8811000a2154a088b7317be15f42b083f3087e006c183851f01862f345468833106220bc0628bb700ce287450d8c17071a0e3c6268247020a044c595902901ce2f54c15844915f609441758189092612ac78c40678046001442a8066818b20cca39861d020a3a8a061c023008e006c00c800510aa2f7c22293890f261e4415d808b28222dcc061947318ae229c67e8017087e2d742be80e30c39030e00c93890116229c01180190036011c3c884450f26001442a8bb701860fa42a6849710220d5c776857d09462f7c183883f0eaa06240638bd51e321dc44218887168a287433c8ce1036a351c0f995688187011c39a40a381ce60aa045c01927121114023879305761b42023c0192712001442a808b12621eac556844500462f7c3c08783008e2e645a283310181022e04580a281831b4445340b38da23daa051c0230032001442a80a28117006430084448037008c00c800510aa2f7c2229389057a221400d934f185e022c5e6979b0b6a04f4a92408b8032008422282bd0aa231d40028855110a15f4045401b8032001442a84451fda31d401082bd0aa215f444e88850036022e3aa8930803715d400c9389088a283c0d394d72f3622cc3844019822a1bc400c818301160d5c0c282bd00361e647aa8885185a14e4b1d84728037045437880190306579c55680c10c92022c1ab818510a6030c00d87750165030e0c1817d17e2030a060c019022a1bc4045818506ae060c0be80c1018a030e06892e50cda030a062c019022a1bc40c195e72a5e02ca061d69d24be01ec00b96711fe502ce011839110a62f7a045c1150de2006432480b30036022c04fc2c70721022e01181150de20064059817d10a62f7c06096031e5e54ba00dcbcd10a6050200cc1150de200640458cff0a76006a045c0190b8a14eca9186748033045437883570032100415a934f15ca548c6294019818604543788019084e4b84214853313fa031200cc1150de2030c04f88530722022c442801901ad022e08a86f10186027c7de8357019e393cb1c808b1e46005c0f081df1ae5022eb1c8e4f15ca04544298b5f072210141ab86491066022c06a807b035e60ac08281df002e0aec201843f1bc625b46c3836304320b1c766814081ab0ad41728792819f027c42980da813f008c08a8bdf01861bc41ab8831019e4b842148533271e27f47248ba915ca19e433b809f1cae077cade40cf818604543788357019e3c8c06a8ae501ca60ac0d791c52d0a0fa422f830081cb045437880c301aa3c8c0218017013e58e206acc751d6214e4b1d40cf80462d745ef840501860454378835719662dcc06a80e513fa06ccae381150de23ac415e94cf1ace033c33840e580462f7c08a86f106ae2b94c1580e3820a3aaa06ac1af238a5a141f48792818704543788357106620c406185330a721e3c3c4840308024d8421f8a1f0fa2101497080171b86117c06786710cf206cc21e962301aa60ac06980db10a62d748e48ba881b704541c88bf101af0b1c5e740d5822a1bc4afd80d50046091c4198bdf17c62dcc6739258819f008c08a883315ca03545ef8b5d019e2dca06ac83310a6022c1c88b5f019f210c50d8d07182e30aa061c1150de2030c33b867315ca0af43cb8069269d030e08a86f106ae030c90480c5aa463922061c2b508020b943cb401bad4e161c15a953f05ca0ffc92183130035030608a86f102fa199406080c3030903060118665022a1bc40c18bdf057a31d43cb95e7003254ba04fc0c1022a1bc404f81850cca31d204fc693022a1bc41278ae5013e030408a86f1002e0aec617821481830454378853b018205f4061c183154e008c08a86f1018202cc05140c199fe045437880c12d4e548a060d5232c26060415a82e506260ffa059c18302fa171429d80d1141a55dc03d8529002d029601180a3aa5e2f7a04fc5390d8a19da043c2bb08ba1452040c63b213101ce5a58b871dc6112a037c33d23f64c5a035c0231c5e2ed202fd1730f29016608a8004809322dc4054033800e28fa011c06f00b2217c09f80fb004601cc01984470816017c0358b4f009248f42888cdf174a2e84314863f0f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a32068c0d1027913ce36584f31f76185412f94728de3044c08882f88ddf1c3c3e7903e81cf05f49a781b50a2e039c293800482ef05dc2ba46edaf4a145a374c52b0f211b8e03d817d0ae91b6e93e8f0914f6145c33385768db31e8455746d58cce145c369c52b0d93153c2bb46c78c564392362c5250aed05860b0900f0e0d1b0e0be80048d7f1db43b481ce8d5b14c42888d3a81030aa402680808d4b5a3c0a1469ba8f6390473c907b19f11a6626d88c08d2f2fd4a7087348c6314e431846958c4e1a42349c67924ee14e230cd5e10d25016e30c83ad0c36016ca394693aeb60e9a348cf2728e618647b0812a89ef54ac89a861f230a4424981861526c613dc2cb87048d1f1dcc09f4369827e04f434683691bb11a360c285748cef351c2cf95292eed0ae6a95910928661c1a15bc83d28e60adcac282672236049415c46759e02367c99580170b2e5cc441346739e02367c3aa932b1ab653842778f3a8ce3005c780911c8cdf1accb02466d8762513a334c07900ea160224ec61b093a13da15cd0b10572077a333c5330a7601ea332c51b0b0a4bda32bd4fd2f7d192629c8cd485a70b4c19293e88c8f152c0b285748c8717cc2f480d31fea1cec43f8e73023918fe203844a8c7b130c8d1463986fa0e0411c81e08c030d5c00b90db18ce180231ac27f1b5e154c76946318a2e15da316c7e904c60c9c3ac8629904e0ecc39a462386525f1a309c4bf0e6918462db90608c13101420d887f028518160c493e30042082c11681df0b85061ea3990670c2e49b40c34601830a100a2fdc515107d17e62888e828a5310ac9778cf101fa0df41c083af13010c3e2a98529002d0a161a383b11a920c3c70e81251e620a122fbc5772a9600122f5c11d152a05722f3c63b1ae9178e73c84268bc35eb48c98b4088cf119c3fc88b70f81170e1a880cd075116e61e087ef265616e22e0cbb7028618345d445b98f361fbc3c985bd068e51e436880b3002e50442be8fb126fa2a1c3af82d7073a0dea1e0c3c1023a16e45aa85c10b8616d4198c3310b8b4c3405945c38f022d322e0d1dd023916fe36683f718ae473c00b40cf8fde22b4a3380cf188d16ee2758e07214d16e63ba811c8b6b006c1dc449b8c3e185428593030936161c9c845a98c66364a0e6c67d0b4e07321e0c01b16b10b8e2d3921f258d05566c88154845325f4274804d0b3e4b3c19483c105c608a441380eb21aa3c022d0c627007626ec00b430f9c3a0c3c6a4459d83e614ec3824591807602722c5c52b0aed035641a80d484071acc10145898b6e59fa071c83901c5054e2bf8152808f221402342df9fea0b7a0f6c3b103d90fde36583f68b0f01d450645838c921b8a2c0c6490d590076324801c8af719246e4453d8c9214f2002c675000915de33780048aeb19c40024571aac200120c2c185000915b663480048a6b14d400245638d2a00122aec699000905de0bb800482fb05f40024183830600122acc6670009155e34b80048a5f14bc00245538db200122a8c6c90009153e36280048a971b0c002453b8d26001229cc691000914ce34780048a631a34002452b8a720012294c6d50009149e29d80048a4b14cc002451795ca001228ac5bf000914462dc80048a1f217c00c8c0e8a1b217c00c88688a0b217c00c8dce8a031ffc07640d5906e0352276c8590bd5080e2d68202899b12a42fc44bb889a1d32071c83301c512ce3d5858888b3101c4ce429590b20a52125c45904951066417917a805b00b420c41538c82054a039c01900e510962d3842480475ad401140a190b202820e4c63b039112b62d5894a894f42d40a144a5996e041a051d473014503fe31980fe85bf1aac16f44a1805235b224bc0f12a9d0dbe320836e89270ec482a42af855e144a23dc8590b5111de1d894b488eb21646e0446f805a32a216ac07905a9003e016800e888b532409e4427807653921b8c5f506e10d561aa8898881b16dc7cd4401805634621ffc34f29490fe6310929087ef16dc76a43f58c7613321f9c6331ecd0fbe2dd917e87d30eec30443d587aa066a1f1c6a9236d095612a813c87971edc7c943c9ab0e0572022c01b00890f1eb838132878b145c08e43c38b6a050a1dfcff907210ef65f5813287732fb408e43b3892a1b4a13ac04d0c8209d4132804d07650c4e0268312876f19cc00243b386a6501c189979125fd0eae33b8004873709741d5431384ca0d4c6de82831f8a3d3a147c12515c651cca95872700760984293839b06160c4c14780f0873704941da83a88733216c44740a3adc6028a1c7c3050759008e01185e286ef008c2c1435f804655b2183c0231c510c06011890e85f3008c60342f580462412177c0230a010bae011928e858f008c700404580460112161c0231d6d0ab601197a68237008c08d4299804654ca148c02319610a2e011931c8503008cb7d42778046421a137c0232c15093e011961c8487008c5f44237804653d2112c0232a21085601194ea8427008cac1420f8046391a103c023298907ee0118eb483cf008c7e941e180460f220efc0230795074601188bc839f008c5a1419b80462a220ccc023078d060601183c482bb008c5b8414980462f620a1c02317bd04fe0118b96827b008c5da413b8046191a099c023174d04760118b5a822b008c594410780462f4a07dc0231795) (ReplayFast.packedGroup 6 0x7be1c086a1015a18dc15681ef204e0b7c1aec511274a42da16fc6dd007a1a847c68f330f660fbc31b8c090fc603ac15987930f9a33d4ad341ef8f6619740c493e3045a17820eac51122e615da0dfd3c5305902be29287f725ca03aa056c6a1015a18cc05788b90b3e075438681ab21ad02be0568633007a1a84057815d04de0e4408a8149023a07bc09e8f0d037e2164138844b080e31f47ef89a70d5e3afc08341ef823a0cd408a86330d424c944b68e5b1b0e290496b85113032034c138863f06c902be0568633007a1a840578f0d06e209c481382df148207bc41a42df9cb60f141e480ed06ba378a0f7c1ef0d5e3afc07640af815a02bc15484c50f660bba057c835007a210c50d80af182e332c05686330d420b7c24f87750dad0b7e42c82710bda600c0c486b31fc909c688c8271035e10b46cc838684e34f1c9a78075070d02be60b8ccb015a18cc350803d0a2217a4c0c84b7223200142ba852b0d5e154400b80af041207be36e8fde815f07bc1ab96bc815b596c350803d04e209bc1c880af0b6e3c3430f81bf0bd202b498184c71f1a1ecc2c487e2815b16dc2f4885901a600f408e8149022a05740cd843110fe10140d78c7d0bd602b423d8c291b0e132c4c3880b1e6502be01e811d02ba0cd408a86a1027a02bc087896d1cb62be44bc8a41055a3e343d9840503de112c42d8eea84e31a8413882df0b6e3c3430f85e908663e343d99303098e06bc03d858985ae1e5ca8b853c886716dc2f4803d086606bc05684cb2a7a3cca219c5b70bd221fc218ca83092a162216fc2710d420ab47c682df07032e6c3c08bdc85bf10143d9803d1086286c6658a1d12f20b7c89693de85bf216494c90272b4e4b5c3e6858f16f509c601e86a10a2206fc4218a1b1996305c1388f8d0f6607bc10486dd1fbe569c35787cd0aea1e4c0d282d7086909c601e81bf1086286c60b8ccb0a221a8413881ef04121b747ef86af0aea15dc88c87d084e300f40df88431436305c66585110d4221f49e3827104121b747ef86af0aea155c2bb42718a221b0c0be9171042351a42ba41ef8a221a849ef87fb18d6469c8b78004837f14443508f0d0a96051688c8574807b00f48d186a9028a07bc4088833007a468c354827103de520c40880f7028a10c421584050c6e20a41c086e50be637d48b881bf245655d20dfd0270f221e5c3e68ef92fca57acaed81bf0dba569c0f2898c83df00f40f782110f86468c354814505be0d7c53580ec86eb0ebc2ff42df807a0b7c108c1ef068e00f48d186a9086610c436483e3098218cc07f86e50be63a843e287b906ea170c13582110c99211e5ee8447170512265ee92d717650b7e3e182de83df422401e842b204e468c3548145086610c4138965b03de1b241f180ff0b4642dc2448835813e2f3a244d2d70d6629042448e5b0eea127a364c03d2cb60b7e8d186a9028a0ab2104cb2d04122dd20f7d1a30d5210ac28885250bee07ba104cb891bf22ee20f7c5110d5217c43fb855b24c900f635086c903de00f407b820905be21fc3d6835e83df1a840f7482f8a7a1e620f7d3c701f221fc3d68f8d0d9218ccc0c87bd106a20ba09ac4870a7a04d40f781b5006a07647a5482f907a062441793e490671f0c15646c98d423e3443f87ad0559180e156898b0bc114d629a86c8870303dc31b8c6f070217ca24fc603170509c61388833108e46a48d18c4110ea20441f184c1085621cc2198431068e596c31980ff0f7a17cc24f83750b863be4135864c902303dc4084847a3520e44b2d8847027a052409f8e410a2221266408fa5020d211e1a385b721763c32419c27110661a84b2d8633278e3e343de80f9106b41ac1af483384e20d1c09f965b02921a849e380f906fa0ebc418c785039d20b6372807a87031264541427184e2596c1c0882906bd0e0662088ad04de0e44350815d022a20b431987bd070210ac21884330602112c07f902d0a2236cc992438180425bdc9e380f9070220be1be822b03c120b608a8c41115a09bc1c886a104e2057441680f9278e10ac8d1882f027a043c57c85110a4a17da417c5b70c3e3f44372482d915a0e443508f0d027a043c57c8511303217c437591710aed16f62de87ef24f920ae7508fad070120a64d28c6e8d5716dca4042718d563e340a2c7b305be051421591a306f209c43724305868e08ac1824813888e2be2408c4c11d2d17fe1a3883f06a316dc0c489a504ba0d42182c25d0bfe0ea414d81dd060a11c2407c26b06a1202e20293df08fa11fc29f81e911a91fee28887f7223200142ba854d28d11fde28885ed0be21bac2a685768fcb3afca3e87fb1c451f8e03d8f370bda06bc43f47df896e28422abc5570a224f1c7c681a30fa345c42f842e590f221f417285770aea31acb9947c980423fbc63a80770a791f0607c8d4717de131c25f807b0122097c5fd47b78a4a1e5a3bbc17d0ee63fbc0c247738a4e1e423a7c00726811b1628a86c48e9b602c2644057881a015a2d9c5b320ae231a385c62b0e151c0638086ed2d1215da3a1c22d04be198a004c00902d91b1e315803b28e61b1c705473daaee4b9400b85170aa215da39dc52b0b0e4b9436a410b8faa042a374c7f10dd11c9639287908e4f1e441f587258a4a01ea328c1c5156634140b58651157e2492385c03b1d651c0628886131e4e)) (q (ReplayFast.packedGroup 6 0x163e42d8a508b13169c83c45578d7a3cfc7f18a508a5b12bc5b38b610a33216c79f44af893e2dec6e2885b253d127e35e81131891123660a872488872afc08540e783e6039a21ac539086a149429393df00f60dc40be934e878b00941e29771012910ce28a83e30a4e51b21e2c025086610fcafb834f1f2e210c79a8a1b1996110c15687b3085a33546ec8bb31d060f140a89473056e1ff444244438f9a0ab43d99354886b31d43184433804a210c50d8ccb055a1ecc2168859111a10c63e69354885b1ecc39d853907ea1cf429293de87eb14e443f40dd8cfe03721e2d4a3200e09ac1e28f4a87c7152c29c83cf8a2a15da1e2c3a5024a077a1c3d0c702290dfe79a869304765ea21b8c5170d190d9639a840d29950d662238407066e0d8c6c5895f062e332c935882686172e6c3b78bd683770ce40dd42ef90ba05a4bd842718886462a0fbc01b01d9054e1ec82ac828b149c3ef400b8016123456941359cf2146441f40eb8a4a0014057c7770306579a01ec25f0eb1009601291a92cb600f2056cb510d663a6a01ec025015a00f4350861f0b6e17a45fb849501e2442455a80171e1a03ac13395b9015e3d441c5403d815a1a8430f85b7004a484c0568f0d004a187c2db9109007a1a842f482ad26ae246c25b8017026a43bc095807501da13acc1c97951c1104d61ec80ec815b0094350803d015a18cc48d8145031204d426285f32e8607dc1fa84af2e7a01ec9f18599041627ccadc81532c7507de05686330d4204d426285f3028a062401e97031b3104d60a281890a22168c0568025007a0bbc1c88149023a04f407d88590d6604d41ac844b040e0cdc18986ef020d04d6177813d028a14441c886b310b203ec01e811d0292066c0c481f7022a04d42258337080e111c7f188f11c6a290451f8a470e22258c4bc88dd118e0d8c1ef847d12a20c6c870413585de03ec0a4803d028a062401085110d420094056863304e20af42f984c127be4f1c09a830a85df0d940a290b70312144401288431436332c48e82ef06b90d6601286a101da00f4135835906270ed41894365828a42dc0c4851106ca0d765ee81ef8eea2f3a0a2c025015a1a84319891b107d02b60568391028a07bc012430b8ec2041a0f7c13d0a220524424813e828b00f40568391004a1a8474181450896111c09e811d029204fc0f786b31902024c8ca810709a62fd40e741ef8896111c08e840710b6052409f81ef147e291c4bc88dd046e44f40b281cf000a46045fa82b38ed6041a0f7c44710b6052443b888f0f9e1abc3d98f8d020e162c34b869a828b112c223803d023a101c42d8337027a1a840a28637181217a407a91710bee4b5c51f8979182a4fe20a2c0fb007a112c223811d080e216c19b813d029204fc08a81450b5a024c96b8e3511f223c474584d5148e1c4c17c88dd231502b601282ad03de20f40c480ad056617841da825d045a0ea41d28217024250941858016856702b40f782ad004a17840c4883d076a097411683a52bf63f1414e40ad83de14441568025015a20f401e87b30c0907be0f782b3015b02b41c042db8f022e6a056c8431436332c15686a10dba0b6c3d98f8d0f9a1e443c9918105ae3be43af94db111202b2159c025055a1a840f78fff0566149ca3d41ef855a1a840f786370cb907be01282ad0d4200f43d98f8d085a4f7c21784c723e607bc2f842ef8dba0b6c7c586b30f9a134c70494da85b71b746ec888d0423111c5bd41458d4200f410882db086a305416b887905be17c4a34814485b706bc0d285f122e20012108c6a12d260acc8b8855704210ace2fb85770dd617b20f7d4bd0d421bfc37e86eb10fe10bc9ef91190bca43bc79196d50a5a005c22f81e2815b1224040d2d71a9d0096b2d86a1004a293406787b301d9009635080ad0c6e009404088b90b3e1c340f983cf10f1020601280ad010202be350907122be12dc07580f507c601ec2db863705de305415987970f26545c29e854b1d7e15d4ab194be8103009405681ef029202bc1548081020e1db40e740af807a07bc08e815d066a04f40a4839104de03ec05785a30a22216435992bf0dde091c0838cc7012502be01e811d0722009405686370d42302417780d301ea112c9e380ff10b6101c16b85eb273e02bc4af41ef804a02b416d81ef10690b6e01280ad0c6e1a840f78371204e0d7431b86a1007a30242f385e901ea01ec25b93c705c203ac78f80ed05b60d7a1b8c2ef0a22062485b836590b21acc67a8fe485df52f42f3901127c107be15484c507ea34941774025acb60092057cccb0f9a569a012c0ad007a1a840f7826f07220474012844b015e04f481690710c2203d49e38c15086a3ccc16b82df07de1e4ca8b87970f9a14f43239076815f00f40f7811d015a09bc1c8815d004a112c203885b066a052415680af107a14440c492d7257e1acc51f8247232a25e40e783df045a4faa057c03d0d423e3479987b307de101c42d83350c6e30243f180d301d60acc3c987cd29fe569a012c6370d424f74012813d0b6e41c471f80ea804b057431b803d0d4200947c687b30cba4f7c28884c725ae325c3214025a97a18dc35093dd023a0cd40cd81390b9603ec1bf93c7182a10149ef80af10b24b5c3598e351482291cb8c871112c62374088802506ca065423f42dfa2e21e5a0eac54b03a9) (q (ReplayFast.packedGroup 6 0x1564703850707661c12196c7b3004a547479387690a2e0cb45d144b1974a2e0c4238b59108606e450e839910ee361c4bc8aba895b002c08880cd069e10b442c848d0f9a210c50d8ccb1bb2223421f82551f2e485c03b83d086f34b745d9411180161c6c1068391027a09bc0ae83ed08960c042c7837925ae4afc71a8a41147e291c4b18e5b12f2237498b81110bba04742038ac91dfe3c141ef88bf05890de600587b30722163c0128133019a14e41fa84050862468c08e8207187e3c9c08a90ad2baa145c320804d06f206ac0d2815b301e15d2218c599098610c2106c00b07da08345ba8843143a361c5c485dd215a5d645af420d99ea0fb42c7800b0f66569c7ef87cd0d5e1e443c9820d215a3e8c7658a87013614f2106c7b30f2614e41fa82d70bce0834856448f97ae1da45ee448d8f66605479a89f887db002c3d983ed019a1cd485684c309724f7c1e88357149e0d9a21accf50911002e0668425001510ae28a854b0c29109631380ed06be13ac27991f123ed10260f580a88017002c1ae8390873f09941a989be8213288415182a5046a3be2005c39f0292002c225840910ee291c46e813d004a04cc2d280fb0b1e0334212835f021209c420380ed0b620472084c877148203ec0768969027a04cc2d2819b04ca0c4c3ad8115070e134c8a085fd0d7604140848ab3118a2afc0a6811c884b112c43b8a4711ba290472d844703360c040ae8e5f124a55cc99282050e1e1c440888abf125610943bc88ce884b0c6c8f781972aa510261cf813d0292002c2c787cd0f9e1f4c3ea81070812290409e80250266169407d84d5078b396c180815d124a55cc38983c4881305243ea87d30aae23cc49488f711ca112c085844725ae1f3c3e680250266169407d819b0b1e033427e842b02ba10944c281e7100a12040cb8409009607ac25884ad157e524a215c1071b3e081c720851704d61d5a212c15d0602112c60b8e6d120255cc1e2c7110de10e7e005839f0b1e0f14aa49326878b33d443b94c6873f002c0668025073e2e845d7976b19ea2f1c2d28bc90faa1f4c5bf95490f9a163c27e855711e6234c49489a106be20146cf8b6b067a210c8128a1d1436289c2478ce1182e247446e85fd24e24c94aa98480873f03b400593d119ea1cfc3e6858f0aae0d7c3ba8d9f1706211c4218b6f15d2286c19e8c1724c1002e00580ec870f04cc09e85a5070d002e005813d09fe0e7c25e8a41199628fc08e80250266169407d80cd078a21648e8842506be053418988370e3e09bc2464425827a1acc42c8a4112d2258c7838133022a467c21280df1a820424959846e873f13fc012800b01f60e7c5208e5b12d203b409e84350d662244215834902920fb443887790a52073a27fc025001604cc09e85a501f605240cd80cd0f9a1f3c3ea8107078a216435984ff1482258c2af811d23aa0d7c0f3814d1b3e20dc388872102ba3984ace88ce8abf002c09e87cd02921f3c08383c5302a3cd427f8a4112d2396c359842b069204f41af8529ad9616c408a8f7f02b913fe08392d704de13566cf835e8017002c27f8baf1086286c66584bc886314942af439f886a21641a4888d087e11347cb89d71e6a14a2005c431079a033427e87cf0fa61f5426a8775175e2f1c2d283c5108621643598a1d143618344c98ccb08f64b5c469800b073d13fe3ba843089ab00947904431804a2ecca5d88431436332c21884bd9bb20f1407644319766210c50d891d1996316c07683c508f610c221ac42b0a72192421a93c70f1605f40ab443588560d2429c8649278e1eec0be84352d7a3e7c2a7801688631cfc1e28861089e12221bfc51518150c362758e430076236a064c4eb0c4e236cc1c86cf0076439492a8e4306ae0324095830d1006100a0a6c5a51e0e258c492833502ba0c4c08a80df1a821cb401640cd829a03341bf43ed869210ac2f2437f8292041c120c76b027d03361568025019a5dc4012824129fa40e2120c7b30f2e161c97283ec819b0ab43d9814d07220094120843f04de111c225842d1d060d3c2bd8f971e6a3e3466a93df0e6a53f425e8791019a1fc41d686971d1a42b2120c133027e04f40a483912ee216943d9842d10b24b5c35980931482291c21284d309aa3c1c46e837f023a13fc70b86790cf618241208bf50861090608e92d7148e237452089691cb6258c57c86b310b2066c0ae83350482483c0898eff040a300a2f2ccd51e6a0ad41b3401f907a007a117d47310fe3cd4353822f11bd170e8288756891b1c4438985a7137226144af85d70b123bfc250428790b2332c60b8c292b5211ec1438a52886341140e743c58a7217942e185510a9e60542468017085e05f415d96bd0f32149c1ab414d829a0e02018c5a50061053601282ad2ee210c415687b30bee10fc1e28619069e3a0c0a89473056e005c7f6814d0c22558a30cc44d22450dfe1bf8cd487db3cd41f68f8c88630ab41e280251086286c6659771004a10b42188dd90f022e32308c7f30fe2186400b8e0503be04b46ee4529869e10ac2948e37278d170e3f987f10bfe170a302cf23002d17fe2a880168bef0094156843119ea17ae43b888d10b210b452844318f6610c21f6c3ed2945179e3d98773091a145c2b685748bcb14e42e198150869170e3f987f1002e060c1db85250f124f822d1c45f00cd) (ReplayFast.packedGroup 6 0x210c50e8d8719a233840168cc507e22f3c8558b2d07a3106c1e843f1908628746708d871f3200b40ef8a251af653b46b28a670fba1d5465c932b09ca09ac62180f100860e9c21f8ae6805b002c0168bcc85d3002c00c87dd1f32210c5128d7b29da289c46e8a1d19a2286c5ae8b5516be2d3c58a8b51022e2cbc533967d1bde32ac79495b301961d5457782e91972139461a8c4304d610142d195c0805b002c59595452ad2037c01643eda3c6199a1f1d5c306720cec2374019801600621eac0df252d0006000800e865f0cbc275855322050de628a917886c3145418782e48323216c4d38e8120820cf42298190865f1454c1c83f107ae3bd49a6852707550b962c585750306005a16bcef507550ae628a85770aea01b4a9c42119e922c5a0a2c5110289083647b8ab3118e2abc33d8c3a83ef109415641c797661acc5d28379274a183462482fd0ade071c4304117969e16945a840cf8b4e3e72056c54d0a79002e08b800b019e016445689d906c23ccc3d980ad149a5b743fa82d707d9075e0b6865883671fbc26a40cf819e07dc00540cf819e002a06dc7ef1a8e1e4c6d18756804f169c67085d30956175464e8589132626c419e8027123e26b432280da822f002c456937a804f20e496480268223361c6708e6301be375a056c7b310f20d840d987930f220b5c635807a80df0f5453040259aaa29d2005c025001622e40378111072204cc3d680ad0f8a03ec08e82e5020e1c3c0eb844b0b1e0cdc203820d022e169c80a883b039e0e241478dcd0229045e29c811707c6152c28a88810c4e01b42ba94d90c3908363e2811d08960cdc223858f020e1c3c3d688b9027a09dc2d28a412046271c108820c8223044400580ad1069045e29c85150a960ae44404111801601bc19792c50b1e044405687c50ffe210c50e8a1b144e361c4bc8ccb11ba083423d84332cea3f74559894f022e111c0d58337080e43446ef41178b4e33843e288b916fe2d2c48b91d10b12045a219d5af17022d5c574888d07eb0bc4b5b43d181be46ec65288aa822302b40128ba102220a863b18ba2822300940568ba10f8a2d3c0888f9920662de2056c7ad117202b2129cbb1164a08dea2a8590822f19e479a86930ba60b0425584a081172e843be8b3680df002c45c808b072209bc3d6806f015b21e4056853880df05743e2811d066a1eb40128133117203ec17281070e1e4b14225858f080e08342d38927124a20ec802806f1a4613444ab897b14820e24129823707be0844782816b022e4384645890c84232164359866f112a04fc3e6859f1045022e005808b065e084405683d11d2102b63e287ad11724b141b0887905423ccc0568f3487db1e5c29e82e130010f46005808b065e084442c87c50ffe00949629027253234241e88b6b16ca2db4387982087a321646658c17045e569c3a4838c865f002c172c7ad0fba1e4c150c8b9122e15942a0422f9996305c23d926115d1084645c85390a2a152c17241aba6b22d52045c00b11721eb43e2808b258a0d8443c8f331e6a14e416b80ad85c2545c3cb98010a79022e0d5884303ae20d400587c5143a361c01292992b16409c50d8ccb0b1e30a410680ad25ae2e745b38bb10b4e022a106c8b90a72245a0ebd2c5001506ae00587c50f5a1ffc012873f0fba1e4c1538111204e210c50e8d87035601145e78b89205e2d7a0d5c58f143a286c51389791996305c46e95a718524a640d5852d10c20bc4930847d1692101c5b041ab96f233045a741118fba1eb445c83eb1e6a220485793de819b11145d74081acde15d2008c1830aa215d2005c0cd0016020410681110aaa1ecc00881ab040e1234741956328e60544b1d81d683571ecc0088433042212b2008c011045d044610681490722002c137815d0222041c3e783f5023a0cd43b681cf0f6617ac85681ab148208642028fa88223020400580cd02220f42106c0810016033442f83ed041a12c42aa8931065e08be2aa82a11c8251cc117863d27990a8615084930f8e130c9e644b1841a0fb4040800b019a00443d98433095b42b434a81ab2456138c2738f330a790cbebb9832f086b2f5c3b88b46865f4a2c3b4832e885f2e8c5ab8f49164910b6026856887eb002c1f685dc87a31ecc3138d9509d624e43f890ad21ca10ac261853d2455075e108842d0f66189c1e88f8d1eca3cd4353947303ad0f469ef842f0986224c00e8eb0865b0d3c9d9845d0b2106be2758e07294506ae43f95cd0e6d044606680810c4e002c49c90e509860d5c9ef84eb0192550ca964011ae7608e46fd81af2e6a349400840818222002c066802501020e440a48133027a16941f6844b088e06ac08387cf10ee290451f8a4712c6237419685dd023a101c19b8ac91e0a408c83b8eff02d622fa196c7b3089614e41fa8431080a468c27f811c8103044400580cd004a02045ee83ed12a606ae25881aa84231ecc7ab83d08103002c06684ad0b1e0cb421a84b11086286c665808129b61acc10844b18f661cd485684c3097248ac568853c886b211c21a432d895a163c00587b302220334012853907ea10c420291a309620cb40d58843143a286c6c389791996536c25e84f289ff42e478244f39086286c665887721f512f63e7888921862aec5c041ab8a721ecc21883f50e6a42b4aea84b9245606ac078883f0a2e)))) (q (q (ReplayFast.packedGroup 6 0xdac25180df022a19047b740af80160064000811d066a057419d8339107200b408380fb02661d9c0e78143033602bc237824f054208dc08a80df0bae270c783838914660dac39588668543002c00c819b028603ec09980af10720e44083813d218a0f8a057c019067220e40318cc50d0e038405782a087c7002c19d83391072073c1c880fb0266050c0cd846f07c6175c7838a3315ee1a1492343e3801604f419a815d10720e442cf81330286066c06980df022a1904026897d2c1e0ed40af851d09a6138408284cf0bfa14fc4b48af686f30064211868701c2593a057c01908461a1c05785d48543368457542538cf219f42a58379013d06ae211868701c24722057c9c31e0e0e24519836b0e5e21b203ec2a1174100060008ba1005a0a82000c01b005a0004b3c40318cf215d4007c17d1e5e02ba000c00b0002189c016803100fa4f0c2cf8bcd14fa1ffc0078139009a25f4421851d09c628746d484cf000e02dc2ad8b7f0a2a03aa007c00b00322f34591884301be2874670924f24ae027a000c00b005a00c403e8bcf2786167c27e8bcd178e29f43ff800102721904026897d2c1e210c28e857d0af2138450e8da9099e001c05b83b70ab602bc5bf400180162ebc2d28bcd1646210cae18a1d143656cc6708cd11b0e24746a0800f0e2a1c5c000400f801600645e6800716fe2c8c5d78ce11a82169406f8e570cfa19e46c395b32c5a26c45b583390676003c2428c870d5e0dc41aa8111843248b204fc5150a96189c2cf808181021c12000c419000101f60169679006200b404f811100fa1d8c3be8bd715023b7c2fa8139167e094c3038b6c822300c404f86410b3e00b408893c3009a25f4b07851d0cca15e427084cf1b52210c2ad8705144e209c20d81e511ba58ca088c00b005a549204fc031005a027c088807d0ec62c945eb8a8116da037c62f411180fa1d8c59280df108628746708007249e2e0428a8e82813f006403e8763164a2ec442185a5143a338466881111a82474c1f1407d80165492018c1ab005b006c018802d00fa128404f81ce89430fc41e1c13f0efe03ea03ec00b003200c4099813d0b4a0e4408e80fb0286066c03e83c302ba0cd41378c5915ce265c6728f0723aa1c44111805509410f0e7cc81cf048b1dfc09f407d801600c409e83910266047407d8143005a01f41e18245039d0f0e2cf83c2848b002c0ae83910286066c1378cec80fb12b403e867d040500c600d800b00622ea45d58b4f174229c44218a1d1aca001c5bc84b1173a091406a44b1969e210c6b28a1b123a01c40058ba914e201f406ac60716c900c6016803107e2299c04fc7dd261a25bc3634031803200c4258809f01aa2f3c5d78b6b2b6658b424f8843143a286c6708cd11b0e332c60b8f2924de10643cf8c2681ab006404f84b1006201bc4218a1d143633846688c17123a474c66284d1177242ac5ba805501a9134600c8843143a33448e98d6509aa286a174c0191086286c48e8ccb03fa032a04fc2e9096200c4268809f14fa2f3c1998b6a878719043ee83c2813f00640378843143a286c6b28cd123a6135404f40d5a57a035226ac4d509e7181c5b344d5803256cc7948af689a3006440f84ac8963002c5e684330fba00b4320859f017e0f0e026897d0a3a139421c8f59099d02fe00583c280fb1f7425692e70ea900c60058b5d16be2d54530802d02721ffc4218a1d143602dc60b80310c56152c28a848d2a5601f40828b4920822d2a018c00b0032247460b8ccb0ffe298409c8b5d16be02dc5a8811703fa12f47cc8b4900621abc25880be897b1df459744b180322d245af87dd0e7e1ffc320859f0b3a4f147978727111a2ba494c8f8e89571ba43b984f501e2382425544ad8fba1d5465c84e504d603c4255c517107d124e421806f016e2872246c54b0a2a185a1f8d5c923b63c049ca402d803600b2038c77b171500b6005802d00e2066c0a1811d026604541c880df07e2317c0ae43f1a4a604fc07d8f9907a31dfc0e7407180160f441f8807114e22eac5d48b6506670ccc421407180160fc41e88071179a2c8c72a920c87ab15dc293837080e300b492983f107a21234038877b16350cce6b2860680e3006406f806f108628746708cd11b0e493c8e98cc500e2145441f83331cc61c841ea85ab158627a455586850bb512360058445a4a610ce3bd8b9887e300b45aa9253017d0dfe2a5837e87a300b42aa82e99f32299a122c7dd1f323a0c1f59473048a09ac33140bf8ef62d32016c00b005a02fc0a1811d026604541c8813d11c6057205fc00b005a0ba405f8a7117562c745d48b9d184a2d9205fc00b05d200b41e88a7d179a02fc5e743d187a201147fb43d180160064174802d07e201bc4218a1d143633446c38c17123a33148e9843301be0f4419a939b1a5a1c8481243d18032210c50e8cd1198a361c67096b907a110ce00c8b1f162e56cc24f80d581aa58b21f8c00b176e2dcc595810f19663aaa174c02d162a2d4408b8b49021e38ac42184d31436305c9e291550eb902fe5918baf16d6169408780be805b002c016819b028603ec08e8133022a0e4409e841b15fa037c22582e90f363e643ee8e83039e2214685851712ce33a492742e98032037c20d8fc9254628cc19c833b1e0e258c6ea8d4125661a1c237402d9f32022c00c82e91f32) (ReplayFast.packedGroup 6 0x7be005861f069e44249ab95e7002e3c8c22e82bb07f60a4c7508fbd034a123429e82b083a70f5c23285c4810b002c0f7808500b2000414c82ad0fde4c341eb85c50eaa1b4404c81d309ca0fcc29e8abc85431b3475f4299803602120f7c08500360d7a042c08503de0d641ed82a1010a05dc0008449053212c45bf800706da28fc25044b1800214c428883f486db0f6c1b681768943006429885110f36200444684252a9111263ba8084888b002ca8342a1810a1ffc1568085000218cc1ed87750542534c53e808502ee2ebc219c843052b00643598a1d143633446658f9122fa219c42586d905290a862db82a087b7002ca83808485430fdc27591f683af1acc7534085810a2f740228ff9010b02140eb8bc9001600645e694d302ee000429888431f4228743cd800705422dfa0ebc1d707b60ab2212c01108471ba47a143db8002021429883590a2205dc39f837f17660f6c1fac01107ad0f6e005801917b62e0c4238007037221dc61489871e7e0fd443041d786b202140eb83da8833409c1f1c84300de08a66b28ae683af0004288853107c6004478082290542075c79782a3a4fa1b0a114c0010a2214c40088f01045218cc2cf80810a9e005c13183271c8636947cc819905461424a3443e3800205dcae083e31f321f74813929908321abc2a8854f0cb6182c00b4421864e09ea20cc5310a2215dc8b8916487c708a4319859f1f32409c04086af0aa2153c32d80170f3624ea040c5310a2202021edc00b010a0d64000843304521f9c4218a1b182e3e641ecc00b196654da032c00b00322a345c39547066e101c0dc88771fc630a40b796b7014a11fc1788d0112b20c8c03080651dfe43b415f4389889a17221acc35f003205dc05f8b050f36031c53342a18fba1ba43b98013110a17fc1b8414d8a4e1e62042c14d010a2f3c5e48001061a2f245d786b31086006450d8ccb1f325822042c14d010a01145ee408590860a840a68177143a286c6b28cd1000e332c48e80850032474c7c88a8517063f24573847b0f361e9421f844f2bee004c5578ab304ca0d3c2b086b7075a005c445812d0ade0f6a042c001010a0c362db81d78c3e43943ee8d53261a25bca1a803b269a185a042c0071326361c66880010ef602145368f9903ad02167cc808500523614532402d83ae00b427941d78c0e2d8a042c01923a63e44665859f0c664b3c606873f0f4a3e6447788d11406248404286b309e5021600c888b14263f7caad8fe5010a1f6c2d680b10ad6075a17ec019123a332c2d686b31bb230140fe8a1310c10a860a6884300162f6c50d82a1088a2eda150c00b123a332c2d686b31bb24b5c3e6843f2a8e32cc1a782652a1a0eb426990a8843f18cc2cf92cf30720e24186414d801600640bb814d179a2f3c10f94d31f41087e005801917922f3453e873f0f36299c9298baf0b5a1acc2cf94d3043e0a842a4854320fe141210fcce3167a0b0410f832b06b2004c5bf42a180321acc2d68d150f523e4434189f7145a56d44ff808515ad05361df801902ee053458280be829b05dc05f835f0efa299c38e8a5d24a62ce42d689971662354c27280f1108629743ee879b143a35940038ae7166610fc0a68f5482ef2d543ba82fd05422d245af8b5500022d641ec93c50ef62d340bb85110a62167c31992cf07c6210a114c6330b3e144402682290a3a1304ad043e3801600645ae8a1d143633446658c3113de22345a586af0f9a0dc42ba817d1fdd05de000879b0fba1e4429286e90a2214c42cf8ce312760ca400b807b0aa205da1eccb5905422d7c5aa93c50ef62d3492993a516a10e261ec934d1e010bf625e8b5485432d543ba8b5516b21df47cc8b2e829b167c69540c78fba02be2cf9640805b006448e8ccb0b5a4b5c6ec81fd255a0bf44304001800200b4121800b003200b407d8143000205243ce8133023a02bc02c867d10ca28cc783896306be0ab41508115062621140ae813d1c961c840a640af80160064000802d0292079c156835f0266047407d8143015e28cc5168963049e0e241bf813d018e05321c4c00b0032258c78383910e7e05240a185a723aa0a8408a831302ba09bc14342a18cfa169c06f922d0e5a1762057c00b0a1e050a052c019287500b60009707000200b45aa800b00322f34052881f02810296421800b00320ab45e48bcd14fa287450d8d6519a2332c573917d25062bbc212884b175d00b600080ed0032000401680590782207c02ac00b014900b6000802d00aa0d7c1568775150a2f7420d80af06260ccc5b740af80321dd459380df1f421cac455405580160004052402d80021dd45ac4001800203ec0168055027e1d9408340558036002c00c802d000203ec083870f026604740a180af00aa1e9c210822306c625944af8963189e240451987310b9a21b202ac0af000200b407d800b0032041c3b381cf07221c3c099811d0286066c02a82a1049e0e2462f964f04a605721c4c00b0032169c2fa83910286037c2e78115248e08dc5198a2d02ba09bc72d8ccb253e1124682436b8f62199a150c00b003204740a18901145a257c12788670e560d8a02ac00b0032050c1c881070e1e066c09e82770b4a431448089b900aa2bda057c00b00320004016810701f604cc3b381cf0b3e1c3c08e8143015e1e9c210822323a628cc4f889630e62)) (q (ReplayFast.packedGroup 6 0x2342cc8a1b144e332c46e933b059a0ba20dec9ed2b8252e45c08a6916f62de4ad9884300e6162c2cc8a1d1436289c6b2868715ee0b3c1658d8719962374398922d037a1bbc23c477f96ae1a463b78b4c84a723747c341358ffe06a4129813507c6009a129c4ed00ca09e41124135ab82094c5ab85af004e2d2c28a85f5026a4a645a488430403111c50d820119964cec37f460797021dc459942538352094c42141358b3e1eac49d86270d224424af3813484a728746b28cd11b0e09b400395c507ba094c3038b608e5714542a586d30aee01b4293861d025a5aa409543e38f564d1c89941a9804e06a41c883e30286009c08e819b08960cdc223910b19c906a601391350616009c1f181a88de71dc43b78b3487c714c428880110f56579c3b9850a8353009c89a85cb0e361ffc0d48843143a286c5138cd112f2332c46e83e314c213b45a58b512b8257141b686dd088e48fc2a4808d057f0afc23e43e387c6184e25e86058ede12821f1ca1d1b0e0f740038b8100c22dea15cc0bd1e4e55320d4c531004e44d4288861f230a152c27b9027057206a479383e316ae16be3b88b2e87c70f8c11241a992fe06a440d42b98a62187c2a585112a9a0ae22d1c76f173515e633e867a86771744527811884db13440038b78849b338433e8dd5016d088e12680ee83931eac0e4861306ad07263d5883f1e4e0622043c55d0ac601ea013c01b010e1ffc0428391023a03ec0a1819b0002093c013844b03923e640e7877f027e18cc3ee8cb907d609ac13641c9872216bc0ae4087810a041c1c8811d01f6050c0cd808702ba0cd413780ef19ca1d24395852d1346163a043c001010a03ec0838765027e1d9c0a1824f023a0e440e786330c0a112c083870f0336021c111813d0b5a1acc19d81c9022a15e42c7865b1466113c228896312d2168c8dd8acb1f1518163ff81430336104401345af8336050c85f80ee8677112c1c881430cf24e4428682c30f620ad45198a2d0f9a1f5c3ec87950ad2332c4c7851f067617dc27f45798b3e088c1a7879b0af2026422f85af0eee17cc25b84c10a7a4b940c4817f305515e62cf879b2bce22144138329031d0e6640a87048393167c026960f039215e4b8f42238a2214c4110c011001e1b4c30240878c3e16dc88495e7010e00eca71801711ae15f463a4027866e001c2238987147e0e6495d852d19ca029468082f10442088c37940198032009a117c019045d0f1600c83c48d4b0064489400b80161a92328c0190ca116ce00c85b28cd3002c33440d1803203423c4c0191f21129e00584a685c7006417141cd803207322c0c00b0b01170600585c080e7002c0394037803200da21ec00b08790afe00c82be82df00640b741b9803206e2125c01904951df600c884a8eef002c65a475980165e6a398c01919750c1e00c83068e5f0064681472d803239b2392c01924dd1c7e00c92608e3b006476b46ff803234120fec01903f91bf600c8caa8deb002c9d146ef803259d202ec01900b91b7600c8f3e8db30064ad446d78016540a368c0191e511b260058cb28b8f00642e346a980324192353c00b27190bae00582ea8587002c16146a18016471234dc00b2a411a5600592f28d270064ad3468d80324a0a344c0192c5919ee00c8ee28cdf0064b27466580163ef2252c00b0949197600c94008cb3006472f465580165c12329c01915fd193600594f68c9300647f24277803209da323c0192e19190e00c9608811b0064046463f80323312112c00b044918f600591c287cb00641f24631801655a230cc00b2a8d184600594d48c170064574460980324a722fec019204917de00c8ad28bd7006488a45e7803237ba2f2c019250d177600c8c048bb7006471645d780322b3a2eac0192569173600c92a28b8b006494f45ab803245f22d1c01923a9166600c8fa08b230064878458f803230322c5c0192189162600c8aba8adf0064614456b8032329a2b4c0191249159600c89b08abf00647ef455980323d022abc0191e15154e00c89ee8a83002c54645398032222a296c0191119074600581d08a53006432a45078032194a1f0c01907c113fe00c888e89e7002c5b941438016050a276c00b16b913860058b2a89a3002c5d444cf80162f6a25ec00b17a912c60058be28943002c5cc444980162eda1f3c01907cd0f7e00c83de886f002c21b443b801610ea1f9c00b0f950f6e0058bcc87af0064432436d8032219a15dc00b16890a4e0058b8681531e9c37a4085810a03b400d80a919e507be28885310aed02a6005829303de2ebc5e68bcf0ffe02145e38b5514fa00042e5884300c3006466885051f92152400389931b0e286c5138d651996247446e8ae7128a3cfcb3a8ab311e626ac4e589cf12521ea403080a9059e1a240f58e3309d907be679800b000216dc1498bcf0ffe02145e38b55179a29f46688d87000e14147e48b7f0a9257b40f78b6b1826392c0ce84de81d7158c3d780ea85270214149876305750d6600c8a2e8577006c5f24293810a03b43b18292810f579c0434293852602145eb8cf3003202145ab8a810002172c668800723a63f249238b810f361e9433c82bb0a222adc008818b2bce1c9a15dc08516ae33440038b811f92361c3ff800105622ec485b96790e5607bc7258b6c8563210c14cc2fd14350a4e00580852a49) (q (ReplayFast.packedGroup 6 0x9c0258007147e5b3c313859f0e0a07cc4bf81872bde574c03d404b804e44d41498b8114d22de42d384bb0ee22d8411b8b328063009c018804b0286066c08e8391017a05540dc813d022a309406540bd8062012c0a1811d0896001c1c880bd022a044c0d580270442026451f83370336111c43b8ce50f9a086441087548357050c08e844b000e25b40cd81ab0c3e2bf409941ab8a2a4424246953102b902f602580270062047408981b70286112c0038a3f130e0cdc1c88139026a02f409e81330b4a06ac22392bb1fc6094c43b42218286112c00389870722167c11086790cce0bac22392bb0f9a0c5cbe34221855204cc1bf83910286088422c81148227012c0a1811d0896001c51f898708220cdc1c8819b0062044c11e86790a6204cc1758379088e029495d8fe315fa094ea2d8d01264108f60188f010096050c08e800712da0e44129811505460574995801702860474003896d004e165c686854f027a449c0ae87571b3e49f43aa826b076e13bc2b68f03047a31ea129c04b00623c040a1811d000e25b41c88027026a094c369801726560574151cc6d1d01044e78081430896001c51f898712da10441c8873f0ffe365409e941b02ba114c8208e8102261a4c2b782ed10c108862cf8143000e28fc4c383910c82111c7f1945b03fb1abc5fe404b804e00c4025815503fa15440c1822104a600441d58531058d0886013859f044214ec333897f018e0ca467142218022145c3d58743018d07f60dc81551e020a8c12982210a6214ec33381fd12fe0b74192801684a7145c2888db704a5088615180511e02088400b932b03320cec13197528443165c2a782210aea406c0be8f0300f50a8e780859f05ca0b4c15142e59a260b92151c33b05520a8c00b87ab0c590a8e9e0854f0a6a097c1b841b982aa02f40dc80970aa2060c151825300220eac163c53b0cad094e3768252854707c40c185510b3e19046c7859d0e0a0d5c4bf866723c6117c1638ce2837302f478081b903fa0b7400b82e5054614ec333897f064b0c9441286f9104d0b9686d851685473c0400b815504420a8c4bf8e1104f50b760aa809b0b2e153c129822105a73c0c33342c785ba0b4a129c517008209ac82642218aea15dc0be865683fb3c040aa86ed03fa005c131862d285e25fc8c0853b0d8507f62cb854f03fa188c33341fd8e0215d40be897e837302f419d86410b3e3c046cf897d009a13a428e801704c618b41938733058d055628a8d0d037218d40aa80110a761f743d5872682ab055430041b98352343428a854b06fe3fac00b818300220eac29d866729fa25fcb6841a98a2a14c430f94cb0bd1012e02580658f2e12c2025c031004e1c6c3ff804b14c213b45a580652b82111c0b785cb1086166450e8a27011a334446e95c5059a152455b416f888e2d442768a61169e56cc4218599144e0234129406589da2d2c2fa8135162a210c50d8a271996305c46e80651da606dcae09665088e11f417886fe80cb2d2c94c8b4908a61c7c94d86fe809700c439f87ff009606a422482930c3201940dc8fe310ee1b742b7816f2d6e0c6430541a9809600c401395c1035207f44218599143a286c6b2879b19a2361c0038ccb123a57141ee8b7b16ee2c6457387370dba113c10c8f9506c6133441c92ad11e507f6ae080270552210c50e8d87000e12b4c1441a983520f8c05ed01b0a2214c431b80bd0bda1cdcaa680f5281106a62cf82a90c821eac37480c719c618b419480170cce154453b41118da22bda025c0310ffe0dfc02580650f0e1282025c031004e106409a85150a960dfc7699109025a187c30e8843009613c450e8d87000e2c640888c78826b1454315921b237a1232025c26d19e500c601381a9026a00c40a1819b023a0e440838133009604f42d284bb019705741a787ab001e1cec92d828b002e478c75886670a2e0042025c03105ca0e42018c1350352009c0258bab09622a445af841b00622ee41a688430cf6166451386790d0e23743cd871b0ffe1cec39e925b1a2a1494293801705820b342a8807b087e507c1b8403199e614542a584b116be33440188504809704d40d4804b14c22d3c2768b5705ca2d4408b8843143a286c5138ce119a2332c48e88dd0e4a07f437780cb058210743338599059a10fc9e2800f018a0882172c1350f52009a025c135004e1eac007873b24b6005c0258a81097a210c33d8d650cf22b9c008843f018b3ac428b404b804e1eac09a873b24b6005c0db87a903520b94224869b1086162c50e8a1b144a33846658d7b0dde23b447989db11c2181401387ab0e76089427e84d104f2031402584e10caa18c486085450d150b9638d87ab0f5a496c17288428f5b1ffc5388b9d00c2210a172c7ab0e76005c2a8800f143a35946708cd1004a2b9c282843f0cf23ac428b82e4818b167c062406180c228723d4c7ab001e152c28a8575075619e4299853b0cce149c39382b506ae1f341b38403080a10fc0559723044904d609a879f89620e443cbcb5f0b1327b45c44135835204d408e810702660b2c22544798f3619e439542cb8286001c51f898708220cdc0cd837915fa111c43b80a508fe15bc3ec8478826b04d40d487ff037a13b426882930c32210c20381b9143a3f8c43b8d8712f216220ded5c1037a29845a78b5716962d4408b84471086) (ReplayFast.packedGroup 6 0x41c0cd81430076018409985a7026e12ec519815d1e0e023c03681870c56493c06f811480db496caf38017110a1e440a8806d0a6e5122047c7ab2266574c74184b928e6054429e92e480c3066c0a185b70c3e3a0c0ae8223011e070c0e7405b8cc214e2001c031004e1c6c3ff805b017a184c3bf8061108619ec50e867d02de000c5d5406186161ffc03082b1176101862e5871b0ffe000e4218a25014235ec00180610ede2e32050c41b143a286c5138cd11b0e332c46e87890a0a163c254847b0dde0284340892908122aaa05ec05b0062009c38d84fd226a033c05e8b5f09da2d5c5a78b510cfa1accad993a5110e18342278451037102f689a80bd096204662bc8baa817b44d406780bd0a8212f422484d10d664e942c585c100ca113c22884db0e9623dc0dd85fc817b44d40928579226a1c6c3d6405b8062009c02d80bd17ae2d7c2d184b10b3e44d45d5867d0b4e39643b88b2d02aa2d1a05ec1190efe02f40188195017a046402580310c0a1bcc3ff81fd042102f608c877f00b6187c2db9109004e17d40b98a81097a57d45b6833518be33940698219017a600a0b9c1190de6016c30f81190d9e026430280270bea106c33d85990cf21e6c98198031e4e59b4abc861a823300c40139135023206545ab4119804e44d42cf805b009600c408c84ed044a13442d385410c4e06dc0aa822909c213cc4218e59066a287450d867f1e9215943548ce11996105c38b8fdd0dde083208cc027226a167c02d8097009600c43ff8173047a046429081df049908f65a785a70cfa298438d8155162a210cae18a1d19c233442e9850d186e151c20e8d1482e7009c89a805b009600c411e811903be05cc04b824d825a117c1e941198c4e44d42cf86cf03e2048c382861b0cd204642849132847b189c89a859f02aa08a411e867d0b4e396452c84bb162d08f620d8b1d14e22d94077844d0e9231f47e34229869e4424096845f2a0251ca0aac6270d9e07c4091804d0e0a19a408ccfa72c56056a02dc05b17ae168c013877102322d1a02dc05b0efe016c0aa8229046f2e4c116c787167d08a60aa805b0de50856af383ea82ab016c0188027042a2a0425e819502aa0886afa82291085085602d804b006218143ff81fd042a08464218a1d144a35eca76812704210856013861f02aa1dbc5368b63089a106c04780ef0cf21d240554155838605520fec0270ffe04e419681fd092608463b78b8a83fb16dc15c81c38d3e1a8cb91405b80b62d5c2d78119004d016e3138027226a167c025803100b6065408c81df009e146c27384e3002e070c1128027226a05ce0b9867d0b4e39643b88b1282e729c40b941c3a13a42ca0cac4bd024b15e45d141198c4e167c3d581192bce24ec3c88827002e15f414b851a80b7189c0139135009600c40ca81c3150212f45d18b3f0cfa169c09b860f145a2db44c7834f024a343c00b845d056e016c1d6906709c60c4413383030d5e09ec294897f02ca028a0e1c027032a08940138031032a44d402581bd0b4e1dc452e84bb16620d3c0928d0f002e117418483ac837b1dc459b41958b3e25f427380170f5624ea06aca7101a905be5408ba3049a2ec2093cce10386493a032c843199a14e2025c031004e1ffc02580650286066c08e8391020e112c19b8007082225b44c38a3f059621dc2238ce502661f6423e92d7059244d4050813d12b2187c1918187050101960328195097a18140ca84ed02de101c19b84bd009600c4013913509a23d2409384e10d9e189c0f881230ee20aec04e804d08da056c7be81e2832b05bc01895c1032a2d5c3488447004e167c89a8b4f0cfa4b1cae58a390f9a23743d58fdb08f906564f6816e830f02643679109025a12720b7c031030e05ba093c449088e4e92025c031004e012c0a1819b023a0e44083844b066e001c2088987147e10dc16584471fc611ec43b813325ae3164672945b08fa0b2409e80d30432065418b8d0115561eac50a82e70d020a9c6a240cb8266050c83981148097012c0fe8612817b1a8c63d404b8062032c02581270961012e0188027226a032c06784fd009619e438d80bd16be2d5c5a58b51169e1accad993a5110e183422a84570373162c26d827c817b02f40658027226a06f2065c027009619e406584b116be06e45c440cb8c4e009c89a804b006207f427684bd0526134419b85a70c32101c065847f08fa3d240f2831709c21dc415d897d009a139c2718fa7002e16040d8842d04b608b4a5941fd809619e467b95c48373442c00a41ab84222d920c3c027226a01ca025c04b0efe012c309804b13da05ba0aac61f0b6e17a42639303230a13dc365838b02a905be5c0876f16ed055629e87ab2bce1e549f6912e8097009c38d87ff226a012c0aa8b5f09da2d2cae0816e82ab012c0139135006202f40de8127889218649d240bd8b1212c2025c027226a167c018862700962d7c2768b4b169e570433e8447261207f438e404b804e189c89a8031009602f4089c215096102f6013913500e627b4089407385262de433e80728097009c89a803100962f5c2588b89024e2eacae0800705c625b43a2877128d62d1c11b8b748097009c3138031009602f4089c337226a167c25e861909a2101c2d380cb2d6e11fc18b81e50e0a1eacaf3827a819726244c2856919961d0443b40bd8062))))) (q (q (q (ReplayFast.packedGroup 6 0x1da400585b5010a06ac031c34f08c201647508e83031231147b28eb10fea19940d2853d0195002e001800b0286066c08e824f0292041c1c882430f9e018c0ae826f066a12ec62f80ef0e9e14b40558ce50b9e091c2258c7d0cf2086409981150cc6076a031c00b0722000c0a481070f9e050c3b08243049e04740cd81d1040a04cc165844b069e044409e876b0eda1afc09f8231146628d45168a391e0e258c5048ccb11ba1b6452a852d0efa088421f88f30d4e24a44d980e10a7e018c3428dd5022a07ac02683b50c82120c0b1831703e65bb415240e18b1a03843d1831f1019038649a8aaf21060384be7423180160e44083811d02660b2c225800302921f3c0a1824f2bc6090c0cd836d0b561a34081879b1012201c110873b2bd62914523851f11ba4aec57784dd0d7615ca110c6d914aa1df45594111869e04cc00181490f9e050c08e8111146628b44b18ccb0a7214b4357843f0ed61afc09f93b30c4e0454114922d035a08642c98017056e51c430a84e32be204aa088c1330286047428281370cf2152c28a81110a4e15da102c00b0373000c0a4810704861dac35f85a9027d002e001848f0442002c10682050ed206e2110c00b041a08140fec003150a3b7c0fe41b995020882005c0030016123a088c54b03720d841b8935b04623fca005c00300160844126823d1086093412b8a1d1436359466885ab0ed22a045d18bb10d1a044212bc00317a22a145d294bb1766106c2c588432b6619ec2cc8a1d1436289c6b286871b0e332c46e8af70dba1bbc129c731059e23cc9169320849b000c1dc423d847a03d44218279047a0844000871b143a33446c380070b561da45408ba31702106c34685e7065a10bc4758b25067224dc113922c847b210c0018211174a2a14000871b143a33446c385e7026e14142c781130d0a2c9c26f922c8447144441f4211842203d4001821594962f42108c085000616a4b22420d80060282102c00317d907f600195f715cd077e4a683e483b70624aa640098cfa169c39f805b0a721e843d18a41147e23bc46885691326073449085910a0e3ddc24881b700121c620e1c5330f6a149439d873c837714cc0dd41bfad7a00420ddc7b5086106e628a854b0cce1b1437141b1866e104433741ab800606564f68b82830f2ecc59381d716dd05fe557810a82e7236c27586cf220505be42297a50d8d056e0fc825682ab2b646ca84eb0c5e36e43fc86df1d59049e665852c822714542a5952a805700a401588cd14c901d62d38074820716ac346863f155d03d63c1912881e327b45c0401180221b4c00b40cb8b0e01ea050c4bd00c31da426740318cfa0f5c516898f0a5100be3d595e7104d000e00d8002805b33cc013ccd1258e01b2001c031005a000c258839102322d7a001c061005a00bc018800302860474099813d04de4aba001c061005a00bc001873f00621ffc05e8027014102f622486c92749009e09c873f004e1c6c3ff8493019e2d3c5ce8a7116ca035419a86b301de265c22689630aa60814823922e814302840a1811d022a04cc09e8e2702b90286421829900ef033c09e844916a22c7c5ce80758cfa3962039cf01283501be6cf8bf5076a3ce47e0406d84da2d3a016c02700060cec030802700060aa480d802f0e7e00c43ff840d2e461a8c15c804500de00b40a1811d022a04f4612815c805b01bc4218a1b1aca332c60b81bf005a0f62030c02700063e6419d404b85523e94a53402f804e000c02580610d9e01b403980751b5e077c1ab802f0a420284037815d04de01dc0a140a1804e000c018804b00c201b403a807303be1b3c6d78357005e148404780970ffe210c50e8a1b144a35946658d7b29da02f405087cd0eae328c63c40bd8962049c5d540a18a5a1b2409380d4805f117c0174077872204540998335160d01d601380030096018403686cf011e01cc3d587dd190a1d5c4b7835702fe2a749a6982b020601dc264873480e7009c00180310096018403686cf011e044c05e8073108602c450e8a1b1b5e077c6c38ccb014201d43cd85c709da1344270833720c502863ab87cd0d2604b476240759086286c60b80b103be091ca358075253202842904075953a04b413580f1074e3a74081807700ea132474740bd823a032c22540b18226210c50d8ccb182e02c43e68693072a14b2058c7571b3e091c8139299071a177a050c6950355023e2cf862709d6236ca16406d8d9e025c1f8862b03e2048c363861b2f4a01fc029820b02b61d5c2b381b107321c1a030cd0d1e02005c62890db1b2a32147f58e11004e01843df84c920b5018631480268097343415485b70c3e439402580970d9e4424385861700a206649a6864b0675012e68680171fd60cea023ccf70a19000e01880270096000c0a1811d0722041c12787ab00c204f435985ad008e04cc33e95e3026e1f345168791131e147c28340478336050c08e8391027a16b425d815d0d661eac12783cd226a04fc26c806d008e045470a858b0126271c4b4844f1b0e264c52091bb1bb239442fb404788be02641a78143049e18dc0f8812128b203d435081db008e21043e6807b0586161c33c83ef0a7901b609e9135027e13642d686b30f56496c1e682152bce005c9c888850f2215840c4851f0a6e15fc05883691c2a024c3ec89c7132617da030c7ab24b6) (ReplayFast.packedGroup 6 0x117c96b854f0b2606b2031c00b06a6000c18980010eee12d41fe840323c610f45108a290be63bf414f402d801a000c0a4811d028603ec2878a3911ba1e7422380632665008e441800d023a066c0a1800b0e7e008c0ae826f01de2b9c12389631cb6378c082802d0e361d5c1c487cd024e2612016c00b0006054c0004023801a000c0a4800b00ea008c0e78785005a04fc225834f035d01d6005800306be542415640338f4206746b5402d800600340a4811d0286001c8da4023801a04740a1800b1b3e401c06287cd087e112c019852c801b00341e08b5f00062d642768a61001605dc3c08b4d05522d3c0118b51022e210c50e8a1b0bca334466585e700571b641744023801a002c00183c116b21e045a68783165e2d7c27695091b2a4f143e68df0801b002c0018085001a133c3c187810576128401183310961008e0068003099e1e0c15d802b09a200b422488431436247460b8ccb0d36008c27980750d11008e0058065004501d695e800b0e7e1df436c8a5324f223da037c34f00dd01b63f78d9e80cb0d3c6cf826517ea3ce42698e6e805b003400184cf00161e0c3c082bb02e61282015c00d010a000c267800b0552009e3c084a08047002c00182930c9a3d7443b400d8006008c016800d005601943c1878100da33cc02c841b001633440138137166e074c5c5406d88362eac5dc8b7510860d3434483350b3228741bc8d870802392a032c0cb0df500ae0158cf280c7201495d402b801a00b40328cd10046361c01585ab1086286c6b284d501a90036016806d00c600343c08b9b171615e402c400d80c6008c0428843001613ac3ad8a1d19a2163c3cd8a9d0dc25224006406380da008c031806d0016008c6ca84eb0f9a1d6c123878300ea05cc5984075866a113432c406d805a008c0018ba516de01b419a8bdd241a124c02c402d8046106c005808500060aa4055802d0bc21e0420694cb16c61ce419a821922ca19e402e402d80ea00b4042800b0552106c0018bdd014a1662055c075005a02c203bc24703b61d6c54b903d272101d6042800b0552008c03680638f022d8c5368332805b021403180ab00ea00b4042800b05520b6a03ac063005a021400180ab17b9018e016800b010a0aa40118003070206ac2f0878108d22d8c5bb8057000e11040cc805112da23a4a15402d810a002c15480230e361cfc001802d00c6178413c806d0f022d8c5368335089a03bc5738ce503f2258c1438985071101b6441802303f9018e04281a9001500b644184190047002c011806300da00b41a7811900df11843f780c080db000c011806d00c6032c20d8783005a01bc421825514ba0a52037c00b1b3e01bc3e692dd00ed00b60118063083600b2031c0230016106c0428075069e018c2cc879b1d063a840c482bd25ca3ec41b386650a7901d603a806d016333cc042800b0552106c0038359171202963cd85bc80eb021400582a900da008c20d80750f022e34536843280eb01b4011800b0e7e000c1588bb280db02140058003014a01d43c1806d018a17841d18b4680db106c011806d005901d6052806d00460214005800311061e0c05880c50bc22cdc2dd8075162503166cf8bf51e72401a052c06d0046000c065406d810a002c00182a9014a01b42f08781200e119c5cd40a5810a002c154800300da17843c08d9f17ea401c3e6843f1e723f1c0198b7680db021400582a9000617846cf8bf5200e3ce40ca402380060164011806d21fa2d1a036c11101c2008c4218d65143601943c1806d167229741a686d10bca2bda011c023069e03840058d9f04ca2fd479c83ad096a19ec201867918ce3d4c3c783b680db038408880650f06008c20d800b166e367c5fa8f390cf6166433c879b0189019620d8003150a2e945d98843069a19ec2cc8a1d1436289c6b286871b0e332c36888dd15ce029409640238222038402c800b00061e7c0d587830f0204946cf87cd00460c4c4f68b76804701b40d58023108617944f6834d00ca359453486bb15ed01b60368a3f2ccd0316211842503060312096caf7089e094a088c0e10836002c0428003055217846cf8bf50b0a1a5c3cd859881c3016428a80e102221e0c74180b1816204945a340b1801602148b480b0824b000cc0941118a2a3a0c0d540e18a2a021400580030552178451b8397200d0276422832e8017000c00580590b6a027407081430336093c0a4810702ba0cd40888133026e19f41718379146628e432e805d0e2e396c46e80d901be16cc496876d0e8a22fc0b895531bc904460dc80e1841a084407040ab8b6e1b3424d409d801602ac04e813d020e000c0a481430b6a01643b586bf027e049409981370cfa0444519844b1e0e11841a78dd50d4e030408a8d97076a04840f88f78824b02ac0dc40c189f20302088c00b00b202ac0a1867d013a04f42da8003026e28cc7838dd5147223745168caf12d216b40838149049e066c1c2833703620bbc13882e301b21c5438b85b31596230c35a8909224903c634086831556059c0ef409d8156041c00181490286002c2da805901e20004099813714663c1c4b186cd00b2050c33e85a70d7e027451e811481e3002c3668d11025a16dcb6b85e28157000c05080ab01c3002c2da8059024a000c00580590b6a1da4065c579174902ae00180a1001616d4042806301e2)) (q (ReplayFast.packedGroup 6 0xaea021c043008e123a041c98b0001011e0218083008e2a045c08bd115aa210a023c0010086020c024808d08163f2c02383bc811b1da45c140438002012406087ff01060124046902700862e045b6840b067a02945d192c7045e28b2052d1351726000412c822c811b020c02480431702102c0468ba3008f19f4023408d8002262c025d13500d9010e00087ff0106012438d8259011a181c421844708162874513804319a223749638c311a7229c4025408d800201243d58d8124a1020e052848f014a020c2528001014a020c024876917062dbc205833d2c8a1dc45a08adb164e210c01b82008107029402480c515022e04ad78bd12c6202145d880cb1746210c2d28a1d143602342ee82e919a2332c041865e819700043568602818b029402480010ee21da44c58b40814b000402480a501832f5c3b88259168d0296052804901621f3467a8692816300043d587732dee20fcbed8516814b02940588a81170256bc5d1840b010a2ec442195b3247e287450d8a27008625e466588dd0a320afa058c00124a20124017c0010b3e1eac0dd9133079619dc39b84b900f608ccb6285170daa125c00b939d005d02ae12c8000814b000402486ad04b201b2042c51500c501de8c68000804b009453840758a4e5bda037c0e902bd01b6379823680cb299456a8b6e80c7390400040498092003202ec0010a2214c40f785270a4a3eb49c9404980923a4202bc345118101260248bc70ed2210caa48a7d16fe2874513804319a22374a878c3100970b342a48d1480931d8c5408b812b5e102c421923f0b32286c51380430152332c46e85d708f9010e223808c806f210c60c91268067008c5b3402d800218cc3de402388a60cf46658c171f9a1c7c2b785c515e50056089801506d6027a00ac5150c4e4424215848d2bce139c27195550255003625e876307b5002e000823504564e444164007a4020002001c35b0003000c00681490286093c08e819b00460e4402c802d02ba0cd400383cd002a04cc2d392c70cfa0de45198a2d1472197402e8e5b131e237406f80d9001604f495e8001039e0c8424181eb125224b46328645006d0006006814300460e4402c80150266093c08e802d02ba0cd400582e3027a4b1c5198f070cfa09e4000848b1c2d0006006811d005a057419a8143049e008c1c88059002a04cc33e805d00160b8c0ff92c71466396c09e92bd0cba036406f8a3911ba0de4000871b0336230c460892b126607ac6f282268017003400a8133023a000c016815d0286008c1c880590cfa197406f811501a6093c9638a3911ba001c000814900161b340aa862b239e05bc0e7818100a60c84a618162802b002c000800d00060524154813f10620034000800b0552001c08e802d02ba0cd40a1824f06ca10343cd94cb0b9a39c48b0400780021c6c006802d02ba002c011839100b2000c0a4811d02861cfc2258007088225b44c3913b006604cc33e80151a8a0b14907403380160004006844b023a050c003898700060524016815d088244ec0e7896d055200cc09e8f091bf23cac03b81148067000400582a9001a008c1c88469005a344430f83f700ae439400b819900a2192c9a64001801a0474016815d066a002c011839100b2000c0a48143049e000407d879d0ef2143c2e681cf146628e406989631cb62374725821d0086112c024813d0b5a15a43f781d30dae1c4444f8033114e10fc9df847d1bc6158418d86f080930034021844b0006052407d8779039e000401680230722002c2db8d110542187c36683f70b7e505430a81230ea6066417f4043801a050c016815d023a000c0a480fb0a1e28cc4b18e4b0ef2073c3ce8001066a008c1c88059001651d415687210fca03443278568805b0034011839100b2000c0a48143049e04740cd800b005a010c2258337000e261c0248271027a16b40258133258e19f41bc89c1145a06c400a8115195e263c06c8c7705de073c190821b090607ac49488f311821ac429185068097002c036804a808701bc00540338dd61b9c2f9402d801a000c005802303660e42011c003001a05240a1824f023a002c4418023005a00cc03181cf040e0c843c2804b027e04cc0328a3f148e334446e858f026e4aec241879b087e07942118551008501960068143049e008c44180030066002c0168063009604cc0a481cf0f0a0c84103813d023a066c36e877d0db22acc0818a33145a28e4783898f11ba4aec241843f03ca0194359867d1baa06342c84065801a04fc1a7800b00ea14e43578043869e01947bb818303c63ac420180430a2e1e3c25c8a1080eb1f340324033805a1c6c0068023027a220c0018149023a066c0a1800b0e7e05741378c5f15ce258c72d85c9257a261c4c28cd11996163c28285ab0efa1b640194065a6b613e47f686670a2e0042031c00b001a04f40018149023a066c0a18d9f0f9a018c22580750266169403289c712d233445208103044101d6006800b1b3e1f34031844b069e09945fa8f39075a041409e84750bf1018e006811d0286001c3a8402d801a008c09e8003029204740cd814300161cfc07d82ad03ce143c1af8a33145a258c66586dd0efa1b6447b8cbf005a112c031815d01de056c7254063801a000c0a4811d028603ec2878a2d19960004319813d11060744005873f062607ec031843f0516) (q (ReplayFast.packedGroup 6 0x4ea0b3c00100c6059c28b826b21621e2c3ab416780020d1c03180850956145c7bb965700424f342a895710e99049609283d6826f036400c802302c617840008bef0472466425f80f9026d058e00080d90032008c0adc79b02b504deb7b813682b7351c2f0411d800214542a585fb29160474b7b861d0a4e0b5a0a9c5a505d104760008515291618ac2154075800214542a585fb00ea15da06dc79b0b72036c0004109830e2f7206cc019014a00fa066cb8b0f0e2cda062cb470f0e2e6a057c79b018902960938fd70ba1006601180190559026e1ba8000812329c4066401980320244011809b14cd015e34186811556015c078409b80361ffc01f8f99008a409c684803f0e7e332c60b92d7015e2dea00cc02314ce036401f801b0ffe02447cc80451fd6409c6868017036e210c50e8a1b19a2332c60b80a50ade169c33e92c726be026ca8786950e46006206cc03f00460c3453340cf800216dc3ee861f07ee461c8848f2f0ce213c4aaa80d6815f01845b340a5807e1cfc5d58b7900c22d92048c023055a008c533803f0fba01640118f99008a11b401e88431436332c2af86af0db501963ee86da807b1f7428a8755190a3fac4b79435061e4d342b8861703c61bdc2ba403380021f7428880331e5e1ec407c855d0be22a0c9ae84951df21d72019c00100661f743c887930ee64604b7b803d0eba0244131955d1df1018619e84530e3e17143054033800214543ee8fd1190a1892011c03f0066008c015c00100b21fbc1e58fa30eae1d5477c84e909ca20ba011c03f00660aa4011802b019e210c50e8a1b19a2332c06c83d70f361cd4251809a8057000401f803309d636543ad87f31eee00ac030869d19464d4cae481e080c300046ca8f7709d62fbc8f884b92a4d00ae01f803300460aa4057812d00c21e0c0524023800200fc01983cb055202bc1bf8037204e008c421869d143a286c5138ce119a2332c60b88dd004a0194084879b2146062c618802a8213000401987350e6e130c25c823300f6145cb62856d031660ac01581051bfd019634a9662805700fc01982a9015e2e240158b828047000401f8033006e409c1bf82a9015e351c1f4879b2146062c4218599143a286c34a8ce119a2332c60b80252e1208242b7802b136e008c28c84152de100de00080630a2e09ac11987571f5642c2019c03300b202bc01b8843143a3344323867d2e0d00de019803f015e00dc1af4033815e054c0328843143a286c6688ccb0c8e03640578843021200cc1af4109908628746688c31023900ce05792150f3601940ad81d1007e287450d8cd1182e191c33c810900660822084c0010c8201341dd810902c21e4c0f88f7680cb054c01f815b015e13ac0b180651085058e01f815b015e02741af4153800202bc0b1816702a60dbc1af415382b6409c05788431436332c60b848904124e9453a815282cf00fc27586210b6e486a0b1c001007e14440a28cd680572de45bd94b90bca00aa0adc03f015e04b41af41558a22018a096c001075e0e7a01bc0010fde1d544b784e50c4900ce0968033079200dc59140cd975603345bc412d80661dd409641539436247456a815280cb0d7450d8c1719962874668803f02aa43a4032415596f248549af415396322d840eb8b7a825b2c9c01b8b6e823b02bcb038b828223000428b822b21cd03ce0e38bdc819b2b545d240af803604b43cd803f019a210c50d8c17015e166434a902724a642fcbeb40cd800204b401f811d0d3a0444057859f07e219043cd90270f5603cc06080cd07ad03ce0008f2f01e607cc3d5879b08da00fc2ce853b0aa2153c386881d062a08fc09bd2050b3104b601f811d018d049ea9480008137210c50e8ce119a2174cae7840b16f1025e04d80970b05033651683bf19964b5c066411d800204743cd8111015e409c3ff803f0e7e494c0228f2f1f5e33d442185990d26286c34a8c172fae0bec3058559095e2e72092c67d2d61040e000859f0c820eec026897d291e0a24272810301d2435208ec59f007e046667183290fba3f5c3c94111807e0444089411780024e44408807a8227044c06387dd0b3e18cc96787af1972344c29e93fc822700043198511230e3cbc063411181ea00fa081cf0105e6005a040c0010b3e18cc96796f712c214442988081230e00b42a8800b01fe097c780821706520b6413d40f58002167c31992cf2dee1f744b7802d01224e44bae93af19c502be2cf803f014212cc05740d98cfa2eac5bc97fd173902be01f8843143a334405740d598622e22057c04301421f7425680c107ae1e6c05740c18cfa022a050c5b10001010e000859f0c664b3c1a38cb900e609ac01681890122125c9c88f2f2eba338a01fc0c10142010c02c80c101b2035407a8beb0cfa33dc000803f07ad01865c18061174903d602180d900b2029407a80c1081d03be6708025016e2e92070c1bd1745037e07a821481b30304b22800101aa1314319906f1a7617cc7738ed881ab030407640d1800218dc07b90692b6e17cc30884990995032e6a3800080d3000426280f70c7645342f981891db201a41a540c58b4e3172060c01b0085029659b8b3300c319f48804049a7560002021c043097a0124030408d80020d1c2cf913307961cdc41384b904660cac181812b071d012600080430092096411240478ee2) (ReplayFast.packedGroup 6 0x334404a879b07ae0db433c840501ce428a04ac7350e6e130c0c081a90cce039c03d40258416000c00c8195000a012404a82ad0c82013442181b1143a286c28b8cd1199608ac1eb8679004a1dd40a086430d5e0f52012c003041600640ca800500920ab4026805903a208bc04a86410182210c50e8cd10362145c11583d70cf205840f283c70d0e0db46708025144e237450d8ccb07922f749d48bb3083a120429682f102a508ae0ca879b045610940c1971107d9025604a820b8006082c076422f800600640ca822f0462028c7dc85e0846308bc001820bac8a082c06f422f800607da116c5b703b508ae3cd8422812b00a40018019032a0124189809484470654111406980d21782113d2e501d1000e00d800280034f34000401f803e0002112c82b000108861828000843b0d44000421b8f82000210cc6390001085e1428000842b19b400042118d560002072c0e50001035e06b8000841f1894000420d8dca0002105c3e9000108263de8000840f417c000403980720002102c961000108061e5800083ff269400041fd9faa00020fdc9cd000107e623b800083df466400041eda1620002074c0e9000107aeb7b800083cf461c00041e3aca600020abc1570001077e0f68000823f047c00041db99fa00020ebc2d50001071eabf800083833ebc00041bdad2200020ddd5b7000106e6a8280008367083c00041b1a91e00020d7c8c5000106b6a1b8000835739a400041a9a5c200020d2d2e30001068e7e88000834335bc000419f97de000207cc0f9000103de07b8000833b0d1c000419986fa00020cac349000106362148000830f0dcc0004181847600020bbc233000105d611a8000824708e4000406f84560002023c3af000100a61d88000800b0eec0004003800200641a480290146000c2588163000a01bc0b880bd07e2014cb298122800b000400184bd00320d2401480a3008d000e0008019069200a40518003018a00040018019069200a405180530ffe04e4036812700de05c4b2981231086287450d8ce11996009400280b7028d048e000834901463434315827f0d8e51cc09191f701d21fa470881a112fe18a20b8c00100de54a41a480f720364b841bb406f80020d241d8866d26a61efc0378674827700041a481c081c304ec00040a3aafa0002001c001005200641f4859f014610d400080190052167c051817100d20fa438d87ff0005028e00083e90fba02d2001c13901c2000c4214073800201cc1f48349079609cc05a95d31ec255fcaf3807b02ea028a05ac0010f56496c1e597288007000c33e85a700320f3450e8d6519c233444c980b4828f2d946a88b9c816b25ac9af92c705a2179c68a81470a8e150c2ec8609016a410a0b8c0190052049c002c667000901ce00095d30cd900a601480bf005201cc53340c1800214c428895b680e700a40b180732786030403a816f99ee0f5a039c0292786000407b802900e600641a4816f27224ebc063416f800203dc1a4881125c254144c0952c80e700a40394117800255d483482e10852045a0b1c001003204ee00780050a66199c97082b502ad00160008349000901d63cd80c6800b003c09d800480e7000400c93c300e601be22f9464805300a41ed8075000200641a48961005212c400883bb009a11dc320859f1f5e25f4b00851d00f6125405e84390ab64b9408f806e805300440b1800100320d244b087ff027201c42d3867d1086395c50e8029016d058e00880010b3e1904026851d0946040c00c834912c201f433e8ccf22cd0046008801880e301c45d0401180020d24b48800f0276199c002c517000a0044292819e82b7152c1e7413b8002003c09d414b800208ac1aa413b857a4d3c97087af0f6d04de000957520d21bd40a5412b8b6e140a081c0011f5e3cbc0814125a44a0002091c123237a5ce2089c001068e509429593fd07490346357859c812f00041a380f720d255d431b83831552184417086f50416506403d80d10a2207cc2cf83a50e0a025c79840db80020d4431987bd230e097411580ff06520a7206cc00106a20d1c30f9109230e002c1bd843b06520a7412e8261084d02462a785fe804f00042d08d0e804716543f088268033006401184a1004e1e04267403f8f0e0aea011c03f012200ac011409180320154013c01b0047006401184cf0122009a06ac001075e0994462916928a20144182812a812300642588293007e035404884f30c7a0cf405e84eb1b2a1d6c3e682470cb1024600080910032008c267898b0f060aea06ac019007e024401184cf09620a4c06a84f30c7a33d400082a909a2469443b856f0f9a0f2c1bf8fa3089201ec421849f0316287450d8a27021602244bc8c1711ba35a44a18e811bf22c3c0c840d5807e00dc048c019004611142674023807e029400c83db004601d63bd84a080bb1abc02e4023803212c430c803f00464e94929844880c303d40894023803212c43ff8293007e1cfc4218a1b1996305c256806109e500660018019007e008c02c81371086287466880db0249008e0008023003204dc06c8843143a334403a80910cfa056c1eb4075807e008c00c813701b2210c50d8ccb143a33440e8816307ae0db406a8679080a000403a81670d26157c3e686af02761e441db85772146068c1a5851682770004292976129fa1c24381907d2d5a)))) (q (q (ReplayFast.packedGroup 6 0x7a438e403f8006003c006830102ba0e4422584470816167c07f82c10652209c3e682eb0d26196451f825112f21aa402b403b808e0362011c003089600641c881070a2214c401181a30059008e0018023027a172c07d813f00ba0034007844708163f8c9899309148228fc2a487a7156e25a44bc81931ba620e41f040238a62187c075401981ee07fc1028637037650640f585ef1526081a008c765027d003e001819a801b050c001c00f0006133c02a87830f020aec03884a08007006c001800f001a12c401180110032210c50d8ccb028213cc36480bd0aa614b435787cd011d0066007800d00320aa40e4803f09410046001800d0046003c25884e1003206542fd8449007613cc36481a5002100ee00680190bf2018a011c00f0962003400c80bf07b602543bd84a100464e9406484488047003c00680bf07b61dec25080a109e60254258800309c202041bf844900231a6c421810f1436332c60b891d0a5a03bc1c9400f801e00444218a1d19c23344011867d015e0f5a011c00d00f2003a008c023002200ec0fa402380321fac011803b018a01143ff80a6808b004401d80cc8047003c01d80228023003c01d800d000600640ca82a90bc2406c03481a903320784079800c801f00ec1af801b00760efc148835f001e029c045400f80760d7c533800d0006013c00c8011001d00ee00c81950076067c41f8499009100ee01d8045055a00340e980188077003400180190076020c09180cb033e210c3cd84a30ab6287450d81a9037233846688ccb01a60f5c33c806d01fa01f463c8499009604ac9278147249501f601d8071833e12e4024c01902460034065819f0ab606e40ca80490e8607f2036c01902460034065819f0ab606e400182a900a2086a01dc045055a003409683c900760f1c4218a1d143633846688ccb106a01b49af867d22ce1ca40fb80e680db286c6658a1d19a2003409680190272065428b85530d5e0f5433c85330cce0f5c0d48151056a05d43cd954127d100ee0068045055a04b400c8003032a38ec01d88431436332c48e81090eea063a022c0ab02c6003403687ff008a3e6403e9253014e01c203ec7ff1086286c66580a7028d01de19f958e80db003c0368019032a38ec3ff800d0e7e03cc02288431436332c17e93d301cd01b607a800c80970654b5e81a11ace15d2006c00d097a1da403684ce801b01dc006801b01bd003603b8059001a048c036804b00fa0ef203bc00d00ee12f43b48771099e02ac15d4077801a012c03680df077a048c03b807d8b4e19f400c8fbf193206e203bc06d01be003400c808302de076a036c00d00ee01b4011c003003208043d595d31ec2496c39b832b035201ec0bb802302f200e400b81a108be078203bc0ab001901a607c897f00ed012e0068003003206540f7818d01f20864041804b01bd0036076801b001a01a403e850101da3a44053c003108628946bd94ed143a3344670801901c219f405b9167258e4d7c06e85470e52029a013c027002d01a6076801b2cf24f0c0768019032a06f409280691d424e442cf8633005a0af407293e90352063461784c10fc213ec289418f81ce2f3a034c0ed278659e400c81bd008e01a2092c019037a16dc3358e3f0c4216dc00c8195031e06ac0d4807b034e3f0cb5e81a1096e11cc0ee8124835718842db84c10b3617bc1fc8db082a71fbc0ca8152811f023c6428c790246129a077c7cd048e37a2031c19500c6145c0bb826b03c6381c63d80ef0eae063479c83fc834b000c00c81950392406c09381e1035201ec07c81988283020c3ee84b322660ecc3aa40798006006401d8181030e07840d580790a2e070c33381a900f605f40a041878e86145c0ed418180c6145c13581c6825700640018195294638ec095874303c206aa0b7c1950a2e071c15e827304b605bc0d493e882df1ed43db4151835206540a841618ac614bc2bb415183420fec0be967a8257000c00c81950cd6000441f87b528e606a40d581c7073a3d92056c5b70c3e079c095407980f206040d24001810a3a0ca3981510042000405692e482a713e405940dd8b4e037204ac43f035a1b2200ec059032a02543f790850eb23fb40fd8465003905060ca81be82730654037825f279503ce00c81951c76000c84282bd04d6203c2438663030e0ffa06bc047043a3a0a01dc2230031002e206861f21ca079c06b800b04be25bc6db91b1053e00ec9c8881710321c0a008c7dd07d64e44319802d05121f22007c0190022003a077c183278250bcaff84e5030903ae04f81d4801f065428880eb001e06a40ab89810449028e106820900f60ad416f4069a722036a012c6b908b613fa001c019032a000c01284cf00aa1e0c05182ba804b000c09c8019032a08bc012806901e605040518843143a334407783d70f0637f20a0c0f300d2009400183c70cfa05ba079c069004a08bc0018139003206543cd80f301461cd439b88430bc2095425184c3097206040bb8a1d035203a403d80ef03e605e43c181b519262cda079c79b028201a4012820b0e7e08bc001801906be0ab40e9884301e65e743ba8a1b1996039a0a0c20b000600640a08083042a1cd426185e0828300a41af8275055901a60018019032a0814034835e81cf2ebc3598642812b06543f78885210900960018019004a0d7c2f08843143a) (ReplayFast.packedGroup 6 0x40c320859f00b20e4407080c708963cbc0689312805b04d4000402380021f7428a854b0c3a1d7c77a8da30aea0dac3c9402183d620fa00bd2530001002e000814f0006002c0008127015a04f400b85ad055201a41c886b3004205746a88a411cb625a40358115283205c40209051089500860058001024e4e44056901b00f601a41548fa50be212fc81d826b092e1eac33940178002002c008c0e10149002e00d8003002204541c8802d0016057413780232a6a04f2005c003005a002c1c88011000200bc00b813d0066008401c8f4b020a04c423a80990f9a13d47044039800209ac21f845f0126134ca2940338202002a017c043000100b6070800a804f000c13785110722009c0c2804a804f003428884050352196c357816106e1008e116800b8006003400783910022045407d85cb0896102c223800b02ba0c04011813d1bf225b472d8cd112f22904618967d1a723d3496b87a503262ada011c003001a0574223840b000216dc30f87e70ad633444bc8c311a720f7c3cd87dd0cf20a9c02f400b8006003400783910896111c205800b039e004408a80fb00021cfc3ff8043027e005c09e815505fa204c3598093145a2614086930909ae59f43408c34802f000402180ce8017000c2258391002204540008015088e0574005813d1bf2396c52092d700c200ca005c0010022087c30f90e500a207ac00540159f320002008c01b0022030400087dd00590046001800d001e18dc060839101f6112c2058447002205741808015027a1acc71a8d5126124c4c3888713147e1e9c4bc80f0802b003422385b70422450c2b54011803200040148217012d000600d8003020e0e440088017004600540998001027a000c05581cf0d1e003400780ab0d6619f42d3871b0ffe167cae98201016a01ec3e6818b2bc6376402d841d147e34544c985430a0d00060018011020e02ac0e7868f0022008c3d580010156167cae98f61040201cc0d4807b03c200e2011c003001a005c0088391020e112c00a81330cfa0bac69c93090f9a1eac0558a330d66073c72d813d05020234347401781c2000c0088391020e112c05581cf002e1f3443b8a411cb60a04017868e802f02c400840158006004408387ab0156360434781ce8023000c08380fb002a00340078003004e03ec00b813d0722008c35981330cfa041c70f813f0b3e00441e6870f0076578c6ec805b080a107420f8a41147e1e6c3d288d112d209dc4c9893b124216440b280bb034205b40db838703f211ca01dc003001a03ec00b813d0722008c01381330cfa041c10187471f15009e001801700460044083800301f6009c00a402d851a18dc07b81bb0be6062415e8fed0f924d7408b846a804f000c09e8195072206f41029391022a009c6ec8a411cb61d9409f802d029601bc331815d04de091c96540278006003401f967d027a16b43eb87d9004e0f5c286841f0075009e006800f0d061a045578026807f000c09e86b3146628b44b48ccb0c9200b470a813e804f000c08a813d0b5a009a01dc003001a003c08a813d0152009e37e8ab2802f000c08380fb002a000c01180170022041c01381bd007d009e001800d001e045407d870f072204cc2d3867d0186009c0ae826f00921ae435b804500761f64bdb852d0f4e1e94520865311d500ee006800f0cfa01142d388f7156602a401d935e808b003420f80448093003433e85a70aa62bb45208a3f0f4e3c1c2b48cd10baa0cfc2f3846f22cd009e3138195008e08a48e58026807f187c2db939103ce17a4797807b0a9a4b9405140178006041c07d8017002900ee3298a32806b154c0e68a3e8047038400840178006004408380c3000a0654102862b0b3e25f402681c10a3a047c2718f2f0872089c0af40118006041c07d8011002b1d9c0e740118006112c08380fb0e1e0e4401181330076045400a815d00225f6409e4011800600ec08380fb004600fc00880030b3e015c04f40158006003408380fb004600ec01f81330896011c0888015027a01243578055023601449a580470da615dc2ba8527006a013cbc8801680ab000c2cf805500af19e433382eb0f620ca470d4055808e04440ce86d30aee15d42938035009e005c13083a8809f011c0ec839b0ae101260068003001e04f4083870f07223f8c989930914821e9c3d2868712d209dc5559141068a0d0c34c40158006011c01d8023020e03ec01f8111072217d400a80510442012402786790cce0bac3d8817506521f343eb87d905361dcc579826102f606dc238404f802a152c0ad872b0aea149c2b68f2e8093000c006810701f6008c01f844b002a0e449898479261100fe006800302660e44225840b0e1e0b8c33e85a7258e0d141a182eb261228cc3eb87d90d723c1c96482f88077000c006800f004604cc1c8844b088e102c08380fb0e1e00ec09e85a5007e0c0418382f504ee28b435e86bb12f6290461885e707be1a4c05482f7156500fe00180fb03f2004201dc003001a008c099844b0816041c07d870f051e18ac18082e30a2a152c008859f12fa013428e8495087236a42bb4023801e0034001844b0722111c205810701f61c3c011803b027a16b43598e3525ae4c4c98482f50686290451f87a70cf2011c4b4897901b6015c8b1813e8077000c011810701f6187c2db81e71e5e00ec01f8010808b)) (q (ReplayFast.packedGroup 6 0x65400a85fb294638ec0e382bd026609ac13493e904de605a000c0110006002c00a8005039e000401580078f0a04fa000c00b001a003c001844b002a00140e7839100020574180845308160c84586824b0bd626244c38985054e396c66889791996092498b92591e9a15bc2e28105048e059405c865f03da0be40998189090a07ac6d8982a8003000400680030722112c00281cf003a0744223840b003e001c09986c11472237400b4007801a000c000844b003a07441c884470816007c00281cf002e261466592d7000e04f200fc011002a05540b3401d800600340088391002a0aa401b8555026619f4aab813c80370e8400840198cce0f5200ac00106be001600880050fde00540cf84691f461d544b780b3092a28640e9820f09910056000800d0016000c008800500b203ec00a801d0266169c33e8027002200140e98015801a000c00280590036112c00a81330cfa0f5c5198e5b0022000c00287ef1b3e170c0ae401580160034001801101f6001404d815d00320454b878a331cb637e409e86cd1c76187c00f40058022000c006801b0722001406581231f7e428c00a81870372034c07c938b02650056006800300220014041826f02460e4400d844b002a00840999333025e1f3409e875502e601fa010c011000a067c15484bf081a008200ac003001a002c002844b0816020c0ae8391003609e41b6933328ea4c4c5198a2d0faa1f4c0e28e5b199632bc47680891242250c0c8400580020ab4006800300220e44002801b004a04cc9af8a2d1996008c00a815d1aa2032409e402580060e440028023002a05740ca8e3b027a006408a826f2a690056008800d0006006c0d6826501ae005421f81331f7604bc09e40238006002c007800d000a03ec1c8801b0896008c09985a70cfa4d7c5198a2d199632bc014815d0602114c09486a518223f3439680250ade042c328894f1e9a0f9c20982aa8053002c0068003002204cc09680278aae04fa011c0030896001407d83910036008c0ae8301001a002c007933328ea4c4c0b4816b08861cba011c011033a04b40d781ad04ca011c0ee9447043a3ddca12847101aa538409b936a802b0044001828b03590016002800105590016006801100060e4400d812d02ba027409e826f004604e428b802702660054bdb852d0cf229041ea89690d5e424c0028114802b00440058003002a006c096839104de008c09c80270266027409e815d01f609e43ea87d30052396c4b48005070e0454044810f264a01dc1c940058022000c09681390a2e05741c8804d000a00bc5168ccb0aa61abc32083d50a66199c0a882832e22526a017c00d002204e428b801b07ae19e41fa4029801a003c0058a331482179cb3e868d0ab205fa013c011028a36c40c2802703ae021a011c00b001a000c0088001025a027409e815d01f6006c22583012e1e102c9998a33145a1f3472d8caf264a0f7c08a82a7009a00140e08799029a30bc3c981b10a4a03a410383f28037002c00680030f361e7406580fa802b1cfc008c0030016041c12080030016041c35f800d0006004400d81330196067c3cd84a30972005402c867d005d0056005800d0006004400d8133002a041c1c8826f0f9e5edc999867d089605bc285401b8002003400180150036084c09d80108037000c00885a9027e002c00182b2802f411400540158006002c083801101061afa008c00101d9002e000800302910006000814f0006003400a8001001604cc1c88017027a1694008867d0d66176c2a9814102b9004600080110029005e001800d0722000400a800b0266005c00d826f0046169c33e85db0a5a1f343ab875500fe048c6d185d080470474000401b801600040a080158036000c006800f0052057400a800b02661ffc1c8826f004604f46a88af9147e043c05b4023801a000c014826f0722002c09980150cfa000401983d72f6e28cc3e68d951e0e008a019c00d0006003c000802904de0e440ae800b0266005433e80fb0e7e1ffc3cd87a70f4a1f74929802d02361adc35c916713723c1c6658c17131e28cc2968d390bce21845558c650f22147c0718f8e805b000c0068035026500a60068003001604cc00a867d005200b408d802fa2ce3c1c51983d6805b00a400a802d001a000c09e80010142002c099867d07ae28cc78389691c2e128c2cf81cb055e4b9c1c8402d8aaa0002014c00300023e640e780750785008e08d9166802b000c07d8059004600541378029000604fc01983d08053000c011813d0052045400a815d00b20e44016802f01c2112a017c00d2092449a016c59f00021e6c03a80e1023100560018015039e000407d84ad0489008e0148085005a000428a802309e20082016c08500b20004070846d007900a6001800d00b20e4407d800b0266000439f87ff005a04f42d2802f0052057413787dd01c200cc22581cf00720a9c3c9879b28ea4c4c99981c50d760bdc4304039801a000c225840b060205742f583df063225ec4bc83c5147e15ba019c003001a057402c813d0722000439f87ff01c2112c180840b00661e6ca3a8c3126264ccc0e28a2d0d76218465782f707bd00ce00087dd00ca10840484029805a00bc0008029033a01643ee8f9901c2044c0298e390fda04840f881df02b20ea4797826b0ee603a2017c001020601d4001800d0002) (q (ReplayFast.packedGroup 3 0x234400481b712420d040b6401b8006002c1c8801304de00140e78321002e04f400c815d1aa2291c46e847d080a00040ca8015036605dc84240138006003400b813d003216b41c886b30002005400d813300261e6c3da812f006206a421f81650341004e00d801900023a0c00b857b0026000c005813f000a20c2009c0110002004c00a87351886130c25c845f0352019a00dc01100020054154801a803300440008195002a060400c87b5214606a40a8817d2d7a4d3c0ab8d670a2e1e341d54019802200540008181032a108c0098183038602440d493e9269e0ad428b8018802f002c0088003001a00140e783210002) (ReplayFast.packedGroup 2 0x110006002c00281cf000200243f7815308c611946ad80068013000c0068011001e002c00083cd002a1c6c00281cf07220c8400b813d00321acc009815d04de354451f8a4719a2264c46e8197063a006c099802d0cfa1a343e68f770b22))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h64 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z2860 52),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R Z2196 u59 59)⟩,⟨⟨(R u7 Z287 7),(R Z3210 u122 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z3927,Z957,Z957⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2337⟩,⟨⟨Z472,Z3410,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4004,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,(R u112 Z2481 112)⟩,⟨⟨Z619,Z3602,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4084,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2000 71),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2905,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3861,Z860,Z860⟩,Z1499,Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1001 u116 116),Z3946,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1687 u113 113),(R u112 Z2367 112)⟩,⟨⟨Z506,Z3446,Z506,Z506⟩,⟨(R u32 Z1181 32),Z4023,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1857,(R u52 Z2545 52)⟩,⟨⟨(R u70 Z661 70),Z3651,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4116,Z1356,Z1356⟩,Z2060,Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3883,Z895,Z895⟩,(R u32 Z1535 32),(R u112 Z2267 112)⟩,⟨⟨(R u65 Z396 65),Z3318,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,Z1730,(R Z2406 u48 48)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3503,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1232 57),Z4044,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),(R u52 Z2595 52)⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1421,Z4137,Z1421,Z1421⟩,(R u121 Z2104 121),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3166,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z3907,Z929,Z929⟩,Z1573,Z2307⟩,⟨⟨Z440,Z3351,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,Z2427⟩,⟨⟨Z578,Z3564,Z578,Z578⟩,⟨(R Z1290 u28 28),Z4063,(R Z1290 u28 28),(R Z1290 u28 28)⟩,Z1958,(R u52 Z2648 52)⟩,⟨⟨(R u71 Z732 71),Z3752,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1451,Z4166,Z1451,Z1451⟩,Z2148,(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u52 Z2872 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1483 32),Z2201⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3231,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u52 Z970 52),Z3933,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1647 1),(R Z2351 u48 48)⟩,⟨⟨Z478,Z3424,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,(R u112 Z2485 112)⟩,⟨⟨(R Z628 u69 69),Z3616,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1336,Z4089,Z1336,Z1336⟩,Z2005,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3866,Z872,Z872⟩,Z1513,(R u112 Z2255 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3291,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3950,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2372⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,⟨Z1202,Z4029,Z1202,Z1202⟩,Z1879,(R u52 Z2553 52)⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1372 u123 123),Z4121,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2072 57),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3100 u116 116) u122 122) u123 123),Z161,Z161⟩,⟨Z900,Z3895,Z900,Z900⟩,(R u32 Z1539 32),Z2276⟩,⟨⟨(R u65 Z405 65),Z3322,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,(R u112 Z2412 112)⟩,⟨⟨Z556,Z3510,Z556,Z556⟩,⟨(R u121 Z1249 121),Z4048,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1426 u96 96),Z4149,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2112,Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3181 u58 58) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3911,Z937,Z937⟩,Z1579,Z2315⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨Z1110,Z3988,Z1110,Z1110⟩,Z1778,(R u112 Z2466 112)⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4068,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),(R u52 Z2652 52)⟩,⟨⟨(R u32 Z751 32),Z3763,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1456,(R Z2164 u122 122),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2888,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2211⟩,⟨⟨(R u71 Z308 71),(R Z3235 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z3937,Z982,Z982⟩,(R u1 Z1659 1),(R u112 Z2358 112)⟩,⟨⟨Z490,Z3433,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4014,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z641 6),Z3623,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4106,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2038,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3875,Z878,Z878⟩,Z1525,Z2259⟩,⟨⟨Z368,(R u112 Z3296 112),Z368,Z368⟩,⟨Z1035,Z3956,Z1035,Z1035⟩,Z1710,Z2393⟩,⟨⟨Z522,Z3473,Z522,Z522⟩,⟨(R Z1214 u96 96),Z4033,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u117 Z1884 117),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3686,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,Z4126,Z1404,Z1404⟩,(R u57 Z2080 57),(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z189,(R (R Z3104 u116 116) u122 122),Z189,Z189⟩,⟨Z913,Z3899,Z913,Z913⟩,(R u32 Z1544 32),Z2289⟩,⟨⟨Z417,Z3327,Z417,Z417⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,(R u112 Z2416 112)⟩,⟨⟨Z563,Z3521,Z563,Z563⟩,⟨(R u121 Z1257 121),Z4053,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1941 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3735,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1434,Z4154,Z1434,Z1434⟩,Z2135,Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3198,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z3917,Z947,Z947⟩,(R Z1584 u96 96),(R Z2325 u125 125)⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3994,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,(R u112 Z2471 112)⟩,⟨⟨(R Z605 u5 5),Z3577,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1301,Z4074,Z1301,Z1301⟩,(R u7 Z1978 7),(R u52 Z2656 52)⟩,⟨⟨(R u112 Z772 112),Z3778,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1462,(R Z2168 u122 122),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3854,Z845,Z845⟩,(R u32 Z1493 32),(R Z2220 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3246,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3942,Z994,Z994⟩,(R u65 Z1675 65),Z2362⟩,⟨⟨Z500,Z3439,Z500,Z500⟩,⟨(R u32 Z1168 32),Z4018,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1849 u116 116),(R Z2511 u53 53)⟩,⟨⟨(R u6 Z648 6),Z3641,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1350,Z4111,Z1350,Z1350⟩,(R u112 Z2048 112),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3879,Z886,Z886⟩,(R Z1530 u96 96),Z2263⟩,⟨⟨(R u1 Z379 1),(R u112 Z3304 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1043 117),Z3960,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1722,Z2398⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨(R u57 Z1225 57),Z4038,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1892 117),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4131,Z1411,Z1411⟩,(R u121 Z2096 121),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3117 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3903,Z924,Z924⟩,Z1552,Z2302⟩,⟨⟨Z431,Z3335,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3980,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2421⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨Z1263,Z4059,Z1263,Z1263⟩,(R u70 Z1949 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z726 71),Z3743,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1442,Z4162,Z1442,Z1442⟩,(R Z2142 u58 58),Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3205 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3921,Z951,Z951⟩,(R u32 Z1595 32),Z2329⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3998,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1797,(R u112 Z2475 112)⟩,⟨⟨Z612,Z3591,Z612,Z612⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u71 Z1993 71),(R u52 Z2660 52)⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1471,(R (R Z2191 u44 44) u59 59),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),Z2197⟩,⟨⟨(R u7 Z295 7),Z3211,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u52 Z958 52),Z3928,(R u52 Z958 52),(R u52 Z958 52)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2339⟩,⟨⟨Z473,Z3415,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4007,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1821 u44 44),(R u112 Z2482 112)⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,⟨(R Z1321 u122 122),Z4086,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2906 u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3862,Z863,Z863⟩,Z1500,Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1002 u116 116),Z3947,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1693,(R u112 Z2368 112)⟩,⟨⟨Z507,Z3447,Z507,Z507⟩,⟨Z1186,Z4025,Z1186,Z1186⟩,Z1863,Z2547⟩,⟨⟨(R u70 Z664 70),Z3652,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2064,Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3884,Z896,Z896⟩,(R u32 Z1536 32),(R u112 Z2268 112)⟩,⟨⟨(R u65 Z399 65),Z3319,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3967,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,(R u112 Z2409 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3505,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),(R u52 Z2597 52)⟩,⟨⟨(R u7 Z700 7),Z3715,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1422 u96 96),Z4138,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u121 Z2106 121),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3178,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z3908,Z931,Z931⟩,Z1575,Z2309⟩,⟨⟨Z442,Z3352,Z442,Z442⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,Z2434⟩,⟨⟨Z579,Z3566,Z579,Z579⟩,⟨(R (R Z1291 u28 28) u58 58),Z4065,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1967 7),(R u52 Z2649 52)⟩,⟨⟨Z735,Z3754,Z735,Z735⟩,⟨Z1452,Z4167,Z1452,Z1452⟩,Z2150,(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u52 Z2878 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3830,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1485 32),Z2203⟩,⟨⟨(R u71 Z301 71),(R (R Z3232 u59 59) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u28 28),Z3934,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1650 1),(R Z2353 u48 48)⟩,⟨⟨Z480,Z3425,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,(R u112 Z2486 112)⟩,⟨⟨Z633,Z3617,Z633,Z633⟩,⟨Z1339,Z4102,Z1339,Z1339⟩,Z2011,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2910 u116 116),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3868,Z873,Z873⟩,Z1514,(R u112 Z2256 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3292,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3951,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1701,Z2374⟩,⟨⟨Z516,Z3470,Z516,Z516⟩,⟨(R Z1210 u96 96),Z4030,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1880,(R u52 Z2554 52)⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),Z4122,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2074 57),(R u117 Z2780 117)⟩⟩,⟨⟨⟨Z164,(R (R Z3101 u122 122) u123 123),Z164,Z164⟩,⟨Z903,Z3896,Z903,Z903⟩,(R u32 Z1540 32),Z2277⟩,⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3973,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,(R u112 Z2413 112)⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨(R u121 Z1251 121),Z4049,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨(R u7 Z706 7),Z3722,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1427 u96 96),Z4150,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2117,Z2805⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3182 u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3912,Z939,Z939⟩,(R Z1581 u96 96),Z2317⟩,⟨⟨Z451,Z3375,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3991,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1780,(R u112 Z2467 112)⟩,⟨⟨Z599,Z3572,Z599,Z599⟩,⟨(R (R Z1295 u28 28) u58 58),Z4070,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1974 7),(R u52 Z2653 52)⟩,⟨⟨(R Z761 u48 48),Z3773,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1457,Z2165,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3839,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,Z2214⟩,⟨⟨(R u71 Z309 71),(R (R Z3236 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3938,Z983,Z983⟩,Z1661,(R u112 Z2359 112)⟩,⟨⟨Z493,Z3434,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4015,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u116 116),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z642 6),Z3625,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4107,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u112 Z2042 112),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3876,Z880,Z880⟩,Z1526,(R u112 Z2260 112)⟩,⟨⟨(R u1 Z370 1),(R u112 Z3298 112),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1037 117),Z3957,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1716,Z2394⟩,⟨⟨Z524,Z3488,Z524,Z524⟩,⟨Z1216,Z4034,Z1216,Z1216⟩,(R u117 Z1886 117),Z2586⟩,⟨⟨(R u70 Z679 70),Z3689,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,Z4128,Z1405,Z1405⟩,(R u57 Z2081 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z190,(R u57 Z3106 57),Z190,Z190⟩,⟨Z916,Z3900,Z916,Z916⟩,Z1547,Z2297⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R u112 Z2418 112)⟩,⟨⟨Z564,Z3522,Z564,Z564⟩,⟨(R u121 Z1258 121),Z4054,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨(R u71 Z720 71),Z3737,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1436,Z4155,Z1436,Z1436⟩,(R (R Z2138 u44 44) u58 58),Z2814⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3199,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z948,Z3918,Z948,Z948⟩,(R Z1585 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z459,Z3382,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3995,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R u112 Z2472 112)⟩,⟨⟨Z607,Z3578,Z607,Z607⟩,⟨Z1306,Z4075,Z1306,Z1306⟩,Z1979,(R u52 Z2657 52)⟩,⟨⟨(R u112 Z778 112),Z3780,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1465,(R Z2169 u122 122),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3858,Z847,Z847⟩,(R u32 Z1494 32),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z313 71),Z3247,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3943,Z998,Z998⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z501,Z3441,Z501,Z501⟩,⟨(R u32 Z1172 32),Z4020,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1850 u116 116),Z2541⟩,⟨⟨(R u6 Z650 6),Z3642,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1351,Z4112,Z1351,Z1351⟩,Z2049,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3880,Z889,Z889⟩,(R Z1531 u96 96),Z2264⟩,⟨⟨(R u1 Z385 1),(R u112 Z3307 112),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1045 117),Z3961,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1724,Z2399⟩,⟨⟨Z528,Z3498,Z528,Z528⟩,⟨(R u57 Z1226 57),Z4039,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1895 117),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1415,Z4133,Z1415,Z1415⟩,(R u121 Z2098 121),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3118 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3904,Z925,Z925⟩,Z1553,Z2303⟩,⟨⟨Z433,Z3337,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2422⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1269,Z4060,Z1269,Z1269⟩,(R u70 Z1950 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1445,Z4163,Z1445,Z1445⟩,(R (R Z2143 u44 44) u58 58),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3922,Z952,Z952⟩,(R u32 Z1601 32),Z2334⟩,⟨⟨Z468,Z3388,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4001,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R u112 Z2477 112)⟩,⟨⟨Z613,Z3593,Z613,Z613⟩,⟨(R Z1317 u122 122),Z4080,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1994 71),(R u52 Z2661 52)⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),(R (R Z2193 u44 44) u59 59),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u52 Z2866 52),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z3825,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2198⟩,⟨⟨(R u7 Z296 7),Z3225,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u52 Z961 52),Z3931,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1640,Z2346⟩,⟨⟨Z474,Z3417,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R u112 Z2483 112)⟩,⟨⟨Z625,Z3614,Z625,Z625⟩,⟨Z1322,Z4087,Z1322,Z1322⟩,(R u71 Z2003 71),(R u52 Z2666 52)⟩⟩,⟨⟨⟨Z35,(R Z2907 u116 116),Z35,Z35⟩,⟨Z866,Z3863,Z866,Z866⟩,Z1506,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3262 u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1003 u116 116),Z3948,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1695,(R u112 Z2369 112)⟩,⟨⟨Z510,Z3462,Z510,Z510⟩,⟨Z1193,Z4026,Z1193,Z1193⟩,(R (R Z1875 u5 5) u53 53),Z2548⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1370 u123 123),Z4119,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 Z2067 57),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3885,Z897,Z897⟩,(R u32 Z1537 32),Z2269⟩,⟨⟨(R u65 Z402 65),Z3320,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,(R u112 Z2410 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3508,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1923 6),(R u52 Z2598 52)⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1423 u96 96),Z4139,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R u121 Z2107 121),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3179 u58 58) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z3909,Z933,Z933⟩,Z1576,Z2311⟩,⟨⟨Z443,Z3353,Z443,Z443⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,(R u112 Z2462 112)⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨(R (R Z1292 u28 28) u58 58),Z4066,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1968 7),(R u52 Z2650 52)⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,Z1453,Z2158,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2883 u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3833,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2207⟩,⟨⟨(R u71 Z302 71),(R (R Z3233 u59 59) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z978,Z3935,Z978,Z978⟩,(R u1 Z1653 1),(R u112 Z2356 112)⟩,⟨⟨Z481,Z3427,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,(R u112 Z2487 112)⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4103,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R Z2033 u48 48),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2911 u116 116),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3873,Z875,Z875⟩,Z1516,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u112 Z3293 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,Z1704,Z2380⟩,⟨⟨Z519,Z3471,Z519,Z519⟩,⟨Z1212,Z4031,Z1212,Z1212⟩,(R u117 Z1881 117),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z674 70),Z3665,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1374 u123 123),Z4123,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2076 57),(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3102 u116 116) u122 122) u123 123),Z187,Z187⟩,⟨Z907,Z3897,Z907,Z907⟩,(R u32 Z1541 32),Z2280⟩,⟨⟨(R u65 Z409 65),Z3324,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,(R u112 Z2414 112)⟩,⟨⟨Z558,Z3517,Z558,Z558⟩,⟨(R u121 Z1252 121),Z4051,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2607⟩,⟨⟨Z709,Z3724,Z709,Z709⟩,⟨Z1428,Z4151,Z1428,Z1428⟩,Z2122,Z2806⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3183 u58 58),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3915,Z942,Z942⟩,(R Z1582 u96 96),Z2320⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R u7 Z1116 7),Z3992,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,(R u112 Z2468 112)⟩,⟨⟨(R Z601 u5 5),Z3574,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z4071,Z1296,Z1296⟩,(R u7 Z1976 7),(R u52 Z2654 52)⟩,⟨⟨Z766,Z3775,Z766,Z766⟩,Z1459,(R Z2166 u122 122),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3840,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z310 71),(R Z3237 u59 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3940,Z988,Z988⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z495,Z3436,Z495,Z495⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4109,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2043,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3877,Z882,Z882⟩,(R Z1528 u96 96),(R u112 Z2261 112)⟩,⟨⟨(R u1 Z373 1),Z3301,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u117 Z1039 117),Z3958,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1720,Z2395⟩,⟨⟨Z525,Z3489,Z525,Z525⟩,⟨(R u57 Z1220 57),Z4036,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z682,Z3690,Z682,Z682⟩,⟨Z1409,Z4129,Z1409,Z1409⟩,(R u57 Z2083 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3111 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3901,Z919,Z919⟩,Z1549,Z2299⟩,⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2419⟩,⟨⟨Z570,Z3524,Z570,Z570⟩,⟨(R u121 Z1260 121),Z4056,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z3739,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1438,Z4156,Z1438,Z1438⟩,(R (R Z2140 u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3200,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3919,Z949,Z949⟩,(R u32 Z1589 32),(R Z2327 u125 125)⟩,⟨⟨Z460,Z3384,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3996,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,(R u112 Z2473 112)⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,⟨Z1307,Z4076,Z1307,Z1307⟩,(R u71 Z1988 71),(R u52 Z2658 52)⟩,⟨⟨(R Z786 u96 96),Z3789,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1466,Z2170,(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2900,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3859,Z854,Z854⟩,(R u32 Z1496 32),(R Z2222 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3257,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z999 u116 116),Z3944,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1681 65),Z2365⟩,⟨⟨Z503,Z3443,Z503,Z503⟩,⟨(R u32 Z1174 32),Z4021,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1851 u116 116),(R u52 Z2542 52)⟩,⟨⟨(R u6 Z651 6),Z3644,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4113,Z1353,Z1353⟩,(R u112 Z2051 112),Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3881,Z892,Z892⟩,(R Z1533 u96 96),Z2265⟩,⟨⟨(R u1 Z386 1),(R Z3312 u96 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1048 117),Z3962,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1725,Z2401⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,⟨(R u57 Z1229 57),Z4041,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,Z4134,Z1416,Z1416⟩,(R u121 Z2100 121),Z2790⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3124 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z926,Z3905,Z926,Z926⟩,Z1571,Z2304⟩,⟨⟨Z434,Z3339,Z434,Z434⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2424⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,⟨Z1275,Z4061,Z1275,Z1275⟩,(R u70 Z1951 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1448,Z4164,Z1448,Z1448⟩,Z2145,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3207 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,Z3925,Z954,Z954⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2335⟩,⟨⟨Z469,Z3390,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4002,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u112 Z2478 112)⟩,⟨⟨Z616,Z3596,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1997 71),(R u52 Z2662 52)⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),(R (R Z2194 u44 44) u59 59),Z2857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u52 Z2871 52),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3827,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1482 32),Z2200⟩,⟨⟨(R u7 Z297 7),Z3227,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u52 Z964 52),Z3932,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z477,Z3422,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R u112 Z2484 112)⟩,⟨⟨(R Z627 u69 69),Z3615,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1334,Z4088,Z1334,Z1334⟩,(R u71 Z2004 71),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2908 u116 116),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3864,Z868,Z868⟩,Z1512,(R u112 Z2254 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3949,Z1004,Z1004⟩,Z1698,(R u112 Z2371 112)⟩,⟨⟨Z512,Z3467,Z512,Z512⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R (R Z1876 u5 5) u53 53),Z2551⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1371 u123 123),Z4120,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3886,Z898,Z898⟩,(R u32 Z1538 32),Z2273⟩,⟨⟨(R u65 Z403 65),Z3321,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z3971,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,(R u112 Z2411 112)⟩,⟨⟨Z554,Z3509,Z554,Z554⟩,⟨(R u121 Z1246 121),Z4047,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1924 6),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1424 u96 96),Z4147,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u121 Z2109 121),Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3910,Z935,Z935⟩,Z1578,Z2313⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,Z1777,(R u112 Z2464 112)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R (R Z1293 u28 28) u58 58),Z4067,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1971 7),(R u52 Z2651 52)⟩,⟨⟨(R u32 Z745 32),Z3757,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1454,Z2161,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2887,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3835,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2209⟩,⟨⟨(R u71 Z303 71),(R (R Z3234 u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z3936,Z979,Z979⟩,(R u1 Z1656 1),(R u112 Z2357 112)⟩,⟨⟨Z484,Z3432,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4013,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4104,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R Z2035 u48 48),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3874,Z876,Z876⟩,Z1517,Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3295,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1034 117),Z3955,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1707,Z2382⟩,⟨⟨Z521,Z3472,Z521,Z521⟩,⟨(R Z1213 u96 96),Z4032,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1883,Z2560⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4125,Z1403,Z1403⟩,(R u57 Z2078 57),(R u117 Z2782 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3103 u116 116) u123 123),Z188,Z188⟩,⟨Z909,Z3898,Z909,Z909⟩,(R u32 Z1543 32),Z2283⟩,⟨⟨(R u65 Z412 65),Z3325,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,(R u112 Z2415 112)⟩,⟨⟨Z559,Z3519,Z559,Z559⟩,⟨(R u121 Z1255 121),Z4052,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1940 70),Z2610⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1431,Z4152,Z1431,Z1431⟩,Z2124,Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3184 u58 58) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3916,Z945,Z945⟩,(R Z1583 u96 96),(R Z2323 u125 125)⟩,⟨⟨Z454,Z3378,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3993,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,(R u112 Z2469 112)⟩,⟨⟨(R Z602 u5 5),Z3575,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1297,Z4073,Z1297,Z1297⟩,(R u7 Z1977 7),(R u52 Z2655 52)⟩,⟨⟨(R u112 Z769 112),Z3776,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1460,(R Z2167 u122 122),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2894,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z840 u113 113),Z3841,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u32 Z1492 32),(R Z2219 u123 123)⟩,⟨⟨(R u71 Z311 71),Z3245,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3941,Z989,Z989⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z496,Z3437,Z496,Z496⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,(R Z1848 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3635,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1349,Z4110,Z1349,Z1349⟩,(R u112 Z2045 112),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z88,(R u57 Z2927 57),Z88,Z88⟩,⟨Z884,Z3878,Z884,Z884⟩,(R Z1529 u96 96),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z376 1),(R u112 Z3302 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3959,Z1041,Z1041⟩,Z1721,Z2396⟩,⟨⟨Z526,Z3491,Z526,Z526⟩,⟨(R u57 Z1223 57),Z4037,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1890 117),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z686,Z3696,Z686,Z686⟩,⟨Z1410,Z4130,Z1410,Z1410⟩,(R u121 Z2093 121),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3112 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3902,Z921,Z921⟩,Z1550,Z2301⟩,⟨⟨Z425,Z3333,Z425,Z425⟩,⟨(R u70 Z1091 70),Z3979,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2420⟩,⟨⟨Z573,Z3540,Z573,Z573⟩,⟨(R u121 Z1261 121),Z4057,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z723 71),Z3742,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4157,Z1440,Z1440⟩,(R (R Z2141 u44 44) u58 58),Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3204,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3920,Z950,Z950⟩,(R u32 Z1590 32),(R Z2328 u125 125)⟩,⟨⟨Z463,Z3385,Z463,Z463⟩,⟨(R u7 Z1126 7),Z3997,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,(R u112 Z2474 112)⟩,⟨⟨Z610,Z3589,Z610,Z610⟩,⟨Z1309,Z4078,Z1309,Z1309⟩,(R u71 Z1991 71),(R u52 Z2659 52)⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,Z1468,Z2183,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3860,Z856,Z856⟩,(R u32 Z1497 32),(R u112 Z2250 112)⟩,⟨⟨Z315,(R (R Z3258 u123 123) u125 125),Z315,Z315⟩,⟨(R Z1000 u116 116),Z3945,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1684 65),(R u112 Z2366 112)⟩,⟨⟨Z504,Z3445,Z504,Z504⟩,⟨(R u32 Z1178 32),Z4022,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1852,(R u52 Z2544 52)⟩,⟨⟨(R u6 Z653 6),Z3645,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,(R u112 Z2054 112),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3882,Z894,Z894⟩,Z1534,(R u112 Z2266 112)⟩,⟨⟨Z391,Z3317,Z391,Z391⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,(R Z2404 u48 48)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3501,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1231 57),Z4042,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,Z2594⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1417,Z4136,Z1417,Z1417⟩,(R u121 Z2102 121),Z2791⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3158,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z3906,Z928,Z928⟩,Z1572,Z2306⟩,⟨⟨Z437,Z3341,Z437,Z437⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2425⟩,⟨⟨Z577,Z3563,Z577,Z577⟩,⟨Z1277,Z4062,Z1277,Z1277⟩,Z1952,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3750,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1450,Z4165,Z1450,Z1450⟩,Z2147,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3209 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u52 Z955 52),Z3926,(R u52 Z955 52),(R u52 Z955 52)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2336⟩,⟨⟨Z471,Z3408,Z471,Z471⟩,⟨Z1132,Z4003,Z1132,Z1132⟩,(R u52 Z1802 52),(R u112 Z2480 112)⟩,⟨⟨Z618,Z3598,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4083,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1999 71),(R u52 Z2663 52)⟩,⟨⟨(R u1 Z802 1),Z3818,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),Z2859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
