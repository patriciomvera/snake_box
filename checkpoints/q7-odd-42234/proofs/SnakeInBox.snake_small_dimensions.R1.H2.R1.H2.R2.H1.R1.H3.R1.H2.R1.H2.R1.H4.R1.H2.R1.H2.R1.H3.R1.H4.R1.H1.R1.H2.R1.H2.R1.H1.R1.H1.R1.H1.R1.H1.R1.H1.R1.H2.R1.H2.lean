import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835596 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (lf 3984766962290204688420) (lf 15235375299) (lf 123709890977949)) (node (node (lf 117658348609682) (lf 3277077) (lf 117658348609682) (lf 117658348609682)) (lf 3959840787) (lf 128107132035269) (lf 1013431976714764448)) (node (node (lf 1297071879269629980) (lf 1917034) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 106115288703145) (lf 16040714443) (lf 131407143297191)) (node (node (lf 100616656707747) (lf 117661166649416) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401632412) (lf 122610110881991) (lf 59930565189677))) (node (node (node (lf 385055) (lf 679987) (lf 385055) (lf 385055)) (lf 4228243499) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 102815008776339) (lf 3227943) (lf 102815008776339) (lf 102815008776339)) (lf 29140480991253) (lf 12175256455500821782594) (lf 15772459235)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 123709085573321) (lf 62129453998121)) (node (node (lf 57727112241189) (lf 119861129461846) (lf 57727112241189) (lf 57727112241189)) (lf 4228309023) (lf 14564384981) (lf 139104127639781))) (node (node (node (lf 3025491222364862709779) (lf 68726725247036) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622121) (lf 47834057990211) (lf 6376054815)) (node (node (lf 6241624093) (lf 3162439) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 5436448843) (lf 486444291670442020)) (node (node (lf 29140078370853) (lf 109963377180726) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 5839151171) (lf 16175145161)) (node (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064398032928) (lf 414381199000682522) (lf 9298226494919463764140))) (node (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 1035941177416278210) (lf 53332555735073)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 855785096552530086) (lf 15906480325) (lf 1892455)) (node (node (lf 1026915284316102818) (lf 125356808634426) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472891) (lf 121510599237781) (lf 131407411962059)) (node (lf 129205167055019) (lf 869298094524989600) (lf 51133398294605) (lf 132507192058063)))) (node (node (node (node (lf 1597587) (lf 132507191877809) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 1269787) (lf 3162395) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 128107668971721) (lf 1859683)) (node (node (lf 123708011454621) (lf 100066832859176) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495992488) (lf 8781650092566125297862) (lf 1071984270166769830)) (node (node (lf 127005875314855) (lf 126457259802696) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 122060287959238) (lf 62129722662989))) (node (node (node (lf 1695919) (lf 15638143161) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 129206509478091) (lf 15504007363)) (node (node (lf 15235063971) (lf 109963242962996) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 132505178579145) (lf 128108608659625)) (node (node (lf 101716168335525) (lf 128657222615126) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 15101272277) (lf 139104127639725))) (node (node (node (lf 10403111059) (lf 16980476124) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 12027736546106405347394) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (lf 279253966913945638) (lf 5436448837) (lf 128108474425509)) (node (node (lf 10773132750418941878306) (lf 123157516910646) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860061) (lf 102157552558725185994768402) (lf 1925227)) (node (node (lf 32438747488291) (lf 131956697071716) (lf 32438747488291) (lf 32438747488291)) (lf 106115691421857) (lf 121510733373595) (lf 7584211051))) (node (node (node (lf 116560313360530) (lf 3195149) (lf 116560313360530) (lf 116560313360530)) (lf 1080969475564880044) (lf 1646665) (lf 436899747296051232)) (node (node (lf 12819112095) (lf 1376296) (lf 12819112095) (lf 12819112095)) (lf 855784546461073558) (lf 5436465227) (lf 56631493189671)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 120960776315028) (lf 1071986469458690250)) (node (lf 1053944579064430763) (lf 5570601027) (lf 68725718605853) (lf 1080995317913796814)))) (node (node (node (node (lf 17717329929) (lf 1085498367919587536) (lf 17717329929) (lf 17717329929)) (lf 12684992677) (lf 55531042054213) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (lf 12282388627) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 1335331) (lf 116559507521576) (lf 1335331) (lf 1335331)) (lf 279256166205636650) (lf 62128917192783) (lf 57731273498697)) (node (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 122060220711062) (lf 68726792429645))) (node (node (node (lf 1812111379) (lf 15571026104) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 1026937276964839618) (lf 6510338135)) (node (node (lf 2214830107) (lf 3227955) (lf 2214830107) (lf 2214830107)) (lf 103916265447589) (lf 120410416439491) (lf 8634112179769926238370)) (node (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 1080978823360118984) (lf 15638257833)) (node (node (lf 101716705222821) (lf 125358956118106) (lf 101716705222821) (lf 101716705222821)) (lf 864796144299327662) (lf 1794139) (lf 139104396091597))) (node (node (node (lf 1220629) (lf 139104060407996) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 118211393167559) (lf 1008928926708973774)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 101717107957927) (lf 14027432139) (lf 130307766132901)) (node (node (lf 99517413499043) (lf 131953610063926) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 51133264076821) (lf 495455339820105802)) (node (node (lf 10994736874783114616866) (lf 138553901154406) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 999920078253801626) (lf 62129856897071))) (node (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 3837319128084159971396) (lf 123710025179297)) (node (node (lf 14966579355) (lf 1572928) (lf 14966579355) (lf 14966579355)) (lf 35737953558569) (lf 7449862223) (lf 495453140528185382)) (node (node (lf 56628003282983) (lf 119859653066816) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 1761367) (lf 1071985919098699946)) (node (lf 3288703019) (lf 6644359235) (lf 68725987057741) (lf 1076488969238724782)))) (node (node (node (node (lf 1417373) (lf 1085498367650955440) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3227941) (lf 120407194837147) (lf 120407194837147)) (lf 1482805) (lf 1663051) (lf 7181459523)) (node (node (lf 2886000675) (lf 125355600674856) (lf 2886000675) (lf 2886000675)) (lf 279255615845777434) (lf 62128917192777) (lf 57731273269289)) (node (node (lf 1035927981531660455) (lf 126458065109076) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 4228341815) (lf 53332287348809) (lf 132507057873125))) (node (node (node (lf 3422740499) (lf 68726792364093) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 56629748359235) (lf 6376087639)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 6107603027) (lf 132506789388457)) (node (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 860289795624386718) (lf 51133398278171) (lf 9298240007368016167116))) (node (node (node (lf 1243039678521843730) (lf 3219847) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 132503030849705) (lf 127007486173379) (lf 1004422578034032798)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 101717107859607) (lf 14027432133) (lf 1062977070778040484)) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 414379549934632980) (lf 131407546245323)) (node (lf 129204227498147) (lf 869299194305118384) (lf 53332555817045) (lf 7449927727))) (node (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 8191210140627843104918) (lf 1785946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639157) (lf 14966989007) (lf 131407277777095)) (node (node (lf 56628540203047) (lf 128655746220096) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 423386749323591702) (lf 62129722712141)) (node (lf 7315267629) (lf 13624713411) (lf 105180088500219139439820828) (lf 508967238281003056))))) (node (node (node (node (node (lf 548883) (lf 132507192107185) (lf 548883) (lf 548883)) (lf 11879686315) (lf 1017924579749298371) (lf 121510733455565)) (node (node (lf 117659959222418) (lf 3293461) (lf 117659959222418) (lf 117659959222418)) (lf 92484965266054652776169490) (lf 128107668906181) (lf 1013431976714698912)) (node (node (lf 1297089471455674396) (lf 1966192) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12953526453) (lf 14966972615) (lf 1071984270166999238)) (node (node (lf 127004935774371) (lf 119860189937736) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 122610110881943) (lf 68726792478797))) (node (node (node (lf 148439304618014) (lf 6577340466) (lf 148439304618014) (lf 148439304618014)) (lf 4228243495) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 120407194820755) (lf 3309863) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986916) (lf 12175328513094859710530) (lf 15369789635)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 132505178595529) (lf 132506789404901)) (node (node (lf 2066251531580122365960) (lf 123159664394326) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405495) (lf 15101272279) (lf 130307900350669))) (node (node (node (lf 10134659219) (lf 68726725247036) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 1499191) (lf 5167996997) (lf 486445941139210276)) (node (node (lf 55528357437477) (lf 116560447045686) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504349) (lf 5839151123) (lf 16175145129)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 292766964886405152) (lf 423388398255423514) (lf 9298240007367613317292))) (node (node (node (lf 117110136348821) (lf 3211529) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 1035945575462789314) (lf 436900847076180048)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 855785096552530070) (lf 15906611405) (lf 57731273482279)) (node (node (lf 1026919682362613922) (lf 126456320278586) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665325) (lf 119311307415701) (lf 131407411962027)) (node (lf 129205167022243) (lf 1597507) (lf 68725718605909) (lf 132507192058031)))) (node (node (node (node (lf 1597603) (lf 132507057856721) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 50029859676187) (lf 3195163) (lf 50029859676187) (lf 50029859676187)) (lf 12148170899) (lf 119311039013001) (lf 6913040483)) (node (node (lf 105563922088092) (lf 102265856147496) (lf 105563922088092) (lf 105563922088092)) (lf 1531963) (lf 1712209) (lf 1071983720075411622)) (node (node (lf 100617059360931) (lf 128656283091016) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 122060287959190) (lf 62129722662957))) (node (node (node (lf 13825851550) (lf 1900760) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 954875284611965122) (lf 6510338139)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740197) (lf 120410282221763) (lf 15504007331)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 132506252353741) (lf 16175145191)) (node (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372703) (lf 14564368585) (lf 139104396091621))) (node (node (node (lf 12013723795) (lf 16980476092) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 113812943986883) (lf 123710025162911)) (node (node (lf 10805813397) (lf 3244363) (lf 10805813397) (lf 10805813397)) (lf 279253966913945622) (lf 6241755205) (lf 130307497681093)) (node (node (lf 10773348923201055662114) (lf 125356540198966) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738221977645) (lf 1744981) (lf 59930565173323)) (node (node (lf 58827831894059) (lf 138553766936676) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 122610245001371) (lf 62129856929839))) (node (node (node (lf 116560313417877) (lf 3244301) (lf 116560313417877) (lf 116560313417877)) (lf 1080969475564880040) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 14966595743) (lf 1474612) (lf 14966595743) (lf 14966595743)) (lf 1515577) (lf 5436465223) (lf 495453140528414790)) (node (node (lf 30239321546787) (lf 109964048269376) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 118761551593620) (lf 1071986469458690218)) (node (lf 1053944578930204834) (lf 6644342851) (lf 53332555767885) (lf 1080995317913796782)))) (node (node (node (node (lf 1376393) (lf 1085498367919587504) (lf 1376393) (lf 1376393)) (lf 15906218149) (lf 55531042086981) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824099) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (lf 279256166205636634) (lf 53331750395977) (lf 57731273498665)) (node (node (lf 819750800968704162) (lf 119860995244116) (lf 819750800968704162) (lf 819750800968704162)) (lf 4362592311) (lf 1777753) (lf 68726792429613))) (node (node (node (lf 3422724115) (lf 15571026104) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 1026937276964864197) (lf 53332690001951)) (node (node (lf 1946378261) (lf 3277107) (lf 1946378261) (lf 1946378261)) (lf 103916265447573) (lf 129206509461699) (lf 1876069)) (node (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 1080987069898670284) (lf 128108608430249)) (node (node (lf 128105521160357) (lf 126458467762266) (lf 128105521160357) (lf 128105521160357)) (lf 864796144299327646) (lf 52233044189267) (lf 139104396091565))) (node (node (node (lf 46732801122323) (lf 3162371) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 127007486189767) (lf 1008928926708973726)) (node (node (lf 14832345237) (lf 3342675) (lf 14832345237) (lf 14832345237)) (lf 101717107957911) (lf 13758980293) (lf 128108474179749)) (node (node (lf 125905692565667) (lf 138550679928886) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 48933972254741) (lf 495455339820105770)) (node (node (lf 102816082665643) (lf 131957099724906) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 120960977551514) (lf 7449960551))) (node (node (node (lf 1252030385236402194) (lf 3162383) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3959857203) (lf 3837319128084159954952) (lf 123710025113761)) (node (node (lf 12819095703) (lf 1638472) (lf 12819095703) (lf 12819095703)) (lf 35737953542185) (lf 4058707078566841499718) (lf 495452590436827174)) (node (node (lf 56628540153895) (lf 123158187999296) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 48934106488855) (lf 1941613)) (node (lf 3020251173) (lf 6644392003) (lf 68725987057693) (lf 1974385)))) (node (node (node (node (lf 1679517) (lf 1085497268139327664) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 102814874558611) (lf 3309861) (lf 102814874558611) (lf 102814874558611)) (lf 31339638579237) (lf 58829979623499) (lf 7181459491)) (node (node (lf 3422871587) (lf 126455112319016) (lf 3422871587) (lf 3422871587)) (lf 105016045559987) (lf 12396644407632502292552) (lf 62129454227529)) (node (node (lf 1035927981531652258) (lf 128657088397396) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4228341807) (lf 53332287332425) (lf 139104396091627))) (node (node (node (lf 5570224147) (lf 8389492828) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 47834058006599) (lf 6376087631)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (lf 846777897163571348) (lf 1053955576194228418) (lf 486445941139456068)) (node (node (lf 55528088969251) (lf 138550545711156) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026805) (lf 5704933443) (lf 15638241481)) (node (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 50033349713947) (lf 9298240007368016167084))) (node (node (node (lf 1243039680132513813) (lf 3227907) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 132504104607919) (lf 127008023044291) (lf 1843297)) (node (node (lf 2214846491) (lf 3228003) (lf 2214846491) (lf 2214846491)) (lf 105015642841255) (lf 14832771277) (lf 1044961022799544484)) (node (node (lf 125906229469349) (lf 117660227125306) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 396363501956268052) (lf 131407546245291)) (node (lf 129205167038635) (lf 869299194305118368) (lf 53332555817037) (lf 132507192090855))) (node (node (node (lf 118209782145171) (lf 3293455) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 1318945) (lf 1835104) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 16040730831) (lf 128108608413863)) (node (node (lf 10846928735012546469922) (lf 131954281152576) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 7084401006900703232156) (lf 396364601467912214) (lf 62129722712109)) (node (lf 4094009381) (lf 15235326147) (lf 123709890978005) (lf 508967238280806448))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192074449) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 1613893) (lf 139103053766869)) (node (node (lf 117659959279767) (lf 3326229) (lf 117659959279767) (lf 117659959279767)) (lf 12282405043) (lf 119310502109321) (lf 1013431976446263456)) (node (node (lf 106113677910173) (lf 2064508) (lf 106113677910173) (lf 106113677910173)) (lf 12416622761) (lf 16040714439) (lf 1071984270166999206)) (node (node (lf 100617059377319) (lf 123158724870216) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 119311441649815) (lf 68726792478765))) (node (node (node (lf 1433759) (lf 1859763) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 120409073901723) (lf 3162411) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986900) (lf 113813212455107) (lf 15369789603)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 132506252353743) (lf 15638257893)) (node (node (lf 3837174995301750308872) (lf 125358687682646) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405487) (lf 14564384969) (lf 130307900350637))) (node (node (node (lf 10403094675) (lf 68726725247036) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 31339772698647) (lf 6241755211) (lf 130307766132963)) (node (node (lf 55528894308389) (lf 117659958689846) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860085) (lf 6107586627) (lf 15638012073)) (node (node (lf 32438747504683) (lf 126459138850916) (lf 32438747504683) (lf 32438747504683)) (lf 106115691421881) (lf 122610379350219) (lf 1957999))) (node (node (node (lf 98966516703378) (lf 3227913) (lf 98966516703378) (lf 98966516703378)) (lf 864788446912544936) (lf 1035945575865450695) (lf 436900847076180000)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 828762948696850582) (lf 8707854109071898132676) (lf 57731273252903)) (node (node (lf 1026919682631049378) (lf 128655343566906) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103916399665309) (lf 121510330671253) (lf 131407411765419)) (node (lf 837765199746654370) (lf 4765294659) (lf 51133398294557) (lf 131407411994831)))) (node (node (node (node (lf 13020446866) (lf 132507057856689) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (lf 12550856883) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 123156108132508) (lf 105564391079976) (lf 123156108132508) (lf 123156108132508)) (lf 33539064487979) (lf 53331750412361) (lf 1908841)) (node (node (lf 127005338427555) (lf 131954818023496) (lf 127005338427555) (lf 127005338427555)) (lf 4362592315) (lf 118761685827734) (lf 68727060930637))) (node (node (node (lf 1204243) (lf 1900728) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 1026932878649893058) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3309867) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973740181) (lf 129206375243971) (lf 15772442819)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 132506252353737) (lf 132506789404873)) (node (node (lf 101716705222823) (lf 138552827412566) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 15101272265) (lf 132507057823949))) (node (node (node (lf 12013756563) (lf 16980345020) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (lf 252231819058266134) (lf 7315497029) (lf 125909316706469)) (node (node (lf 99517145063587) (lf 126456051843126) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 51132995624981) (lf 59930565173291)) (node (node (lf 58827831861283) (lf 128658296356966) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 122060556427466) (lf 7584211047))) (node (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (lf 1080969475564863656) (lf 48933166964805) (lf 123710025212065)) (node (node (lf 10671579287) (lf 1490998) (lf 10671579287) (lf 10671579287)) (lf 35737953558581) (lf 5302214727) (lf 495453140528414758)) (node (node (lf 56627600613411) (lf 116561118134336) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 120960574849172) (lf 1071986469458493610)) (node (lf 1053944579064422562) (lf 5033746499) (lf 68725987057749) (lf 1080995317913600174)))) (node (node (node (node (lf 1638537) (lf 8892402629997261095088) (lf 1638537) (lf 1638537)) (lf 15906349229) (lf 11953868503918762827842) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 8560262142083443769480) (lf 6913024067)) (node (node (lf 2885984291) (lf 119858042454056) (lf 2885984291) (lf 2885984291)) (lf 279256166205571098) (lf 62127843418185) (lf 62129454243913)) (node (node (lf 1035923583082487970) (lf 123159530176596) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4362592303) (lf 53332287348821) (lf 110016382146554406048989228))) (node (node (node (lf 5570207763) (lf 15571026104) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 1630279) (lf 6510338127)) (node (node (lf 4093878299) (lf 3277117) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 1080987069898653896) (lf 16175145189)) (node (node (lf 101716705222793) (lf 128657491050586) (lf 101716705222793) (lf 101716705222793)) (lf 864796144299262110) (lf 52233044189211) (lf 139104127590605))) (node (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 127008023060679) (lf 1008928926708908190)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (lf 105015777091751) (lf 14832738507) (lf 130307497435301)) (node (node (lf 125906229436579) (lf 105565599039546) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 51132995510293) (lf 495454789460115498)) (node (node (lf 129204361732267) (lf 138554169589866) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 122060489179290) (lf 61030076833871))) (node (node (node (lf 1252047977422446610) (lf 3211535) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 3557187619) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 14966579351) (lf 1736788) (lf 14966579351) (lf 14966579351)) (lf 106115288719541) (lf 14027448523) (lf 128108608643271)) (node (node (lf 56628003266595) (lf 125357211287616) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472861) (lf 47834326425623) (lf 62129722712165)) (node (lf 7315234859) (lf 3615931174303144902723) (lf 68725718556749) (lf 62129722695729)))) (node (node (node (node (lf 1679533) (lf 811091) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 120407060603027) (lf 3162407) (lf 120407060603027) (lf 120407060603027)) (lf 33538661834789) (lf 58829979639883) (lf 106993846205060452603936802)) (node (node (lf 6644097059) (lf 128654135607336) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 12396716465226540220488) (lf 62129454227497)) (node (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 4228341791) (lf 123709622509781) (lf 132507057873101))) (node (node (node (lf 3422773267) (lf 8389492796) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 56630151028807) (lf 6376087583)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (lf 828761849185206420) (lf 1053962173263995074) (lf 486445941139456036)) (node (node (lf 29140078338083) (lf 102266795671606) (lf 29140078338083) (lf 29140078338083)) (lf 35738222026797) (lf 5704933395) (lf 15638241449)) (node (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533936) (lf 423388948615282762) (lf 8855504637150434525356))) (node (node (node (lf 99516339626131) (lf 3260675) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (lf 105015642841239) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 414379549934518292) (lf 130307900334251)) (node (lf 102816082649251) (lf 869299194305052832) (lf 68725987057755) (lf 132507192090831))) (node (node (node (lf 118209782210711) (lf 3178773) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 119310502125705) (lf 1013431976714764496)) (node (node (lf 53330676293663) (lf 1867876) (lf 53330676293663) (lf 53330676293663)) (lf 12953526455) (lf 13893198023) (lf 131407143526599)) (node (node (lf 10847144907794660253730) (lf 138551351017536) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401697964) (lf 423386749323493398) (lf 68726792478821)) (node (lf 7315234853) (lf 13624729795) (lf 123709890977997) (lf 508967238012370992))))) (node (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 963870386419851410) (lf 3211543) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550840499) (lf 128106595131529) (lf 1013430876934635680)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 12953526441) (lf 16040845519) (lf 1044962122311188646)) (node (node (lf 127005338443943) (lf 125357748158536) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 122609976533143) (lf 68727060930661))) (node (node (node (lf 1695903) (lf 1851570) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 125908377215173) (lf 1826911)) (node (node (lf 120409073868947) (lf 3195179) (lf 120409073868947) (lf 120409073868947)) (lf 252230719546621972) (lf 120410416455883) (lf 15772475619)) (node (node (lf 12013838499) (lf 105565196386356) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 123709085556937) (lf 128108608659657)) (node (node (lf 97318121824421) (lf 126458199326806) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 123709622493385) (lf 139104127639757))) (node (node (node (lf 12013707411) (lf 139104127525053) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 12027664488512367419458) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 30239992635415) (lf 7315497035) (lf 128108474425541)) (node (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860077) (lf 6107586579) (lf 8855486620552901755048)) (node (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421873) (lf 122610379350171) (lf 62129856929895))) (node (node (node (lf 116558702747794) (lf 3178765) (lf 116558702747794) (lf 116558702747794)) (lf 1080961229026328744) (lf 1035945575865442498) (lf 436900846807679008)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 855785096552431766) (lf 1695823) (lf 61029808365607)) (node (node (lf 1026919682631073957) (lf 131953878499386) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021045) (lf 120960776315076) (lf 129207851638955)) (node (lf 1053937981860438178) (lf 5033730115) (lf 68725718605901) (lf 131407411994799)))) (node (node (node (node (lf 17717067785) (lf 132507057660081) (lf 17717067785) (lf 17717067785)) (lf 15906250925) (lf 55530505183301) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (lf 12282388643) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 123158188531868) (lf 109962437656616) (lf 123158188531868) (lf 123158188531868)) (lf 33539064487963) (lf 62127843434569) (lf 62129454243941)) (node (node (lf 127005875298467) (lf 138551887888456) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211759) (lf 999917878962077846) (lf 68727060930605))) (node (node (node (lf 1543675923) (lf 1769656) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 1026937276696404162) (lf 53332690001999)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 129207314784459) (lf 15772442787)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 1008921229322191048) (lf 15638257865)) (node (node (lf 101716168335497) (lf 123159932829786) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309471) (lf 1008925627905638600) (lf 132507057823917))) (node (node (node (lf 801725406134829203) (lf 139104060407996) (lf 801725406134829203) (lf 801725406134829203)) (lf 11215908654132681343016) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (lf 279253416822489110) (lf 7315628109) (lf 130307766132933)) (node (node (lf 125905424130211) (lf 128655075131446) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 46734814781461) (lf 59930564976683)) (node (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 122060556427418) (lf 62129856897103))) (node (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 57729796874309) (lf 123710025179345)) (node (node (lf 12819095707) (lf 1523770) (lf 12819095707) (lf 12819095707)) (lf 31339772813353) (lf 6375989319) (lf 468430992672604198)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 990910679573102740) (lf 1062978719843958954)) (node (lf 1417261) (lf 5570617411) (lf 53332555767837) (lf 1080995317645164718)))) (node (node (node (node (lf 147339658756124) (lf 1085498367919390896) (lf 147339658756124) (lf 147339658756124)) (lf 8707709976289488486564) (lf 11953940561512800755778) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (lf 6863008549520194945170) (lf 8560262142083443753096) (lf 6913024035)) (node (node (lf 6644080675) (lf 123156577386536) (lf 6644080675) (lf 6644080675)) (lf 270248416591036442) (lf 62128917192781) (lf 62129454243881)) (node (node (lf 1035927981128999074) (lf 125358553464916) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 4362592287) (lf 48934106603593) (lf 110016824868412175078228012))) (node (node (node (lf 1812127763) (lf 2072701) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 47833655337027) (lf 6510338079)) (node (node (lf 6241361947) (lf 3309885) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 129207314768067) (lf 59930162520101)) (node (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 5839167571) (lf 132506789388489)) (node (node (lf 6789194545579406164104) (lf 131956025983066) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144030826654) (lf 51133398278219) (lf 139104127590573))) (node (node (node (lf 1243022086335799314) (lf 3195139) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 106114751783081) (lf 118211393151171) (lf 1008928926440472734)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015777091735) (lf 15906480331) (lf 1062977070778040516)) (node (node (lf 99517413531813) (lf 109963645616186) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 414379549934633028) (lf 131407546245347)) (node (node (lf 102815948431523) (lf 138554572243056) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 1810525) (lf 7449927759))) (node (node (node (lf 100615985488019) (lf 3244303) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 128106595147973) (lf 123709890961569)) (node (node (lf 14966841503) (lf 1753174) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 14027448519) (lf 128108608643239)) (node (node (lf 56628540137507) (lf 126456722931776) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 423386749323591750) (lf 68727060930667)) (node (lf 3288703013) (lf 13356277955) (lf 68725718556701) (lf 508967238281003088)))) (node (node (node (node (lf 13691617436) (lf 811059) (lf 13691617436) (lf 13691617436)) (lf 3154468903) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 120409073885339) (lf 3211559) (lf 120409073885339) (lf 120409073885339)) (lf 33538661834773) (lf 58829979607107) (lf 15504023779)) (node (node (lf 3422904355) (lf 131952670539816) (lf 3422904355) (lf 3422904355)) (lf 105016045559963) (lf 132505178595533) (lf 57731139051561)) (node (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 4228309039) (lf 119311441764553) (lf 132507057873069))) (node (node (node (lf 5570256915) (lf 8389361724) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 56630687899719) (lf 6376054863)) (node (node (lf 6241361941) (lf 3342661) (lf 6241361941) (lf 6241361941)) (lf 846776247694688404) (lf 1679437) (lf 468429893160960036)) (node (node (lf 55528894275619) (lf 105565330604086) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311931) (lf 6107619411) (lf 128108474212521)) (node (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533920) (lf 423388948615282714) (lf 9298240007368015970476))) (node (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 963883583378350274) (lf 53332555800609)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 810742502202319010) (lf 123157785346106) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557187741) (lf 121510599237829) (lf 130307900137643)) (node (lf 129204361715875) (lf 869299194036617376) (lf 53332555816989) (lf 132507192090799))) (node (node (node (lf 100066162565266) (lf 3227925) (lf 100066162565266) (lf 100066162565266)) (lf 3959840803) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 1884262) (lf 53330676293661) (lf 53330676293661)) (lf 12416639145) (lf 14966972619) (lf 127008828350631)) (node (node (lf 96218610196643) (lf 116561655005256) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 423386199232135190) (lf 59930565189709)) (node (lf 7315365933) (lf 15235342531) (lf 139103322218715) (lf 132507192107241))))))
set_option maxRecDepth 524288 in
private def p1835596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc2c84beb8012002c5e24be98d161a344e64be7818e174a439c8e510e52f961fc84ba97c703445564be18b4215a25efc27305452f763be883a97b71e1c41d4bd9851a209a5ebc7670ba92f5603082ba96af00240248b5697a71d9c19b4bd1809a02a25e7c00908b601fc2c84bcd850a209a5e5c68b0f0e2cca5e4c04906612f1e0a282a6978b0a5c4134abf8e1e2afa5e1c59916f92f063e686ea977f1c943824bbd869e20fa5ddc6c9104d2ee629f8b34976f10fc5dac51908e12ece145882697631a7c0ad87290db52ebe34686bc975b207c1644bab8596289c164487790ee008a5d4c77710752e9e00480a716ad2e9625b8a01065a17525d1c4210dae1be42014ba1867220fa5cfc345107d27de00289f711212e763f7876897370a1c1984b998f8e2e5e34986ea972b09c41514b9180a22e425c9c061057d2e46202856a971f2dd44134b8d828a295a5c5c763066d2e260cf87f8970f1dcc35d4b8588aa1cbc2d28494970716944184b8182e61bb25bfc59b16fb14643314b7b87260b225bcc14505452dde035804e96eb001c00486b096e714dc59a4b71849a1fe25b7c4110aad2db629b855696d70bfc5944b69886a12425b3c68d0eea1af25b2c2ff05c92d8e182882c96c314dc2ac4b5f831e1c2a5aec18f0e0d2d6e2ff884c96b312ec2e64b57897617525aac6b1104d2d4e25d85d296a31f4c3754b4f85f20a1415c4b4d8fa61bb25a5c40f0d752d262a08852968f0e241654b458efa20f25a1c5ef168314ec29e89fa967f1a343bf84130d752cf6395882c90af239c42b487590ea008a59dc5190fed2ce613882ca8eab1d543a984c709412cde19d83be90cf05a4376485590ce005a429c85510a52cd621f85769667104435d41cd838e07342df85bd011a0244598c49f093627ea464c8e511910dfe1fc84d308610df61bf801906f92cbe5968a7f0f622a42596c84d109618645564ac18a562b02595c04b00fd2ca60c481be94ff0dd453f4b2789ba136436b4b258fc606343824b219642184c3da884896432a5c5904b23821218543404b219092212c30a8a7e963f28c425c4ae988ba2ba258ec4e3003e18543e04b1b89be10aa58cc45b162a1c0c2c887e30fc22c5e03e802a962b002c22d8b138e062c4638387e303252c3e4dd85a313492c3658689850b462602586c5a50b5a268a585c4df08612bf657e8b0b121e1c744c34b0b8e421c6c48c4b098fc6206257ecafd13912c0e57f87b50f6e2c0a583c69f0db52c1657f87b30f622c0e509801f16030dd44264aff9092212c1b98a1295fb263438f891e95f72be44c4871f12352be63888713121d2bde07380f307b9284e3058a1295eb140427a881895e7114c3814a3f8fc628fa578c25910312bbe40d8aed845e2042575c213003d2ba63f0870295cf1dcc36b4ae5886a1c2a571c211003d2b860b482e495bf1dcc3fd4ad786f20ddc56b4add887e1baa56dc6a1104d2b66053804e95af1ec400f4ad5850e0d6c15c4ad3868a0c4a568c8250ed52b3e05385d4959b0fdc2304acb85f220c2564c0a7066d2b1e3d6801e958b0dc44264ac3884e1b5a560c7ad10352ab63d88aac957f1f3455ec68b0dd52a861d18aa0957711543814ab9846e00aa55bc5dd0cc92ad6395882a95670be44174ab1860620ba557c6430b152ab63d9801e95571d044154aa98fa61bca444c8e511112a9e3a28a7a954b03dc1db488b91ce222a551c4b70ba52a8614682e2953f10a400f4a9d850a0be41714a9b867e20fa54cc64d096a175254bc7b7003d2a563988a93860e20b2548c61710912a3e2d1882a951b16844184a8b8b4220ba544c5a510552a1e14282f505c52a163278590950712dc2ea4a818bf6173a53fc373003d29f614282f705c929ee182883094f3209415c4a778bba20fa53ac5a91055228647188a094e70bf44164a7185fa20ba537c30307c129b6392882a94d71e844254a698b5620aa278c4450aee13c43754a67860620b2532c4550e0d231647188c48b3f167c2c64a63850a0be41724a61911e22ae47088aa94bf09cc1a282a294bb09c417782a694b7137c00f4a5988221afa52bc68b0d7929561b6801e94a714e44114a3189aa28c2528c5a10b15293e10d81ce949b1b6c36c84e10f5e007a525c6db0db213842154a498a0a28da523c505005529160f1877094871a343ba87529483060c3988706947f1f840154a3d8fb61dc251dc68d0efa1d4251cc77d13d928de11d802a946b135c104801e9467135c2e94a3189ae2122517c3230b9d28b6052802a9457074c1994a298d4a209a513c07100de05dc0bc89e393c60012512c0510ab1288e08780f8944303541984a1f866203dc2e74a1d814e173a50dc4ff005528660b982c8942f1a9c4134a158dba1b5c39e815e93f300140a389f89427182400f4a1186d627d2507c36b06d2007a506c29314170a540064a098ed61dc410a8a0789ae007a502c4af003d21d643a8869802e216642c886894071f1c376485390a60012500c6ad096e1dba4ffc6af001927f602a89fb800a27e600b885311ca219a4fbc8e510a527d63d487a7003d27ce143835b066127c641289dc93df1e1c4f6c34f107927ae22a858893d310444c249e788962796258840293c7008c42b88e710e9278643a802293bf0fec1fc876893bb062438349db884215aa4ecc0c5003d) (q (ReplayFast.packedGroup 6 0x1ae6424884d06ea27d21f5c2731a3e1ae44dd89a51362176429f85951046155c5b085bd07d6014c2618577180a13b4460c4171176230442986970891301660285768d7309cc47c85391a4e245c48985d90b2a208c2ab868b08221ae448d890f1a561cbc175882c9a4f349c697c8f70b2a23ea693c1450a72347c6978d35138609cc411868b0d1e1a444de8d2705d620b4386872f130a10442ab86c30bae1dcc4244d2784e60a9c5ef805500a60ce41a0885b109a21ac2eb8d269a73040469bc85f112934d62ec853904e6208c2ab8b610b7a1a2c34786910822014c2bb8d3389da1124698c005118d34be0a285391346176413988231a56155c34582eb0822269c4c08d2d8e5e20b2695c27310460a9c5ef868f0d220154029834110a62154694c5eb1a4f104c2ab4d258d16208a691c995132618a44c84d2191162782655c33b1955347e68f89af0c72268a68fc62b0c62268268ec279059107560ea876c9a3715ac1fb858c9a3313e428184949a2f00341ff858c9a2b243438e897a958f078c5634d138a2e144443a4d1180c60dbc15d4d0f929e1df44a54d0d81d60432685c235047204d2684c18d0e15341e64387689a0b00a427f8d038ee223940f24d018e5a1c0a67fc90311fe305c4794cfd81ea021267dc50308cd2d363498b4c99f30e341cc893e99ef1f1c3a84cf581e202a2679cbe90efa1aea678c68d0d75336666c89d30efa2722677c6510a0e195401280f50fde1be42c64ced8a0e1fbc675c0250cad33a635786538512209a328c653004e1942673c6ad104d339607a808099c703d40434ce18d521c0a66fc289104e04a415c4cdd85760b04144816099b723a417888ec99b31ddc3c389c699af02a42e94cd5937617744d84ccd929632fc49148d991b2333441d4cd399a218842b34cd18ad6034c2b34ccf80f60b8a666c83d068a24c42ee892e9997099c1078cc984061daa663c3f9083a330265dc007051632ea662cb9f10761e1c4994cc3803602a22bac575059933063b488e50f85238e09288e2997f051452f4cbd8e1e246a65dc06119730af415d821102c132de25b84af0b8a10b42b348d991b220ea65ac5ab0e5e20c2655c27305e62de2654c38905e20ef2470c28f11c12c6625b8402962b16ac473c73b106123963b482090ee1238e102815e91c30a4400648db84f20e241788a1891b3257c2ee895c91a7050c52b48b984e232aa459c6a9163122c63548b14914f165c5b948a5845232a200bc8b9002d001645c8004910b22e4442402391b2008a441c8d9110521b6470886c90bf238442f485d91c2217234ec8e30d3921c6471887090b7238c42d489991c6226243fc8e310fd21964718864913b239c453487b91ca229243cc8e511391a7646d869c8a93234c2a4428391660a0a438c8b10505008e43d802290db21e4011401790e2005a435c86b002d217e4368016800b217c002485d90ba001242dc85b000929163578a4494a71a345294ba38d522e8a605c711181532ce0268b8e97971c545e54aa98d262aa2619c70f186532c639e8a9298530a3c6144b8d8e262e32592c6ab164928f63538a3c94831aac5204c5d8e762e0a623c20518b92b561818ad486030c046234a4f83e2293a5f2c4d317c932be39e8830995b05340ab81e69957207c13d81490d7932a61018268994f0a346174ca581aa1894651c01d0709328625a85cc993f12d43b74c9d86c22d6a64dc45d0e15326628384f91031325e40984fb1035325625a86a70fca1da2649c4b50a1132460ac81c0991f1d7c2e94c8d834e1c12645c0c307b532260788330990f1e743cf801e990b076c1974c8388ba1422439c8730045320610481e6972f10fc5cb42278be60d5c41f4225844e08941644c7f817e0a9263ec125065d21be00b88d910dd31ee31c853f0aed31e640e86ba814302840064c778eee20f263ac5dd132531ce33d881a98e3204c26e881898df03ac1ef4c6d90c6003a635c0cf003d31a61af8b7698cf04241ee4c658d16265a42bc85700092166127801710b222ba568cad1065d22f600b841510d6238c45e4c6380a20a92630c3611095317e3ba899a98bb04940b24c5b825a04ac1974c598bba20ea62bc205065d31560bb86970dd9314e26b87be98a31d145c14c4f83c60cba626c5070055312e226858c98931ddc4cd4c4782b62b52622c23f02d206fa5e4c2951791310e226858898830394061810c820f041c05280f8987f00540e04c3d8e7a20b261dc4df086530e61ef83d9019a043261bc4b3080530d621286d6958f0cdc19780c714111eee3d78ac68f731ee400e87ba918323944604c338d161f343764c31857a010c6084c2f83120b82616c71d16e130ae13c8399062530a60c782e8984f006c00c87bc984b18144268c238b9e173410a80c71462007a1d9c0f301ee29421d8c3b3004a0ec25aec6ab16b9308640f86ea983f186430b801e983b184c30a801e9837006c00e837a983303dc1da4c178a321f1c60ac7150eee1fda609c59516d9304615e82b901a2019a607c965067e25e2606c4dd0a5d302e3458b3298130bc413c83890591301e3a18b6288db11b4602c46b0cc5300e39a88fc980310444794bff8a7223e25fec95912ae257c4ae8bfb8b362fe629c8b6e97ef16945554bf58e6a1b7a5f9c27304e224f25f8c4db102d2fbe2d088f697db) (ReplayFast.packedGroup 6 0x34f455a882f05d616845c882a70d1201445f0856b0c2e10b400583f71a36162407a8cef0caa1c2c01482d903253646345814504e616846c8882e9b1323a40f88d89022d36461758b909b1f14643e487f69b1336246c6c70d1b1716844154d8991fa36241758a8a9b13051434682730b422e4635f8b91054d361e34c8d858a8a208a6c1c5db0a27144c3314d818db61b5c109815e9aff2c9c2974d7d849a0ef20f8c11703e2241258fc7a1163e307c42441f18b4220ac39d87250e6a1c3441781f1120e24c449c893512521f3428c87fd049a249c69a82fd126e248c6bdc173169907c613985a1105e0bac415870d03e2307c58f8d4112021f4c4638693169a1bac21a85890b1a03d432a84e71af60e3419d82a517be0c4418983bd0226086c1df803507de036c4f14d7b91d235a46bccd4f11d9350639288fe9a67274c28c898a963f1edc350884b0422081c36e876b0ede10842808b1e8937232442a43eb8e4a1cd46b38519139d07c62d0882f05d620ac5f0856700a21b3c152833910a1045e68f83eb0d6607c408b899f1372270c49d89ad0bb209cc100c5950a6e34cc41141179a3e045c4c88913134224b44d1853904e617646a08d611352231c4d3882b0b26208c2ac85570d321a6c0e685bd0b7e199402a8053080a2174429849b0e96023c583889510aa04dc0808341048e08026a0c7350e7626ac442cb7f1301045e3598d1f1a82358408b8937125624c449785370b2a17642ac85570aee15e42de85bf0cc600bc1f2849b011a11ac20b8057110a22fa08bcd6104e6045c2c98d6f1a7a35e429b8595137e231c4de4d79932626644cd853f118d045e47c811711f535de2028137160d045e1398d610a7e045c6bac8c71201358635087a11092212c36b84df0993035430e41179a3e35cc23486b3099220b4175869f0a7e09cc2bb8579086a351c383823910460fc46b08193058629cc478838d06760efc5ef82a501fa045c01780729ac308e434f800b0222048c6b086d910ae1e843d588c30fda139c22444c98a7e13242bb4d738b5e20aa6b5c1930016048c52544c984e613244cc4d418e7635bc6b5892b1a8235c629b85769adf35bc4ca8597130935be2ca859912fd35ae39d87251ad6264c4c18b73136535ae39d87250a7e35ac4de8b35130935ae29f82730e761acc6b585770a7e10fc4bf84c98bb213244114d6b8e4a1cd44cc8d67139e17645bf41f187d607c44824d6987320bbc6b2c1731a3907c60f888ea9a831c9439d8935087e24a20f8c1f111f521f639a86d883e321f42c981f1122635044b7838d06760bcc1de824d1ac935062c983bb1a6a26a441585930e1a1c944d38b4d02e6353c4a241f18b2616640f88983106b1cec41541f184e6152c29f8d411ad60e3419d882306220c4c090808d012235a46b7883505d60ef4152821b03e2016444088ab0d2607426b7c7350e7626344878d6d849a0bcc1de4d6b84e6353c486896b19f224fc69e82ef059205cc4bb4d419a82231c6b4c82b1acf1c9439d898890fb347c43e88f69acb26ac6afc735105535761778a1890fb21f447c4d5b87320b2a43ec87d11d1231e349882290fb14fc139854b10fa0e34179833b10462f7c15285770af20c4c09c802f07e202346a2487d9aba1a246ad86930d321a6c6af8725105620b42d5887d0f56231c36b84210852157c4288a7f04220c240af812316ba1c146b1c50508bd21f63a4853f0aee1c9429f854b086a351c38382390fda139c2808d550af2358443e89029ac300b4037800d031e23b26afcd5d0d261a244bb8d5f139e1eac39a86d7085220ac53f855f10a1357e349853f0a961f242bb8579086a358c6af89890b56109c6b04d5f8d261a6c34c853f0e42357a6b1c6930d361a6429f870d0e7626246afc51908761fdc43e874b0122170a6adc53f1ac6356c3d587350dae357c55a855f1091357e39a87ab0dae109c2108d5908c62cd46af4d638a7e15dc2bc84351abe1c8428c843b087e2f0c3338d590bbe176c06e8d470f8a1ff4121824910e9357e6af896b12f2109c39d87a10dad357e6af85ab084e1cec6b0c0130925357e69a898a9abb14fc5fe4d5b93a634d44bd4d5992ee34d44e64d478d3e1c9438148c78f561cd436c869f165e25da43ec00510a6231c43e84491786177c2ed8d47028221526abc87b10a61a640e84d558842100a6a1c69f0dad0fae47e830b1a860faa6a9c39d073621d26a1c8f71a8623e26a8c2791045353e4178d4d85fa23c26a1cd4311d5352e04889fa9a87350c474407390ae221c0394d4384e614fc6a188229a9321fc4354d4784e6177c2ed885506820aa401780589a87350c4824d4580b2214c43e4d4399561a344788d419a6a240269fc5ab1a7b1cbc4154d3b8d1a208a69ac6b90c32185c4fa8a7f109530162df8c050b7934ce2bb84c98992198a697cd2f11e9230620b8005117d13261f884eb0ab2155c029846b099223025fec27310450fae68f83eb12be25644b0892512ba256c2ec85390b2a2ff42ab8b610b7e16f4234840b00aa014c602c5770af2301406f8823012609d442d888c9a4f037401b80b101250fae68f83eb1256241c4988933125e24b42ec85390b2a155c2df85bd0822104c205808d012215dc2768c05104609fc42d8d33119621ac38984a30f02234a602c68b0d2234ca1f5c3eb11e9))) (q (ReplayFast.packedGroup 6 0x16404a82a901be04e42be857907de216a286cd4900b100d6474838d1bb2023c01a88f50a1a164c6f1450d87320bac476838d1a9e20b42d58bef11e618c41c6839b073a0d145cf8227107a17c46a088690a1935063c9878f1a8223f26f9c02f0a8615e2449c73514e5143644989e1020214343334df1871a378e1cc8d78806b16c41a28bdf027209cc152834107360e745cf8227107a17c46f1885510be21ec4408059006a208c18b8def8e9a07426f6c4270dbd37ae21385669bd304e44fd4de78a8600dc2bc4de58842159a6f1c27306820a9442f8031111e02526eec273068a368c1a08b9f062617d46ee8de1911221526efc2ef05e635e26eec2731b460a9402980949bb714f402985589bb3023c6ebcdcf11f537564178dd38e7616ba6e8c63f0aed373e2f68b9e811f023c4754dcd92721f3449a4dcb909a212c3db8a129b931cb455d4dc78c62369a047c08f11f537163e989be912302c443988910205023e04789049b8714ec29e88569b831a8436c4cef81f608fc1f041a182560792047ccef0342023a6dfc88b13ea2bfa6dec5911b7719340154db788ba00aa0d0c8e903420bcc4788db711d136e648087c9120536de1778aff1b8636fc3b9888b1b7a1b0c35e84110d1a27d44a78be9131622ae3978a72834306844558aff11162c1448187c913ea2402455c8ab034136ce1898dad8112173a6abc3bd049a240a455c8e9115636b46ab4db188221b0a6d7c5a51a7936b65ef8339067636bc4264d5790960ce45ef4d2b8f9a25da530c09514c20742690c9751b321cd43e6897a915705144558dc1073a36e2455caff11162c0c58289f50aa727243e489c6848325e43e4897a834323a40d086370c6209042a9489d8d1a26a231ac2fd11d9154e6d1834117be0ce419d884d1096182c6d7855317be0ce44258773067621346d7860b0682368c6de86bd0d1a1dcc58289f51b62274a120c8e9028205140d086310c6a18dc3138da304822bfc2a9888b8c162c022a9cb03160a36cc4d28afd0e1a2a22120cda3028204e413985b104820e6c1c6887713c2308c6d7884b06720a940298dad113909066d185b1048234846d78c228483368c13985b110960ce4152831300a6025444588f1077a09044f041a191d209cc1a088ab073a36940d08bdf054e0ce4426884b0ee636bc6df8dbd0d7a1b0c40e85531a5506861ce8da500420d046d18273028a04e46dc8aff0342213419c82a506260c4402980db01be0b2c6ab86650b26353c6db4d578bd6153442a8d57104506860a282730bae182c10081a116061dcc4d28b0513ea27244e38b7f0ff2261c0cf85a5169a34f44e24db99b4a23c21a0c34102822f7a455c5b111d222ac6d182731b720e646e08dc517be0a9c19c884d1096175c3058dbb0e1a36f45398db69b8b051457f8db714e61c346e2884d06ea36ca6e2c60b1b6537062d888ab11e136e62d888e91156368c1398db906722f7c1528313028a014c04a888f111222440808dc09b8705146df4dc190be17ac332859316f936e62d888e91156368c139884d1096175c3058daf1b720a9c6dd8dbd1b7f2c0c47e4dbd8e3a2c144814dbb8ee636cc3618553082634e669c86649b73368c0a28db303431c340d08a731a3a36de581894a9b6b169424b4db38ee62ab458189c91b631fe43fb82431a2536be3b9860b142627d455687b712f225ec4ba868d028a1c7435e48ab9b4609cc1c6833b077a2f7c152831306220904123813900a60254446888f115607446d6c85b1b5714ec34c88229b531abc0ec876a9b4f14dc2bc4da5867603f41df4da384e60d0c6d0c05505493486139838d06760c4c18882a5077a00c404a821b1a412276445889d03a20c5c01880949b3f1a843d286dc9b3b1a7c39186d89b371e2428b87f69b2f05143614cef811e241467788f49847213461188489b2b27d44254cef86163096302884d109208546128cef0f421ed400f80c701a2174c2b68d8d89fe2f92677c605109a212410a8c2519de034400f8a310ba6011467a4cef842a18142b4856d0b561384216801f07f22f9a047c08f11d507c60b98b7a822f1f6c381408f91f607c408b808f11d1220e2f785eb10d1153e153881d0a9e1afa047c90519de023c47c45db8a7614f442945138bd6144a047cd8d011e176c44185d916fa164c2d28663120223f447985191ac2350639a890296fb20ac6a788fd11da1c946b488fe9107265c4b6899b1ac21ae46cb87350e76175c417899d12fe164c5be45db84e60e3419d82f306262f7c1528311077a02340488139028209040e888ad1152220c43780590bb614e42de882307e6216a047cd95011d27de5bf8902811f35042c982731b0e23d429c85d9104616fc332869b011a024404789f702013506139882b105e365c29c88c71a8223f26ccc9750e4a25da6cbc99712da1c9417e89991ad2250a6cac273071a0cec18888f50a7217640e64d8d9b1a0bac41785930b4a23d44798d938a7236462ec8b6e9b1b05141398bdf067236444118d8d0a721c3438f882b0b4a25fa6c8c81d1b22164c69588f49b231a2c40e88f511fe34ac69e859b11e5363635e87731095362629c88f483e307c44754b918a8e216a0f8c1f1022e36245c888e89ab3212c426861913e92e4647e8d8d172133be31588f8972336444828cab1ab2051413985a11b16) (q (ReplayFast.packedGroup 6 0x212436c80d515c53a3e1b4836b183e007c27088489d1b3094302884d10920da41b58e8b89c2007a744c52d09293a1e1fb84669d0b032419a4e838662081c19b41cf843e04640e74e8197360cd41198c809cff056c36c4b218d122c8435d4e7d8526003273dc71d19e139e635e8e77903e0a8a65bcb670bf637fc2e78cb70ba513ce3078849109a0854279801f09ba19f434383d31ceb03ac08544f3819a0344279441589861052739c7a50f460ae415e8e7181a2007a72cc4d5003d27e609f89f8822f1a9c08b4e5586aa1e4c41e4b898d2209d441148af85f20b82127c7cd0e1e1a2c3c38a570d7630cc5c4883b107a1fe40fd811309960874060886910de22bc44d824f13da05226f8c0ed00fd377e3548ddd8d560032166c2cb04460b326a9c18905fe06f2688cd1114a9280e3498a029a931b4436984e49a0720946814bb98fb61c125bec58d0a062b32591c5a914e12c8620285668d3b202c34345b58c72269221dc5390b7d0d06130881681c3038447441f3822a07cc0e841c9887615da070c341006a1a744818b2101c216a42d185ad0b2623d447b88f31646190431c81c881c3377c2da8b9f068a178c1398ddd01c20c4a2dac65b0b6a3522590c9030d3a37c42d485a311ea2c84591c63f11ed1a761a282730d3a164c2d485a30b5a240c5918b9f107a3924189878d016e217c44788f511ee178c6a94b2391ea23dc59188f28d3b240c1a2883d0f0e2ee45be41c98a6e0d141398b9f107a39242fb85f50f0e1ddc42f886b10d2223c4f0882306220c4c0e480951af2000c2bd843f0d3916d61a28273173e16d41894d539af2369a591c5370aee10ec590cb9f1c9217dc2fa8d5286830d0447444f38c1e15bc343868109f2136441584810a610e6e29b8910868300d42798b210682275c5dc897c8683189c18589030682168c2d6839b1ce623da1cdc5ff1092213460d821506f6031c06685d10d0613d429843419206189c1858e71164639cc73a863b0c7a396473b8e55068232ac47e434184e625d40a2871d06820a9c443839b00a601d46a782cb127d39de1398e7706760a940288e669cef25d43bc8e669cb3396453689771a9e33e46b2893e9ceb39644b84e738c722ee44b84e718bfe1a04424884d1cdf0334736c21506f52c8659089049cd72f842b5860d1cc711dc1fb842c96cf17ec2b44b2192062c842d68e6315fa2d9c731cb210b4623dc31c8b0311f12c865908e6311fa39a638e850e9cc7368c4804b2385d620ba590c62716462c82279c4f312062ee44784e5d9b2a18544264d698d021a1c27c853097730bcc72c44f3806a240c4828e6909e62bf45b3cda3120223f4287c14516cd13ce5818e5d0d6609cc73684f30a1e16a42d189911cc626a44d38539118d143e1dd8b7c89e739b472e8e6904e613cc5398a710e1a164c2d4850f11fe231c3498b510a6e10fc4bf450f9316143c5dc89cc89e709cc73587c91cde0e641778d69059634744c489b300de01c42794e6f928225343908b969cdb1c9454788f704e61c9441682eb14e6397473489010f9223cc476839905963474037807111f213ce0b7816b1b0e13cc4f14e698b5a34f47328a711cd2051438e8da317d21af43ba8e6b939a35a44a74e69938a35a44a54e658b5a20d2580cb210c2a2c0272fc5a9105d368e35c86151cc90d061a08da31cbe21a254bc7b5152d143e72e8b03136913ce287843b093a13ca733c60f0ad1399635c8d9506e63072731cb031341398628d88d1802e2342048c5c30b7a024404685e113f5397e20987891b2d397653583751641396e3ba86ba9bf31a7c6fc4e59871a395e19d8d7c9cab25b465589969ca732ac4d84e518b3210fc375881d0aed393e7248e4d10aa17c43c6883a9c9b17cc1a4883e9c9700ac0068e01851e3802724c3471c8f1e3c41e4b8998661e1c5c48a569c8b1a5c0b686ec9c870fe4720c4d3085938fe6ff856c9c7b10fc2384e3b90ca21aa71cc089062d38de21b8e2c9bdf18142b44121824237ba71ac6d90dba1cec2154e338bda23d2718c7d7087a1baa717c4270ad538b62a085769c5709243c787f89c531c344184e2791c2209a712c7251061388e0b48c329c4314643e687f69c3f1cbc55d49eb8b4a27aa70ecbc7001935b619d8d6c9c3733d42e94e199bfe2f8270bc5ab1bd5382e70585cc9c2b1e6436b4e0f8dba34de471876e978f0a4441345df8bbe383a080c6650cc6037408085171a6d1de60288bc68a2b14543bc87f69c270a3c708c6af104d383e04685be95cb05a45724e0d81e2013a705c0f10ba521b6080886d112938261478e07896e0032702c1910e15380e24c87689c03062c1704dff818a01140324dfd818a15b21a1c273068537ee0b989ce9bf31c9c55d4c7f8f42213a1a1c34318fd37de0e1876a9beb0d1c41e81f506210e6e1ce839b13c100d601a88ea91a71e4c4694d5b84f2356a6f1c4d10a5d31d62c9882e811f17b463a403591f600d404788f91bb317745cf4d7981be00dc04a4035806a23ea6a4c273068a2e7c41e84cf0682350646a80b7062523562fc885f11a900d66ec808f006a23a4139834511ea352417582ef05e6378c18983110b6209cc1a28b9f044e20f42f881f51af2164c5f7886b10be21fc4478d409bc718c45f7882e9a93089c1398345173e17c41a082a5062600c42864d419bce) (ReplayFast.packedGroup 6 0x2ebe3a48cf28fd71e045d747e98522333a30fc7e900521faa30dc61b0036187a602c53f1809024629c80909eaf207c7ab4f718e362cea753c2f31d4d038614c80e0894b12947cd4cc787f6331a761c68d1f1d050617981408a27166c2894d058a0e34125a8c69316a1234e38988d29d531c547544e678d1a3dc2684c6ab1a1116763578f8485f70bec76144158b3a399a0fac3e7082904860fa81209aab1a8c6aa41a1846206827d2c4fd1fad1b2e3658fa49e6304947984df1809237c2812c49309ee125a579caf300553c5e0248f16a047267c6e389aca0430d84426501f8bda304a80ec00702aa304280dc34f172b0bb45ca501980a2157280bc293104d405631585dd0cc5404e0918706a023001c032500f850a304461880071f15403639a8a66a0171c846c75009867e3aaa803c345107940161c98f4aa00704b40c95001825a066a7ffc12502c13ff61b3884e9ff701441604ff983020b827fbc0070246304263ccc790aad3fd634881130d793fce005845e9fe300240324fef94e201fa7f6c5ed10753fae3188d709fd33a4c74384949fcf07e40ff83c29fcb218c0084fe38d161bb27f0c285115d371e2ca8dc69fbf1df43468b450d7a0ce409b82b89fbb048c0b04fdb8d161c4c5c04fd98f9230b27ebc3fd08c13f563cd88489fa70d3c13882a49fa314fc31c8b34998f10846634fcf800e02a27e6c3530bee20fa206c5f5081a155a716c2451c593f2e392882c9f93055415f4fc78aae20ec573c40515cd3f1619f883c9f87019c15f4fc186a20ef27dfc13714ad3ef625b85cc93bb1ca44ee4fbb849a0f0a7dcc3ff08c13ede1ff84669f6b07e41de4fb3814e0cd2468c77d0d791476468851c9f631e1c35d4faf8b5601aa7d6c3fb08613dc638d8f709f571c5459d4fa9814e174a7d3c3fb08593e961fd8f3a9f4714fc4114fa198b6064a7cfc04b104d0a0e42e82829f3b125474384969f371e8c20f87690a0a100a7ccc287050a24fc7cbc33f12793e563a18f9385fe20b27c8c367050e0cba7c7c7750ea115d641085749c83277c7204f8d927a35ec4b24f8b85ca3c041714f8981a62c6c7c3c00900cd3e160f1876e9efb0af415c80d11ef93e0e14382b91f030d8c1b2801e9eff0a2435282bd05721b6436d80d109c23df610a801e9ef71cc453d4f79907620fc3c6834910a93dde18280129eeb16bc7b9c01309213dc63ba8b329edf1a9436e4f6d8d421a9c4a5824f12993dae2d085669723138c06a801e8a8b15145c84f699eca185460e8aad1ecf0da44254f65909a21241b58aac9ec727d41bc884c9cef39dc35f4f61830e1c125a5c79116953d7e13083d89ebb1a8c352800c9eb70a247acc28b00193d5e77c827b10b53d5600b88df0f293d4e35b8e769ea3018403180aa9d373a6c2e74f4f8b2a3d1a7a6c2711a493d2e13882ed05913d2628b85eb1e453d1e07f85ef0cc93d1606880649e870b240b988fe9e83241c49a8923124e236c4924f3f934e35944ad4f3d837620a40db4e2d849621d21f2c3e51c5922f606a80c906650fa6411883b044e0fa42f885ed11793cee270842c9e73134c25c4f37841a09a279ac0c701513cce1bb8c1e9e6308140f24f2f86e2033c4264f2d81960f72795c0cf02193ca606480aa9e4f034c0334f2585760afc18281609e4718c433149f98826102c4fc44ef82161a0a0a1c57b09de15e209dc143027627ea790c2fb0746329a153c13f04ea0a9a78fc7411e253c762d68d3c9e371d0c4194f198d4e1f9c7604f1781da020278ac8010d053c4e2d6882a9e23175c5de4ee99dd20652787c22b07bd3ba611c8ee89e1b14fc7864ae180da2b82786c6390af13c2e1ca839710e93c2629f86290af13c1e2f68b6c9aa71cc46a94f058b9a3c0e28387689e0308dc0ca4eff8d121bb277dc2390329088e1118efa9dfb046c08982a29df708741de4ef984fa14f44114ef7805e27ea77ac5e3107d3bce29c85e30ab13bc6126834b8a321ff20a0c34b02820a8a777c34b05463bb60fb83bc9dd7078419b4e3b9c76003a443c869110d3ba6118876a9dcf07843b84ee584760eda771c34f072609c417682a30592067c76f4ee18bc62ef276fc34f07793b760f38334872309c4176839100e20b2a6f4c1411bd104f61a5813d054536861a68da0966f0bb41c48b369db71cc44184ed98e860c2276bc82f10561cf41844ed58e8220ca769c7c914853b460c987049d9f064c3854e4786aa391a766c5f510753b2e10f88729d930af41e282be9d8f0f9c2504dc380e215e245ac85f116a0d626d2c22f04cd0e2e1c58da48173370c1df80bb01722d826e1c0c1017a2d8231fc13f1b85089612282250ff1072631f81c89d8b18a45e14ec3830a0ea41734ec183c21daa75fcebf107537263ed8dc89d7f208c35a85569d7b03dc75dc0f106653ae62d18ab09d6f104428c87f70f16208c35f8c551d6b176c44b81489d671a3c34888529d6306f40e0822b04d13abe3e687f89d5b1e4c347869113f53aae1268ca89d5310fc5cc4ea7828a1c7473c4ea5904a0b4441487069d471cbc22f4ea18e8a20c274fc413081627ea74ec7e51a053a6e27f85d2908b1e4c1a888449d3316742b44baf828e2eba74bc7a50f46007a74ac01b00321f02749c741092d278e221844513c53a461bb8379003d296e425884906ee0de452d4ae39096)))) (q (q (ReplayFast.packedGroup 6 0x461a8c6c9c7169a271272dc9d713aa396c4e5518b97d2271c34989c4a2f31914326859d0ba60c7c8bc51898252209a8bcd0170d12213c4828cd922f21aec8bfc9c7138a24646bd894aa2f345fc1d19179156624d41278932a2ff45fc4ce51878b3a187c28451858d4a405a8c1c631137546062f689baa2ff273c4e489ab22fb14744e0517b928225444a7894d182e25228bcccd922ef27b441d896d0bda25ca8bac47f09b210aa8b9c2871bfd45c600f84af1a0d45be143876b0f3a321c83acf8120e945b607980ed066d45ae11b83b6810f03b40248086a2d3181c5f051678eea33c28b2c9d10bc626ca8b1c01b003a0e0a8b0c295066d457e34f858d0b16140c7dc515d89b2137c343515b84ae0ea41ef49fd94b2376c2ae89fd0aad45661bb87b31095455e74d8be50ba545567ad82bea2a718146e588490f422a5c06380d122a33a6c2e98be50ad9453e5b685570a7226828a6cf5b104d452e41282bca29301e42c851478d3e1ca48a2c14f14952b9e3fb8ae708e138ee07f8e3a9a971a7c3948704811b02346a55143846e064a8a0c37f0921437634f90dca27f1ddc5b8513d8d3e1c9c575513b81e20a3419b8c89040e079a89cc2910056064484149f18ad6334403247338e66113c4f8513788b6003289ac3ad22670ebc01549dd8d3e2772898c45b0e1544be1d18330a25b14c4343512b80f6377a894c22d102d28de28380f7146d449e03d8590a24b0eac1d4802aa2472064408820f04c9448644c886aa23f12dc84b511d850a0bdc87e511b8eee1fe288cca9b0626175c6d65117837e06f41058268a22b0a1417b9034a227007c2148566a2231aa4006510f98224436033801902c1442e1058266a21313dc22f4d49857a0aec65c8d4914a9441e0ae8f7d0db9163e228858ea10b191c84251058fbe096440a510385120032880c22b04cd43fe27190ff07ba033c00f820906660cbc62080e5052a17fc05550ff89c6083c00f80c9117a0cc4114829304ce1e6c0f34c6b860e0f641ed825d18d543f60c482e4a1f7178c2e04a5586de2952745cbe11ed603447454a058b9e173404f8a0490f30d3c11183bd05463bbc0cf817d10f2052a77bc3930d2a3bda87cc8230d2a2eaa87bc2ff002543d62d08588990b0da464250f38e8a16ac878c2ff106139d63438e750cf943be0c0800ca1db2a5c36780d10add2b5e5968ad721d143ae2d58aaaa1d3212c7998848a09317648244ef7869e0bb413882c905962ef44f68eef054a3bf405f84cf1ded439e0a682b8a1cb213456b88489ac71c146b18706861b208c1868752a1c7004c24741df83be00aa870c70b0e0a1c9c22f50df86be0d7400f50dd8e4e2bca86dc84d10920dac54b50d986d2307a86bc3a305c13ed60ff8fb49ddb07ec776416b85e209ec0b58b7aa1ab02ac00f80ef06d2434e0eb832ea1a31f743ef802a9e530cd419780ef1e51433e197833103b6433604f801e8e5b1cb43f084530e11432e3038603003d18a629f86291669234634688d0a19308440b250c79d22212c10982bea18b1df460550c389c2138c2b650c182b639fc36d90bf89c23df285ec39312f542ee2c38cfca17325240b989bca16f1a0434284db0a6142d610880d5070142ce10a8213058142c62f68bdc9ee71cbc7b950af93ea1daa7cdc2e50e0e3e6c38250ad82b60af2855c0c9207d42a62c590a7808601fa644c0f719114296389868b028a1afa851c8250e0e3384850c2390325427e3068611003d4276148800714c60be40218cb8a137166459a50998c06174a84bc76f0ed208d40f25095810603e2849c7690eda1abc848c23303c9423e14282f905754236304860b1d2236527b1cf6310912bae2138deb0dae1b6c66884e315d5422e3188b34a11305cc38c86ee9e370c1c78d4e0d904a03d4706508789fa0ff425c5085895e007c30080990b9d29963998a64a10701ec1744d0b829e342a840c009010140fe076903ea0ff032c085507d8eee24da83dc0f720ed41e62f1883aa0ef03bc2e75075813e0cd2839c7d3126d22e607b905890f321e444b422590aa21ac439889911720892838c079001941be079804ea0db1dcc28588108a3b17b431888a70b2a14dc5b68b610aee20ec41f8f23082602f422287930a393fa640c850b0cc506d67f481b5002513d627a8de2a0d70e6413c82cea0d3093c49c5067902641961018264a0c719cc0848c87102d41862d28fa4a0bf168c2c4505d805a214a82dc7d315794166322802aa0af1f4c7ed4ed58a5a3b5418380131fd141560098494a0a712d425b845e9d271d0429685ad1daa19f418380131d2612541fb8b0aa0a310fc827c7111579413649282791245412e26a84baa09316543148662968f0bb45a34e7b92ce25844858e7b12c5411e4b08145121533366668908a08b0bb41798908a0870064312504192ce1e1c4b0503f809202a25dac71b0822166c5da503d8e221c3c4c64bcb927224ac49a8bcb125140ee34586eb0e261c3c48f408f811e26542f189ae93fb14ec09f89fca07313d42688532a06f0dfc2ea85cd0192137c3125035830a0b82819c0d1070940c629b8f4ca05f0bfc816c33702560652815c537104540a62ca8b72a04f124c24a84d908613f5e11681be9f3703cc5244f8f847200aa7c2c07d0b1539ee3c38b8c99e71dd473d4ccf853200d2252c6ad0949) (q (ReplayFast.packedGroup 6 0x49441dc8029047608dc116923b102e4904321848109b23e9c9228743156246f2839d07312694916922870aa4a7479c2b45251878e48445918d48a49f10fc55e43c7a0f60f1c1dc8029047608b491a8816a37f11dc20c859f2357010c00643c7a422352483d84050e1a493c53884830ac6168432b850709f246ac3a1872b102e09841e38cdd237d493e3a0924d9c86173291fc58b0b1200ac03d8457001948466a4907b0e6e0ed41d8923b247e4844925c5a924794926030800ca48b11dc91c52118052195c90892450e8e1684923c2ff105d491623b84190b3e490e03d800ca423101438685a115661cc490889cb13aa248467989d6a42323f490880350d1a259291fcd4920f60ed491d822d047600a491f9241247b48f42b452418cde205a91fc65717c248f68f39156a47700a45f285cca4730fdc22f523793aa1f4c4e8523589021364297523382c6085a767c7311d9d48c62cd89a2a45f174c916c0a7001948ae1948826940705cc5014d499a9248a61bf87370ba6489e0538329240b00341fd88269a931cdc902884906fe477c8e184050e1a0ee41da92271986479c01585cd0c8a0bf43a0872f0e8a48948f482851a91489e1bf85d2a44b272c4ea868d1cb5488e1e48686a43b37c42c6520586fe174c902802519861cbc6598f35109d4816012837f0ba6330c202870d243a48141d4872f0e8a48028f3c04523cd48161bf85d30b9a00946618483046e3d04202870d07621cbc3a2918b240a190c72d921114c642740405205a40a0ec2910c279243f14dc463521d804a1d04661521b8092020290cc82f079a1a1a90bd18b1cb633648dc521599b220f2902c0250052482c2c68656a3fb0094014920b0b06195a661c42f0866002466151c3890213642195179803600741c04f4188ee0fdc2174737a2f241ec0158f41238647f439b51c38d4a1b4c90247379e8245e439b907b0056455c18f884f013e0a4c1d683a5045a08cc11d8405233a470c8f7d18b0e1a47bc3a18e5b2423336435d883d23e325d41a78932a3df46a48da917ea387467400591c321ce1d1c211801f02a2085a8e1c741102e13642164f41a2f21cdc83d802b045a08cc11d8ab900161c348f886a50da6109c3b5813523de2f94144828f22ae17348e180c70186213c9078d090e6a1cf441483e1120a3d0448188ff242248544b2891d11b625e290ac7c70eee401c909c95516e2242a908c93f129e242412687c72235483e2c0845ea41b09344ba520b85ae20ba8f7c00723de455a904c5a90cad47fe66c91ff1395481e36189c9138e26ec6c78986a3e347c48fec6af23f147c601287370016001c8ab80a923ce006c8ed842c8e6f45e400591f123fa1a9436992050056029407b85d117ca12bc0f1842b0ed61c9c39b87eea40b0a4c11b920383ba04d28fed1f122f2002c202870d06fe10bc2ce85cd01ee00ac1d6872f0e8a1d048fe9201a31645fc35d8cd923ff27543ba89d6a3fb213c18f85d2a3f7273c67989cca3ef266c4a18997133a266448887c91fb547c68f8873b23ed47e611d82330ed547de005843106fe006c8e151f58eee3f128f9c27911d947c6005842b0036134c8e1d1c323bf03dc07785d0a387001c66b5179a2f2470c8ef8483004e001c74d91efa3ce15a28f6d1e923d700d44b451e9806a25844b1824f12cd479e06280a8a3bf45e48f391dea3cb1c3439e91e4a3cf009c01483b923c31a948f051e5806a255c4ad8963236225928f1d1d9127147861478826a3bf009c8bc800b000e10b400d80a91d3547764ea8b4d13a146fe01a8925208e46fa8edc4830ad12b4e1398ad2a3b324d449689371d5224a28e2c12d104d470e00591c30d4a1b4c8e284a71c69475e48d896312ee35b449a51d58d261bb28e9c99d0a6e26aa8e8c99b0d26266285cd0b9122d47168e186d30d4a45e401480270016001c1dc83b5051e38d417e801b0152174432288490e7a471415c91cf806a23ba8e6c99b169a26628e5ca5505ea0ae28e4c95b0a6e25628e3c48308ee16228e2d01d22c5470e8bc8029004e002c217848323830ee453883b4a3731aec41d9181a302265a8bcc293145245e400584050e1a1d04395842d003a134c26c859d0b9a19348dc8137237f462c35f91b2a3731734326872b0a0e16743a187411d360c7c427870d23722b548ded1a9237746d48d951b98e8600a48dbc265102d46d68c591aea367271c4d289c5130e46c621f8b50a35f1afc5d78937028a24728d5c3cb102d467e4e387d3138945e61498a29052645e48ce8e9b063e213c04f832b000e10148d5864d09fe16748d784830e8a108c2b4801f2312467a8d7c70d20b7416c8cb50e7860a439a8cbc98f232e275a82dd18b19b2416c35d89c7134a27147548986a35b0c1415c505b939e274c4e489ab230e416a8d5d1791d360c7c04f832b0016001c2e684a7085a007c24187450ad2467c0a88064a353272c4e88921214a24ea8d3c1731fc546964d686311385460e8c189a4a34726f431889a6a34326ac31889c0a33f00a410b826b15aa01928cec6ab104d45e68c29178a3371bc44c59199887e26a28cbc9ad13aa3aa44e85195a30e15da8c9c9cf169a274a8c8d1910aed33fe67f8900a32323fc8c7c43f11e5461e4e7843f131906660cc8134a2f3002c202870d08620dfc21784d9090611dc397874522f2) (ReplayFast.packedGroup 6 0xed40ec84b511c20bf478085d5207e0b92905cc931b5200ac8fc8e1d001a482c94d4c9f9c264a820ecc1d900561abc64f529da53a0ee2950c0f301de0034148804ea53f2ecc006529da3f238740068085253720942e4804ea5330d1419f8926a523013c006528b86fe4a2c585527b92c248d654d8974a3fb47041e391fd01ee17143268e1d005547f61e384df1cc647f42418588a3fb137c219855f0b1147061e3927b0bf6157c94880f723824a4407b83c724f6432c302855f0aca17ec26f8e630bae193455c858d005608ec91a91fd07624a6420c8745251a3d6c1818a5505754a667318fa7085a1c2c413800900161d1c14b830702ae29541605235a522193407b83c709be398c93d855f0b1a00ac11d85fb246a432c3a083411f4e209c16e83b0a25308ec8945291878e49ec86586050abe15942fd84df0bae4a4420c8745251a4a4c1818a5519764a5e160929582a20032949cab307614a461e3928f89be390c945842ca51b00d44b2896117ba25a2945c0090b3d4a2601483b8a50f00241fc859f8b3e1752940c02701de2f942ea527b878e137c1bf8f4116163eb421980090906167c93d85ff0baa03dc94091c18cae00a48e052818b1a209c93ec2dd165547ee48d91fb138949ee20283c709be10cc2eb870d0e8248a639791dba316396c650d1ff10751cde34283cd105d167e06480ef01510f1e39b83c70b3e328436391f92452108483d91db250548a6650873b2502167c1e3926124f93db67c082be994348a483d859f2502328477e83c70e6e49ec7b651db9dfa00327b6ce4324f93286914859f078e1cdc202823b074a08cc1d691f91e3232848ed8825014e12bc721833509060ce47c0856900be007c1b487410e8a46a441e92850f0e3db44ba89331dc62462942c951123e25ec7718938a507287400652818e6e0f1c2cf927f943a3ef40065229a452167a93eca3723b549e63a0872f0fdd476e3b6832b0ba5328611d89df0019167e83d83c70b3e1b1c8fc87371c8247e465051bf81ee3906682802a99433284015459f8b3e1cdc1e3927920f6488c8df800900563a6c28391e723b639028dfc737078e49e483d91bf24f7106400651bf9c86174c054801b00323e9c84b4e419c8246fc21652238b9a173c72191e723b5167e39b83c724f241ec014823b046608b470e89df1c8212bc006848308ee12042b491e700c2010c02f85cf0b3e007c32b874502c6085c9118e74a4f30dfc8ef8e1d0056173468285071f5a46fe00e90929c3b08ec0ea9092878f1cdc1e38e1d237e213c1b4836b003e134c20f922ea4ab108491ed22d22ad46fe39b83c70da638748df923d0d8e1c3439a87250e7a1cec5ec802b247619143269245a32e48fe67f91d6a47728746a485cca37f00a4119822d17ca3ea42e9800d063e027c20f923a9dfb00ac27f8fa890f33bf443c4e1d9092387491e83c70da61cdc8df8421084e10a439a8725247e0ee4014800d17ca14c42309221248a495432b85a9243149565f085a100861632922c725248a43d42d491e4a47f1c941d48d11164647942d08dbb247d488652a8b9385162e4a688c28505ea344415c51bf9c3a0f1c36986c70e6e1c3492a87350e4a1cf439d91bf24f248443219220a4f348f41dc802917ca1014181926d0672295420f8ab1001a164c1458ec900a249dc32188f5120a156c41e9263a3a614dc9315277a3ae49cc93ac9d512a627446bd8920a4e720fc2f6899b18ee2672910d273244224b2939cbf301c249c64b291c9118e258a910c925124624dc4959221126949be6f88590a4db0b048f385d2a4d7258c7c6cf8d1215495670e83a9247a0f1c36987370e4a1cf439d926b24aa49b445c91e4a4db0bf4807526b8d8e46fa933c5350a11498626983f90855497e81f85d09e7f251479f8912a3af27044de89bf1292280c48b4e1da47a0f1c36383b1076a00a45f28e1d109e174c0638bc70151387639b83b1078e1b1c8eb84211c3948ee10b801ea3af48ec313923d076a08dc1d883c70da60e1c38687350e4a1cf439d926124be475c932c96901c224ea8ebd26524ce475c93485970ae626245a8898aa3af49a429b91950aee47648eb843f01c2255a933d26b24d214dc2cb926712d6255c4948d6d121d49ae6d3926992b60384496525f85f2497a933c9ab230e15fa932c99b12b225b48fa899ca4c71ddc4d45261846e0ec432191fd14c6484292fc28518620b9291dd23d24760ed292dc9650eee259a92bc97b182e25ca925c96f12d625dc754897aa47b009c5f291dea44f09cc19d8312a42347ac90380e112ca255c4b18967182e257a903c939126a24a44988c17126d46fe41385cf0b9a01346a443c7878e1cdc91391569a930fe400643c79092352483d873724220f1c91e83b92476492c83d923d077200a432b8be1237e0ee401486570b422f842029207159a429c2c652078b4247fc386873124b6495c903525b8ad2429c0309251a26e163291ecb2324a241ec202870d24aa48f4241856305fa496c92ec73120b5496e8ff86c3026e495c92cc285057948f683d923ca4a7494c0065257806a411e82389248d871b0c4c389c7123226ec80589c8a4ab0ea46dd5251a0f6494417e92550906493292ad2450ad20fe4721800d0e8a0a44929c0431f154946397924ca48b494c2e843c7a42241ec202870d078e))) (q (q (ReplayFast.packedGroup 6 0x38449b53218092003283ed07d12714c7e4b4895f0bda256298ec963071a25da98cc0f526314c6e1c98954a63303b42e8531781862f42782c4b51e093876129821683bf077c70e4f03896a3c0a695cd2b12f50d0e1a188d4a62b031c5e85313896a19142e64e1d8ed63e3c70e5199939a262c699919908e14c464de8add130907e63fe81f90fed088618b831304420742987c95b26062e7a986c34f12a94c1e4a08949128a14649834c8b818e322a985c43f21113cfe4ad894512de0e2479f530992822cd44a65307928238f44a65305933226444ca909b12fd3cb60688f2ca607268c2f68990a6034bd40154149a242052297fc97b07122542906d20d123134260158d0900194bf60bc92fb80de278a97cc64725cd4bde2f689bca593265c964899ea5eb1da411a876ea5e72c2c218837f003600742e98e0b207e33d4003858d19da195c978c76d00520792967c5cd096a15a491192cf25df00943f752ed92ce2e7c49c52eb81460032974c787200d4b9e2e8867f01ca02a2972c18524360ba2971c94b049e2542970c24f12f54b7e12b83d8a5bb401c49852c9933a093c4cc43c7878e455c9648568a0b3191c82c52db92aa0e4c49e52d9a356163296bc6af03be1daa96ac01f25a7017c00649ff8b1a209c03d89fea5a3173496485d2a59f173c4ec80451b520032826cbf320994b36170800d031600aa965c39912854b2607891e69c97193432787e91c954b1e4b4839912a54b164b08965208e1a3435f52c392c20e344ba52c19c8610b426f85cca55725a41c6897ca457051449d4f078c0a2c2a626cc4107b92b3e2fd8b0a878f1734911802717c9076693d883f17ba303a0d9c4050e1a0f1c26f81d9159e0fe41fd8c4d250206cc369841b08421cd4392873d17b23c1c00c92ab00560edc63086250c8a48aa95cd2b924fb49f43e687c913994ae63fe89cf256f26344d58b9713a549f64e787d313a53c1e2eb8a13003e027c06986010baa3db431391d724ea472c5de9279074a00ac3268d2f11ea3c1c93e527992da4a1418dcb7f12d506ce0ec8acf189a4a041fd83f707f2002c1e384df0bae101493c85650abe181420c831b23fe06cc01592bb256e20ec8cb52b797b23b3c4138507257106ce5ec823b046e1c2c3a392b7036620ba95bc3a51eda47ba18dc1d9159e0fec1e3927917b2432c2b28c4d2502002c3a192b7076e0d7418d92a702c6481618182ba86370f1c93c90cb03b22b3c1fd8bd9189a4a0495b83b704c2002c004831b24094ade3a1822d104e4a9c18d527983b22b3c626928107f60f1c26f840508661d043a2872f0e1a002c93c85d7256e476a95fc6450a114ade5ec8c6106d20edc95992a7104d49e6509801f013e035476e9200959f07641e384df256a4adc56786c70da61c9471a929321952b3e95b83c709be4ad40ec85d7080a10c4216860521961d1439781db252620943578acf0b920cd419c8f8124f14af61d6802aa4f320fc8d44acf8eda08ec93c8507159e003295bc1d9256e1b1c95452bb9b7643d295cc3290ba94ade1e384df256a175c202870d086210b43029228a54f0a1c95352b58e6a1d0421652b3846608b410b52b18eee25ea76ec3ad051a3b72626c3fb07f21dbc8fc89df0656175407b8c4ca45748ac2ea52af83b61dba956c50900554aae116831b104d4a0607b9280a5532834413489d913a2692953c29302c54a9601590d1096a1db27b6c2871ed94a4e8fc81db237f1dac3b784b50fdd327e4a7877712a10c6e193831b042d07661e384df03b21b1c3698c9f23f246fc39e8e350bf63b248e751bf801646fc2cf52698b8a1da428387eea4430ae4160828b00cd3b264138ce91eb1167e00484b70b3d327e0ec86d30d8e0f1c26f85d7080a327c07b8ec90836108439a873d24d24a4c32286010cd600ac00f8233045a085c9108ab314aa0ec2949c72501ee195c8e08bcd23c949a639e87350c4e175c321929324d24a8e5e6929d91ea240c01a895f25372dfc4ab52938e7a1c9439a862501a603549088bcd05820c0c1d8528b8c02007a943c0f70c9a2ae4015823b0e1549f64c089a31352269c60b89aa9d93327c07b83c703b21b4c3638ec90bf6109c2b2855f0e4a49f432b91e523820be492c527d81ee1934413846124fa163292dd1fd24b620ea934cb030761327e1e39287193d4886944922124d2165c4ab80e112514a264ac80e1125548865b69268a4170be480751fd973e472e49c8ba9126d3c0606980d5057d327e0ec86d3078e137c2eb8ec90bf6109c2b2855f0c0a3c0439291cb0762470464f84610b1247928e5c6d323961cf401a896512d22ea44b351cb9a224a4a8e0c0272511440e17b92589e031cd40ec4ec983b21b4c36383c709be38d21e6c3cd0d09327e7648c9f2205390614291ca9c3b04d40064c9f85163b22243c99f067e25b20ecc3c72382327c07b85c51c3a076462689de83b347041e38c9f0b8a387407b8e412196076430285650bf6171c8fe84df085a121c3a0865707720ed40068c950a0e23843b6804f1e62080c16b82df244206dc8f64e4189be2c2c7d6800b1c81327e8fe91c1078e137c731928f0906120494585fb0c0e159430290cb08321d0464f87450e5e3c04013802501e603bc93c8da9001a013c14591ec9e03432c1dc823b1b524a7264fcc9f0e8a1cbc905823b24f2) (ReplayFast.packedGroup 6 0x66623b8c57271a434c8ee8a1d0b9a173c91d90cd145e2f94192919d042200a40cc92c124120dfa0ccc6c70e7a06628eec84923b94e864df8d3313a64e7e93e87fca73b27344c589a924fa2b72904c4831e8a15a28eec47721a64e346c685d306460ce49ce919d064a1014386920923ba396e8c592151cb5477619c870d0d8e1b4c392813502d2464c8ee939b98ee2402904d38d08ee315c6c685d3013e382c7d484050e1a1cd43a087430e5610bc904864d237906665ec8198a41301942b48be12411434e9c6847703664e6c91d90cd0526434a9cecd8d245d4e6e6c6922f05260cbc9ccc133104d4e3e85c8b4ca71b11dc9c7938d143a17342e78a05145e029410884b5001a1abc0ef538d836611dc9c6922f036611dc9c68bd3272f282c413539594162b6a9c7c4770366313c9c79282a7270cb43b7538f836611dc627938f245d4e463b7832d104d4e3e2e58a0b06614e362ce85cb1d4d2f4e41285cb17a5313e1498c4e9d4f0a4c753538b92361f4c48e50cd8b9a173c26990cca713253c1c98978a70f029419b53858f921fe29c0c5030a0e1c2a9bcc2930d56480c0c6802aa6ef09c446352579316422c4df4d998e761cd4359834f1b32495c4b55319835608f2915d22b124142f685e8950a43b25dc1c9894c9f774cec4ce4fb1869e31da7a0c9d312f23eec48e4ea783c60cda62bc47703660a1c7538f4109be15948658f8118ae3db27a0cea708ee0a1c9bb8f410906158c4148e43057a209c7d4812900193d0623b8ea7050e15a403093791d4e15a4030847726ee0a1c0d98f411c8610b49609099243a3ec4006521d8c9a118498c921c9f63101423b8ea71ffa4ddc0d985691e82390c2ce8fb10e86018438692f1153a36a27d8d18b0e1a47fc7d84f4180c2018c7a05379a33a00327a0c28708463e0400f90d300193a9e7538b0b0e762c6a753c47703663a9c7d48ffd080a1c349bc8431085e470c7a0801d0e821d143979381001a167490b538391f617b44cd53819f520a1c9bd800d0b3a462c30f92bf00560774197835b04da49f48fd886704794dfe4d389131352415c4a2537d933224444cd905712854dee05286470ba14de623b9377850e4d529bac287104d4c6654e82f926324b329b8c98b139a26a4979c43f0de1480e901802aa5cf16740064f078ed24bd43f74ea7850e134c1bf8f810da60cbc5cd8f6d014e27640eb8d4888ef4d9423b8f07109111de9b281b325ce4bcc23b872f0e561cc4721842d0036007426f937122c64a5c4148ea707b20f6c133802502193a9e01a932512c2242c4b49041124a25541a78ea6a6e700d4991932512c2242c7348924a6e31cbc721842d0036137c5e88731252e158c414919d19711b0e361813705724dbe19c883ca6db402c4e352f1a632020223bd2f325ce4d9423b8741256a390c00d801d09be4a5c2d085cd0ba6382c67a8657000e32cc01487dd26d533ae0148cea88ef4bcc973936508ee390c216801b003a137c94b85a10b9a174c7058ced19ea195c00392f119654dae0f2876ca52f4b442b44fb18d7623f223bd2f326ca1d148f68fb125ce108c3a293650606295465d84770aca4a5c8654fb18e8a4bcc9b291ed0e8a120c9b28ab308ee175c9b48ca10e8a120c5599369080a1c347d8536993a2272c4eb892112a64cc63e68fda9f633b2434488fd1f624cc2967c24f12c111de3a2848315664d94202870d08ee36a693a8901175e45fa23bd2e70846120c2b48063003e018423b92f326ca4b3c6d48ce925b136a60068ced1b514bce9739365159e16a45b392f30e5e4be2962d323258a33c49b3c0e112654d460c882e0a5e74b9c2d48b6726ca2b3c979874125f14bce97385a916ce4d9456792f325f3390c96852f3a5ce4d943a292f325f22c8c73d52f989024b9c2d48b6726ca2b3c97c80cb0d0d4be69b292e709022b3c2d48e74a5e74b9c2d48b6700c24d94567935326b54b9e9b2842f0e821d1439792e723da4b9c9b2842f0e5e1d143a0848325e629c473dd2c726c239ea979d365085e120c218801b23862c2c73a52e7a6ca10bc3978741090610c400d8f4106fe2c2c97385cd0ba64bcc6598cf4a5cf4d94217872f0e8a1d042418431003a006c1bf91c3161606cc97c917925ce4d440948160a5f3120c55852e796160dfc218801d003645e4136935102c2049409180070ede4be4973861f0c8a08f40155199a3ae46645a88b4d26ce461c4d55367a60e4d040b9843f12254d9639e87350d8e45349b152c7a09a2744490893b12a64b1c6ae536391de4d8607088eaa6bf16a48e7535d920e2e04491535ba5a2455c5f2802723cd4d6607088eea6af25e44a789cd11b624725ced2f51e0a2e729aac6c7104d4d4e674800ca6a32f4496882be9cf739ec492534f938a246c4bb8cab12694d360938826a697247c4bd88db12a14d2648c8975268f236c4a55345850a0be492c8827025232e29a1cce924914d064c58a03121d48c65e888269adf35bc4c0923113214cfe97b8998a67b4c0c4d6533b93ae17b44e052f7a5ee274299cc5ed12092f462e98e0b17a14cde41f9299124a2ef44aa4bb793a226b44eb89c3176e263a986d299261a249299ad197266720fc41d8c0f0eee4cc64b3932f953625ea996c6430b994cae2818460a653401c49a532792ca2d344b1532592ce038449c532392ca)) (q (ReplayFast.packedGroup 6 0x1b1c392873d0e763fbc6768ceb0ed249b421591b91acd49b60cc85c703661084865922588ee434e0f58a0b1d053fbe39d873d0e4a1b1c67181990b8a137c2eb81b30bf619ac30086450c8e19b4215801f1e0e00ac005861f1fde4cd41298a7107ba065c103823c9fdf1cf47f790d299c706642e384df0bae06cc20287350e821d0c39592b51cc63e9c21980090016157c2b290cb0c0a338c32792bb1a36209c912926d268a01fa936c29705a620ba912c1d3050e46a45d0833299c7066439a84df0e8210cc3028565256a00243a1872b036610143869225237a4d1467193a4a44b066439a84df0e8210cc2fd8605219615943a18fa7256a1cac31385d703661c344ef8a011e061f1440381db040e081432b80eb07ba473c9a282c105d6480679f920b240247a2905c957121e26244a088db12d5480672888fea3d3270c4af8a9b12e5479611a82310e15386e1b48a2a83d70a4c0eb83368333066400483f907f61b0c0f585cc9b331c343a38d8f153a3b3a67ac5a90d011b0e42785d31c16209c1918f34878f30b449041eb9b32386c0cc83f907f63c1400580090366101438691e5004a0f1c0f58cf50d86120c3a2872f24022acc8f651d980ce32e2361c4050e1a10cc00d8bd12742007400d870d02c21b0c8bc8fc326e51b0e8d791ff244a0c0c36151afa3fe4c044eb4cf587f21c34369841b0e4a1cf420f8cc319ea482c607d27523ae49ac93b8c0f067e25ec4bb8c1712d533d61818a5524d9330e392873d242107ae1e391e507f2002420281eb2386330c3a2872f0e1a174c96891af24024d149b84cc3804a330a0f5d1e507f60fe400580090836107c01485310e7a190c386872523d2187c2e98cf5003207ac136823d02d2065c8c99327179a03848ec51e98ba646be67a91af018620a434343c787f20024210841923d20f1a912d1ff258947a621093aea3cb189c202870d20b249749dc93bf23ca4e846b3c70d080a4794912800b1ace4f0c39781951fc247a29e1c405244a47fc6c7828505f21b0a9dfc64d0c9e00aa8f2c00b0e7a1c940ca841b1ace3f848f253b9a0b20fe4004842108320f1a6c7d1ff006a4c8c99289571b1e257a92ec5070fd90f1e202870d0ba6382c96883c719ea3cd48b488290032497466e9372a74f191c015524ba6ea481a72dd24b12f136669df93a703320fe42e9809f1c360fec78281b3080a1c349e18e5b1b324ee49d0c731242d36661fd800b0e1a106c392873d26aa2f6430f8197050e0cb411e823f274249d48eb92071b3249ca9e1c3f91c16189c202870d0056141c32693c123724f0c3a2925ca787189c1fc8e0b0056141c32693c123724ee61fd84050e1a4ee28dcc3fb0e7a46e29e0c3fb07ee002c202870d084210645ec93c0a77f4e9c0cc83f90ba6382c70d83fb1e0a06cc9e193bf0052195c1fd83f700122f64413832327894f1e4a485ed12854c064ea898f13964c044e153c5988201fc1ed88290b194efe31384050e1a00ac283864d277e0fec8dccbd91acf0fec1fb800b1d9e101438692751ace47fc8c591b89acf1c348eb8405083635bc8cc89cf1ace266497b8b7ea78706641fc85d3013e382c70d83fb1e0a0fdc00581b3080a1c3421084191cb62f6401585070c9a4f06767905aa7770a1c1ad830327614e9e0cc83f91c16191401583fb1e0a06cc32185d3013e386c202870d274e4eec9dfc7450e7a49729ded18b0d7646ca9ddc3f91c16191401586430ba6027c1fd84050e1a434c9dcc827050e4dc68ff93b513964dc44e453b5a76a33c449b5371938e24cc7d88974a1a70fec005870d08361c9420f8bd90c3e065c00f927d03a608f411f820d232e0cbc14392850ff21ddc4e6891d129e05cc9b84e5b87f60fdc202870d0842106420e801f27721cc4128861f21a60ce472d53b983a61d1c4138323254e085c9dbc22f04561c2a9daccf11b2e24729d8c32f04520f629d3cfef23fe1c3420288fd23df33c44804fef8da6107c70ed0df1c3a007a70dc84903320fe47f787410e6a00248f784330036386a8f7c1b3033200241fc83fb1e0a1cac3a187410e6a101438691ef0b4233949d2cda9153a46f28f7c19907f20fec7828fef0e6a0f1a8d7cc8b19e93fbe42493a70e561cd40cc83fb07f206cc20285d31e0a3fbc5ec8827050e0c8c4148c4107b647ba7f7c7350e824e94219801d03320fe470585d3013e0fec78293a707ee06cc2028fef235e16345ec8df0a35f1cac3a1873500161c3432b802903ce4dd48d74fef8e561d0439a819907f20fec78293a51c161d0c0058433003a05841fb8009080a1c3456a91bd1fde16329d2c19907f2174c04f841d003e0fec7058f050e861cd41fb8405274a4aec413825503a60c8c9538216a74b1cac3a187410e6a4e929d3c84903320fe41fd86470c8a00ac97a93a727614ece4ea898f13a246c44d653b187f2191c3a087352762330e66185d2a7631cd49d7c5a9078d4eb647b93ab8b2e23ca9d4c53711ed4e9e0cc86470c8a00ac1fc83fb25ea4e9a8d7c385065e462c14691a9235e45fa9d3c72b0c861d0c3a0873507f610149d2c70d104e0a1c8de53a38d1a27529c6c3dd04b600aa98cc77526031f247b8522b9256051448852099f020cba8eec35d1c3b074c70e50d383a64c6410b50cda456272a782ce0b1e0a4c0265bc00d06ba313a62bc5a9196d) (ReplayFast.packedGroup 6 0x4b144c7532f887e2cd4377853721a54c9e25d8fa8a603100c00652c592fe17b44c252bf80564aee19484b10ba94ac61b48a12945b0a4c19b823d14593ece14a8fb2a5473ff40ae8a12a53b12dc20187690a0a3c1a946d0cb0ad90dfe14380a706fe2872945c44d080549e62e785cd013e12ac00f52778bae12642e6526d814e287474183310baa432c8f480d52497135431249e793ce0032244c68309121a02103c8e3040e057a914c8bd0c493b063ef8ec0a3d317f494551db9f4a1642821c4b50fba1da26ccc5fb0acd0d561aa883e9b1f180c7b646d39d06432a33cc4b10055120e00e904288ef245c4df8d7b12910dfe2ea84d51f020df65cd83350466079a169c2110709081e108833283670c0c65c419983da1cbc0cc84df19c6181c3928e4305a617541be903f085a002405480e5004a009c7d3800b1cc643d42fd860521961cac2eb81b306fe2804103820307ba47a48d091a510761e1c93d437f8e561cc439787250fda36621bec1ed0332137c67187250e5e3e9c72182d30baa181439585d7080a1c349c891ff1076275467889ca84d700ac05285d483db120c57f82d308ee066426f837d086610c43a28c0f06fe17542ff860b1426002c0048fad036610143868679207e02a401380251e0e09ac0f693731d222a7410b813722fe462c35f467985a611dc0cc84df06fa10cc8e38c0f090617fc3a2837f14263eb42eb84050e1a4abc5ec8d8e890719e423b819909be0df421984310012120c8e1837f05a640dc2ea860101520394342467988ee066426f837d181e3eb41bf82d30bae101438690370c02007c95791da86fb06641be85ff08ee19e49b282d30c160fe42ea84df181e2bfc39e800901520094135800b004e284c36986c71e0e07b410b8e91239d0df60cc84df05a611dc369867926ca0fe420d8c0f0e7a002c00486c70bae06cc38685d5019240fc054801f0c4a009c01280e51e0e06540f6837d216e20a41ed820d07bd0df6135821706fa298c9999274a3f73a447e151999226269c4d4894502e6475270ec9950a3225fa33cc7350da61b1c23b82d30332137c0d984050e1a1cf439d8e3524c200241fb8bd90baa0324052801f255e480433c85ff24de23fc6b791988cf3032430f870d0c4a47ec86f8e1d00561424285867907ba240c11f939ea44b2ea448052019f020a1c7e151fb8bae24148dec83f1076472c82d834f2561434e48881731285416e49b8bbd12f13cfe29292be9b53055c15e447785a6066426f8f3f1cc643d46d486050c0e101438690d308ee00241fc83fb0832175405480271e0e416a869c1991e7e36a430285d70366101438691db2196434c0ed8a009e7f066486582d30366108423b8d49014e003414993549b530b4c0cc84df0e6a398c87a87410e86390c2fd86052196159430385d70366101438685d51e7e46f481f8da9153a4a328ded1bd1f333db4143820524113cfe39a87411c860b4c2ea819909be398c87a87431f4e4ad42fd8605219615942af85d703661c344ef8a0125ea4abc3e287dd100e081c102802b01ca0f748fd8ab3057e0b041758f3f138626b431892009e7f09bc8fd883f1f323cfc9059217249e49ea90bc91b243a3d0a8fdd33723d5434e86590d3104a1abc9168e82a1a74abc2e490d29a9317540f58e83052a3522671c7250e5e10ca607c7350e8210ca567c2070edd0b4e0cc85c70b8a137c0d984050e1a338c56786430c9a193c1698c0f0e761d143978fad00563c1c90b882726e60a14661918b24fa45fc8fd86bb1fc61dd448e8173129d485e90b8e1b1425485e3869216981f0b4c567864f0c9a190c67181990b8e171431384df0bae06cc38684330d8e1b4c392873d26aa00ac7838c0f14262bfc70d92a31986482c8eb8b7f239b24444cc894302e64732661c91f139e25440b99192981f1cf4392870d0c4a034c06a922519862f341608303181d489606a80cf0bae1c3445e8287051a08a41ee927523ae492c5de927885a706642e381b321960b4c20c922485a706642af8acf0c9e137c9368e63085a3e9c2c6800905a6209a8dcc919130e4db44dd4fefa1be0cca169c82f05a601fa781c9111336265c734892a9acf255c4ac8b7312c52b3e67181990b8e137c2eb81b3080a1c345678a130bfe18149148ceb07f6359c21987450e5e49a47819373104e0a146c74f038e1a3a0c1468d8f9a5e45fc8fb8b6d26fd359e0cc8acf0bfe284c91483fb001633ac3028ce30c4e137c2eb86d30e4a1cf439d92691ace07b4581826b042e3a4494e4d6783322b3c3028ce30e4a1cec38685ff142648a41fd8ceb24d235bc39e85c703661014741828d233223fa567cce30332189c26f81b31fde2b3c6758d8f08623eb4219862500161d14397801919da49a40f388bd1acd363e5678ceb0332137c7f78e6319c61c342b290cb2452002c1fd841923721cc4781925d1d9e4f049a28d8e9e072b3c0cc90cb245210641fd8fef19c6189c2eb81b314023c0c0ed82070406195c07583dd23d347a4820898f135a2f0c4eb504191fa20ec8208787265d46e65678199219648a420c8fef19c6175c3868ced2372462c8cb939d17ba46ca914c1990b8e06cc91251b9833217144ef876d03b611da567cfef19c606642e284df0bae10143868acf0bf60fec82c843325ea48a27f7cce30332171431384df0366))))) (q (q (q (ReplayFast.packedGroup 6 0x16a467a94790ad13906a568e4105fa51cc4c5897f12ae14dc463826f04e60b8c170892918623f741b68f5ea8e7462c56e843f295e467c29b8597082215ec0368a9d23694b2e9658958a51f10445d743c98e1a1d0439a874329764a3c1e4918b28e626044d689a91322528c4d254bb8b462abca5cc5891f4a42aaa39d125295a52a2947c7350e8217ec540947301de4a3aa56d18b295a2b74a5bc90f131635ec4a054ada9621f4c21f891d2112253a1e4c7350e821c348e08b23079252b4a5ac981135a26a44c889a50efa10449de54ad8b462abc2c484fd215552963e989a887931cd48e08b2323161d0438694a50e821c341e48e4193aa263c91b8b96879352b439a87410e1a0f2472094b324ee262aa59d18b15b939062b891b28793470459185250e6a1d0c3a0870d295e14dc8cf94b10b2e10445b785d70d0604241e4801f1c8246d2a58c7d3131552be3e9899aa95b17f425385cca95725a4490897d11b6254aa54d18b294b2734a5289d0a94f2b7490547b58f6a182442454a5938a26644c494a38efa2cca855c5cd21561752a50c7b702a61b72909d21312cd527e28084baa93b4d2c4e7528b82b6440a7ffc027001212c405485d494c311ec7ff80790055086e1de83bf0436036c5304fffa5160032265c4cb1ffd526e499868b126952664bd833b1271525e2828501260152568f485ce96af47a484285cc809301245ab85d509aa173aa49cfbd0906494aa48c2051401494e25b8fbd24a6447aa47cba913994cd67dd9335267a4cfc7549382a8df1a84a374cf78d2633daa46c60721963a5c6cf82050ed5522e25a88e4a9131114a43c443144d52164e789c5267e2f6aa38d1d31aa22542911d22328e1520e7e2897aa903138c2e6547fa7ca0032821c6a1208551f64cc92f727f951ee2e7868301ca00aaa3cc0e523cd51de0638380a8eb13542ea54738b9e15b407791e6a8e3173c8f3856ca8df1dac79886dca51f4a3c911546d990e410aa35c5ed107d37de19f8fc506221dcc6fb46d38b8e1b4a9c1d38313a92dce5b989a4a8d326644c8924f12fd519e0ec931f23024e0c3be8fc512da42c44b95465958e0032a31d29910793c1635684b71e0951864e58a59133d517e4138bd7814e2f5c7d9545d8d5e1dac0988826a8b71dac4128336a51b006494653f9931e4cd49fc54598fa23f8c10e87f8a8af04046d3545583b65114500800ca8a71814426884906ce3a4427084d728a34b442b64d319a62111a4fcc68b13f1513e4fa860b289b284442649f994ae27e435d544b8a6e2ff2a24cdff22ad511e31888faa88b076c7d95443942609741ec4fbf8eea2d349c28169047e3efc0db5441842208340db4c8f813e323c83a522182ae4882a1fc051218d42368468f62a87b0034a1dc0a727d62a64a1cc3a7286f0e9401543e9907a0a741f45435849e2702a19c7e91ff20032972c3a925c950c60f18134a85f1abc09a542d8196033415d4c4398863d6aa15c8ef11e22a6c48254298bfa149c33e5427933a093c4cf54259356093c4d64de3902e378c3b6459d8f3a16721fac44307e9492e2ea80d32495508e1498334a8432d0c35f53f590164fd4556541f84660cc2a0ec4a7283a1392831c25b0fbe418a720c2f5050a007415d8e4100ce010c0a88f8aa83b1ffc284541b8c0a2cb47ea8849155a2f8c0639150a83314dc4a15417990e1f7c0ea5415a1be0e941ee454f8a9e208aa09cb7528230a54413540f90f6073a5a1c273027e27f45a188228c7f208c31f86bea81b2604318898483f707ec4d4540b931607ee3e981fb16a13fe61478ff8a813437c8675407830a00aa9edc52b27b527f620889fc968315742ab805516814fbe3cf93eea80b0d8c0ab82870571500e3c98347107950063579043280200aa7fdc1371ff5447e00586ad223d50063ef92d6a7ff1ab425b88e4a7fb258c9fdca9b12ed4fe64ab8a9b12d54fde8f48a04a7eb0334341459d895e1672936c0d3003d41be14a926d20de00aa9f9c6ad096e410c760826aa7e3027c2ea5075850e41d400f4fc18a563f029f7c36304be076c0ab8216a7db3a0c9b253eb814e0a549368a99066e193c9f4c1e100552b1e3578293158d4f9e2ce8c4f095e437a9f2c29524d94f8e3eb84450dd54f868658a04a5171ab425b928aa7bf0a1c7c090cea7bb3a4442753db8f3a06647e053d98f260d4441e4b1985ea0a14228844d224a1fa496647d98d5a2c620b8c1710fb23f8a7ffc4cf0d753f063ce84af0bfa13926ccca1314092e1e25784e4848f091c7e045a78b4e36620f6c70d080a2e1c0f64ec7840a3ffa24dc4130f221aea0fdcbdd11a22ebc5a28a3b099607ec06084ed09363b1a9ebc0e527ab030c08553d3828a234293bcbdd24ee28ea9e8c06d05c90c361868c76a79f01ec226800ca79b44941715107803a441a9e5c0610ad94f269e4815d142631fa9e4c2110f421a840aa8e91095e425a9e2c9d3137e34cc3fb53c38c8e173a9e0c5f70bea21529d7c6a1096e4a747de92538baa032474b51bf850a1b7415e86a30d4a494a739c6d11ce5152634a86ea800b00142a44ee99dd24ebc0c591be88f7164423d858aa7734d948658e3ea51b018c94653af82563ba29d2c34504e60c420e3c1c710a94e861428bcd0d461a94364925322954e7e36781eca6db437c897c28d225d4d9686585cea66b) (q (ReplayFast.packedGroup 6 0x3adc0d5873d0e764e7c1e4870d0b621284a5b927d0af6466475489008c6f1ddc480457b92ce274c34994708a7b35bc8ca92570d261ddc81d8c170c6d128693e92b7094225fc4ab8981131614dc349830d8eee0c32250d2b724fa0be4997857b12b6264448989a90d260c3429e853b16a2391467b851510b610f446584a08af710fc80e806d1d52266c2cb899b0a6e15ea80ec28505f24072997c2850ee61ddc8df899b13520554931843f0b2e52fc7c552b7a4fa4ada80ed01d1f154a866b7919524ae4cd45d45257a73a26a440e9256a32b35bc4d591d323424652677c6a119dd479e5958590a2070a2480e4eb783560f2475b5077810a013a81dd2c510753ade350939f19df4ebc7644c038d421b7494e8155253d2c663508bcc83570f246018b1913ae272c4cf87cd19de1d144c781ab209e10d482f91ae83571d144c7819d13961a2c1e489d70f9a25a414c870d035652ec4a989c304f23ada677cb1913960f244eb8c030f9a1d1c2d28589086a40ea58ccc0307924b3c53089c90f9a2c643a28987060a0f244e4870d297634444dd91810b2620fc28c8a9b06721ff43348cef12e92c661e4870d0e8e06cc2d2847b23fe45fc2c48fc500fa2c644ba4c43a35632e2530c3c90ec3093c48141ab99d21d1414288270d5a0034893807b1f4a118453185d5004e06ac8f3910283671d1c2d28589089a1144621847b238e27f46748827215629840cb91ab0ec21d9c0d983b1047a09b4765c20b041a0afa601cc031d9626b44e583c913ae1c343e6924f131e1d142d6892120ee47fc4ea8ab11fb225f283bc3c913fa4da2765cc0307921c34765907725421d148d952a18e1a1d1c8bf921b8b5a2aca83bcecb079233d2765d07711f90b1687c857b058a1bc2610c7cd12c225d4961833f1f8a2a6c610878f0f1a17dc42a86f11d960c4283bc68b07924b3c127947107924cbca5483050e8a1a2c601870d135626748e9898d230e165c7fd94c1050a005467488270d5a486c950907700a2175c5b0521b860a0ed40c28a632882486ca4a54c1953a52fe036857aa65f0f24a54874518061c34127868b135626748e9898d0b2e4cbca5ec4af0bfa1732a56c91116e225b2a54c3c9259e1a2c4fe824f28e1528e2d68ab09dd30a147748a63115e03cc8fc83b4976f270c4d68595131e10445db4c03920a0f2460192cfa59e259a8becd6f22fa2dce4c3899723062dca8bed425284e093c4c691a1114d39de4e489c723022ea267ac24f2946274a601ccf50aaa300a67ac3bb0aaa27244cb89bb2302460c4d28595107620fc3c7834928ad1556a129427049e45f21e4c8ff120a1cd447e87410aaa234c1e488f291a7168468843c991de0f242aa8cf50e861cd401a89fd11ee23a4345843f211223b22aac73511fa1d041e488d30e6a1d0c3868555295a52a4485895912ae2554492904708220bcc1a78e76a9531d0c3a094a9121e25ac6558928a97309cc5bc54ad91de1cd43a183c911a627f42aa94aca96b236c4a254ad91d223c446d88ec8aab1554477532f860629547fd45558d161d04a5d93db0e861cd4386932f2952243c4bf892904e60d140a28b9f0552155435f54a98d161d0c38688f511d623a40a28a58a65f0c0c52a89fd11e64cbc47b94038b2e23d2997c8f70d1610fca01839b0a6e4cbaa01c68b1ff62444997d08912853fee2088a591ff6156a966c1230019300e8c0923491a7300c3a1874111a62d2c01a87411806234c5a580dd0b5e2aca8f5c96b258a2a6a5a5c95b12b2255c8da895e81bb1d043f980dd130a25fc28e898081bb1a2c3a180dd0c6f245c4d1930b129103763a08d6f0d161d0c38692cd16960e6c06e933d26164f1a06ece4d280603721cdc39b1225037634591eb0c6e199499780dd128a05cc83551eb8d1605c48f5843d10e94b36411827912864f1c5b7528f8e8216bc5384a79850a449496648d38e6a0f243a1874111a6344441491cf19d227f49478fa50baa17340648483190e0e040b08a79212d3446a5c858a93fb0be468848d38e6a0f243a187410e1a52a401a890b12b2257c98f892512ae126e469868b0936166c4fe54a9860633a4688928f1f4a17542e680c90906321c0b0911f212e0034022914aa51f33a481b859124de1f6485585cf235612bc241862501aa33728f5c6eb0fae21d2688cce9050a4d144138f8b0d5a46aa1e4c8ff120a240438687410e6a1d0c1e491eb29464a3a054cd110c06174497880a901de2a72a51c7d324ed51e62eb883aa51f25848bf8035156616848d951eb87921cd48f589c5137a27344cc90b113a147ae39a83c923161d0c3a0870d251e51e4a51898f139649d48f582f914b204dc80754a38e6a519a947c9050e6a0f243a187410e1a528c9478987138e258448c89bb2302467c2cd917f006a0bf41428fed107e0ce415d80510f063fb43c28e4d10aa156472285daa51f1cd41e4874129464a3c4c590b113094a3e3868735251e528e4cd8997295e49da8dac631114d0f261e485fb0b5219f42b3880b03310f2639a87410e1a52a439a83c90e821c34a5d91b5135a263c4e5843f246e2af28dad4a3131625ac4ab91b5130d528e8d99479251f4a3c4805479933e25b44ac94739336265c8dac77d1f893d7e20891b49c83002403f43c98e861cd43a0870d29760f2467a94b51c8252a267ac5fb1502) (ReplayFast.packedGroup 6 0x2a0654088fea16717fc5ad88491d22135ca404f7da3661f347be895b249e255a7bec7cd0d1635bca3486eb0dda3df4a068981128252246d34f7d8822296498386bb03fa044c13c8eb510453aa6182874500963084304860b14263a449104e3f8c8226ac56e908d24f931262ff8c22950322bc142804b104e42346118b750c12182c509815723f5234e51885cc915f012c320870d0e8e234c45792b714c22a040b6847b0b4a42ac2c483fd09fa2e4e25d801b0c1240fc2e74a818b5a2d6ca148e9094c32bfc181888b06e22b1450985a7842642cc2d382b8915f234c02588af0c8249f453082f90e1a403c09b88f11502246448e877514ad2a0647e8b710eea2402457c04b050a234c32087470e1a274c8c98b5102d210d4531909d115e03cc04085a50b11298614282f915fe2b142718f7d0426284a469d08d009505b60b6896112164cc449e416d82da0e6e4dd8917266225220b6c70d11a60e6c9a3816d0f9a30b21cdc919073624243458d5082db4d1c0b69331128905b6386878b0f12236c34589430f9a18c429b85951fc615dc0b684431046371c01c8f4713f5234e4ba893f121a34ac8d34641a2b2284c87245a7808e019a025c04b11fd1206a4289d087930bbc47641b7989252b2054c0351249012e1e480a9009623ac39e93588097012c0db8a510b4202a42d391c70901169e02588d3036d12062b5804313e106de1e480a9036e1d1402591ed0bf6169c240868315020394911438188c61422162ce3f0b9d06de1e481b713ae272c4c789ad087e2afa0dbc04b07921c340db8a61130e26948c18e7b1ca226ea0dbc5fb1776488c7218e0a80970e043a281b7297619041c0874507923eec02582c4836f19041c0874507921c345c982c50bfa06da320d10707021d1405483c90e1a19048ff8ea920be168c21a8a7122b6272c4c78eb7209d456ea3192ce9d53324c93e915b138e27244c38ea91349456ea12824f131a461c8274641a20e0e043a28641297a06de21981b6a20f0f241c087451f7640dc0db86409f7721b47dd91af049e4602162c0a907921c346108c93209a1c3448192cf049e265c4c3894b134a39ec29b83990b2e10fc4a581c9058930862e785cd1f4a49ba320cfbd0e8a02a41e4870d11c23bfc5c991071926456c1278997130e269429b8597087e2cd40e486411841456e96791d3139224e48a4c68b17f9441ea5e85cf262614c4a3d802525c93bfe7de85cd104e3e94357912700190e061e480a91b5106de0db85d707020f248ff80a90e1a36a43a294bb1076324a6d4d32524ca4b3c127936687030f244368745070121b68ff82db907646ba0dbc5d701520f24386886d0e8a0b6c02594bb1b520c1c43682db009647a438683c90152175c3a294bb1b5209740db86af105e19dc00a83e107be510411b819a9d6f1f344eb4e7b8f9a27221c1c02725dd06de3a283c923d20974413882f0cee00541f083df042a51048fc81b70335012e3a285d701520f24386848317263444414804b07061b2699b890487072edc88f86af001a0e0c25a8fa509aa452400f8f2b0056035412b83e0870742ac2ea8591019231047dc838323820f6a025c015176e447c41381b7001a425c02591da836f04c4093945d025a1dbc28081b7045e1fba16dc86d0e8a175c05483c90e1a0bfc16d86c9297636a699b8c9393ae272c4c789ad0f9a493a364c48317262edc88f94331c4e1abc00691271f4a3ee4282909285b721b417f87450e1a36a48f494bb0c02097441786750cee00548ad83df07c21b241d5944108c600ac0b482db1926209c3e28efe97972f2c4994da985fe1d141e4870d09062e4c5db911f28660eac1d4802b096a42ac84985050b212ede27187c2972745f44e58bb7133d21b64368b9299eb094c11e4b93879202a473d486d90da0f242eb80a905fa4cdc932486d87921d1c1c085ad105d0e0605483c923d906aea539198815306ac1c0939f17764a3439e873b01520f2438688d310da4912329c6a50ca521b69cf8e9718050e061c0874503560f24386886d11a6462c2d891b3232e49f4a058add284921b61828745079221b472192c10332173420e87c30aca42ca436c74511a60c1494686c926a64f2c14580611b52432a364c7d91ffe11921c0c1ab079202a4386838122fe4da412792b68cd316ac417438187921d1c1c08199084610643e1821504262e4c9a9438187921d1c2d5856b00c233a40068ce7055a20ba054c1ab05f20a14334939f0e7a4a3436291072196007c7b593cb01520e0415c81551f16003425592f081530a1417c910721964f2c7b5928d003e1b240aa86dd09ae02a2364c28505f23e2c43680808d8b1b2436291be8cd306ac1e48669173316ac559486d850a00941d58195115d19a6334870d10da2e648cb4bbb8bf616a42b3486d90da2e662d08ab290db33d48d94669850a0be467489fd19ce1d14960800d27960184865815724b115ee48b894911b625ca250c73d05f20b3e1428bbb201d06ae48284a11d6e06ac39e873b07921c342bd80e381c63ae482f8435256e2e649ab896481c74adc071898b258a2ea2071d27d256e038c60b91d681c74adc4b2891d13364e0c4df894f153620fc2cd8d33073209e40b98349059e1bc43fe8b7f0cd2038c21e824310d94ade4e9891f1af625422bdc1ab0e7a0be49d044a1920a))) (q (ReplayFast.packedGroup 6 0x4d9c9d0d04d11ea14dc6ba52538d42494a978d2f112094e7635087990dae1b64930815d02aa425a9b3c6a10f321b5c36c926102b2053c84b5353a4c21b5a9a7c2ab104d4d1e411869326ad4cd60aa8a4aa4a7056c73f8a4b0f4a494a998d261265f4bd4798876ea60f16542f6896f0a6e3f1a978c8ef25df23d4972c8fb237e23c2962c0cf01f138f655f89d68a43165c71e41b58b5a06d441941c5838a24121e6c3cd0a4200aa0e2c1c511f93dbe13c8c2b10460c446bc812102f241aa0e2c1c511fd1d8617c882c838b1d840e2804b22b60bac47a92c505fa3a4c1818307151e23f482688ff11de4b944968f6f12254b160e2804b151e23fc47e81c522b64b1447b88f500964b940dac52d0d0a19f406791e90216009c01281b5103620643cf87f0a5cb4eac92752c5838a23d402585930b5a493a95cc263037e070409190c902ca0f841098c72a557098c0df81c10246066c11c8237103219ec1ef524f91e638f447b524585da23c26a0cdf51a81471e34588fc9477265c51d899a838b07148e0c8ff1b6624128cac9c3137650d44de506d86060c1c8f64db38ec223f2364d427132d071647d89051b6607148ca92450d920be461085cf0b4a37c42c54db3838a46543f9831511f636cc4b4899f139626b4345853710462ff413c893b05f2254a6d9ce332381071647d81c512091b26364885d8bda50aa18ad33f238d07160e2919506291b264ac896d125609cc19f838d1b650c5647a85ed0d91071647f9195248a071402588310b4a41b461041c5a32a16c49278969133e272c4d691a512fa4aac34585950a6e208c69490230aee09e413f82811e8e01b4221844512a62a74531885d10b608dc447886b076a35e419e80d9062a071443b524f9c6646543f991c0a0db0a142e7882723f6452c15d934502ae51da71ec68b08221c449278e3d0d761f1483651fb808a03140334a2584de208451282baa3b7278c2bb51c1a3b647ec8e0528d92762a6c49351dba3b6256292bd3a9104549168ca92358bae50aa911ca9b11e1488617f91cea3f7476c4829235153614744b751db933e2a6c4b651c1a382256a8e3c96327f627428e0c9690a3a25828dfc33f28d546d64a091b5128946568ad9193860645f618391cea0af26ec48b89bf20ae2522855cf8d215618927c6c4e31f19456e025882ca157035406783e09f1b136c40d4f6f868a2de2754c5af106539be38c891882db20fc4cf404b809630940b64e3f926a24ac4998c0b1251367e4d2892d122639a44d44b9392661dd449b48d39966234a5b9c933120e30b44934b4b8b5e20ba469c009293e1752244c213109505b6025816d091217fc5ad8849152e22be06385ce8913012c0b6873d0e764e7c38681ab1a2220a46e581b31846284c42382111b3e3dbc36e88250d46003423d8f0b006a3e3223dc07b1f1506ae58187350e7a1cec38681ab264a0fae78587cd006a242c4ab895f1de225520d5c73b1ade2c0c39a873d273e1c34250847b232a06ac48d89bd12ee0fac12692b8835749f492b8693035511ee3d08c028367372c3da8e9082db012c0d9816d0bfe2d6c42493f5042a089460d837b0f7a031c06685d10d0612d42448530844b2d6c2ff88d314fd05b623d804b02da08943a287431842344450988292156240a432d331264908960d991ce82db11ec0d9904d00961c340b6819d0e8a1d0c6b78865115e258c4cc89c5129a24d44de89a713120e6429b8e6f039225dc411833b05da34a405c8eef07223d4c11248afa09a21946b78b9316e521964e7899d13921a2c754416d88f606cc02588af0e822d2c4328f0b220e36fc0b64b4b9696273a457c1b300961d1c4578b0518934d3c4b1447b8096312423d82ff0e8a38fc0258c23142642ae47e88ff11f6005447987cd1ee21dcc4258e2328813df6509860b0c120bfc53f825d28860f841d5810c9cdf1fcc57f8dbf0ee649f47b84b938d1635bc3e694691cde42ac7be8b930f161e2420885191c7a50844ad50ab925a46d44944f7d9efa51a2737ce6f13093df63458b931ee239be92789a29727255ca25898088f738fc3f981b300961c343a3846908f63df42ff85ad16b612245388e6f109111ee23d85a500f642ac2c483fd09fa003414788270d5e2e4a7bec86501523c2e01a896290cb1fcc9b3896081531fcc7be91071b7e02a401a895b2392242c823895f12aa1f343188595049a15dc22288651e160ce4427877324253c2e12682f322b617bc2f58f0aa2b70934179863118263d3c2098f0b971a0ef43c58f0a90cb0bcc31885d71426304c7a781ef082621ac43280110349441e3f980a9006a4c8c734890a9efb1fcc9444e3f9c7e1d0c4814ea9a05626aa71fc1b3009638fc4b189cf160a4d3a71fc1b3169638fc3a093249c7f06cca5d91ce969706cc02588af0e82259c4e48939123e2e34655877315fe25ea457c04b0e8e22bc5ad85ff27ea2122457c1b3115d2a064b08ccf126522be01a8b4a8367012c38690b3150238fc0d987451d5223fc0ce8299211a3df20d9ce3f1502012c85986410e1a1d1c457846912c626644e2894d123609e488381b3139a29843ba8fd912ed441e4de89a7234614dc2ca88231a52371c5f4868f0d2201bc6df885712ee218c12682f11e8e004409d81a49c7f2a0402586410e1a273c4e488af0d161d147548e3f1319) (q (ReplayFast.packedGroup 6 0x1a8436b86d9026e106c6df8e2711d623c4476925786762e52054c0e322b623f4a4088ff120623f4234870f01520bfc477868b11ea5214498892d24ae30cc137816927a2371aa42c27324ad520682688f511ee14dc411947b8d1623faa3bc6a10f424f2436c5469938a51764de89cf139a515c4c4544b871a489a830c58b20c21642a1fc4010d6150ce26b87bca79f23fc47688fd0e1e521c7f152f18b4a162c9e78588a443155c29b896e98f325cc4bc945712d522be071804b044a31e43b09221105908962ff90b316b6212410a8225115e0dea63cc0e31846038c02586090c16284c63c8dcb03662a5c1088ae30dbe1a24351882b16361694a194c7981c6284c30485d722b6012ca258b6314c23a44425877323ee4bc441585930b4a2bf48bf8c790822482a978cd2f23ee462c93e92f10a6e208c2ac826f287d512e8c588fd289650caa2bc7751ee1512e8ad927d120623fc55f843524de175424c8ec3120150ce826925711e9456e071804b0c82456c7ea85ff091647167ca91ce89173f543cd884b142619042ff93a1041a204c3ef881b04222c14416882b0612122c0dd819b0d5e47128adc0e322b617fc5ad8849115e2ab20e2cdcb0f56071442486a3142608441068bf522ea206a8adc0e322b63e5432091cea74318243058a13155a212c1069192a3e7415c4de515b81c62c14320804b22b62fdc4168c23061218243058a1304be2ab48c9c81b192e14ba8adc0e30c824134025915b1b961eac4248a131056083410885af103611fc5fa515b91ea462c92b4cef8822255a0e2c7b50f562b8a0dac8890129038e02581b5151e456c8c9915b20aa0c1417c81b5009620ac2d291f3038a038c4e8942724e9038e82a81b5009620ac2d291f3038a456c18282f901c623fa0e2d15b05f206d467781c4a3e706d40e2804b105616948ad9055060a0be49ce91f324a727444c792750e3224828f9c04b038a41548ad82f91eee06d441585a5273a494c8f988fea4a7494c4ab51f3a3e64e844b951f391ea17b48f95055920a415447a4c538dae314c2014cefa926308458d8cee81c7038ca13d4270e321c5448f5427931a1c5c4874c1592fe26744cd851918294e864de93a926c3252446d8916a4a7258c9d4890b0e3249aa8f9c0152752240434987d3153625ac49f890d0e322e0282ec5ed24b5415647d85ed266d3dfe3e6895b107e0d1c1a48ba9107626a43b9878d0d4239fc36c886b1226057438b8b811c8a447c34a800d005a216a7a1c717122d2d262a18b489d0f05547bf4e4d9c9217b42ca86311c9a515a1a1c8ef23e614dc411868924e223ea0dac04b036a299c0da804b14e606d40e2834311de3a1c65893609d0f012c74393a111ed3a1e3508799039e410c36b85ad0a5a3a1c8e490549b5b3d0c4744343920a0714359804b0686494c3508dad12b2257c938895a9b5b509c0e286b30686494c350804b1b5a266493889bc9b5b0714359834324a61a8402585b11b5a14dc9388949138224c41cc834520b949c62ca85370bda3f1a6d6c92b12860d140b685d71b5a30aa929d04d24e2494ca13d33d26cf2e7c4965253a6ce266499f925313794d9e9b3892b133a266c1a28c76a6cf14dc463938323f94bc64d389ab12261c5c8cc4343a09a06d40e286b30096487c1a18999267e26f44d39253926a18c4100521f8d421e6436b81cf239e472678d826308fe206a1a1d04d243e07140da8243996200d20dac1b51209073e9b393fa836b012c1a18761038a4bc41a181b50096090c4b1895912b647244aa8967127a1f341c981cf24a6242c695c717175b05cc1788573975a2e020e7c95512ce1f347e6933312ca17d43bb8c77118e1a4c3a9835104fa09ec4378855115a214c0e784431551090e02581c525e20d0c0da865b284e25dc4bd896d12de24fc695853704f2208c46386890d2a1a5c4bc9253121a1c5c0b9906b0de201c40378573087e11144f188571f8e090c46785f50a361ff2a13c04b038a4bc41a181b5284e494c66d833f286633e440f827928e235f4484543399f2446619f9118a4a7494c2d68aa6a84f509c90b92631f89485ea148fc50ee6327c13c8823268e1a2473f41b5809606d447791f591e21d8400a93a919b647d44a68279242d4ea60ad83051efe07040de8259033547d647688db11d10d0e477804b06864ea44758f9301c10d0e9d492f1038a41348fa834312c647244aa8925286624f21a1c5b125320d0c4bb897b12da25bc49f89270a6e33e482ec83f0bee17d4723900710aa222443d8f6e86874a64350804b11fe0d0c4a2892d1f8a1dcc36c813717290d0e350904d0cb6012c2d883430a6e512c49c892311b63f1454d89070ee61e343c785d70bee208c36c8fbd10aa1a5434b814f20ba0032a25d04d0b62196c1a18537286b23b4a19cef710450d0e94c892b1286267441f82ed1f8a133c3c78342a3eb41348fa9270a43f47244638964a3eb41348fa897712da25bc90f8978a3eb4ea49d089ab23ea26a2a14c9cd23ea273aa13c99d23ea266a9d0d3a111fd4f5634193d50ba14fd64818901227e23a29d4d2f1038a012c0da93a91f2a4fec47b93f511fd508638c91b0a81b1f4c56e53f591de4fd447a53fb8d421e6436b86d924c234da9fac53711d609cc6ba53a9809606d447b93a911fd4ebe4769245a48a23aa9d4c82d0612) (ReplayFast.packedGroup 6 0x2c649509196a5cb1a4c40f868919f246fc4df8df713853b564958ed5293624dc0d593d1266146fe8df8904a1731a2c34480a919d6306485c864111ea4a3439a930725ca0be41428fe11d0e43040ca5307a8b226b2972c68b251a1cd434492e512e64c1c4be52e58d164a3439a8693103e207434494931cfe4d8467c859525ca254c4908dd105e243e2a49c7730f323f144ea528d939625d48df89baa17324ac76a81c52935071e47f88ef0152073c47a928d19d630640e390b9125a26ac7f087cd02d21bb43868760a17302a46758c19217223ac7f08a9d22a706540038ce4a1734a340548ceb183242e431382ff11d63f8454e816900da454c61989bb195e164c6d3515380da14dc31385950af142e649c89c1153a30260368dc6838f073c47a928d295a071c496896f1356251446d89130372524a0e3d4cb038e25cc4a48917217230220e3d4cb039e02a447a928d11d614dca568cf90c4e16c42ca94c7035651dc9a591531ba24d5c2bb8f490886071ca6694cf921a280c49f54cd99b62eac47641c7850209fc13c885b10a624fc4658f47038e1d52a65c1cf11ea4a3447594ad298e06e618280a919d606ac0ad8e87033606e479b82690572083c4128e7ea98f073c47a928d290e51c2a42c3050e8a20b29a9cb1913f928964118ba114494a36a568641125a14dc01a8f95209a208a76ac931127617b4946448ba22a27f20e7c0a9091652140e788ee8aa317fc3d08848839f1914313855111fe3cd4344868b0d2623d476a81cf0b2e24141a280e10e7a240441e877326a63c1a2cbc68b103a26944c385971669073e14c88fd0e6a073c4804ed58b5a3b540708c99860e3a822a8c5510bfe212447f868b0d2623f43d089008aa3207c32286470cb616c464c8551005625dc4e88219263a2a6c7e285f50bee37d49d294bf90de22b409045518b62189c32d8c99103e2074344864505321a2c34994bf298e0384a61873d0aa226b4a64c8a7131d154614c8345173e518c3b986d70db2498409b8f07055226a44c585511669531ea618735039e26a4a62c8a71315530e4d294c1914e261aa5fc81f103a191432394bf01c21d142d6883305fe2414a1a88f0a97f1a4c8e394bf0ee61e644ea8fc512f152fe577802aa5df1f3497754bd934a399c4d4544387a620ba987c74510554bbe38a8adca57315042a18d449dab1d046e7c5ad1da9350618392b91e352bbe3a0852d15dd340e12c9442993309cc4b6899f06762a6c1c68fc5099e3502245c0a9290a23fc40f86270d16122c79a8c9912b625644af931f04013266987848b0d161a4c64c88f519da33ac3448299006a23f439e8dcf138626fc1a18bc7104e0a3c7038d02a43f1f344814c99853223f439a921f120131be18382631932195c07b8c6e891723bc67586930d161a2414c848b19da00d49779459134a26a44d6873d0f422a24a5dcf310ed54bbe40e868b103e189c9778299006a34bc47e873d166a23cc9e88d74a95b4b94482448b8d160a6497781c523162a047ca874309154bbe97789049e6b2c0c6df918a981b206460688129967174c6598f34a61f4c3c4d64dcf9b9e2412a54c7c728ad529e7778e3aa9430bb44764d4585da2e54152813f1a8952563e3899aa91b1d147c9548591de521447a548991fa32ac47441c58e6a0714415548189ba14caa2cc837267a2a6c4b754438e86204a6ebcdd711e9226642a886b10a6226402982a505520bcc0a553a19a524a1c434888300aa1562943c78b028e295a7b7c3991edd3de67248f789fb31f2489f4f7d8eea3f62725c5ff1ef91b1e7258588815b001c056447b800e11ea362c6c70d8943fe07b90fe908f211c630524588b64a1a501c717140543ee29c90faa2a71fcc9224e8b97223a2a841c29121052c7e8a98b1ea2b3456460e90e498a71a8c6294c8f991e007a837c0a720dd422e2cc908aa1ab00649fb40ada1aa02b2279c5a909e537462228dd094f317fc9d0447b852211ea362c69f0d890bd617a8a78a82f1c3ca2c53b19722510a89dc3a527610df6143837ca1ff009489d4847908e43fa863c01d218d3d262ca8f489d030a1c74053bb8d4252329adc3a5277505c638981709f3300747cc53178aca4d6a943c6a9250d498e2a59262a4070a4c90150ed908e43b28a3c00b228d428e00590a2968f09c45a34d61963e358298ac019282d4916370927c9dfb3bf450e459f8b3e3ef2873c28921cd3a2e10a8e8a96bf1aac5af4d0b8d4a342a314c5990c51483e0c88db6a3b70eec922515b8d4a5282821c6050acd3e26281920e9e7315947c44dc186464c52072c0e5262d34461fc8f38972308545c8417590d221544f0817510a52a263d08dc08cbb03f432e91da8fa318cc07e866482eb1f440ba86ec915f1f4411186ec87d71e6482140e380620882054c0e3115e423447788ff22b6038c457804b07d602a45448903266223f447a88f311f634442c990b391d62d0e3e6868b1ee21e243c5870f168629621f5cdbf0bfe42cc5ad8849183627d406380cd1056174434185ad096a14c2054d15b01c622bc6df80a900964cc4a4483eaa6631a843d086d726621b621f5c9030b5e23f4a40883105fe2bf41f540a9a91202a2a49d48711fd5226071908d115d521e69788f511ee23ec29b87cd0c62371c2bb8445279d02a607188af009602a49e8c8ef0f42)))) (q (q (ReplayFast.packedGroup 6 0x408c831c977267e2ef2811c7f30a3a23ea80fc27110453dfe06e89971e6a07ec2eb9177143a3ef43b9800d28020a4c10c4e7b9cf63cd4787cf0f069e3dbc5a289be9edf17b45de4f3592da28e44cd4f0f8a3a25ca774c4b527e251b273dc97523022ef26fbc9911332265ca57897f0e2252ca577c9ad133e254c3c9c2712055086601280a50b9e175426a8ca50906189419a80d320de086425d800b03cd086625b81e3001907ee4b68bbd133d06e605486470c8a17d431381b9005623fc10c8a61060607ec364d425134907ee2bf86c90a6e07ec2cb8d5083f714dc2d68c9910661c340fd457fa5c6254a0fdcd510d161a5c48c8e7b02e615fc378807125f506e605486470c8a17d418181fb1332269c01585370f26462c0dc41fb8152191c32285f503f623d22fac30314e20a1489282e10ce23c3c01541fb8152191413f8a610606191c2d885f5135a269401589810e2207ec3c9c25b0fbe418c1f08a5527b631c22fac0a90c8a09fc31385f48dd329541f045f58bea1a2ca6045f58a6e35441fac8a71281077e0ef88ee84ff1d043c941df8152191447581df036609fc4bb89d115363f142eb877315de273ca1486a11e0a3c1c2578e3502b6246c7749009129909fe05486450c4e09fc3498aef07ea0be41a185f51ede229c58c89a88beb0be41a1881d132225fca018b3487eb09fc57780a9103e19143238cf911ea0fd44b789ad00562a6c7e2833f1f9a37d410c85f5297e0c421fac6270d26207432288a707ea241467c8627103e37d46fb86970d2a24fc4bd857f00de214c42d8f790bea17dc435457f903a15fc374906a9bef207c6fa868915363f1419f8fcd1bee17d418887ef043252fa1fac98b12f2275439d921684ff02a4322862715de09fc17c834307ea3dbc453896f135a26ac19f8fc518ee1dcc79a89a89edf26344c7896b067e3f1463b877313163cd660186a11c2b498478343f593222674977897e84ff2bbc05486270c8a23d413f896f135a26ac4a2833f1f8a31dc46d87731352244c350873d1cfd09fe70a86a10a6e229c6a89471104624fc4a98941050209fc54d8fc51f9a392439d85f50ee621ac36b8f0710b6101424c83f49c2b14dc6a8893f12a6327c7e24aef8152191439a91f50f2716b429688331eee3e721a1c5ad11cd077e47581df12ee1e4c1a189d08f2726644e280a9134e14dc323864500562a6c7e285d70bea17dc3b987870efa1e4c42a89cf139a1f7ca008f051a0600344fe802d1d6606e20efc8eb03be0d0e2ff884d1d2228c47b180a90c8e32ca0efc0a90c8a191c0ef896f135a26940158fc5284a1dcc3be89a90fbe340c4fe94b51225077e05488f50c8a191c2d8853706861a2440f868b0d2a1a5c8c5897513960cfc54d8fc5071a175c2fa85f70ee63c146fa886b10aa216c444887b005a3dbc006894b13fa0a240a681de868723d429b80a90c8a191c313865b15de385441188a7050209fc1a1897d1396263c4eb8eb71c7a1c3c2d6844508862a9c42b8921119e093461687fd0f12146a1a1c3431c9b4b844ba4343850a0be4015833f15363f1490a85d70ee60d0c78282370476298c96b806d1886369c2c98aa727553856a388d5112a6093c4a54aef91ea02a432286470c4e16c457782f90ec23e54386874113fa403c09b94c327662964a054aef8a6e354449f802b12a63f14453877315de25026b3c15b1d0e15560e081bd0456066a1a1d115050a0b8c7008ce7188506ae3508e1481bb073c0d580dd0d12207440f8f35068615544de8999134e4bdc4e885951d7e407c7f689c5080a1dcc36b87351806523c4e74555839e06ac06e83430d162ac4181882d1ba623f21a1c0dd1e6a207434480a90c4e24d4496892b1262526c49d85950bda40a4494873b1f8d037606e8999134e258c49a853714c227440dc81c70902273c58c89cd24fa0c320dcc9631aa2253206ec0a90c4e06e453080dd0686256c4ac895f12d216546b3853d259d0d0e53080dd068615544e189d7204601b4531816918664f444e5455594c236cc29e8a670e1a4a8229ec73b14cd0d0e5308905015203746768a6119d60d0c4c889ab267a2514a12883f107609e44d2834706921dcc3c6877710aa26a441185db28de04440cc8f7e868702a406e8ced14c233ac313855511ea14dc1a1870d0e761cf49cf8d6f0a7a51bc59a8773207515562aa86c912960c5629b8d5081bb23bc0e380a9062a195c28384f911ea29848068e4d134626b44d280dd10223b563b98fec9c9b23d429b8a670e8223ec6a891b4862b23d45308303015203dc07583db06722414a3588fa838f4a3c53941b9877602a43138925125a24ac49885370b2a06e449c8b351252071c5818dbf1266441c411948d2099071e4958e4d127506e601a874318dd06ae0548627039e16c40e3881d035626f44cc89a712c625dc49a85951daa273c67583151832371c2bb8f491e8e01b41f88a9d129a01bc34889c50372246c0b58eab10b60cf443546918d223acc42d8855111a0cf46bc8c2a9dab190418a41ab91de071c349868b103e207405481cf217233ac60c8ed523d64a340d5947723a226a44df8dc700da2a740dc9346a51b33ac60c8997134a27244dd8dc700da2a74a4351eb815233b4345881d0d1223d4983928d27a24b944b9897d211649c439d91eaa7a31d84386873b2543) (q (ReplayFast.packedGroup 6 0x27044df8f7d122d14a60b680dd0a52050267ec5370aee1af48c3870f0e3626221cdc9bd073627025c3c9c51392246438b917e8b3b0a1c1be8335003a006476392008a530d9c1438305235a0aec0ab92a082db03740a092f702da069e14386af03c64bec8b787dd0056029419a859d1f0105b60a080dd050e374c811848b19d64bdc06e8141050e0dfc3208dd3034e27f4811816d21a2122c05383b700563bf4741833109f22e448db416d89160a1c64480f71c1a34bc19c8bd300a23ea42eb8b6102d9122e0538bd7256217520d3c14125ee037414393ef2046029c0d38ceb03c217542579074834f03740a0828706fe4bdc3208dd3034e408c05383050e8620c42c9848b076e3bf49f283310bae189c19c816d25de0adc027806d1b4d122e06e8141050e0dfc97b86411ba6069c81183050e8620c42c993ef004e49b467e85af0aaa3e0c0288529090a1e745c385d716c223d20d3c6ad01ba00340d383ad0915069e98390d1060a1ab4143802b1dfa12d40d391ad22962e448d5876d063a2a720d3d3070056029c25a85d509f243443a183050d5a0a1c9528fb305761d748d58815034e298a952d3070056029c25a85d509f23bf4868874317224a9440a831d034e3f82983c3af00ee2a7297ec9d1139624847ed8952a4db0a1c0138cfd056e3ecc644926c99fb029c0278cfd20dd4bee3ef81e122dd4bde1bf80dd02820a1c6e986ad0d5e323c8ca800d2592029c2ca92e513fa4da497385ed25de4bdc5eb8b9b19d632241db52f7814e0a1c7c082b3095e013c67e85d4a5df452c0288b60a5cf3b1c0b082111f654b9618294851695323e1b38c8f257351140064c8f94263ff43d38c8ea56312bc7c04a338f862edc519526d814e0a1c50293e50baa0c74257926d057549a625b8b9d253a4bd493490369fcf1eb461a4fe5860a30f26e9c0dd26ea0502366c01b0d9933ee36c86db09c24804366c0190f7d0dfe06e814103660a1c7f28dd30e6a1b3467d8fe70d4a3d74053837f1d061ebc0ae848306c641ec9598efc86ff0a1c1bf80a719fa0df4159804e9fcf0a1c9588fe700160554526801b1e020d9404f9075173607741db80270976477a7f3d2b11fce485a958c01902ba293290bcf81003e027c1be4cfb82823f946e9873501ba3a1c951801d1fce1a8c41885af242e1094294815b1eea33ec1bf800ca5470a1c7c08f8305760574950d1fb06f93f9e3d686d709a63f9a366c73501ba0a1c17c8e8710622f6435185af242e056c0ae86cd00263e2c78b8f5d06fa0dfc7c08cfb0a52124290bcf8323d71eb42128bf49ba73f940a081b31ba6485c47f91eb12da26744cd8911133e4a3e3bb928d8e2e09349c251eba3d623ea90bc3051ba947ae4818dd5060a23fc8f591f59202280c47451eb92a6327c7f64dd59baa20b26e9cab31ba61d827f3c41f09be48ba7f2c14101ba3bde1438ada894b1a843d184af25ea3c1c5ce9269094a175405392e69a431cf418290c098db1a843d092a316ef1b740cc86d895bf284c0ed92af252623062e483328283050447b434b8e2a0d2a0a0c14111fd198613a88c0834b175c1de83c10672198456f884e828323ec06e81a502821e5c47a8b7712fa1acc3e98d2112f21a849384b7791ea03740d2814116ee1f147b790731b9a1e640d589df1757283456d4b7781ba06943cb890496833a0c0f34883861220b2430c71711d11b9653c8f64888b0a34170414191e223ac47d888311ea0694359814111ea11140d280dd1ede241437288ed1b8e0a3417f8bd900da0b8c35186a5075a0ebc0068efd014e182c5bb46e58a6e165413882ed0c622dec3728576888b23ec47a8883034a1acc22281408a93110c2a441419ede23a43188140888b037447a85950a6e18c46e3857700da11142218bab11da21845ec4ad995b200320d5c7350355220e44188ea95df3bdc80f488391ea069448181c511f63dbc48248618d122182433c27116f521864338b648f2f372c32ec7b5141d069647581a511f90506126871705e63d3c2ca85370aee391422187fd0ff23d243cb8fb51fce05041ca82770cb91e5e437885511ba214c3cb8277118d06960d288f089e32964239813f1682220c63641a591ee069447f400f882214dc2ad84731c6e014c00788611d66214c09f8a58834b23ec57788f509e218c481488e905e609340a285370e1e16549d08fe5034913c647a8aef01ba371c3e6806d0a6e1654345870f09e21bac7f18169279e2d961468b6495df2bbc4814bab84e20e4c1768baaa36b09143fc511590924ac44255069926a24cc834893aa20f12dc1355063896e1dc27bfcea700193cd62418bb695df03745778e7b9eca18243058a0f155a212a577c7f3220e241447b8aef11fa1fcc47d85ed0a3a2ef44bb4aef95de03744cc896d132e1a2c79a9115096a1f741468a4519ce00347888fa895df1fcc88380dd1efe33ac32b80f101ea03dc7878e7b13a2272c3458aeea05f0a546448e832066013a787c28d05c640bc1744e7b91ee1fcc73d88fd20c614dc3458f0f1d4e147480f91b5129139ee4cc89970d1639ec7539115236b0a348bbc2e305d20bfc0ca511592da0d3c4ca894303f609c480f85f325713dfe3f98f7f220f24d4496892b126224cc28e893a9eff3dfc48250b985da0e447a582cb25fa15da811cce700193dfe47b8f7f11fa) (ReplayFast.packedGroup 6 0x283c0068133066a172461151f78b9a1424304853484db05b43cb803904da28cc327807f0b1a10d48e451a3a34627328e4c8fd11fe2afc4814a338b1628cc6f8807f0baa173c013904a84db1e5c0b6861f00720a345ec91c904da4efc1d692a10b0e47da952cf03133947de01c864d00262f648fb91152902123c2708faca543345c09782e8a04f124c1fd9026a4db25dc5a68978a46f2bf44dd89c9130e28b6778891884db2f64146858907fe0034097813323ee114489a8a2d065e083413651f78e8e20aa8e4c0390f2e05b417f88310e1a1d1481a93bf239147d64cc8b51133540d614683ad2069472693e8589086a46de8d2890116a251728d2c9c516a2271a8d1c9cf12361dd4616516f939a3f6c48e514b85da0bc448350cf929e252c4a6894912a252a44a04ffd92f631e44ba4b93972624e259cc2ed16713f9e4a5894f0eea25427c8c0a7143a3ea432685830976013c00d806a9eeb029c03d83ad009e0cc476ac0d100d5375613888ea995b2dfc9a089888d871b0c42784ab141d323e36b884f083e283a5cec60b14262a5c0ac86d8946716242c583fd0f0337c42ea416d807205b41438ce915b6209c6738c8f001a4fac053848b1532193c89a802b1dca07847d98f8106c612bc519876c82db05b43c0877f25911e060b680390f0220dc8ca85ed173a1ab4357800d195a2f5c6528a1c995b029c54c8cac9ba708440b34dc78426059a67ec5891f4a173266fc5a5261d32b6327802b03c22e847d94b9d8f0205b45ce92a8981308bc0df4b9d906e465476a926895bf08541c248c1842a28ca438c4e108651e06482877fa89e4452278c4110b3614647b887890f1613c20b6c8f511f605b43aac8eb0a3b17b41bfcbbd11e105b60b68904838f1a845ce837f0ba505b625286a10f42283c56f884e81bb23049574039807223da02acec7065d00e60e3803906060374143835b057605b49ad8ad500aa14743aa91fb06691d566568ec68a3b0d6c56a81a7050605843cf945487d71d0453941c7807205b402a8b05038e14744cc89bd126a27144e8933f129a14dc2ca83ea8a3b23d447d816d00aa00e4582890511fa1fcc28e42838e862a4a0e3c1c7007105b602a803902da298496491950b2a0c0c06e828706b60aec02882830bda2d82141c03902da2984482416d80aa05b414191ff232a4b2431acfed12090a0e01c80dd20422bfc509820f111605b4141457587c20e9c7954283850623fc183863523ea240a141c36107b20f841d3810c82db015401c8dbf232a4b2448280dd02da17b429b8595050624d44e2894d07d709c475f4283a5c60a0c28e89c8850718c42f6824f07d624ca0b6cdbf232a0bf46048aa080ab00e402a83031ba9040625a85d280ab00e402a889316060374080828302da2664495899b1222250c869827105de231c2ba8aa882db23ec44986b3120a17b40b68935234625341f5c271040105b60b688eb0a6e0f1e1388d74850732c401c416d8e6a18d441641018e6a1a841f581ab0f323b0436c810127f6238c7f3841b21be3ecc015800d074e4f9a080c73504c647246bf881a80ab015401c8b0302da040447a416d939e27344e8933f1751040601c8b0300aa040449889bf050605b44a442838a6e4dda0b6c039160603741d18d2f05fa2a840368da70c4e05069f2811f9eba2f62080c5950d6618c448285ed24e6472c5b0829f0401015647a88ff01ba00e425290df00aa433c14a8c4f02821a8400684b702da1dcc74b809f28f2174a02ac0dd00720e941d38387050614dc08f80551262252448b802b04e20bbc27390f880ab00e41dd86a1028218c42f685950a6e422c7e3873b16c2371c7f68929131a01543c7810086ff027c74b428382821a8447d873d24e105b625b8ba519da1da20a0c0391606241208fc6a107460a3417e8ce7178e0b840068c5b27ce0d7c74b403991ee03740a0828706fe05b41e38641050600e44cc89971336267c488871326fa0be47ef403985060dfc0a083c70c821fcc0b680390b3a1d544e2811f13991d562ce90570a3a23f22ced23725f900e60a083c70c8205b429b828306fe462c06e828706160be401c89bd13a24cfc2ca8a2480730be43aa82c30b6200e44df89c3122e1c4c7ef4039a3160a642ca859d1fda00e23aac9bb0b2a337a141c141180e0f1a08fd33f17b900e629b91a513aa48dc4638dc70aee1d4c01c8443023e0a0a2ceccdf0b3a26fc3be89c28b3b337c29b918b0532167429b897d234a275491b8dd1118e1e043bf8dc70aee3d1c01c844310d6215443888c9023e1d5266fc537231626ec4e5859d8bda2892233c467139114a619285d3287e209a244c27d10b5119e4e289bb1396261c60b89c6878f05b41bf814108ce465496492e523fe49f47f6897d13960f1c4eb4467891203740a0828706ce119c003860b142605447e1446786fe12240a080dd06ce439c294839b0c6205b48fb8595170e002c003918b050e3ff43b98c271f8604dc0a8812520ea50cc7c884e109ba477c1db802908ce33f435e870d1eea1232294c489028203741b382f919bd12260b6837f0282037424491ff232a4b2497285291fda4da2294c28705f23e2c65c8c311e2e3b1c15bc2b7066912260b6837f01ba050414383671ba62dd4294859d013e3f0c2448160a04725b44cb899d13363df44884f839376))) (q (q (ReplayFast.packedGroup 6 0xd2c5bf859b082229640fc84730cce08742f7819f1c7621620d9c005030a00e40b6863f036621962d2883485bb125424984d90a6506ce0c2816d000a482c877803905ba23fc3e6886510564e7c0d9857b0ee6300c44c486582da0014054818511fe1f3490590ef00720b743268581036615ec3b98865113349d48eb926b182e4d5a432cce90d423854432457ba4261fdc28c857a90cb1a843ec929e85bb4c9416e86c7061223fc62e94270f9a31e231fd49d12cd13c64cb90d318650e2e48589611fb624f2148ca81006a3c2c4858865127900160c2816d007200142d28745154e240c1c588fd05220bac418438b830a00e400285a5154e3b5a148d04d11fe2afc21a858d00da23b40f6c2cb1ab64c6a002c005007205b40548627030a00541c58467259246540ce93f90b3623f41488ce9060a20bc416858109021c34208868b14b207b409b87d9001a0a2c15c82bd22f20344028801f0aba5104711933a8523166c47e890311fe1c6c148438b8f2e4152002c18502da02a4313838b0b2613c400290cf24fa27e4a3440058e9205b40548627030a13c40ce80390ae216c4846800489e30054359873d09e21e5c47d863f12011e5e39e83051acd18fe93e8015120618fc47f88f305d61c541a58c4516990e2e0c2803902da02a4327838b0f2e472421a858d00fe2cac5c747978d6632bc17583050c7f240c47a927d11fe413447788f111d6240447688f319f22dec19d8eef1b421c5428a81771b5622621c5c8fb02da13c43a480a9033a061401c86270ae216c40028a7b11ea23fc481870d05321f3447788ed11fa0e2c479400591fa23fc81e800485230a444aa896b1686249a148c291216623ca278c73d266112864dd89c1130a399c4df43ef92da2ce4495438b882214647f187f70d1605dc3c58d511d6a1afa148c7cd12ae12844b0400591f600144aa896d12ee25ec4b58975124e07ae2cd8b42800b07ac4cc8997133a250c49589590d1630cc5fe817728962afc1f7803f000907ae82681eb138a4c744e7894d131224d4176859b0822146433384730a26529a0f5d04d03d6259c4e492ff293225444c689390d160bb42088e310c7e3d2c1c5822313c107ae82687cd052207ac49489330943166c20885190a2611cc0fc8e3b0ccd07ae1c687cd0676512c18881eb166e2d1c5ca8c5505da03fc01b8eed043507ae3e6894b03d62502148c7cd12ae24944b081eb8d1613c20c2c16d007207ac0c282910b4a2acc47f88351b510a460c281eb02da02a401c82910b061284233901d1c1112860c2816d26a6473a148c18502da2acc8e7418583d600e40b680a90c9e193417f8cf30f2e00ac23381850522160c41741eb82da00e459f81eb0b4a473c14282f9201e12847c8c82708f64d14094910c83d72cfc0f5803902da02a4327864d1f22160c7048ea19d42298a7c8cb3f03d605b470482f909421d1c41844a185f212844184e0985ba1b1c481927d21de31e601a89571de2242a59fc0390f2e0bfc0f5803902da02a4327864d18f2160c00a8e090e1a1cf459f4a7d94fa3a8655c8a9c9c1300ac0c28fd705cd31e617f81eb195e20c43868b3f802a49f4a3488fd12063efc48046c7806a257a16ec03512a907ae01c81eb0b4a05b4054826d0c9a0b7435087a1104e2f1c7048f0684db0bfc75041eb82da00e40f5826d05bb27f48e7426d807205b4054864f0c9a0bfc1368583280e0a4617282e7104a0a3c14883b5046608ec831800c84db0bfc01c816d03d620c447e890311fe1c343e6868b03da1bac21a87d90b1a27fc16e86c683d702a43268b190d421e8499888271e0e4e7c14785c50dba28541088c7e82db00e40b681eb04da16942338f91167e31e4877d427139e246c3908988995b330c93a85ed195930f64cd89111af6250a59fc16d03d600e413685a508ce30f41828b3f12e627044e189bf1f6224c259fcb3f12ee25ec4be896b182e25e259fcb3f12093e46146803904da05b45ec86a30d4a0034053807b009e33cc7c582f91f223cf6069806a99e70bfc61e426d83d605b41368cf323fe46549648f3d1fda1672825c5890b1611442268df11f77175482585ce9e7b05b40f58cf3261e119a679c26d02da07ac415870d0e761cf463cd23f24e92cfe903834f24e51e062c4858b1f4a1e02136c16d03d600e4559826d232a4b24233879723fe23f47f689fb93aa24ec4eb8e6912411e5e17f8c5088cf119c7dd927d28b909b64158bd90e761a8c352924322bd07ae0b680390f2e504c13685a524fa51a44fd90cf03d62e1c1cd8fdb1202247ca54890e83d700e42d290cf24fa51a42c981eb0c4e27e24fdc16d0f2e00e4a09826d0b4a187c877902324fa51a447e8c7924fa27ec4e08917130a26fc2088cf293f724044818775295230b448749f9a4fa00548c588fd18f240f43758c55120223d477c89f91382399c4c249f9a07a2cfc7a389f9131a104452c84390d7607f44fd49f9a07a1dd4a548fbf13f20c1449441eb80721694a098c210c12182c5098f3d141e019c21a81ea9e7b49f479e945d207a469263ccc7912f546965a889009e7b27144e489870e2a46920f5c5a5002a49bc2c8807f004a03cc19981eb1f32311c452819b1e7943be5ec82ff206a43bc9df92e2a1df16141ff90ef16c94b8e17f903517b20a342d2859100fa00ac8fb84a70802) (ReplayFast.packedGroup 6 0x461410e84a515b60a54268864f0c9a001486f802b03c2003419984b70b8e071a268c0390b3a3082239c30102da001401c8dbf16060e2ca0983a7074a11cc2d28dbb146511ce0b68039000a0c041c583a7160636fca09807f074a11cc21a8dbc88e70014582830121de2c0c6df927d236d0c060028039060e1344239835b0602439c628828308ce211c42e447380720014268830702da3144239864d0c9e0a0c4238467195e1cf48c285830b0200542aa81591836003414a80a7005631a44fc4c1ba77e0e949df8c5304ae107c0df90df003e08c404f8332908f00e400282830c9e19341838c5109a223d42788847166f465401583a503c24fac00686ad096e28043b887730f8a3fb44e589d71ee2263a239c039000a0c1c62884d102da30842398cb108ce098c3a190aa950300e48c2848327ca29f403f90610b221754006809f171e0fdc31284e30dad29f60138025014a09ac0f384d51fdd11ce01c800509a205b41838c511842120c2788847002a21743a1847290bb00e481b816d000a308479a943d171e4a72423ccb1000916763128575813e381c2ea44d1860e2bfc1b0902114264ec412e857482db00141d1816d051a0bf42228bd9025e06541158231066e31041ef443992022d3447f438b908e40820b6c039000a0bf4550807d07461fa41c590351ff200ac00684b108ae17542e6809f1c96189426d84df09c614243ec861f04c61d0c40d400582da001421c864109a2167447f88f511e252ac42e936112bd239e39a86a10f324e7441386d90b4a0aac473459d89a2001421c8641007205b4054864f0c9a189c3a18a7b060a164c2d280151ace167453cd4671209167647a80151ace4fe46748555026e0e6ca3e8a8113761a2c59b439b93a2272c345839a89a3001421c8641007205b4054864f0c9a0be4268859d14f2462c80781371d42160c418870d0e82519ca3093f894f30a1417c87351d0e20c42c18f8a8b3b00e4002816d01521934327935309a31d0c53d858314f910e601c816d0152193400284d120aa10e45fb859d14f22f163a191ce8b3b21344248c1b155a031c2e984bb0012002c2008bc4887300e40b680a90c9e193421c800489a305b48e2800488733f5450985c5262a00aa0b6c00508721d0401c85a502da39ec41884d118960a1c7bb882718f2409c228844d0916412ca09859d0d62193c01581291b5636d619c8b429b570a1c7e1809f13f1122e143882709e20034053848b0c9e42ec015804f1b530acc4fc4c79850e169435086530d46412c006864d0c9e029c01589f91f020ac48f54c4b89a210e400280390b4a1d04418816d061131169be899683f317b40fc4c17883636024fcd41f0669199e35684b7277e1f7c77344d1807210e42d280050e8220c473d828d17b20be487b89f90cce409ca098451089a003489a8133065e4a8465285870b9a40dc25d84d11b69199e14686a30d4a199a4fcc28d007213c46738667a5e200347ba93be887327e401c816d08720adc3334c11903620441178264971f10041ff8b3e90b321644c34477937a245c38c847693f300e40b68439056e0a1c4138689000a39ec10e84f119ce27e4313864d0c9e2e3c47a8c1712ee25ac6088974982f23cc47f88fb19b60a442f688e9182e05cc5bd9089104211b42ab4c1792963046006802b181643440f087731f664ac43b64b8fa5fa003401587c503c23ecc7c0879d095e1db242cc9892962243c7ed8940856f0a1c41382f908f6403c094800d0d464d1476391fb056d10e621c885902da199e33388ec968f1c645a6466791fe23cc47486671201216621c80051cf62f6447a8039168e25dc4be896b12f2431442c8974968f00e44828b47126a24a449b90c51266216635186a5001a2164053807b20c217525a3cf6f11f5199e38c8d7a887305b400288f5007208743bf866711f610e4482466780720a3467384f10cce2166327864d051a00ac7ba800c8ccf00e41468ce71dfe329433344398bda10e44bb896b121a25d44938af9093510e62f6885910762ef47e68935120e24cca4d892915f21e4477c908914b210e409d48598bda0612372c99f1396263c20891a882db00e40028bf702d906ce006807f189505b600287430dca05b401c81b3050e0c1442c94131822055c0a692170036019c15d8339120a2d0e41f883d27061df48c04b3fa4de175242cc015050e209c6748ce710b12cde54089bb07362612540c5ed1fda198c3b9850b220a00aa4fcc28719ce226667488270916003242cc00d27d6029c2458a990c9e2ae40158259037d06ce0d9800483f3416c85881f912e906ce47a87430dca23ec48285ed0365199e2788a0d28be0032278c2931c2111ce0b2855487371c4452c438b85fe40d49df41f990762ef482d877d126507164798901218a23f20b6c039000a07140b685a5154e07e21a5cadb083628320b6c039000a1d0c0e2816d002a4ea40fc429191e6166c47a41f983f223ea10ec6a103561e649308ec127224efc2ea41f983664ce447a41b391e223ac5de8904830b254c5de892282db0a3417f8bd9206a1a8c352800d014e01ec3f4804f075e44d477e864d24950016002818503660e6c01c816d0152193c31382910c7e23fc3e684f107164d241278c33157e4da421a81f9241616942c6807f1656209c8468b7483f31c3c6cd868b0a32)) (q (ReplayFast.packedGroup 6 0x29417a839b088e336441d85d70b9d119e05293c2888f009c012803903d60d1c17385fd0c0247a427881db001a3ecc8378f8100d50e6e4e889cb207a0e6a1d4c57f12990e6e64989d085eb00e40f580a5004e0bd401c81eb004e00943f780a5068e4e54350829303c61dac19a83738ee60ce441e890486930d1c05293e51efd0d1e0128027220d0bd647891972786175c2fe860123d22ef441f8ba700ce478c19c828702ba0afa173c0a50b9d095e052828d075e3a0c8f493c2843b006c1c241eb8bfe2d6c88a902106d6283c26e8a310d064dec08541c5804e08620b6ccc525d900e601c816d0152193c326800503d607142d28bf7043a095c964802b232a47fc3dc906d18a220c4386819915ea11ec1d480131c020034226848f207214cc26d801b19ad095e0028039038a2fdc2d2816d03d629845388c9910561c3401a93231e16242c6bd893c843b001401c81c517ee05b4054864d043907160f5816d000a095c582828305ce0bd48e78a670e1a24148e681c5267e4e0c2f6938e838b45fc0e28bdd13990bee65c882716ea443a17ac00504ae00e40b680a90c9e193417e847285cf001412b828302da40348e7425783d600e40b680a90c9e001412b846715fe29844458d0d05ce284c5c8820f22fa0f82173c84d06e650cc659425782da07ac0548627000a2c0c12b8847002a1e5c173927d1332265460a899e85cf241482e88fa84af001458181eb007205b4054864f0c9a0bf412b847b24220bd43518bcc84af0bf4657858305f600aa0f5c03902da02a432680051b7e07ac2d28bf7043a41b462888310e1a47b467482e719ce209c65c868925b210d447f8bc1120508762d28c5d0e760bf41818307264a3c2c01a80130f9a242c49e82dd02e61c5c21a86f083d7001401c816d0152193c326849b03d60a0c8e7830319d2299c558858100560874412828b001a12dc3ec92f509c2303a10ecce719721f7c12d800d00ba321c6868de304660f7a0f5c0051b7e126c10e803902da02a4327864d0c4e15c4964802b232a41b40f58ce905220b9c41382570d1243bc65c8051073617b4240883f10764b3c1a483470bda15fc6a8853b0aba133443488551186176c0bb8c550dde1f5c236844687372744490895313963adc8d342e7904a0a2c173800c84af095c0ce8ce9053246546738827001a1a241cd85ed107e20ec19c877305760ae402e81571a1a007c1eb84af0476424a1cdc9d112d2254c4e589d7131e3adc6a8903d1ee23f8c3c581771d6a0e6a0f5c49b000a36fc0b69069232a4b240f585ed09022e7c96741eb93a225a44e589d703d6263a24dc16d000a00e424d828311ce1cd49fd449b8d42209c10e80051b7e05b4054862709361b1c1818ce905161fa49cf8c031d2e1b441b782c101a6381c96847e9807200140b680a90c4e36fc10e86a1104e126c363828b19d20c0c32688310b02003425b87d91e0e107c36a8a5505823ce496846c7a512499499280350d8e17b494d449b800a36fc350816d015200e4183873d002a1e5c9df8257037e08c411c876b06031dcc482883d06020d144958fed12610c0698f883a843b00146df803902da02a4327864d05fa087418084738056096c1d48c38860300ac1d487e91c02003467386ad05cf12dc9348f3517a2006c00c87c2843b001417e803902da02a4327864d0d42209c5e3828f043a4e7c015800d075212dc3ec858705cd087610e80390d42209c147800516320bf40b680a9106236042c19261277e0ea4173c2e7046208e43b8421d8072001417e816d015232bc2c182fb277d05b601c849b0b4a0874239830102da2fdc43292c9232a47fc57a870d10552bd67f692748a5352bc4cc449b800a126c01c852926b64efa294c16d007200141808473043a126c31388470c9e2cdca09807f0c9a1b9457a8197277e0e9412d8b8f047a30342948f2b282a138c5f84529874a14a4190832d07b2174c4148fa50b1914a6a0988270a52345c414913a971f0e9411a8b43067231341994af5852600ac1d281dd15e92cde01c800502da0c04239821d0936189c423864f0c9a461439a900d1056160c540800d277e1a8c1d2825b1b0235fc40c841f046a50546208fee95030a54053802b009e28ce76a89f8908f43bc8eb927522f632b48e6449b800a211c239803902da308424185d7043a0c04519941315020a4c413812902662b543728b37074e0e9403f802b20c2164427b85d5086a292404f862509c6204438691f511fe47cc5a889c7126e247424d898a966f1b9457acdb5065d2a060068b8f104e2a041d383a5257d2a060068a7d1e5601fc83085910baa115c6e0938c946700e46108735105a2a041e583a7074a3e34015862515ea4fc2423c473007205b46108483043a0c040028467230a199c42386a3001a029c9f285d5074a13540f390df1f65211e8c28827050e057c36c939f1429199e27187be843b00e40028473043a1344423864f0b4a05b427881b289a316942c4858b08a21134278800d23564fac1d2906e843b11cc0b68005007208742688667108e2176278800c908f193c326943727d5134601c943b09e213443ce93f300190876239821d000a00e496488470c9a193c2788b36908f087423984f110b916761d293be843b00e40b68473230a08742528adb052a1344327864d000a50dc01c816d08e6) (ReplayFast.packedGroup 6 0x9401480390e86005408f8f69105612c404f93d705ce321c56f85971f1e3c540dd821323d1165e40c867503ba0cbc1378597231640ac2ae45f596f623c2173c7431a061f7c173859792da266c4cf8997147224aa2aec9a912de24b44d28a39135912c625885cf23d22e4451544b184b21d0c681881b046a0b4c33a8a2f06650b4e0128029046a3e3c19b832f0376027c16941c78176301c0e34445a3d211120e3c03901761d0c00a8f951ed2071c1db802b0a4a087430091e904be325c104821315be06ec800832e838f02ec3a18039004e02940e380e909621fc4277855d0d06204440c820f23d1157633a93c289df1d0c41544b1807202ec258879f16ad11c64a28943129a25044a5843f08221c4423844b1807202ec3a1882b0962097c5ab44b18072029440d86750b9d0b9e47f8593249e23f20e3c0a50e863e547b493e5010603e441581ab8cee4f0a08fc03901761cd408f81ab0c8a191c0e3802b05ce12c4772822d04662b0440987af20e912c6258809f23f61eec7cc801f0a562bb456044b1850e2e6c19b8f8104522b0224dc22d10310fd60058d80838f02ec01c811f0356191c32280150f2e00ac0e386270936207c41083f51286407c49543f59baa25141fa894c893723d447b8537077335d447f41c78f321a8476041ab823e02ec39a80391ed2071c0d580290a4a0edc9f283b9043a17f430091e90962220a1dcc5250e6a087430091e90f76097c64b421d8d064f5c2e741ab807202ec0e381ab023e0874173802b077217f430091e9174e12c21dcca1d077236ac0aa815d0889077650e81dd03a6111693c800c87733e041b2852b09dd0b9e39a8882843b00e439a801500560964560821d0c02027c2e7421d84b21cd43dd801f1a0605647c781ba835706ac3cc926127e62c6c215852b27a9071e39a80391ed2009c012882b038e0b9c3f886010cea1eec40841c783560d1c1a492611636477a08fc0bb0e6a00e47b48cf30ec220ac9fd81c70c8a191c335802b075a047c10e8bc9150108761468bd9023e1a8c053821d1f51071e01c80bb19e61cd412b81c700521494891850127aa17f430091e90f76206c1058bf5149a0bd61fd842a838f00e405d8f6904ae4af40a040bb807202ec0e780a903be191432388eb0bea071c0dc8a6104a725844b18967049e25a20e3c039039e077c47583030152191c3228627002a440c3cb90ef11ea071c93e91990a6e4eac089930911fe35ec47441c78d42071c12982f5045a47e41f081091d2d0bd635083db07b2042411782291d2e1daa129c3b90fde332c1ec41c78d4229541b684af0f46425a05dc03905ea191432380bb038e19b42fe91e90056094ca0a41c7817640842ae80390176408417a86450c8e0e6c31381c720b24d6c1d288f524fa465c222849b21de478c8cc853727564c241e3c3c711fd126e18392de888b0ce4423439b94e20e8c17e867107be1114115802a817700e417a86470c8a189c2cb85d70b8e17fc8f480bb00560e6c32e883f09360ce414389f88cbb0a3489a8e82817700e42cb85ff23d20bd430085fd0b8a171c33586470c8a1acc32e877f01760a1c7c089f900551dfe35081db1d2e1dba32ec28d156620bc741806b05ae013c08f45978b2e197447e86ef91ea24044818e6711e5165e32e877f0ab9126e1d492c90bb614dc5e582711046165c4bb89c513de273a247cfdf2365044e4cd94c5139902ee8cb86ef0936327c267907d1072123c1c98ee31e960bb45ca8113077e3ed40a580bb2241197632e82f50c4e00543f481c711ea49f4445879721de330c8cc93ab0a6e4c2447f8b352681222e48286ef093620e4423d39b12051fa632e86c719e643bc8cb8e5b24fa4fd210ec4bb1d060872363c6a117b1197632e884c838f2b6c27881c7052a381a17ac03905ea07ac2ae4473888e281c36b42f588e600e417a81eb0d8e175c2fe884707461fa418191032545211e01c86c723d218042fe85d703d611cc9f284b1023e1fa68cb87e923a620ec5d4926313351f5ea0c89448d8f0bd436383a7074a28748c285cd0cf20032363ca1d05ea32c4239861f0d8e3d743eb47e991da23fc1e388ea8faf28748c288270b9e173491d8197050e029404f832d0d92007c0068cf50cf11b2600e84d714291b1e50e811e88e700e40f584730ab9176e36489a68abb0e6c252cdb311fd11ce01c82f508e61294350860123d23a5c0ed9293255e17247f7449b8936396a258c15d24010bd601c81eb05ea0e6c2ae91ff242a20ec19c85d709620a1c50e85cf0b9a027c7e18827025250fa2aec39b09e2157414a8a1d104e175c5d08bd68abb003435684b71f7a17f42198cc10fb2525c2324481866e3c5c174447b9c9a25da17ac039090217f423d82f50bb61b1c1db8029174e47a42eb81eb230a00343518827050e0ca42ae85d50e7a498422346c7807212042fe85d703d611ec8c286c70ddf396c8cb8bbd23c51b1e17c92a28bb700e424091e90bae11ec0f593e5230a047c00686a3104e0a1c2ae873d02b21b643b984b08aff2dc44b5455da4a612c4942877720b512c672d9197093727b48f1448f92f631dc4bc4481a30a173c04f85cd143a0bd401c800d096212ac29884ee88f700e40f586a108e618048f48e97255e4a4c8c284b728fd11ce7de8a1d230a0032223c6db04261b5a17ac03903d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e05d80391ed20154033811f02fe04a40898233045a06ac0d3870d22521dcc23841a7a5f6069c9ed86ad1f023ecc00641ab98e2204c7c090751f66006417d41138052119401c84671f0214ac0d5862705ce1c3412b848122fe21646fb841126fe2ebc0894481935a267ca6489d085cf00e42338f810a560b9a233c28717360cbc04f80a71d8e3f0a173c02908ca2064408822905ce062e48288591bee220c57d81519cde2712033c05502fe02ec01c8f69023e019c3ef8235047608e48c5818b0dca21646fb821d15f61e4c4a5406780aa05fc05d80391ed2047c0a88067075a08b411b82330dca120423392410cd70c2441744678e1a00a42328773107a0ce48f88fb308ce21647af8df688cf4f6c2198466890300e421cc81906cb19bc415406782a20154014846502fe02ec01c8f69023e019c337882b0e1a095c1b2811f051a504c67282e902d210e2033c15100aa00a4232817f017600e47b4811f09021c3412b83651ed20a34a098ce505d208c4115832f066e019c40b425783c24f6c1738c0f28b6029c12b448190322044114825505ce3a543e08adf09ae13841978fb3104a0a4c98042e78f3a321c219809f22c2095a0c5c28d0901054602a817f017600e47b4811f02a21c340c583ad04661b9433591c3101619b40148465004a4b5c3ec800d143a0b9c7d9466b875a44a4258866c831705443868055005211940bf80bb00723da408f93e50356470c12b818b06cb19b4372418b817600e47b4811f27ca0154012828d120a02041748bd90462062c3588401065e1734173c3390bae20fa10ecf5f236506ae10e91e903a6095440b823d1722316c197828d032d054602a817f017600e47b4811f02a21b940d5850b06ca08b440982e7096221646fb918b0f262bec3354467804a00a43ec879f001a059c357920286cb00e40d5852b02a23da41b2842f8cea20aa1b2c1dd0b9e027c00f8255102608f456f8c5b032d095e56387d9001906ae40c825523d208720a8c0251ed20a341d693e501020ba4118822b065e0cdc4098067813e2b7a02ac17f023e02ec01c8f6920b2019c0d58287025205444028257076e4f9410e85fd0c023e0402a920084af1ffc0cc8805004e0b4c23287f101d2069c9ed87d90d063e04006944523d1054601c80bb023e05fc0d5812920b2019c0a8852b0a4a00ac7c08287014a119c19a860123d23b1c0ed8ba71f8505461438f6904ae05441db93e5088a087440b85fd0c0247a417dc21324010546143802705f603a434186850bfa18048f48829174e48040a891d885f70294143844517363a0c19b881706ca47a451a937a84af069c9ed84b11f02205c9f992b904c904a614389fd05f2403c5ec812905f506ae01c80bb1ed2416403381ab085e201412b83b7004e03a43f88683068e180403584f10fd341bc0064257807202ec7b4811f02fe4164033842f0ffe201c402828d04ae241401585010fba4f542eb85fd0c0247a4469810b01021a1441482e51f16048c0958ba1042d10be0d5803901763da408f817f20b2019c386842f0dca0edc05280e9108e1a0c3f491e9041e08341018335104a1dac42c8df7110745fc48090c511fd211e0bf811f017600e47b4905900ce10bc37281ab076e0294386880b08ce175c8f4866d0dca076c3b5882517420cd23c9c9a50f2624ca3f4c70d0072205c3b984b108e321646fb917f181623fa217c039051a095c015852508e2205c132820d0032080c21744718a4a3da412b828d09623a5432e8adf085f042c19a86830b923cfc5ec83ff08c506ae01c80bb1ed2047c0bf905900ce1c349f281ab05a610bc372802b0fba19b2217c28d17b20204174812f032906ae01c80bb1ed2047c0bf905900ce1c3421786e5035611c4132820f041a080c568866d90b237dc8bf866b882246ea238c03908e2149401544718dca00e482c88170ee612c442c8df7043a175c71f84711ebe467a238c83f069e11c232ecc81146a002c015852188c63cfa258d0d5190d06ae0bf80bb00723da482c842f27ca0294184808301f206ac417442f80723da49f2828d04ae111401580810a4a0ba410e8817032a2e4462d406782fe047c05d80391ed214843b08067076e009c05284b10fe20d1c0d3842f20f600347e091e91f025112258c287224614ac7c0833520ce08242584067807202ec290828702fe047c7b493e5088a1974169802b0a4a325c3ee821d1d2a47a40338f988cbb0a1c63888131f024f7c3e08e9504263f0a290c17f110602ec01c8f69023e05fc48282570056149489187c50fba14049ea85d7107e47c4480877d08e20d3c71f447192ee25bc4b5905112e90b9e4a282e7128511161328203041a0cba169c02706921fc20bfc0bb00721d0c00a817f0c8a191c015825905a60c1441981bf0cde08e440c42d3817600e47b48f950e8605fc32286470056096400a811f05a63b9440c850b11ea111448288f71baa11c44bb896b0a4225d2238c53711fe50d44754445928a0b9e9d5847085a7096432386450e863da4415866f1032206c7c782d303760a4c0e3c21302c905fe01c80bb0e8600547ca8f69038e009412c82e7060a06fc0e0916b02fe055c9f284448b2f47a493c42e78176071c12c802500721d0c00a8f95023e3da41738ee522d6340c63881bb042612c68f48a050f810b9e05d81c704b2) (q (ReplayFast.packedGroup 6 0x4e1a24dc82704de0a1c0efd2a51202240c6cf8537022734ec47e400f80aa044c00780550e62077c41380dd141a113c24d8707030e09aa06ec609141e284c30589f503b603720efc0550e62209c2e685cf03be2832290c8271b3228bc268c7a9109d12c617f8ca6801f015400781138d4e377c5d386091439003e02a8731033a019c08985d70c161824219882704de0a4c14a8287001a0f3424d826b0806061c21a87050f8a003a24dca1307fa17243818e1b0fd9003e6b7849b1ade12040078991132a3874791400f9ade003c4d189850a6e2dba007cd6f0962003c49b44b18d1a515c815898089031204499449b9356474c8d08576801f26a44c58d330c621c6c0074481932e26944dd9183040111c64cb89a5230635c21e6c9f51749044e3988a1d022617342e781df87fa02940a0c7071f1e1c0a089c45f14820032033c0550d3e1c940338bd9230a209c14a800d226e1c1c3818b3f2146061c28084b70fd9019e02a87250d3e077c9f2882d00ce009c0148253043a114c0898af31482063c09187e519f60c22033c0550e4a077c416869f00ce05049ba830880cf077c02a93e5043a1c9434f9485079a120c65284710cce1b6436b814f00cd11c69f28c4f001a0ffe227841b0fb10f369f280550e4a1a7c2e780a50056061c8c285cd0e0e0ea61fe800c843b01542d78a6c83bf0154392869f043a009c0148253056e077c22990dd09f60ea413f8f73143a10940898a0f18b50ea634f8b9d0b99077e014869f03be09fc2e642b78a0213f4381427f8c12283c5ec8fa084a71c142828706843b015410e87250d3e094c509844708364aa2129c5cf013e2a5c36b884f084a283a10ec0550e4a087412980550e4a1a7c3048a1317b2209c223842b2472428a129c69f143a173c04f8a970db21b5c6479239259a1c1a10ec0550e4a077e34f9147173a287400692790f6e323a0e7d1db11d906e60c5802a835708748f8418b85fe40d2054c01d0bfa281202ac03900aa190c2d180a903d6062c538878109a2412a0c5c03900aa190c05485a30b16417c0f581ab03160a1c41383ff0372114455382b7039e0ea49b481df170e49f493b916e83bf0a1c44c41cf904e2b6c0248f5c837300e432180a9050e417c2d18cfd1f4a17f430091e90baa3e0405392951f8506ae32185a317ee1e04321905f17ee3e942ea85a317b23ee49eb85250d09062e01c80550c8602a40f591c10c86417c2d191850316113497893952095062e8c2864303d6417c2d18cfd1f4a175c30091e90efe1754053800d1eba0fdc5ec84470e7a46f41e74055807201540c581cf0152077c47586450606298413f83430372094a0c5c03900aa06ac0c587411b9e19147328e92831700e40d58c9d00aa062c8e083a50b5a0d0c45c83a5074e0f320c5c03900aa06ac2d68c990716062a0d5c03900aa16b455581aa88cb3b9424d83b687ab1a4c3a943cf93a2275c4908953140627521a0c9cb13ae25f44908f7d13a90bee25584e485eb27444be8953127624848a582e784e22862169c9f91f6639f212bc71716e108769708976835700e402a81ab0317062c8e041ab8b5a17fc426836b141e149c73a41a791e227b4475418b80aa399401c411380ce279a05dc2951591019e20d800c80ab00e405d8055039e02a40ef88eb0c4e40340dc895b12c62564453895680ab00e405d805502260a1c56a835b06060aec0c583a3201a00548fd83351d8e1d0c033418ba3f627ca089c055017600e47b48113074e0e8c1d2818b023e1b94015905911ea069c3ee84b1035605fa0c5c0390e6a00ac292864502fe04a464b87af0f7647a40848f1482ff1494322881904c20f3c8f48682822702ec01c8f6900aa044c014802502fe047c48282d311ea062c3e287df05ce054657d8151130d062e05d8055022605fc01c811f005200947b482d311ea2414232818b0e1a095c10e42e785ce462c7af89a515ba2712169c2fd07362a849f280808317096c6388819282a19ec415417f84b600e439a8ac1282a04243dd8c731055044e05d80391ed20154089817f023e062c372905905a600ac3ee88f5034f462c0d38afb043b087417341a7934a261c4e2894b261624620bfc03911261cd400a806727f61fc4292864502522b0464b90df18ce1eea094c26123d21a0c1ea882c822702ec01c8f6900aa044c08f81290e1a062c0d3905927ca020c083802b03563a5432e817f21be0cbc149800d0cf23cfc21a918b05ce0bd44d289c5233e2b7217ac8ff12021f4c82742e7a96e26220bfc01d0bfa05fa0d5c525068206648f492790d06118c084941d003d069e9ed9409104a416477483490055062e14682fd15420b8478b902c825300e40898f6914e641649f281290106041c01585251032204413091e90f8205fe93c84a70a4104a682c8349005614942588810823f1d0c00a8d40822700e44498735002a019c089852b21be04a4409811f04c2238c0af8293065d04a629590df0f5e1eec40791e90212027c79680d6823f1cd45fa82f50db1044e40c881104c21eb43dd91e921be042404f80d70d064f0c03490a70c8a2a02033c30725563c6a02ac0bb00723da408f817f00aa019c09481130fbe062a089c0390176047c0bf8067025201547b48113045a08cc0d5870d034e0b9c295880b1f0241d49598137231645fc42c8a591bed) (ReplayFast.packedGroup 6 0x1a9c41286890052009c0078a13141e3ecc640820518c20edc893888b0e621cbc37b909d2046230c2a988f11206240449ecf7d11d1230e4618d6f1ffa48dc48085570ea210443ba898c91171c2416f82d50312013c15c883100a2164c811888b1187474c29b8d9e911715648114793896a1e4a403c2930fd3467402a47af8d1a1f243a847938fca291224dd0170935172614986091426283c0ebc1d70669126e00781c52822209c95d800c838b01540e286a70b92126c053827fa8ea2e9a0e2c00f287209fc02a87930e4a1cc40e287af0526002c02a937504324de40b3801d09062d623d7c0550f261c9439881c504fe0a4c02a9375043200ac9bc8dc71e311e4e00781c5052609fc02a86798cda0e9c10c4185927e254c9e3818484334dd410c41c5801e50e413f8055038a1cbc39286790e624dd4403467980aa1c9413f800f0cf2029c195800d1f7a3cd4500467980aa1c9413f800f0baa173c26a84b71e6a18948fc80d30fd1071613f800f00aa19b42ba87c1014a4dd40e285d507fa28322bac0a50ae919b60a08ab914921c122bad3750b9e175465284d5096e189400680d3052a27e4837427f80aa1e4c0078055113209fa1e6c23b0fd909fea08827f104e2f6419485cf0baa182c1e6800d07fa1b9411d82370e150f361e6800c84ff003441383a90652182c2ea83cd07fa1f02007c055001e1cac73d93e50cda377c574889904fe15d2336c00f1cf64f9402a872b1bbe19b43f0870308b2405c006466d9cf64f9402a872b0cda09fc1498b25005602941988a73105a0f4c84a427f9cf64f9402a872b04fe00341d4848314fa0504015844f04b61f8c606466d9cf64f9402a872b0aea0a4c592802b014a3a0c1988337025619b406a85ce8cdb0e147f08083144515d673d93e500aa1cac13f800d0752019c1fe826b0baa1f8c04f87050c4a08ac27184db10290ea62e685cf014a0ea40a0427fa7ca0d242ba8c8680cf39ec24180550e561c1c38187e31f1e079c0529375194a0cca007c055001e1dfc9f285c900ce09fc013845d0b222f6403f427f80aa226413f42db937e19b44e9427f80aa003c3bf806727ca172416d87af206e19e413f85ce8f5f4f9402a83491e6a17347de875928c90b6e3bf93e50e4a461413f91370b9e1ebc3e0406780aa003c3bf93e50b92019c24182db004e00a4461888b127a279c12987310e5e099c4418f2b07b9279e0058b0b0efe316c0c190df09b6220c4f2c4531ee524f62e48055001a40dc473c45913c9230e01484830e4a094c46186670db21b5c09184df03ce48a2461c7e5158e351c22c800c8b93377c02a42db80ce0154007877f09064f94461866711a60b6c00582930b921cbc22f88830a4e0cbc11a87ec8b930a4c02a877f0f82148421a87ed046a0cbc19c85c912050b6e4618055001e1dfc9f280670906199c46991ff0bae0034473872f05b5239e3e08435089e35bc0eec1dd235e2f7473b48d38e4a1b6436b87c107ee137c506800d21be31f2461c06700aa003c3bf87af1e6a0d223d7c77f06923a5c04f88bd0ebe17523bfca950715019e0078055143a126c03387af001a1dfc2e648b993aa4e0c41d48839b6a46ba3bfc0290a020adc25384fd16be1cc486f8fa10e15172669781dd18ee2412258d44711ed0776258899a80cf003c50e80550b9a173c05280670056077445c44b1937e3fac4d441dd83ba408493c83fd06ba1f040c3832f0e4a4a9c3dc91dc80cf003c50e8fbd196e2812007c05500ce003c25885c927ca3cd481b8ddf110632543bf489985264672441c055001e17249f28ddf00ce40dc2588f3506921dfe80b86798906003489b840309aa189445e91e503cd172602a800f0962019c3048a0f0b9211742c485910b4a2f246ef88988b9318242e486a70efd1726509860901ba2f644138ba70526283413f91371a9217243e044b1943a173c6ef827f904e2f64149913724dd003e02a800f104a1aa4355800d014e4f9450e8e831425003e0078029004e019c02a86790e5e114c57984fb110609fc9f284b1001629045858f72896340dc4f3427f9106175c02a800f005219e4397825302d2114c13f84b11482209c1378295050e279c2028d2f11da230c910896c9187476c5bd4679801e019c02a888311324f9433c845911730034506919c8cf3019c44c8029004e4aa433c90370805226602a8029004e1824219882705260a54506949708b219e48fb488b992a037479a4883801e1ebc95448479b62262a403d1ff15fa46bc73b903b254a10449b847af8052009c33c85cc83bf24cc138894a801f015400793e51bbe003c033805503be3cd43d7872f0692201a3d7c067001e077c79a85d70f5e21b20fdc1fb12551ebe02a834986923c6401541df801e01543d781df0e5e201e3e0844f25511f06383870304721fb20efc1df08be0ff42e641df801e019c3d78055104e173c1378287014a00ac0ef81878e62061c38347afa7ca01541a48fbd001a1eb6563879d8fce00aa007c055001e1e4e353849b0c121dfe5d38dde8937015450e8dde88cf113c851400f89360374413826f0c12019c0078a0f08ce077a2e4ca1301ba100c2e48e1b0dcb1fb4767466f933a1f244cd466d93162ed44e3465d921a249c4ba897b1cd225e2290c705031a04ac9c3802a8937148400780670935149e3858d090256))) (q (ReplayFast.packedGroup 6 0x382c2418ca503ce3af2033c055001e02a40948025014a03dc87f8e7b0e564dd432380dd0e061c1c03387c502d2064c2e984991b1a15d40c282db14762d0c0fc91f112e624c451c89be85b724ec802897c82531cac06e866d02520034015821d834e02ea094c72b01ba002401588070fc606bc21c40dd8a06141c38140a980aa226402a8129282202a4007862726ea209c5ec826f043a0094323864f014a03dc00680dd0fda120476787250e5e10d41fe82db1c15037606e8aa2890304a45ec800f01520874327864700aa50440068025104e09bc9ba86270fda1f043828435089e0ff40c98e0b173a0b6e2eb8609141e3af40e18d6f09020ea476982db13350ea64d591d30aed087602a800f2822209c10e800d0056222c32b9137248a47943618e1b0666284c1d48a0e8d870154a0885c70b961b0c20188c189c2338a445c5ff16b6283c6e083a98956174a10ec00d100e05042ff83fd16b637042e9412980aa226402a93750152003c0948725075208741a0802b014a211c00684b71c163cd43b481990df21f621d4c05502521c94054800f043a4e9c1a0cf190fce07843b885cb096e2304169421d80aa04a439787250e621c349ba8341242a47c410e8939126e249c7be8906843b0d0490a91f123fe27b41d4896c82ff20f41a041298152003c02a812902fe209c14a800d100e193c10e844f08361f643e048078cae44dc0a0417f825202a4007805502fe201c32b81410cda4fac89b480782fe4dd400780a5108e201c006484781ea03dc8174807896e382c2eb8903120a1b9641d883f0f0e47c2300c6571b6e05020bfc1290152003c02a87c102fe009467581a70cda02ec89b417f80aa02a4007802b014a03dc0bf8597941a10ce5a0833682ff47fc22783fd235e51e4705412980aa4dd4054800f0c8e050433693a703d6069c0bf80bb001a0fdc36b8773025107ae3f381e10ee202ec70341af845e08ac38241a7846208d4382417fa3fe4dd4094c1a7120902a6007805500524e0428185070e061cc44138bd92005003e02a800f03d602a435486ab0d4e04a439581af02fe07ee0fd800c82ff00343f0817f27c906be395882d0d4e1aac35484330e5607ac0138029001a1f8429293e522460edc16a82d716c904a6007805501521a9c34f86ab0d5220940948a95086607ac02a8027035e003405393e5143a4b9c1d1860115aa01ac83b412980aa02a43538129086707ec6ef4129801e07ac02a80a90d4e1a7c8ff86ab0d52009c014800d014e4f9450e85d5076e175c28084fd02521c34398872f0dee4274219883b219904a6384810785aa20b2054c00f00aa02a4083872b0fc2149415b88191022083c8f486830ba204a49eb4433a04610cc4fd89ca886748548f883a911a224da217cd9f13550ea68ff9371082227b44b54107900e041a0d7c45d20bd041e02a80a9001e041c0f581af0e4a1ee40cc88e7255106be00781eb00aa02a40148253056e17342ea85fd23d2029c006845908061c0c27d81af05432f640c941af8bae24140d7843302b21b643b9883a835f16b424a81af106109ae36082a11045041e25a87e5291647a42e640a9801e0154054872b0dca041c0058b25005609560528fba820f015400780a90dca1cac0fd800d0752165c2fe826b21be098412a802b074e2bdc083426b801e0154054872b0dca07ec00685970752095413583fd108d09563958255085e2c22423c05501521cac00786e503f60ea42eb888b03d64dd40a08707014a05a4413826f051a20b441582eb0cee241404180f9070e0dfc16489228dcb1f6c9fb867983b61e7c3b545278526002c0038025074e1fb429340a9900e02a210bc8d1108d02a600781eb0152015433c87250f721cc49ba81fb02c6003410b8597003a47741ae802b014a4db4372488ba26e417a10bc00f03d6015405481fb001a19e4398872526ea058c3dc91ff1116209c14683410dca0294196802b28f249e42e6821707fa4eda372c1fb001a1cc4392937502c607ac3dc85d50b9e0ff48f486e503a64acc199488b801e07ac02a80a90e4a1cc419c8827145e175c41f83408cf302a400780550f8207ec00683a907ee47a4223800f03d647fc2aec5d7094f20ec482449b907e24121a4c787107909fe3c388fc8153201c05441c59c5622d2054c055038a1c9400781eb01524fdc13f8349143a51140158b911e310d263ce800d096e330213fd3f700324dd40f5827e838b003c0f5805501524fdc9ba8019038a09fe0128347001a01ac83741c58cda4f941a4800d0f4a12dc01587e71981003e02a81c51cf6003c35586a71bbe029c50e81fb0baa120c01484a7118507ee053827f1439003e02a81c50e56003c0fd800b164a126c01387e115d2094c5798703031e44241db881907963aa224dc055038a1cac0fd82931cf619e400742198036328a0fdc055038a1cac0fd87e1056e1c0c2ea8459245907ee0e28e7b001e0154395866d074e03cc1d780a509364dd410c92810baa173c13782950bae00341fe90a30e0e2a140fd85751a5e1574240853710463afc9d145758e562c1c0d4882c893739ec02a872b1dd2015433683a70ae9071602a81c50052126c35486ab0d4e00340538a1d0baa13544458483118718940f380d51f65222e0e2849b00aa1aac354800d014e175427e850109321a7c50e84d50bae) (q (ReplayFast.packedGroup 6 0x1db472186cb0ee11196182940488731b2c0cc442b9d1a410a1ffc60528a621347468f450ad90f362d5930e87531cec534439b8fce3d821a0c45f02810b6e5258d8102be0074215421d83120bfc7cd8c2e83230adc1fe8140830b1cc47c9417f80aa23040cc4163a21e32e205dc95912ae25844b2841119e102a63b986d723fd029e3f3877080cf48341de400f80aa003c03386a90d561a9c05380a501ee07aa053c05501521cac05d8a7302c602ec0548e7b00aa1cac03386a70d561aa4412800f014e19346ef802b075a44e2053c65719d6003428184f90a0e029c77e87090866120c0c482651dba2e4440a416381760154054872b00ce1aa400786430c8a3c4c82c845f0fc6064438440bb80aa02a439580670d56003c05d81630506299c4158ddf02fe19342c18a8082ff195c67585af03261cb20b1c0bb015239ec02a872b00ce1a9c35586a9104a003c6ef80a7040600a43f18ceb13f2058c0bf8709157206120bfc5870b02013c159883082c708646529326820f1a7c22a85a50026409a05dc05501521cac00780bb02c6416205dc055001e02a439583650c8a1194083802b017608a4584410780aa377c03340a980aa019c35386ab0d52209408380a907460bf49a8800d014e10ca054c17f020e0154033869f0d4e209400780a90e5e08743268ddf014e00ac1d289f90efe220a10ec05501521cbc0bf810700ce1a7c35386ab0d52003c675800d1dfa175c4368aff06c232047d940a980aa019c35386ab0d52003c10e864d01521604415421d82fe041c02a80670d56003c32b8ceb0a06141c3848a95032505fe083805500ce1a7c3558825001e190c322839b152a02146ef80a725ce00ac0278ad51465041e083817f00ce0154353872f0d3e1cc4481821d054323ec4799319120108764ba8553246d080e1db843282ff003c3228055020e1cc403388251bbe029c01589f900aa019c34f86a70672080c8ff817e840717fc50781dd94623ea2083c05500ce1aac3548825001e07740838503001a00ac32b80a70b0e16044fc804f10620acc76a410780aa019c35386ab0d52209400780a90052141c0068709014e10cc08383b683bb015403386a70d561aa400786430c8a3c4c22f80a981522ae41e68708815302a40158709001a061611880ba8153497411a80bb0019019e00781850c8e0154054872b00ce193c63780f7014a00945ec81dd0fb63a9c76841dd80aa019c0548185004a003c323864f014a03dc3958c6f17b2077480b81eb804a165a0eec72b0016064c383844f0b5e2ad20c2c055001e02a439580dd030a2c94015418580ce0154054872b001e03740a081850cae116c3368601043a00320c2c0dd274e058e3f1825b161231c433994148153003c05480f7014a058c753805500ce1dfc32381850e4a1cbc4138295001a12dc0f58e0b0df2120c5db8768830b003c03380a917b203dc05281631d4e27cc075864f0c8e01540c28adb052a003425b8e0b07fe07741fb86db0dae360474b8b91060e22f41eb875b1919077685183070b5e32ba0c2c00f0152193c033805501ee1dfc32380270c4e0614101843508be0ff470585d703b9080e00780a90c8e193c0c28d6f00ce03dc05281631d4e01543bf80f50e0623d40f5800d052a02ec0278c890eca014419c8e0b0bae20fc5b089ac83d712dc2018c3b1c15061600780a900ce03dc05281631d4e27cc07a8185001a0a540278ed5191107766b7890507522f6c238418582c612dc00780a90c8e015403380f70efe382c2eb864f089e100c20288f5120634bc5b6890517b626920b1c00f015203dc327806700aa058c01280270fda002c14985271d4614820b1c05500ce003c05480f70efe03ac323802502c61c9439788831d7a0f7410181e682c7003c054864f00aa009407b80a50866283414a80670efe009c32387c1086a113c1fe8d6f1c16175c241866711a60772094cec7066902a603380a91b7e003c02a812902c61c941a081850f2600aa0c2c055001e019c0548dbf0252058c3928341005636fc39283410e620a849c0416381ba050432b845b255104a602a8dbf0c8a04a43928341005504a6322866d0f5a19140f593a68153019c007805501521dfc81083a3074a171c015925d0b92140c76780dc8153015444c805501521c943dc81990e5e1cc4033800f02c646bc0948a0d001a029c0c2864d005636d44fc41858cae33ac4419381225e064a094c00911ce00ac09491370cad058e02a80a90e621c949ba81630f721cbc033800f0c86191401583a523ba0614006845f23ca02ea0c2d1e900ce0154007864500560e9405487250f7206648ff870d02520ff42e9809f003e139433988271b820f74481823f270a2402094c3a523ca100c2e584ab1fdd02a602a889900aa003c06e866d0056069c05d81af0282019c006880707fa02a41ee8671105502a603390df0bfa174c191882680cf003c02a80a90e5639ec06e806700160a4c592802b0c8e029407b8c891d4e4dd4652821916a5019e02a800f01521cac06e8e7b0c4e4dd403387db022e19e4382843522e205a404f81290c8e193c423800d096e113c70587691ade175c652877319120a340c241f992fa0e4c4a94185830a20ec16d4185928a1f5c2bb41298cda07ac015406780aa02a49ba8e7b001e04a40128647014a211c006806707fa) (ReplayFast.packedGroup 6 0x20c41682eb16221f8c0158677011215146514b118e0a05a4588413b8e461f84391872b151e1d845b1882b0b5a16a411b800b0d522c4c21a83e30cb604ec4a1894b121225046478c528277164c63c890511ea04ec6108b0e827704ec4c1898b0bc62f72610cd710c7223e209dc4111df210348a785f70bc62454644813b0d8125a638f88e88fc3240434688fc8a8b0c544774487927e3e5c4a94315867e23c211bc72b105616b45b18a8f14ce121c11b83150d56404a18ac72b0e461d845b18a67151e20ac2d68487046e1f8441682b505560ac476381170b52164c0b08b13003a3b2c1098689293e206c8ac83650cea173463c8c210a8a23d418a896112ae25a420885570bc62572610c335065e03bc77247e18e061c2435581931fba08ac1098812890f117c8848029184108de395882b0b5216b42c98b630ec22a3c3918a67022e3134589882522b2121c0078c79046e1f843f18c6f0866080c079800d009e014447a8c7d191231ca637d1fb27ae0afc6378b911e2a03c432c42378e12064c1158237046231c49044c9183261c22243d1590e561d845b18c4d16261a2408b882b0b5216b4547872314ce15146488487062b23c419f8953062a26b2648c96112ae2564485896912ca1df462945458e461cac08b8c910e461cac5478b63105616a408b876114ce3274652808916261a246a885450e12064c014822b16120d947dd8c788a8b1f843f1854512da51cc4cf45458a8a00ac3238fba994b3274651cc2b192132764a5894f168a254a649ccf925b532464b08969168a259233bc6470ba219dc07c4c8f9a1e254a646cd1d11dd32264d889b90efa26d263ecef30ab6263c20889ca98f3151447a4c739362264c48a89b518ce260a637c2bf1eda0d8c634c52b1821319e3468c5388221c7c35d4c4d85124672625c947072625c2391c6530e4518d631a88f498431f84891472398421a7c395876116c620b439183f7269e2c1a61dc53f11f130e64be85e312d92c464778cf91a391c8e34f8b110e4530d6014826498431a7c94f4acd8c96168c2c54a7b8e8629ea3e7cb7d159a009c853443d82e610f43e786f098373a0c81983309817168460580510ad2175c99b4c158ad215ac26f842d00120fdc68d807f181f03d42c44c0b920a413447582a5069e0d144aa4bb58b1a162407a8bb497832f048534bc98b422f22604c93112e62524601c39316712fc62eb8f6a97af14643ba87f683af0a4c0eb4b7d8b422df25e5c5a1079a362c417873d0e620c1417f8bc9975e2f245becb7d14a12f262d08bb51783009c07a8acd21e92ed6853807f0ad2002430b842c975f15ac4f8804300122944995858c94af21343d48c1c83ef057400f41238246358a0cfca570ff23fd40fb819f02912e9e4cb89b10bb226ea5d2c08f1372270c2ec899e972b0a4447d458f8c92163a5c7c84b10920da460e4b759d661a643ca4b65971209d43ca869b10452d861a782a491471a9c398821c856f0adc25d489f81ea195a42bc44f083612423f5c01f152e30d2201c8250805112e226844b0cad1c9e271861c8997151426585588a8b14e429b89a08997023c2ec89b886af234409f87eb0d1a2f745a284cb053a0d5c411886b0a8a2352317c69f0e4e1b5a220c371109505f63098e90804705f444f88a310ae008c2a0862f088215da534c69f0e4a094c5344b5b869e35f25acc5a11ed6390c94b4b57825a209412987050fce1d64705802a96a71a8474b86dd02ba055472c90969687524488f4b4191823dac02a4b3f82d21bca59bc64d08aa1f020dbc1b713391e7e3cf8cc910252c960ae86d891231ca473f40db81b62242590c78d1d992c1623c870895f7164c69e8d6e95ef1cc45b14af591c21ccc2278f72836f06dc4cf4af39e023f0a391c69f0e461c0a576c97713123bc448d43ef87de250a572cbb7223d2b7e72493c11ef12b2609581929583076c3b642cd929e09e44b2414390d6215442d814300de0b32422c0b90a6e34a4422840b10be21ac4408f57059601bc02b4ab98312352a3bdc77b04921fe20a1c87310a601bc0a14aa3954625e24f4c99513d226ea551c96b1cce25d2319c6331b852a0681c914094fb38b4434833d077929a634f90e094c31c9434f814087371a9c398839a94b334544ba4a4d86123892522c53710460b246b8868915c928ee4df89bb126239a448b4a399c3a2672473c84d11ce212251ac9bd132a2614519c8a7134512862508994945f017c2b640a38012028c0154a2394461752515c9cb157a2742023c0470019288e27e83fd1f75287634f882693ab275434689ca940f1a842234a05934641444dd49fb9692208a4f9ce43085a1db426c82291029097612e8c9082a71a940a986d893cf27344d4898b26162472473cc271cd9234e747884c8147028c7dd44738d3e0adc5f286d70d9a11ca461c9d712422dc44be48c18d9e066237cc6f90e11222e96e895e91071a7c436c421230a4e5a156c2ad108f0184413919d2221201e07f83be8f7301846ef47ad8e6220aa3c9c71b11e51cb61fe8ce08df31aa422f46c3801a1aa441346738e6220b2300ccbb1bbd17f6147919c8b97062488b45c98dee0b922cbc97d124225a472b893a8b070bcc47445759642175c5ee45538d422baa293c02b1f1e3022246c533091914862d58aa6890316ac33544719c86)))) (q (q (ReplayFast.packedGroup 6 0x5d26bfd02916fe26aa224c8f51ace175c6bf84489b0b2dfc4794449889223d46b3800f0c3604942eb88fb11fe23ac47b827120620802224c8f51ace31ac2eb86e10e6220ac2c98d8508913636613884a8893003c63c830b11f223ec478843b11ee379c22485769b0b23d46b385d71aff337c47d8d7593ee23ca6b3c00f1a9323e431588fa98d7003c47c88f50a72003c30d8125152a3184271836118d60e8c47f88eb11da09c44638901104629ac8e346078c0e01526a0c361204231841c587a718d534362d48d0d0ad2379496941ab869e06aa51acc791ade28d426593049a7b0a1417c8f8b004a03cc0ca8fe080873a1c14292591a523e2c02191ab18623d7421086da9a531a7c58390bf0db10b3e41485a10e4a0b3a68dd42d021934660f194229a2f1a546c24527a22e00942934d158d52116c687c5890c9205062c681410b11343684f9112953f1b6436b815d153d2fb603186110ad12ece34f8a1d17662fb2607c21302c12fb66078bec9a1723e478688f69a1318ac4ca4d03937618ac4d84cfd9472198a64ac3a7065d2fce38282530fd92fb61449250977303dc5f64bb78d4e00ac0c88e9c953302642e948e5953212d432685cd01921f943538c9511ca51b44fa8bb6959f1a9c5dc4a4598f223f45f98299104623c434588ed11fe476c52249f193961c74490450da5a245cc2e942a7801227c205ec13f00020a9c15180bd0a192ae60d0877094932ae4567818913ba292407982e508b623823a5c5dd103a20ec3a585bc99f7432ca284cf98e561cc40704cf5971e2a5c30a836b1099121e49f848719260ef2678c30310652b8e35087a110921b5c26f8ae299d325c472989148d0b18e445340e78d0a039c2c54ce584e623ba504c76d1412205c20085250971338ea4a899c99b300a41db48c58b1616947dc44499e8e176482487d10b7e16f4275809307da223448188c51d8a1122665c4e10acd0d9e2b3856909c22762092c367109a332c0928cd78c0a003a665c367109621342718cbb050e001c5798d95003e3a0402290c695e700640698f24824b0d9c425884d09c632ec1438f290412307c00f8af301a604947924cc98a324122662cd1905b932ee1438367109621345358a970f6e0324780815506f92cce47e8b3311e932de4a78e67129532ce3c38c58995b0ddc4254ca7930e1dd44c54c5f98be265a652c7a10d42383a394c7290d3e1c1a428cc1d10a1295e5c78a1114ad15ce0b98572903f207c5c04ca38a72155a64cc5ad193132761768fd299331d047444b7986762de2647c50308a21e02327c5890b1a193c3268df100562cac4fc4c8d8ad6137c5f04c8981aa188a63ec285218105062c380f502812a1e47e85d90a7236bc1488b6f1b5e23ca094c28506063f84543818f17f1010659e804105f204a2607c28505122cac89b8c0e98531cc4142911d225608725bac455170a387c27d87c096cb1a7c6a38b17a1421c1a567c9dd08b60624394869f04a62ae4841800d051e30a46858b1691bf09e447481f111fd1f567ce80271a32042e33e8685019e042a266c60f082a3d14428449d85fe32ba203c49d0faa1d421e1c5ad19310a7e5c880d50d5a1b7426f83f9159e007a02bc4210ada2e4436e40038a723bd441d855703fe02f4266885510be005c44088bf11be101c0018057053e0f0c5ba88228007000c0198ebf082d101e29c8557099a104420387950786015c019803110461d2c87d43c38aae13346ed8b6510a503fe07f80b507852cd63e687150b322b74318881d166930864608bba908b16a45b341d980321882030c837108a01842d58ab480c304ec47d8723167a0c1441b884503b20184639867791fa23e4480877d18b101869ba86a9050e4674006867700c24b9c6c741d980821c8c3958a67107607643b981170d4e1f6c61083fd0ed131ce353937498e3377c3814c6f8bba2412621c9a3135a17744d046418c82268a020c04105f22cf25fcccb90086058a589c28505f233ac60c8fe1153a063c621800919c919de14388271bbe4f2c7218fa88c83175c4d685dd134249e494140418082091e1828b3c8083175c32080410e5615a42b38c4d00c2003402dc6a90ced01063958a670276175c32090e5120a23ec4788cdb11da17c42f985ab0b26152c14c8bef072618c447488f302d6091c71b886b10aa21fc42d8b4900b609f40378de7008119de1fb8b128c8319dc4228641162323d42ec88f8825304a44228ab50b4a164c391864111ea23f447c8bf911e5211633b8b11120a04ec5d2872311ea23f447c862b0a7231643b9877d108a2402588c72b14ce003c5884c53a44623ba610c6a71d9121162de86a70fb6380a094c13b11f623dc3958a670e463084007812911e223b409d8ba50e4631e414c83931a5e23d447e890519b62db4422855882530a1c7b2836710962ab478080c90251308609d87230e56299c6108641167a0bac522cd1f1a5e324c47688ef11ea23f447b88f904f23e8c3468a450fb62402610c72b14ce2c4647a867711de46fc478467791f604ee8ac813a8a8b18e46b84237991a23b209dc72b0ec22d8c11b800b0d522c4c1fe813b0fb61c140c981a70ee104ee391872b105616a43b08a670276003c2a2848719391516395882b0b52299c3b08b63046e002c3548b130276003c5478723120a0ec422c83fd0012) (q (ReplayFast.packedGroup 6 0x1af23f0c37b105a20ac0518aad019e1ecc60f8a1308fe1e6c58e8b910ee60c241ee87e10b4a1f8c51f83a7209a227644e899713362444915897f0d1a1c7c35e489d91fa206e47c8a5312011f8e606802908ba2ba438486ab03251f862d787e1103211e468087090d56450a3f0cc79147e0e9c3d5d04d0fc2208a33ac68d1201184e2bb889c86f720ac41680a30f66307c509847f0f362e44556877305f2301c020918b06f6169430985b504de3c0409b815123161af447e461397fe31122dad18b10450dee63c837b04de208a1bdcf0123122bca168c305057508de4d38639136504b62da89b08147028c424884b01aa20b4415837b05d6007c7488a7f141e083440d8675232616ac23c84c9000a1c1c11b882705a204b414b423782d22f1c64982368147212442580d510560dec00f8e9114fe083440d8813192e19d48c985ab1f5e11e42648005022e28fc3f18ddf1c1a028a1bdc82d01aa00747c686130c2e136c1e88c1101fa301c1bd447f8e6a1eac23f882d1092212c06a820d07a2007c26f84db17ea06c4608447f8f561cd440d882b1092212c33a8f8d01aa464c00f847f04222fd258bc2390456204a0a0c5a50e5e11544f58507028129f673488ea90c724a4733892a8fa345747314511851a440417041a3980223d20b7cb170e0500461788389049a41243e885110a2e29f443189e1002205bc0d1485d89d23982393c84d0e4e212a1bcc3791b191ae61b886b9088236543d4885c8d7f18ac2ec8662853f1afc14f48918d3e0c140ad88910382083c5c24c0f88b645325c2c15b1d612dbe662858885bb169439d8b8508aa37e427d82dc96a7002c3529334967318ac5bf48df99b6237a599c6c517992c961818d2c89932124264884a94df1a940af4a6b94160ddc1bc8a9714d521460ae885094d730744244a5b99761e847b18a6b14b603545a94a0b909621343db8c1c80bb017400649638f6e2c92472c7211de1232e2838656918b3f444c848af87ee2d9242bc857089e14cc27d8d4690fb1a843cc887c914f032c441c3db07c208b4133485d81a60c0ca428cdc853f1a843d08a6b1092035400f8211053e38d23f5c6a10ede4cbc4718a0f01fa31fa3d3c6a70e4a4cc454487a1024a283c36b884f24c203f469b46bf8f4e212451884df19490b4e39d87ea82630b4c4fc8131141519f600586ab1ac5154e2d58552890b1a8436b86d9265e238c68885010ed5104e4418d8087eb094c3838d6324720fd2075c8050d0e03ac33e4349907e178c4db834913610eae0138cd886e724bc83c892a852b1e643cd87730fbe1d6c3ee87db0ffe200c3ac802b01de03a41b983ab0826272c4e886bf127621741d88d19066a066c0e38295171a0034242892090bb24ec4e889cb01d20f845c6830712411afe2458a6f0761122e1438334890b121441544138fb61e6c3cc87590fbe1f740158373075603bc40187ff0eb6104c24583b11a320cd40cd8287052a071c006882d1056178618484858376005423e84850805122e0748803074e0f8424588ef0ee6178480389328bc30c1c3e287730d7e1c4c2f046bf8ee6401c48345e18d162e349ae448b900603a4537441381d203bc401877308260e9c1f0830312c61dcc9944413876225dc19a828713da24d21d5c7730ffe104c2f083af07561dcc4aa848b13da24922f0c3ab0ee6518c245c7ff0ec1104e4e589d10ec224ec5c68f951241102e3f28c9a83ab0a1c0ea8a1708150756143802903c227e419783ad047637c420982bf057613c4413848b02c2303c35685a1003a075400784b8891700a414384f1104e16340b08c0f0d5a122c00e84b903a9104e14389f9008a339c42e440b850e102c15c82bb1d8e0cbc19a80ef082600aa205c40b050e0be40ba8ec703c60afc41386ad001a46ac02283310bc200ac07b88c51771178601383b68827011406291fb0156168432689fd2151102e1438ad506b60c0c76382bb065e325419a83a3074a00ac02280c523f637c405585a10b1a239464743b5972a2fdc697429d875a3baa14dca0f0c2e3d920e6c02700520ed208dc68b0816104c29c8c330f9a2afc411811b087616f401e84ed10b622a446584a30eea4e1452181cd149d067e08d870f0d1617842f2819f10d63a7c45086bf02920a7414d419f8e1e4a1c3c5819e910f09dc1408931024a257a14dc11b029209c414d88af02f518565b789948b4f1cc439e83050b4e05f67b1817d1cb9169e2d48887183a18541bb85a71959221e8c585a90e1a23cc42487731665186e4c6898f130e093c4c44513939e2dfc4c44449931a2fec4e44175866a0cbc07783b6827b2234447885b027a217a07ec8fb11ea003c2eb861b024a31ac6b3817500ea3e5447688f111ee003c30d812511d6003c69785d7061623e41388ca31e9e300c100840b00de1044602407591ea1d0c4158593105a0bac66f85711f2a23ec47888ed11e60e4c7a385130cca03f447582711672376c777888700e905d647d817511ea337c6b385d71ae905d622488f51ace05d44a489a3291a0bfc4c28673114e26f20bac449199205d43988d7299935234476417591ea003c0ba89b3139e269c664898882eb35bc0078c79089223d46b38c6b0c3604942eb8d7f131a260c4b589411252260417f8cf3105a261c3868f4f209214443e885170d16376c2ab840b250e) (ReplayFast.packedGroup 6 0x6460c8872d1bba0ada2cbc45b19c1064628087ed293e00946ef81908b0b07746124573813a00321ffc0051205077666b800f109a283c0ee83fe8a77436c60f87b71ecd149e32d8035264a4a244ab8b3912b913ce3708927120e37341c98572899b09c416186e1208a0e4c17a82c9069e434c0b9883f0bc624520c3c73d030d12f61418034890b155c0d188fc87a7458c1e98c89225911ee23d897c88ff165c4eb4479926e249c49c8f7d126510563c78eae881f23c42c188ea881335b447443b590563b6441743759272218c49942ab828e2c7c14fca5b053d07a63d08147151e2a240f483750b4220c456d82ab024e011c5068def09090dd635087a10dae2a249989261024a34da0f4c6a10f421b5c5448421083e0fe499881250fd506ce005800918a2169422682ff0b12163407a81b2828f337c0a341878d4a45120a3c1e90e7a061c5e58a8f028e0dd21bdc71511e506fe00282ff18a200540df9117045a3804841800c828f001402a8b95028e240a1bacbcb11e907a639e8a8f11f5061e5e5869f03d250440c3800d228e060c532418783d204945e5873d151e03f434f80050016116c670814117b2061c1ba869f0f4e1e8420f8b270d9213921bad25d0fda009c5e741e98d3e32c439e8bcb000a07a46a3818713ba29040a080152662224492e859117d63e7c00641e9800a2f2c39e84550d3e116c525813702b607a422e8bbf002a149c17f88f111da23ac92b88ee83d311545e5869f0e7a116c52581a90ce5051e47985190d7e23e209ec285051644dc0b74135800a16a4279882e80eb00d44854005800a2b5c03a88f4800b01d4002813511e9001603a88f5000a1d0c47488eb03d223bc6558b2f11e101ee171915305c101d6002874111e60dd42a5837b000a1cac3a1847f028e01d417c82851f22403a03ac37b22b20dec092813d0a960ed400281e9082201ec3a0874308fe01d47b185d7014618520a3c37b03d204f4002872b22b2347c0a38a3313790dee23f88fd000a1cac47f80050e8623a4475841121490dd609e88f880f704f403d804e862734244c942d5936614e44cc429b936214e44cb4225922a14e4488407b827a01ec16a8a710b42089203dc2d5000a1d04395829b0b422acc5d78b7d00f601f4189860f082a133483f869c86270a6c00282d50b422acc09a8bc485ab00143a0872b08fe1d0c09a8b2f027a30ec16a8ad717910b662c4858d176a03d4853856a85ab25bc4a28913134e236c4ad429b827a089661d88f683d311fc47e41478b36364a09ec0050e56506c02a413585362cb203ac04111f204d44b08075129504d602088f911da01d4677807512be028e2ec8ca280eb14e413c85b4809f362447c4005809e3d94872800500ea3c7c8e74079804e00943f8407580ea00140518aad009e21341ba90e51eca1e6c3b9847f11e623f447888e90e3e01e44958cab12b101e620893b480eb20ac41682eb000a028c556804f109a0dd419c90e51eca1e6c3b9847f283616ac03a92c300f2249c48694b912a901e61c688ee80eb0bac47588fd00ea25a447940759cf2411c09f8147276a09cc18988f319d2103c204808c8077247448791b1122500167ca80a3009e21345f190e51eca1ec423f8005079a01e2002c225026a028c556804f109a0dd47b28f950f3620ac2c990e5018e1ec423f800503d22fdc01d82d50b6623e201dc04f1eca43940518aad109a0dd47ca882d05d6324c11281350f361ec4063800511da11fc0f4904d067202bc03a82cb007623b482688fb11de30ac47a85d90bd6037c29d8971125e04f404a4005800a174c2e784ff09761aa45f54225826a20ac0278f650b4616a463c82250c8e01543228365147e2bc401541358146013c7b28f950f36439423f87aa80f315b479d8fa717d5013e02780a30f66307c509847f0f362c7403c813501fa098c7ca837b03d104d609a847f01461e6c3d98b1d142601e460f804f155a2cf402082d904ca08b411488bd239d0b6663c82fd07960e2c3d541339a76240203cc0a3009e203c4018aad019e03243d98c1f142611fc3cd87b10ee62fdc416882b06f60b6417e828304b60f2c1c58133116201e47c487090e0604bc0c94133a09a04ca03cc8b3097a320c01580f90b0a01e463842d99056164c1bd8bf701461ecc60f8a1308fe1e6c58e85d708f20b6403a447986f620b402780a30f6609941848029004a08b409a91391bbe06ba16cc5d705a9013e05187b3183e284c23f879b163a175c416882b0b260dec02780fd05fe0a0c0f485a500ea0b5623f88f90c5626544f48ca283d32914475404f809e04d6051847f06f61dcc47588fd11fe2e34474413391fa23a440d8989171a24a2027c37b105a028c55680c90f661e6c5c887e10266013c67288ea809f028c3cd87b317222ab4064882d0fc204cc1bd882b01a6033c60f8a1308fe2c743d8889d0b5e31e40b38d1f0ca20b54027844f08f211d440c8b09147e1bf438081e901f22bd409a807780ee0032027cea50c2634043848ce11bba0b640274613900228fc7b980f91f5a0b6438342d58b260b5452988010c2610d47b98fad0e0d184e309882294a72c1440c489d8f66307c509847f0f361dcc44e4133851a0cc41d783351dba0b5451f81330e0922762d2889c903723a440d8a5311d5206e346881b1335294e38f87e3828a))) (q (q (ReplayFast.packedGroup 6 0xbec3d2877300aa432c4778905086e4ca222ac95712be2cd44ad44378f9a385c803888b1f5624a21f4c959259634744a141a7896e108467d40698f4a47a474b86a100d2001c004809d0b9e4c4c68686430c8e01543928f1d068101a63d291e90d4201a40068fbd096e416468680550e4a069c053406987d201a41448ada87d31e948f487a30d42276442280550e4a2d5c41340698f4a47a42e985cf262642143ac864300560fa402a806910890fa6005818d14d101a674b80cb0f4a47a498987a30f3201a470b85a922590bee0078e97013e1e9486585d3096e2eaa16ec82505ca04bc7c5422d845a442a166ce43198e3cec3b441e983d2012215bc00b08b62d92145c36f07ad050607b866c820f041c0a0426b917622fc43d887310a6005c527862d0a8e177a134c1ab0e8d096686585670ad2455c21189d8845f37144de41c78efa462c56e8929277a39541f488d0836327344c58add135106ae0248065238106260d5883c80cb1cc45b1806482af20945ea8dde80cb1cc405d87ad0b56005403283070506055c0e08137009247fc2d581890362240c3c988fc836316ac0e381b11205071e4c388d1131506c62d489010f92234459d89ba831347fc4e589d513ae263c38d86bc82af02ec3d68065050608fc02491ff0b56240447e88f312061c6c9c2406581761eb42d580150b5216843988049031219f40d9867300ca055c03280150376096433e825f03ce432c48293af038e1dcc1178219036220940ba904d04d2390c2b68051266e20e415288ea84d31aa42e68e0b1f12090651f8708845f432c11741c7802a06ec12f90cb038e08be00f822f0e0a358c3838a3f07fa382a117cddf1f4e28ba0e3c0150376097c8658259038e135c8618dff2131071e10c826b03631c146b18809083a0bea0abc1b1038e059400e919280cb241433e801523fe08bc0dd8c472192059400e801900ca209413481751206055c14589ed12d625cc1208f7080cb24146b1870700120fdc032856d0bae3282134cceb120a3e9c128d479058908be1288269005208bc37c81ae84a322948ff890504a208345f9826b904a05d409941b38e620bfc0d9418982d2062447593af11da219c4784153977617eca24414182822aea05dc1530506003c02a80bb0e6201245478a78839f1cc417f8c510bfa00540d9cd5304d62ca205dc0bb00aa1cc40078049036600540e782ff0312354c594867d04d7082c0b241cf91d6241447a904d11e2073c48088f311fa23dc5b0868d0efa104429b826a836701240a98055001e29e42d68ab4835b1c140d6881882a7054c02491ff001e06cc482428b92ea3f144b041b391de058e7e288f082af249c7e2892482a72a5402a4133a8c623ba05dcaf700a9013622f87c08093161405d8a13009a01241bb813302ae0c148d682c105163c9a099c58501760134024866f0bfe001402a800f02a61cbc0b181330365058e17c82850bfa058c41386f72139054e009858501760134024866f0bfe175c0028055001e04cc0a988271bbe0adc9a28acb162642748fd85af0dfe2a042ea42b7809a02ec3048585000a0154024800f0bae17fc337813302a6209c7d6919d1a5e240c81181b30c2610d47b9853309f606fe0148c908367408c166843682a7209413782891eb60a140b7844f086e17ba09ec289027904ce30a85850176013433785ff000a24042708902809b02ec30485ff0c16284c002858500aa003c392869f0f6e1b5c0a985c90026209c02680dd02661f0416e83f71635013602683f71ffe1f02026c2b7001a01342ea413399d6037492e87c10e0a0fdc4708192809319bc05d85ff0b0a0154007869d0e6204cc137904d043a0bfc0c486a91bbe30bc87e81bf039a227c02441338d3a02ec2ff80050b0a23f44818609026606cc150413391fa23d447b8537026506ce02a8731036627ac22a85a516161934246469d817617fc0028585001e4dca337c0bb0c1217fc5098aff14fe083c2f58303017617fc2c28055152a191600791ce8bd70f841ec80e91e5510de2d885eb0a6e10dc2708d3b139117ae4c089a5134617ac4d445ef9ade264451c8f23132917ae98c89aa8b931a7c5ce44e195fa172462f84e08b932a8c2508afd0b921f247338a2c886f35bc4bc89bf12ca271c4a7899b131634cc4d486311fd610446a88663086e17bc2f5855b0af237cc34842cd859a191413c895f12ce258498c89568c8b252c4a889492632250230ac0050b0a015439789eb020e2cda309c8f11f0623f44808feb1efa244a2e4c96b130e262c7be890e8b67254465b894083230bfc76d40bb832200242c28055109202ec392869f0f6a2a5c15b8612817700142c280550176003c4738af71092213410a943325a2174c0449345067216cc47744e1933a28e433787f6817700142c28055001e2c0c57f8a950ee6309c4268ac518460ce453f8a3109c213742e98e0b17a2022481f882701764cb48e740bb952a1a7454a8afd0b92413430a80ba8b930bf42e48a728c2b1a243228a730c291a764f28f1d0cad191634486f70c2a0bf41724615904630ac3eb45b3985623b20c8c58500aa377c0c8800f246206442d986138ba6031c6e545b3800a06442d98c2717ce213a2d9c1910b0a01540078bd10d8606442c2800f17a21fa20c8c849000a161402a84d703221c943de82151099) (ReplayFast.packedGroup 6 0x109ca40853315861b7c00e8a6e8afb15f45708aa88bff31f49458e870bdf1a8c92445df9ab23ccc7b1407b99d6306403d45c98b42001453d8283275e302a2c2c62b0bb214e4387811b0aad15fe9978b768a9f04fc2a78b888aa7063c03b400380063bca2a7c81d1042153a2a8c77718b114d629884f70c921622293c54b150d132e2a584ca8a2320dca3344cd80162eda22ac7df13e510f647089fe880f0bcc5ad405b8016016a0c3c00b030d0f7e349840683d702840f543d78e1e4a1a1e9c5951fd501061238040853b0a3414e43738aa20122055c73311c1026e6df8048801b026c0064045808a0032016c02d0019002600480aa810700240414007800e02aa03fc00700fd02060038080836f266467181b6869723d447c8ef512090d0e48a85e312210bee99982f5067e25742f1895885eb30e44b84297920623c44748d6d11dd092602f87a10ee60bec06180cd04920d2c482829707860dcc4f688f085b73f4447c429791ea23dc133c8f311fe1a1447c42498f4224143d0805f019a09243b980a68493030c39e8a8e819b030c39e8d8b01861cf453a80cc847f31bc7624133936e26cc4c18b351341033647d87990f42017c48180c3019a241447b88f311f2177476241098e2a3942066c73d0aa5030e08484e101861e643d0877321de03344e88eb71185033606686a117b2030c17d87730265030e3cc87a31d2e033408482fb0f4a0bf459184e1018608fc2d08cd10d9e20c211fc0351e1611549924109819a1e8417d87990d4204245ec926481870bf41d1936d21be030c28883d68213017c17d877306e603343cc8109047e23fc481805f0f421e643b986a101c2099c43087cd04922dc447442678a722f644ae42499a9a1cec62e83431a5e2e947e3423f819a042417d87a30f321dcc4ce8999251224443e6871716e225b417e936d1542317478b4109819a017c17d87a51d2e1e8c3cc877321de08fc4ce89992512264c48887cd16e231644b6899505fa042486f8882847f017c3b98229a0f223e20fcc8f311f635244fb40cd83f213843b9805f05f61e8406681f9047e399405341f9819a07e43d0805f05f63a5c3d187990ee608a411f82f506e623fc17a83e907920b9c4764229819a1e8417d8229047f24ec4e889530b0a2482114c79921de033402f82fb0ee608a449889bd1292161448b422998b226dc4d98e21130503360fc87a100be0bec74b87a30f321a841c38249087a033411f84cd21be313c6c082db24c20fdc1148535174a1dcc06181051fde07843ad802b0a12189c41d89d7133e263c5bf89c2847f1e6417d824903f203341c3843d1d2e04249b182298f4a1e8c3cc86a121be313c1ee8d8104ce369411492610ee1033621e8249070e07e417d805f0f4a3a5c3d187a10f321dcc06690df047e04241ee82670452220c45e8829052d08fe3b9834a819b0e1c06684cd0212220c1ee882904ce00a4298855d0d0d033664480cd047e0f7c41491cf07a61a1c27c8680847f43bc11f82670052009429885270d0e1a0c2d186588a4f3c2c7579324899b2e9401a852712bd10f6124805f0f421dcc41a85ad06950e7e56d8c1714190d2e0538904849313840fc87a100be0bec74b87a30f321dcc17a824911b24b1a124c7990f463a5c0fc82f5070e017c05787a10ee61a8486f8c4f04910bd630885a9052f04246b44249a1de09244eb89d11d6e263c59d89c28493092448b891f052e243a124d0ef12060bd44d789bd129226141cf83a11076179c1248869087a2782124c2491d5d0bd614b8c5913050a5e41d85d70bba26cc59a89a1282216846f2800c83f31e843b9879900be0bec1a590ef099a0a5c0fc8c93217a0e1c90e8c4b0f9a15fc486893f12d605cc62c897305ea4bcc4b742f59d2e18443d28e8b189e343214bc2f5052e25dc493890d127e16161388d5c852f0a5c4e78939123e25440b98f4a852f16144848297129916168a589ed09e624d2266d0ef1206161417a85c9099a248c484904516b513362e4914b107608b426684f28b9325c461c883a8b0b07e490e8c4b0afe41e44b6457f8f9a0e4c12b890886971e8417d87730afe0d2c17d86a10e7636049a686da8aff04cc04c457b934e1c5c4894547967615fa270c73b0aa5135e7cf8082891b1844686443799b623c21f4c921122241e448a4301a2ca20ea17dc6a126ea1e8474b87a30ee60bec03183010606295416086d50aba15b2180c2fb1d2e1e64180828505f20fa2180c77306023f941d490ef11fe240c3e6857b24150c062d48bec85f71e8402f87990ee610dc142848d06021c3439e82fb01310c067f28301105912363d18a5506061e9474b879914ce1cf436888a7058110de3d0805f0f321dcc3508d2106020fa6739882c85f723d441d85e305f64592180c2eb06060be404c883b045a0c042f189b7122a1c5c17d4301a1a60fa217dc9b7122a25c414bc7cd16e108b68b28998834f0f8411683da814f2e9441d4099a9562742034c7171229017e3d282fb00be02643d080690ee618d447d40998d42069c04c409da3ca029a04cc8270ca63d6202fc6a1086e0c043d282fb034e389c86580691d2e1c9470b8827091a2d5c14b809d00be4d942b491690132195a180c7a100d20bec180448d896a1f9455c825281333a5c04c8a990b9e1d647c48d46886f1e6448187a100d2)) (q (ReplayFast.packedGroup 6 0x32a4243449191c6109420d85008023219439d80111cca124458888fa87cb304c2ca8f4907ca376c33082008923347c63c801311f6069669788f70cc615dc2858435092210142ab88f4802300441b9864480231cec092801128ee0122008c1250e761fc400888250d3e1a9453381a515960be47c585930b4a0b4e0368d0a834b23bc47f934b26ae533c46f88ec80231cec00886db08364532008c73b12c60b4c057801b002604dc0aa914d14d6215c5338011050a2b2c17c8d3d1f161694840401194d61cec09287f1002611a40d28db911de10dc00841a58b4a11345b740119926240c69788fb11ea23c400885d9034a093448a401191ee23a4476801111f11fc63508a890f424cbc36b8d11084a106c0148f310a011fb6146856b092e37fc2918c1b053a44ca233c28508ce3d6a3f5c42117551fa635392a88fcf168455a86f9175d1ed62d090f50b1a03d43da47e181de001a280c76b0ede140425c47d98e5e47023d2c4311e261cec477890305d623c43d287d7871a03846be89068f4b0ce472e87a5067611e448347a592ea24343d28926885710ac02a47d5a26a0cba2bdc029004a1962218c52d0e8216b40098c99092e0fdc37f857b086219bc6c587d48af716b46af406980aa1ec403489b284d715ec8cc41f584d607d2299c305195d0f660098532821b0c0c1b883d907c203a4797810c8aa70bf47b989e5089e4494470935105c20b8c2a9802a8fa316ac89e47cf8d3e39fa327c4350c9d1c262d08be10e1215aa224c5d908911f062d0866a8f6f26344c5890f130e329c39689288a1f245c4df89bb0a1e24c2396c68d0fc517ae60f8b91041e17aa37bc5a915611b3e4b885dd12f918d631a93448d7f19b47098e43085a4b04304801d19da33ac9b54483851a339c24145819d6e2742241cbd91c2649fc916829d0ba63a6c015907b17a5117673489cc859f168c82f858d0c96390215bc725056d01f639680550d7e01f20bfc7251a8501f62d0800f11de168c01c88370b4a20fc41d83390ee605fc99991fd23fe01f484782cf0d3e3ce436b417f8b42003c2d180390d4e05fa094c1290e5a16842d185a505bf23cc6a4890316fe23d2145c0510ded063e28c901482ff168c2d08039031e05fc33684830d3a2b92094c5a311f501f617e8129004e01f43674129850a0bf401c8d1b025244949a8802a82530a1417e800f0052193422e85911862442c09482df0a0217448fd903f06de423a094c2fd001e04a4145872508e6497a0c7c5a10b4600e40bf818f0fce4efc7de866c82ff16842d1803902fe19b422d87d8831f1a9c38285970e06063c2c0920f25d6173a396c5a10b4638cc47d46fb8d4e209c7ad813d096e116c0bf84028def0ce484746f58fb61daa0e7c6bf039d1a1e34389f90b9e286c2e94687814a287a15ec7c91d85038e6ff8c1a80af0af402b82c08003016400080e28a67109c39d85ab092e124c27b85328c2b283450e4057904a015c7ad4377983e0ddc30a45ef8d4a17ba30ac619183e2a5c0ae8615057e20947ad84210db9185660f815d0c322a5c2b286dd22b617ba1aac5dd06a913ce49a890712721c5c279453582b206ea23fc5a308fe417c2c6864b0a6a1edc85386f68a6b11fc82f864b0c9200ac2d18d8b0e1a20bc30a879305fe1d1c29a860d0c22183c2c3856b080a3e9c70287e726e1161e7f8901125b114d62d18f6b1d3241fc343915d0a6911fe2d1882f05d6362c30a87c10dea1e4c17f872d0e8e41fc22e845b0df642dc01588e10b0e0ba41c383ad11de11fc3e88f6a88ff183c23f88fd12061e1c3de47c18b4639aa37acd8b0c2a1f5c1fb8e630f9e006c37a87c08faf168c6c58615175e334437a845b0f83404402388268f7b401c47546158b46362c417861515660c1430687470f6e1bd460747b78b46417c2c6864b0f6b429c720842d0ad51ece7c081d48f6349f43d6834305ea08b412687b10bc630f23d8d11b13691eb63d6893f121225344a78c9f25191eb63d6921d0726533c9c447ada4fa20ec3bb8979139a34ac48e47ab81a20cca3d3c209066513ce49389351246452c27947a59cd224023d1ce4108c10fd63c38fc48793178c54d4341879223aa0c6c3f50f4600a4012818d068229841fb8d808f4735ac1fa479b9f9623f23ccc411229d1e4e2d18a708f1f0384493477d8d4e2f620e3c8ed14e629c487582830e1a1cac2d0918b2366071c48d891d121e503448941c7920223b4539872b14e2168459190eb0e1a23fc8c582fd038e50343be93d31259071e3e989851302071c3bec2851fbd1cce35d883b080a2fc2001c5e300051cb63258f848e13137c7d346ff803614ac26f8e748dfb168417c8bae8df3168455844fd8a0613f42e642df96be490c16f86a90e1517262d090f10b911bde3068be08d9f0a149e646c992021df447e40ed8d9203b400346c9a64203b400446c3928641e44a341cf9852073a35fc2ff14911a7602f866d16861b62340c2fd10650876398821d01560a3c1428015036519be2d48ab48cdb1a9c71342b58b520ad40ae86d5213e15ba329c6d9153e05740aa848c8c8f0be414282e114c603cc840462d85f20a140c7862c8c6b0a142fe88270d524922316c2e114c6020607980808c2b16a45588f6b17da39d426c85348c271ddc80540ab8156228a305c73b158518269218b7c8a67) (ReplayFast.packedGroup 6 0x240c47988f7023e14dc5b688e9081a156c41185f70e3e365c0298eac836b1cac48140bd824208b402a879b016f0bac18382fd14be02dc09b88fd0e4a1a7c5838f1d0179048602c88f0817b292c00588ae816f32fc474405984e627b41c68bbd0ee64e9456981c300b2048435986c9069608dc05b899900aa1a2c20d8992816f09cc5de89ed0ee60e349d281c300b2048435986c9069632ac56980b7099e37d414c830b017a16c40da88d50cb601d20dac38d13da048435986c9017a09cc88c8ad301122ef42eb8e9b0b621dcc9d281c300b208dc05b84cf1bea0d14185874305b6114c2d4865711fe0364345882310aa00fc0da4453906215a41758c62817b2ef44f68773071a4e940e1805902421acc364823715a60eec05e86b304e60a641858ce9189216e469240bd80b20c2c3a182db14ea02f216dc7430b9102f602c8743177a27b43b9838d274a070c09086b30d9208dc41b8d1f188602f4879924711fe23cc2c982da817b04845de838d15a602dc4f684cf274a09cc6fa8345017a0bac52f8f5310aa04544fd40bd93da1dcc1c693a50386016409086b30d920d2c1a28b45177a2b4c05b84cf04e637d44188593294223ec6f380bd1bb2086a1a5c54b045a015411bc6a70de908b61a288370695048602c87f3177a0e3456980b713da133c3b982731bea0d1441b812114be0a94437813711ba1e543a486c91b3a08dc2a5854d00aa231c116423793da01643f98273071a37d45de84cf15a602dc090886f11ba1e5452f93a50e9a226c08a814b033a005c46b8bbd071a2b4c05b89ed099e09cc66788230cb616e42fc412185da160c4768cf311f901665de838d15a602dc4f684cf274a09cc6fa8345046e00c4437886b10aa22b443f888900b20f242a68095004204844114237854a0aa41798115120621bc4f78236884b3c6c3a1830704c616ac61f441b8b72208a1f4c051055204dc5bb86df0d424c5a10ec6a704390f1e00e80190c450e7e86586d31d0637c4528437988320d267f8856a860348b419a42fb850a285a0b8c6a102e22dda14dce0b0cae173211bc89b029507560d290d91ab10696a26884882bb03540688a99096e4a420aac00b0d5e1402096c2111ce1022e3508b771686389c0458827024e011c2b581991055022e2d086a10c162ddc99784b51686117c47784af011605c407088eb02ba05540964171829e0564096c01f0ae64d92045c6a116ee4cbc25a8b4319d63cc43b587ef0e4a3f2c3838ec903520c22033c08f2382019c0458ba50132023c482904118e647fc73b8bdd1171019e04c808f00aa1cbc3b080671205022e481808b0e5e119c0968a171b7104b6045808f01321cbc3b0890500ce23c447e8787185a0fa2033c905086e003c4778c9311e20fd419f80668117196c04c808f08d2015423d92c9025a240c0d281d51242272c4dc89d113e228ac1268b7102e21ff43c4878b09d6146c46688cf10e621a42f2808b087507567e68b21018626c44e28919241a0a6c2f18717082a1ff442e85bc834b4b242c087cd046d04b64818627011e4b2402a812d034a075411bc0c31389075604792c90132015412789b10bc611ec54d88ef00aa0d2441d833903aa47fa0d2c5ad011e27444e58e3d086a1622096c5db025a08dc31c824f13710266a5180988187093c3c383008133023c533872f00aa02641b886b906f21c9a04cc08f0fb2299a047c73b002201a4047809901860bec5d281a512090bee2d68cf081871cec04c806906063a1c62e8011011e015434f8f1d1c4a030c5b2843508ea02a448282fb11f60f4c47a42fba60620ea061c73b08ce0c0c694815d018618bc2a984dd0f7d026604c8011011e0bec4828f1d174a06921a1c9b70c56270217dc011011e01a439d8a7310ca241422988ed18f20f1a047c0690a7a023c04cc055001e0264477408f80d214f404740c38e760c0c74384250836295400f805d211d023e04786a10e7602644779185073d026678e8034811f1cec061809880d3023c207801100d20bec00789050686114e495892f20fa41e21a1c8f1069e0d2a17dc8ef24ca240c3c792990fad01a6034873b0d420bec02a800f0d390bee047801105f623bc932878f251203841e4892e85f71a845ec8069811e1cec475830901c223bc007806901323f2c12440998d421b6424886d680d300440478309002602642d68e2500d1023e008873b0ec210dc04782fb001e23bc649890311e2241419f8c77077a093448e42fb811e1cec008876100260bec1a18069890e114c1e78069136d121e1e7899d1222266438b87b088a70f3c2f187ad12050d0e39d869f16e90bee00889051206023c008873b0ec223c40d284870686175c00980990b5a36e421b824d0eee31dc12b86c30ff60ce417d822d0726142c34f83c1092a03ec22986830cb20504078802506662b245f94487936a178c4cd41a5a44a240a04cc73b174a24144328c791a3e06944818ba9137d023e39d8761011e119c56d408f8d42030c39d86d90dae05740aa8661084a007c20d83ab011e3e040068b9a811f10dc00886a101861cec36c86d702ba05543308055002623bc2438099192619143b5850509f62a6c24a85ad011d198602a8d111e0d121e4778055034242447f084370132324c32284870c7d1916486893f1aca25da243c33f090e0d0c54d4487849a))))) (q (q (q (ReplayFast.packedGroup 6 0x260438c89a6879f1c8447442f7930a245c39089c084ab241c49487211271081e0f3879683d7083c29a4183830619f202bc15b1ef60c145d8856300ad079e39c82f70bfd03d634987cd0dd613b467b40a5851a07ac015400b804a029407a800b04aa079c143843301ee1754200882683cf09540248255079e081c48281e71c16111e2eb815c83cf095407a80270b8a2f940f343cf814a095410385cf0bae05744824347a77e288c87a425581ea0d1c25b86ad1c16432c0ed92af042a3af20f5c3af0865079e2b681e700323fc20aec6c9107503d605280f50b9e18149b28a0d1d060e9c0f581db058a0ce42eb849a81eb07ac50680f701ea1b4c0ae8e0a83d72834052802704aa03dc19b939903d5057605283311d0612bc753815d003d079e00580252196079c705856d1d7a12ac50780d121be0e12103c0a5004a461410390cb26ca382c07b83830ada0f3c25584b7003e079c0688ebc879f46145d581ea870710845d59156840f02941038421141a2eac9408e82840f461405283831d06209414384470e7a081c36e82150f4d0e0e052802701ee0ebc1d383b30b9e17242eb86050e4a1cec39a873d07064eec12a83cf0d464dd48f18bbd1cb517260138447140e1a8c12a43018d461a9418045b985ca05a47f141e383c650ba113c5ab11e623ec2ee85990a7e18cc11383551b0634e22c2c3a9011d160e09288ea87df15e4604859512da0e4c1f74581891223da2b9c34d100d154e496853f125d15360028837139e1a2c280453d9ac21cf414f452d98ca266205bc0b7134d133e0ce90ef099d146e04791c08a03272400289ca85e31f34280891302e60bc440f8b7a8a0314043e68d2a8a0324544878685122113ae4d68c9d1259137648d824f1231133e90f849182e61bc48c788f6891b4f144e687151315122682888fc890f2f0c48144758b2a1612233c7350f762a7a22fc71915b91156496896f177a26b2229c93312ea2ef44e5442b828a2972040c2e501020b82212c5670dfe10b220dc82d105e16943a3440b88161e72206c0ed0b190f861b8888307c232b21f4c5e317b50f861f0820f1105017636d86df104a1a9435187bb00ba0afa0accded02b2307a1cec5dd18b220fc2de85bf03fe131c05a8f54869701542d4842a85eb09ec24442db932217644d142c5804a009c3ea8174855332cc47e40bd8dca0bd44f780bc85371b6c1fb8a4a84c732cc4c34237851a228a0fed0690a42186a0f9c3770ada10a42108e9122a9079614690d680870be402141d18832159a0dacc8b01d90666544819912c61e8436b932f0fe2134c9308c1f27b9066663693c882e31a9c6e4414f829e17a42f3886e829f20fc41d83530f2221ba0a0c6d70db210a40a78159091a007a09cc6bd107a04dc19c91ac82671cf42ff41218c4e493416240bf8d422dda05ec9970bc626c205bc68b1349016640888130e0a1c0c292852d035e3fcc0c9403f81ba0502016c307195d00060008121016e00b42d4882f060e0382016c0b700020164016803f012a25d201fc001016e19bc02c802d12ee16a41a282730d16208c01f890d197e0bbc6a7893e807f16a414c87431f2a362c9d7896f054a14fc0288b6712e100b600080b70cde16a41a2827305322c8c78d802114be0a9409b805116ce23a465f8095136200fc6668c2b073200b49d240958b52357a01fcd171b0e271443e89cc805b2c8c2d48f1b00420a9401880b3027237a442d85e71152210c3c181f3043e0b22010c299068223a2000c8fb017a02dc02c8345106e09cc1139007107e1dcc26785d700021acc010813703fa2fd443e886f1136333c0ce842502961b3c08a8e3922ad008605e8001068a20fc2eb90070ee602dc1398bdf055201441758b15053215b42148021081e33cc9d740218e6a464c1318cce80030d1441f85d7200e133c3b9822714ee02f43f980b700b209cc3648749000225d44d88f5503fa37d4154839900a2252c2b6819914e5000680386c90e920d1441f84cf044e29dc05e80b700b23954010897110de217c4568881000204dc0a28425122900062a5834504e600041544021a00e1b241a2883f0bae1dcc05e80b704e60c2c7828021055201442b68be10ad206642d5842d1c861154960801b003a0a6c84c8e0b0a0e3f3c0f284708043401c3b98345107e175c78280b71caa1d24267822714ee01641398137028a04fc35b886f10be22b44478221007e04cc709802d012a00841ce81d1274900fe1cc8d51274a00fc05f4133927e109448440bd817a4ba448140bf83e6008404a40bd868a20fc2eb9007099e1dcc05b854b04e602f409989bd137627041d48c771c8e333c4c289bf0e7a1a846c586d9134604dc1548051017e15a446a85931fa104ce05e8345107e175c8038773016e09cc1858a77036a0ea4667873d1b1604cc1f4856d0852108411b86a102e21b646768ceb297508de05b822d875233fa0dac345106e20fc2f9830b14ee175c8038773016e26c44e289c9242a31dc7238e4f1e0a333c444887b036a43cc35f861b1ed62cd42ed41b5868a252c61583991af24e94835817702f2074205ec8fb11fa240c05b83450d3e401c3b987250db204dc13982a9107e17cc267854b18ee391c727885f10f6220400040b79bae23d4090822d00aa09cc14c80b71f9602f497481b51066164c2d685a30346) (q (ReplayFast.packedGroup 6 0x240c65988f8857b20dc2a585ed0082115499b8595001e23e42a28435043b045c0ae41cb843a072c3a28a928553000447742678552240a10ec74516c623aa0e5c51d11f507261bf88ea837717b434486a11076289483e405f80be15fc930817e830726146b78fd11345044e7c38019114d013e5ca88f311ea23f40278d9111f5036e065810e812324141cc83170226036c0ee813511e60244475417d9c5a0ef2048c17d0092024455982f9050a164c2d181831fca440c7e582d31f15060e0be80491566168c63c87610776060c4cb899b1efa169c48841839566168c0be94bd0ec21c3455985a30b260a1417c817d009223e40028db918f6169c3a3862d197201442ad841108d648343fe409182fa012447c8091105a20bc38685930b4631e447a81bb030623bc1c68fe51f960bc447f41bb928a32dc31c8fcb26110246476817d0122060e48088f51cce23f2048c2eb11de00140be8db9071a09e41648305009223e41dd81831046047448088f511d2361c3908b710ef614540484183809223e40028c7905aa1c9454740db82260c5c482839903060dcc477833b04e60e3432d80050c1e06ec63c821d266220ac416859305d6512c18883bf11e6240447b81cb0392036a10ec73d01c106ee4778005028e03820c1c317022624141cc81dd026a23f44778183009223e40dd918b04e6512c41185390b760af44cd41bb809223e413981bb0cea3e8a0ddc8f719f22a3a0c1c8ef000a0dd447a81830376087407041bb84e60d2c47c88f728f63e8a0c1c8ef05320eec9d788ed11ee060c1a58266830700140708e5d04e60a641dd801519f20e6c0c18f37219206ec0b48b7a86eb2a3ca448731069623fc027914883bb0ffc4824113920a0e64002812514ae077467a813511f216e44768375120223d4138853902250dd61ba89368b7324140ee88f919ea295c09283990cb60a342f285b90d9a077447c800514ae04d467a8125133a3c0c17f8673105e26642c985a3118916e60028db9131a262c4c38a7d121e0bfc339882f1312164c5868f0d00da16e2366c905073233d42f288fd171e1dcc52b841123dd1796002870d1f262bf22e0c1dd06c206d216ac5391336250c11282d51406267218bc905073223c418b8b0111f90c66658872514ea063218bc1351b46001437740918ee623bc04683170e9e072c04885c10c7a18ec2f28874862f23bc18b83190672324c4288b4e873316b4415874511d224140028903000a1b342d682e7243620ac3a2873b1e3a0e644e689c7126e4c8c5c68773171d1b362d682e714e2486c4158745105e295c3d243998b5a486c415873b073229f4499463f9cd227121ccc5ad14e220ac3a2873b000a39a44ba93590b5a20ac3e4870d171e1dcc5b842e78b5a20ac3a2873b1e3a001431f8ab11b461b341738387071623bc1cc8fe71246252c5c6890885cf001478e85ad10561cec3a2863f1562368c366870d256e001478e85ad10561cec3a2882f05d618fc5588da30d9a1bac48e894f05ce24da375c5ad10561d1431f88e9000a3c742d6882b0e761d145588da30d9a1bac501894a8dd716b455886eb1cd2248a375c0051e3a16b4415873b0e8a2ac46d18a030d9b271448d845d939e117449a463f9e3a16b4417882b0e8a1cec3868005061204940be88ef0c7e4d5c36694cf12ed1b3649e917e83c717942ac80b30b7d06060c081e28c4b16843f3867d1055185e64381db245a1db414e84b5005516166108a74805b2aac0168584846308c4564459f9516362c183874685130a247e4441f80721c94239869f001e1f3c6908bb10d9a3d6c20f862517a1104e44c869f0e4a104a1edc8250c2d03967ad859f150603941ed40c7818e03b230bc6a3245a4fb2045c05f011510e614387250e5e1cc4007882708721ee430088290ad5151e2a38b3b121d115e4c28a051379075e22b8c36815b185c60f8605141e02b40eb41f58f8e33dc1ea8d9b03ea1fe236bce9b0cad0bbe4258c270e4d05160a2827105de0a8a0aac01d04c2076c0aa9232836b0bf455083a3036a44ba0b8c5ab051a339c0b8843d1c26114497892430caa00941d786d687c30014181837107c23d8c067872685170a2c41f46b782522aca2fecf6b0d6e2f820d9c5fd03651b7e2d08f6b19a21882369c3fd0da515560c38015037908ae87b8496837b056c39e8305037a070411588911e6e2d3c2aa46dd828e00141ec80688daf03c478746d388ae3c1a29ecb1f0a791b3e2018a0c82f721dc450817a8d8747548cd41238d3e048c36c46bf92062cd447f46b98b3223ca35bcbc116f90a3e2d48ab281030a3c040469d866e08c421946858b42196424e86830d4610845e68bae8d0723849218f8a892f109c249849709ee3edc575467d89be398c3da445f923e26ac4c6845f139d183e30785a914ea282c87688488cc33af432a43d99796001473283d88cb3196421086fc8cb31bf48f086088c671cfc30c8a9702b1076600e81d8817f017c05f462f8d4215fe02f857e8c4703447f8460b8eea23f2086d0e9021a2b141078c1e8bff49242b445f98a3223ca2fbc5a1176517363f287708b9723cc2e4cb3b1205094e01488272006094a0d9c1b321e600520d7c69f16d606bc2e5429791de0e3414b45358a6a1c7465e4535923e1c4c4e7452f91e61c6c48144ab9822464c61a852e8803) (ReplayFast.packedGroup 6 0x419440b405991d60a2c02c88f90bc62e7c5de8ef511de0ce40da88f080b302f40c3805900fa2a54252407d80b2061c2a588eb01c223bc007826280b3045c47c853900b223ac80f88ec80b3000c08b88f920f21dcc0c385e302ba02f4121811f0d1201f455a872b0fb6168c02c41178486061c2a5800300aa003c55a872b11de168c08b86c90f79045e35387db159e045c3cf81a120a628f205ec2430a96000c0d480bd076a168c15e88f900aa1a9c3958b3d0fb6045c184879f035a47a41b28fbd221102f647581870a96240c05e800f055102f641b854b017906a60c3854b057a23e402a800f017623bc475830919f220b20c3c003051623e42f182d50b46357c18b8cb112060c640c382bb05aa000c18b8cb1051623e42f1830f266d061e00182d50b46357c2a583171962240c6578243030e1cf414588f90d3e345468781a90e020d14205907115990d162f183199752416a18bc24305aa000c2d182bb062e0a6e14d8a4c862f000c12182d50b460a2c47c82bb1abe4d8c18790ef0bc64894661430f8b46357c350824925521b4c16742f18c72464216ac28b11f20b5465882bc85ab0aec14582430a96063417842bb85761c9416a828b05e323e4121854b11ee23cc47f94031fa10b5614588f900061e4c15e42bb94e60a2c47582bb11f1063634f872503190a6e34f8725151e29cc18c428b8a960bc20d4c69f0e4a352c6a381a90535090e41b854b000616b41458d5f04860b5447c82f1801e0b8e47782e1800223aa16ac837000616b4145802d1abe152c12182bd91d60aee77088f08517000c78f88370a96000c2d68243051623bc15d82bd126624e41fa8926857b0a2c15442bb906e152c00185ad04860a2c1e193628517000c2a5800f1e3e098a133cf1d20d1098e47c890307d223f2121caa700cd07fe17e83a3036a0b8c170835f01da3a9c14e819483c716b45538bf700cd072e3f083348377004c7bb90ac830b152c697866311ee142c5b48d70818704f4413407da38e23fa001c07d002e000c1418185006a030a0c2c8fb0a9601f400b800314e61cac02a88f90c5614e43a08a710b26224c17e85ed03c628942ab883b107e16f43a584c30d6a07fc133400380fa1fcc00b88f1030a23e40dd82f918ea000a0ddc75511f5064e1a788ea830b23ec2f6854b001e04a654d88ee8187152c477800f11f206d4054c3391de901f603e81290a96015405484b111f620dc2f6890301862dfc0c2906907ca176a0c2c8fb0bda20dc2a5807d096202a409480551206030c0b6801719e6023a0b6cb7f13020f944944129825223ec397872500fa12c42a58017015206149b1800f04c623e2094c54b11f617b400b807d01520614094882b0b5e023c3728902825329cc00b40a981522bdc054807d002e23ec41b854b0bda019c6b7883b107e1dcc19c908f169e01442ac84cb24c6003c5a1866c815301f441b854b0152019c2a580550962005c47d88370bda0a2c51a40a98a9601f402a8c79002e0be414c88fb094a1cf424e8c7d0b2606ea03ec01711f620dc2a585ed01520be403e805511f218ac0948c5119e627dc30d412980aa0be4142883700ce04a456580b58e8e02ce362882680fb005c05486b7002e152c6d78c2911f61bec6dc807d15fa1b242e5407d80fa29b2054c0b30152005c47d85ed1b5e02d40948a6d02ba1a9c5ec816d11dd02d62a5800f11de496c02f816c815320dc2a5851b015102ce00b82ff18a2073c054c8f311f6152c02a88f90c5617b44fb40178a9623ec00b88f9001e23bc02a85ed0152010401a8283266d02a62a581cb032623ec00b88f900be0154392800f11de0a4434f88370bda02cc41f8339068a472c41d9333083e04f405483030576101480c405f80aa1a7c007805e816717b47e392631075005e0c981cb11f6152c2f68539002e1c9434f82911f8d005e47d85ed107618ac29c85bd098e20fc0ff85bf016a064c359824301660f9c00b88bf082e166c5bf846d202a273c1ce846f16a102ce47d85390396152c2f680b2848714e40c981cb11f617b42a580b30fe617b441d862b0a7216f4263883f03fe16fc05a86b307ce005c45f84170b36000a059c2910aad00c601880b30125064e0e588fb0bda090c15e88f903260bc447d862b0a720eec2f6883b02ba20fc2de85bf098e1d2405a81ff04ce2fec4c4886f0d1622dc4118d5104e20d620c9c8fb057a23e412181cb0bda064c16a42f192822fec4a541938e5620ec0ae877305061f6c5678811162e13d40c9812b0ed90b5631582638bda11245bf8262857b23f42a5800f11de090c47d85ed10761e1c15e84bd02d90af602a80411205090e47d81cb0bda0af412188f8857b152c41f8055001e4c340209040848717b40ae8749107e20ec0ff85390c5616f42df84c7016a090c133c98716fe3d52121c5ed17f623ca10ec83f06160c3c9fe8d2524f5072e13381cb043a090c3f9854b00aa23e4697800284cf072c10e8bf70487152c04784a4843b36bc2a588fb0486072c10e883700ce4d8c007826711f10876121872f11f617b410e843507a623da121c2bd0e5e072c47d854b0bda023c34f804117ee34bc12188ef001e31e47e342bd8e5e072c47d88370a9617b415e808f0d3e0104432927108a90af639781cb0a96041c39781cb11f620dc2a585ed057a4104033800f08a6))) (q (ReplayFast.packedGroup 6 0xcdc1b580ec818f0a3411a8239053a0cbc06382e882eb0a4ca18416391ea05860018904828337fc096833482770384483411f8ace15a421192d4822f002c7828a0d245a0cdc74d93e8822718942fe402d80261cec58a85ab084e00b424b8493061211348a685ef1c5d0276286809c821733dc1ef8103893e07d204ec4b70d4e3ef42b68d0507ee027401540e782f20e3c164408d8bd2179c3e685491c8a392442a808d10f6232442985c30502231c11084a3107213a43fb405f80be0242072c6a5104a238c0af830103b1030e0718569018615aa066c0bb0532000c417924705d623d498780cd0c4e12c42c48baf0bfa0fdc26f842d0e7a362a066c003017623c41a788f5177a175c2fe856911f601447e982a5129a25044a288212135030e26f86210192288205ec28d001613c4868848319ce181c30b90ca8177017c47840a993b62eaa02fc0a900be016414c80bd018610c4066800111de0a3467380bb0b522f64212860d0c22427c7d38c8703b615ac6ff8337066a0ebc10690d11411033606180590b520a641da40c380be129205ec05f00b216a427784a4817717ec5dd884509064be2054c05f0d9227b202fc05900be02a439e80cd0d420502054c059012a240c7d8890080bf016404a834f0cb60a6402f80bb01c223bc03e88f90d8e02f47d8891d05e6093438b80a91d5e1e3418c8f411dbe17a41cb885f112a040a05ec059012a240a05dcf1100b2025400088ef00be1b1c48d89cf1b7227343bb8b711c2e43ba02fc059012a017c4e7891b243a101a03ec5a90bf62eec1c18de5230a48b202fc059012a16a478880e111de3794506805d12a224249478adb129d017664e80510ad1016647a800380be1a2402e80030cb6152c03e80e50d4e36e405e88f9001e23bc02c80bb13922c3c4e38537061902ee121805f01ca02f447c854b001e23bc353807d01761b2434480c302150166121805f01ca02f447c854b001e23bc353807d01761b2434480591562039c085c6bb08223f144b540bd80fa02f205dc05d00be0394353807d0d92090c2a58afd017608a2072c07d00ba1292054c24b082901f62a5824300b2017408580a900be1a7c35186a500fa0be4072410b99621552072c68311ed01f602f869f0486017487780030d4236e402c807d1d724662054c54b00be1a7c02a88f90a72090c31c93ab2321017e02c805f00063ae447b854b00b2000c02f8eb9060602a47e5805518f223e412193ad05e102a647e805d01ca02a447c40e580be017402c80030a96030c02a8a95001e2ac4181810b00f2069c33880e5104d042e1b68a5506de47a425792308187152c02c8055152a299c386830300ba090c3648217026e4dbc03cc2c10572044c7ad405f80ba0164121854b0006017c03c85a3018623e402a800f155e190c7bd88ef0b122bf437d845b1eb6039c364806d00ba0164121854b042e04dc61882eb05f2356c2d940e78d923f144ba40c380be02f647e805d01530fa4481402f805e0b2a03cc05f0486152c9d6807911f2178c47e81a3229d021e364816280f323c42a5800f11de01e402f807f84fe3f1203cc05d1205017e02e890300b2090c03f807d0e4a152c02e8555018623dc03f824300b2152c02e8555086e14dc03c88f9001e017c47788ed04f2208c0f6890115be1a6c34c806f10a501e603f824300fa4eb4392807880ff2f3402c407d91e20174481854b00aa23e42f18059048601742aa87ad1dee0f2447740798a72178c7e3405d80b2152c001813b00aa23e429c85e300fa357c39a85931f8e0164001807d0e6a1d84416854b04862d4c8068d5f180e04ec41286a10d4601fc043805d00f202a46d49290815347ec00687bb017a07dc7b6407980560edc1018445001a1eec64b405d804a01e4891852b22ea3e040ba80a100ba08141be40878006016409d807d201a152c02a88f90bc6314a03fc07d0d42209400180590276357c2d187350ec2152c1218b53201a015447c85e3010e021401280f30866314a03ec00300b204ec121807d0342168c55980e7015201fc013864b1f72417a073c58d0b1619247dc40a980b2000c09d81a10b462acc085807d104a152c02a88f9048620dc08f80e7004a429c05482be81cf168c0738525022d047e2d18ab31be204ec6038197105e2a3c412805505623b1c0b083350032082c1e383b11cea2014292823d022f3ee401582cf20e1042e03e868900b22ac42c9854b000604ec02a88f90bc60c0c29c8a2480fb152c02c80030276015403e811f156101f60c3807c817b0074634407d8006152c02c813b00aa23e403e852b034241e402c80030276152c02a88f90bc6301c41b86c90f6650aa03ec1a902160164001813b1566152c02a88f90bc6301c12180e7275a02f483c877300f9042e02c8003027620ac2a580550486201407393ad022d039e085864b01cd042e0158649021506a602c80030276152c02a88f90bc600940d490d102b906a62a58059000604ec02a88f903520c0c558825b035a205c3b99078835b19ec29586e8835300940148059000604ec12181a10b462acc0d4862720be1e8c2c541a98a96015447c85e30a7201642df9375043a23ba0d0c243275a000c02c813b0a96015408b41878006016409d854b00aa047e2c9811791f2178c29c82430a96121205ec15110b21e648bf407d8ed6) (q (ReplayFast.packedGroup 6 0x1b7a0c0c16d00be05ee47c8773023505b6044801305f219a45ec8013051a339c035805f0d5e4d0c4fe870905a219442318f8102da01dc0dc90d1095205e628f850882db0a3454e831f25210226363805f00d623e40098089075233cc0b68025139e15444e64025920220dc47c816d0bba05e401281c882f343bc5a888e90ca2396c947821c82db27044b989bf137a4a3c48b408980be23ec47c85dd002602240f381c8811323e42ee80130e6a02242d08acb0391022647c873500d60a3404482f915963a1c2c98f8b00da053678488f6811323e4039c5dd039101ae039805f11f201ac044814d1e420bf459e877d18b205ea0a6c8f900be01ac044811b98b224c44f689728113004c57b863480bf004c2d48b2300be02240c8866f029a25d40358919139205b417c8e2902362dc20b6c97500d627b4499414d802616a43928acb0322104a044c013164616a405d8089093a357c1d490ef029a249c6e68939120e1b1c126907d0ff1053600985a9093a0be456586c517b1022647e805f8026022402f866f120501ae3be86c880bf01ac0098b2300be23ac1478012811301ac3598013164616a441b828d0fe6093c3c3808921e606444c4805f0e3641a4232909f029a462c09c414d851a339c2ff814d030102263c387f300d61acc0098b23106e022426e805f0a6a2dc483489fd1b7102263c386b300262c8c31a87f30112046e3be8db8811327b45b9406b80262c8c2d48ab31056249c38680bb0cde25ec3c3828d17b2285c2ba8978804b1adc482401382c6022400788f9106e00140928091004a01ac08d8995002626f40c1808f02f5046e012806b07fe00146dc81250112046c9528991001e20dc0488d23000a02240398011133204244bf411b804a0ffc002883701220494044800f11f2004c68f88ff0bb22dfc01e88f7011e11d41f28932802701ac00780128217070c47b40ff8bb223d2063c9ab1346264416d888480d71df40d288370122003c0448bd90d5e1ab40928f3d00d601b40128d2f18f2347c2bc88f680d706941469291019227d46ca861d063e0c9451882e90eda031c0ca40258b8220dc0488025024a001400786dd21b6175c0fc88f4807b18ac6c240258ae220dc04885c1024a0014044800f11f201ac2348107004a36e48c5817b0c56042c08892a50bb223fc29c8823120610ec2de803d01fe14d455e84ed07da34c207fc93312ea271c48c920d05e61c5c3bd80ff1661042e0358107004a169441b80910112003c9788bd921fe1ac4225865507f613e4871402580d61694083800f17b213c435692f1248610f4228810b004a0ebc0508f0e821720dc0488654814b1ab43ae800d066901ae08580a500d5042e044883701220494002800f11f205ec16f85d9254901ae0928bd9011220dc048800f051a285c27886ad2486212c264836b146201ac948831f064a0ba477d876c814b2f6441b8091000a003c1468773014a2e4417787270eba3a12052c1a5000a20dc0488db901122bf42e08125041627244ce891f13a6319c4c64089801e058c41b809101fa02940d28088814b0bfc00788f9051a08dc0e7819121fa164c0368f0d00262642044c837000a0494048861f02161acc24e81470e7a461468f865118f2046c47a8593031623e42ec89030b7e16f42ab866302da022424c84050a1602940c2847d0a11046e41b809111f5042e00288371b7202442e082ff033a23e40858973137626f44df89950236347c62884a0823714e40028837012227043878b4d22ce231c08d8887033d042e0028db90b8223e40bc899712da26744cd899918be1c3c59d8b4d270a459ca0b824b1fea042a0bcc8f9000a20dc04888ff0bb2240c0fc82ff0e8a2e0c47b847511f9004e0018905051a049404888f90a9601cc0bc872f020e347c697801305fe0b4c87e4013800624140028091002605ec21781c38bb2152c6978b6d080a06120bdca3b1381041e39781cf020d05e6001890500e600140488903054223f2039c28d143900ce02488f90a7e15c48c580051b7220dc048882304e209d413b8d1f02f200cc2c98f0d0aee110c03941798ae204245024033809223e429f918b104609c4476800504ea36e4110803311da0bac17988310e1a1fe49f186ed194e05ec136821f1232290c48e4033809223e429f918b104609c4476827311de09d40e1918b000a36e4024828d04420ef41c3839502f200cc59f82e8844309141268033157e261c1368918838700146dc81c311fa240452183fe842f00146dc8049051a20dc048884f0ee6072c0e1875312f2274c4e68257091a43cc48e41cb83960cba102c82707f607d67f8856c8013012414685c103ea307c30c80ad06d2209c42586b104120cd4162800883eb20dc04880050b82081414681251092234c3b98c2703ea085c1ff421d886a461c87a89aa83eb16ac69f81f50add085e6dc820b036607d42b6420b8a8e28ea102c70d105a20ac17f85ab15f907de34687af14861af42db849f022a208c52782f5115107d68088ff116a907ce3e591b483db0d3415241d1850a0b947fb8f8a830f15b40f984290daa4f72019c9e304ee061a017c033005d06d634a86e710a61fdc28b8854835b436c064872683532d2444b40ad8c3202b20d3c68f0d21047e0e8811e834307442ff4197869e3d2c1388878830f150c4114179865e) (ReplayFast.packedGroup 6 0x16a453b88fa81c734d44829439002623e467386ad09660c9c3b8876f0b9a28dc3ee84fb0ee6092462c91950b521cda05ec007002634d41d39439141a2eac95483350d4e076c3ae87670ec602f494880850e1243ac8e040d58b42323205ed2d32356007c05e84f90a06035484f856125b2194206ac4e50ac64b6490c8650817b29448e090eb0a3e0e0203ec28719ce01f41ad9343240902c62d4867e80fb0a1c673800709e24dd477b9343252203cc03e8ee50162076c18e8f248163122c3b690c31f0101f63b3848b1f021354269856c8027001c005807d076e004c119848b1f0212bc84c407da872040425a86032196175486f81db146e0cd4412948a80270754482800b000e0eac1db8ee500fa173c2e984b717564aa43538013013f16a405d83b520d1004e00580070cae17f42d0801280fb075448285d721964ffc5d0813080274c3c2404007851a004c003807d19ce120c3368adb0c0a02f48e0407d800e004c146804901aa0be417e80b101c601f474190cb22a101f60038049120a0a34009882701da01f406a82fd05f202c40718709013e3c5c174812f245a111c10240b181aa0be40038049120a01f407682fd01620a34009882700160eb401580e5013e37fc2238569040a15b427e8829245a101421686cb16ba007426c8c1102a24dc2072c04901ea241203ec0ed01aa0bf417c8007009224141468013104e002c03e86a50d3e1a8c32c922d02060eb4072802b23c63a6c78888f082071a8c352922d086633ac1ed40e5800e0124482801300fa0a3441380b101aa0be435186a5245a002c1d682d700564a4474d856525a6175c3dd883f17ea0ce407240ed81aa43dc17e82f9000e01241468013104e16ac12c801906f203b4352869f1c5e1cec91680e3092e0eb41a340ed800e012448280d500260be42d58259003203b480884470ad103b606a82f9002616ac003825900320de487b828d104e002c358922d0e5e3a0c1d682d700564a4474d856520490356009866900262a2c0098007051a209c05880d5105a1a8c352869f05ba46ac02489050d121c3439a88c11b7215b40d885d71752117a06ac007009224141468013104e002c06a86ab0d5248b407683ad005603d62238e9a81db0a349a8843281ab001c0248905016205448d986c9051a004c4138689107a0ce435e86bb02ba04dc20285d7169e15b46ff86868163001c00990f305fe20b403bc73d0e861cc4134400981aa0e12003c007120a00140928077002600243be81b311d2240c4808a7d11f90226315853f0b7a16fc78686650cc602c469384c11bc1002603b8007120a004c0ea8009002501de003890500260a3441381250d3e01dc1ec8b150b561cec1154077800e2414002828d002601dc56d8db9104e1a7c34485c101221a14328808905fe062c39e8015222e24040b488ff169a1bcc1bd821c8113001c482828d104e1a7c56d85c10111030e489898111ca26aa03bc28d145201da044c905000a02446dc80051cb643bc4818089015b26fc4de89a30d264c42044caed007623944794077913201dc0098007120a02245e582ff0101022603b8013051a001c48280ad024a03b404489c50186246a076c12b1ba613440b340c3920a001422e408980ee001c48285c1024a00140448dd30256197403b8007120a049447c80050112374c09580ed00be044404880130a96030c483891f1232245c3e683d7123a1dd476180f503e62cec081916682571abc0ba408980260a340568125109e02243d486af02ce05d2076c28d06d60c7c07682e8818701dc0038905024a030c3578d191ba605d2061c007120a17040928005051a022419c80c3066e0e1c23c82f31aad030e14693988113462c009828d015a1704002884f184e085a03bc28d025e209a035c05f120a00146dc926d231a240c61991a280bf241400285350a02271438b8918800f01dc02f86c705fa2a840f283a3051a001c41386a326421a72003c12b18b60cdc8b6835f000d017e03b806b00260a34161805f050607fc0e3405f80ee01ac02f883711f246542ee82fd15420e8c146815d19ce20fc19c8c4f264244ba03bc06b01121294044805f00d6004c03b80c30b42491c33b918b0d9226ec4de891702831c4c39940c38d9223e462c822f08ae2e6408d4077811201ac02f883700260a34673816d17b21abc0a0821900ee108c72184d90c12194423180c3065e0cc40f0932122ed030e1d783ad02e101de0a0801302da20dc1468ce700d6017c0c280770ace030c5d784db09aa0ebc1d6865108c605c203bc83700be05b40c281410432004c0c08bd90d5e0a34673806b0b42194423180770ada37fc071829d066a0ebc01587670ec605e203bc0130b4200741468ce709b6135403b818305fe20a46084183851a3e547c540779e2e01dc14e8171a1a24ab20a0c01302da20dc0c08bd90d5e0a34673805f00d623e40b88183030a334c2c98195002a05042b6862101924a440368f0d029b05344d1414180260a3467392d32356007c7c581db04be1d0c0a081c0832b004c669828d19ce0bfc4149193095608340ec81db066a01142b64185802619a42d5874121ee1fb20c1c01302da20dc0c0828d19ce022402f842d256a19a487985ab21ee030c1d783ad21a200ac2918495102a421c560826482e3004c1468ce700d6017c41b81710c12)))) (q (q (ReplayFast.packedGroup 6 0x427c06784b1003a194407c90d100561f942ed9195090e186a00ec00d000e020a006c0db0026001c278801d008a003407a40458b42334400d8100803b039427880db0026007400f80d5008a03b407aca0d17164aa2076c01d003e0354074cce7050e3fc2022c04519ce1ab42569392803b039427885a10026076c00e856717c203b404fc825141a0fe4957401d8026168407280f506d2076c00e8007013e3a0c4128a0d255e28041fe82cf0c41027e00985a101ca03d41ae836906c6076c00e84f1000e0c8c6738adb01d21fa404f40f583b60cbc1998825141a4abc50083fd081903962d080db00261d5c07b875b1d164dd4954833301c6007c4fa8c871d2e38640728dff0ad503962d0841907ee11fc2c485c703b1038e00c88bd06cd036e00380e503b603d44128a0d01b6168407180f7003e3344080c41908420fdc3da40f789c6332a071c76913be12b4668801e81b7039407a832d141a20940098ac701de07840ed800701b61da44ef84ad0966007c0158cd10b52135c32880f9019e032c2b640db81ea283408083f701ca0784071802b01ee0cb44128013158e03bc00381050ada159c2d484d701b6040a082c0f501ca0784071802b065a20940098ac701de076c003909f09c6007c06784d702050406072875f0ee603dc07a8a0d050e20940098ac701de001c6aa84030832075448282cd11f204041da41038ca203e2080c5a9023503ce55b88fa81c703cc3b980f5141a03940ed80e307ee15b42eb8c1f094d038e072875f01ee03d45068287104a004c56380ef000e35542018419083a040441b82cd01c605ea080c90501220014328926681e70754072875f0ee603dc07a8a0d050e004c56380ef000e24140808cc70d9e116412480f28203014441288f911da341c0698103020213ac4b741038806158c1da4101886a0fdc2b3859318f503de07280f5065a0c845068287104a004c56380ef11f207840ed800711da34d407b84b10ca204042c985ab09ae040c02885631fe2006c06580f9005612cc3b486cf08b209246608283020a24b44d2842b1225040e00380f5104a004c56380e503b603bc506828701ee135c328832d03c2040c2b6810f0ed212b4259801f258a00aa087c013158e040c2b6800701ea209407281db01de2834190828701ee040426b85ab0b261944258832d11f207843af84e30d9e007c06780f90056116447b81058a7e4642081c013158e03940ed80ef01ea20945068321050e03dc08085930ca234d448284b1000e0eec19688f903c223b420e855f198e0fe41fb89df003e035c082802b0a12203c405812b0c823fa44d141019a6a040c20e8cc713be040400f8569019e20ac40683dc8207159c66984e309aa1da2080cd35083a331c4ef801f1e5a203441540f79a6a16a484f8a750ace15a47f88cc713be203479640f580262b1c07280ef03c2076c0038ce7104e2b6c353876701ea0cc408180f70bfe159c2b4811f1f4e13648d585fd08c6043c10c944302024574328410f80262b1c41386a7000e040c67380e503b603dc08f85fd08c615a48d592d315b6159c7d384d901ea1d9c07781e1026a34d4328810f0203142407c802a81ef07542d485a1120a12c40098ac701ca03bc47c88270d4e001c67380f506620ce456d88ed01ee4a449a18c1b077604ac49685db134a0a0c080412b8b52089c47540f78b5216842588013158e039407788f90b2601b407b814c8207004c07a8331067203940ed85d7183e126a080c145122503de29f857881eb03940098ac7104e1a9c3b38ce701de07840ed800d008a028400f802b01aa03dc84f84df09b615ac2d580f481ef004c56388270d4e339c02280e503b6003400f80d503c20284015876701de15a42b685a90b56136407ac4630ca21422077c1e103b6002c9f090cb005613fc74d922f065a339a072c013158e0394074882520c62832074cce7245a0cda072c013158e039407480ed99ce011419b40e981ca004c1438a0d1fe237fc3d540e581d2039427184d50ed9039600980e9117a039469a90df0c420cbc56885a9141a321c663856a81d315a42b685ab0fd611c2072c01f01ca4aa48578679198e15b42b585a90c410396009801f1f32001c41286a70d423214074809f813e1882009c1d5000e03941d5801281d315a42b685ab08e1004e072800700260cac1948ce709e248b4022800d01de3b940768905104e1a9c56d831f01d21db43b990c3003e084c15f80f3831241a2076cc870eda0eac074c4b91a2213542b640e580260ca427888270d4e1a24673922d11f22b6c0069321008a0cac18f800711da34d4a1c920501ca03a405e90eb0506321c23881550eda39642b640e98b422f8438480d50b1e1882072cd3511f228dc3ee8a51017b176c83480898a7e407a009c4f1002501f6493892911ca241a039cc592329004e03e8007017a01cc67386ad064e004c2d083b31dca1dc41fc83fd19a2161c2b5401383aa01cc67383270d5a02f403e801311f2001c48280e50ee21dbc7728773052a009c07480f7011220ec2eb85670832107429880b102350396039807d002623e41fc82a70113241418585930b5223ec2ee88eb11ee0d54044407383aa02f400392a90d4e2eac03e8013120a027c47c807311f5027e04f890481c716a41da40bd802623e469a890501c602f419c83c5105e) (q (ReplayFast.packedGroup 6 0x22646c587b90d52021456c4093937e27044b9891705ee44fa032c125120a018400689030c6e3162013c011001a009c0928f7b00ae24142d486c900ca23ec62c88f88107003448284b111f2020c4d489ab18862ea2041c007025623b2013ca95004d01f60958c42804f1cc40088d8b004d01162d08c14806f17e43314027801a009c03280110e6220ac2d48036804f001c398882b0b264ebc01388f711d6001c00888ed04e217d40b48d4b0e5228fc21a800b18f623e2013c027120a0044398882b0b52164c69f800d000e23b42398045135224b44b78fb11355011634f8015275e23ac13885f502d2352c3948bf31ac62e8c21a8ceb03d631ec333927911f100de013800d120a23e4018c6c90235009e00881350a7634fc47d800d000a007e6dc88fd12062404a2b88f2802323d40018905000a0244007800d000e009c008877f06c250e4177869f0e4a094a008c02711ea000c4828125000a024400788f9001a00c4493897912e625ec486801f0c5639a44ba8011063500c647a8003120a0014013800711da00346dc8125001e23e429c830b120600c42ec862b0036241c03e806908f100c647a8003120a001409280911206009c0068007147600440c682b70c29009e54a88f111ea000c04888fb003b003c0018905024a001c47688f90a720c2c2ec862b0039004e02c8090801b004c0488003001a23d2009c013001a058a009c031001a003c013801318c20494002853d034a212c07e8339001e001c476830b120600dc493890d028a25d201bc8f90726452c1de824d120e089400d40318026212c00388ed00263184006800f11f218ac4b98393024a24c417682710c7a18ec002834306260ce450784bf1b4205f2013c5d70349007e4b685d912e50076475801b84e20bb4601901f16f604742df85bd006e037c1f9885b111a00c40f6809280331b8447c8d170031004e2788a1113ea007441389f5034a03243d08a11000a001c009875b066608ec00d801f004e141c28291e6803f1d6c3ac8a0d001a003c3f78661003d006e006800f11f2004c4fa81a5019228443ad833304760e1c3e28a0d07c609bc06780fd0bae02bc3d487a10ee60494002830b18f2240c68f801b0fca2beca1c8b730b7e23dc47d88fd1786379c602401b801e31e40928005000e23b400c87ef1106139c41182eb016e43e447f4013941a0f8c13789f5034a003407e84f114220074092800f000e006c0098019141a0e2c193943909661dc2009c01b141a001c2788a11001a069407e89f50192011400e87a1024a0014007870b07fa1dc40f083270efe004a00dca0d000e13c4508800d034a03f44fa80c9008a0074898801a808b08c48a183328037283400681a501fa13c450889f5003a1e840928005000e106c00d83fd0ee20c9c6a08308803709bc4fa80af0f421dcc0928005001a003c0038045010603645dc8d410035020e32a91e6808b001400681a501fa1e8420d82eb001e001c4768a0d04de13c450889f5003a02bc3b981250966075c3b88871064e16946a0858d003601b41d082ca803f116c4f588710805007641280a4803723e400d862b0626340c4de85391a49006e476890300362654495896d132e266417680e70e1e0f5c90f8d130fed006e48188f90a72208ca4d88ff11f21a5c345897513762e9c1c98c0305da2dec2df8eef006e1b8c0da401387c623e44768d1f0026006413881df125624b4498893508ea24e2009c013086a113c6b78c7b018d006668f8c7911da34bc9d788ff11ee17d42bc8dd1144d004e7678702801b036c27880190026028486892a90d4e2eac006812523810036278801300324aa4006922d01b6028447c80070d4e43443448bab11da075405e40138032004c67386ad065a00743b783f9003622f46fe401b8032339c19686ad003a1dbc1fc84ad09e2006c143801f03ea0754310401f8032339c19686ad003a1dbc1fc82870b520d2200ec01919ce0cb40098773003a22f44fa855c803b339c1438019003a15b40628ff0803b1dcc6738287083a1064210801d13ea007c10780451fe215a2022cce7050e006419184f1001a036c00985a918820f74022800b119649fa022c905023623e200ec0db0ee6006419687c50026038c04b85a921a223ec47e88f31ee2240a00cc4f101b6004c00380f519ce0a1c00c875b0eb20ccc10a8b911422007420e8421003e3fbc3e1816501a228f43ef88030ffe15a40cd85e110590076311856c8033004c06d80f519ce13c400c801d010615ac2b681d50b520112041c41d013e007a022c5ab0b26006c47c800d0962001c35684d719ce0a1c06d80130bae157c31081d9142a12b497a86cf086a011407d8c7b0cca268a00ec01301b603d400c80e8803703bc50040198026036c07a86ad09e20034003801b0032034406980cb0666045c42784d703c21d9400e84190842158c0228083005644b40758a748107141c27d867e808b1f1432880f921a200ac3f288ff0bb6122430d401d8026036c07a8ce7001a1b3c66885050b52040c01540198026036c07a801907f21d9445e856c80330034003801301b603d4356801909ae16a42c984f10ede03bc47c8ce706424bd43288d1f003a213c06b890501f603ca00ec55f019e1b3c07c8a46803313c400980db01ea1ab43b780ef25ea00640068cd10ad202a420c85d7183e) (ReplayFast.packedGroup 6 0x3400388ed0022462c0158031000a2414364805b0b4200fc0398975233e45fc48c89c50e1a05cc41d89ed151a2a3c2eb893319aa2f84159864f0de501ce00488ff00560034018800900e64e2c02d8011000a2414364918b028101ce01f805b001a00440188005120a1b240158009231601940398141121901ce0328031000a241402d85a1001a00443648009000e00ac8c588ed1fb645bc41d87510bae13147b5805d080a20f49ec87530d82030408a814880cb002447f403f807e016e00680110062001448280030012001c0158c44807f00c45fb80110012001c0894031805600c402d8905024a019401f405b801a0044364803f005600248c58007170e14d4399403f806200346dc802b00220024003803f000624140928309083500fe4ce8911132e25b462f8c2c8063003400880310b42168c007803f120a47fc053403f801e00341b082ee806300ac0088009001a00fc41b8049024a0d84810838b18c202441778c1f0766309c2cf820900620de40e58b54807f0044004890500064b24008800d120a36e40158009000e23b401f847f14ea1bdc133870d00b61374039863f139901ce8c58b8080b7004400691ff120a00248c58733139100fe008804f11f2002c0068007006200fc82582590c9a4efc1ae81d328720cba01fc00b0062002400385fd0f0216741cf40318012001c1438a0d1656163422683f7175d00ae006803100120044015803f17962414364918b00b627044dd89bd0e1e1cca02dc02b179624140188011001a06ac33b404f801a2414364800900e500c60188009002200ac01f800d1796241436485a123160a0c53d893720e6046c41d875111f2175c24c8e190ba500c60158bcb120a1684004803105060332018c02b0b4200c4026c307105d00c6008800d035623e40158bcb120a0a640048031007f2f2c48285a109de11fc23483c3017607f2015c8f500060244007801119be009e02788f8802f001c476800f11f214e49bb8003120a024407e9021024a24c400e8926802300440158027002e004400788f90012003401f8539000624141b0838b18c206b41d2918519020cd413783b8807f004447a4029933a15444ca402780220024006800711da024454780030e1a266c4cc8d7b1221005e0088009001a001c4768029007e005c04885a30006357c4cc91d1122214a48778b80802f00fc0148011001200340038027000a241400b899b133224444bf90d3168d009e00788f90012003400388ed1b72058c09288eb04e243bc0138539077100fe008802a80530044014802b828e058a014cc5d05d6004400788f90012003400388ed061204940f18905174a000c4cd8999122226544b68c59062607c43c2883f104209ec13e8353166216f2013c99923a22e0448840118b420044210856b19a21a8c9ba8ff08023461400891ab0b4215ac50693551b15008605d88ea802316840048a510b1a140c1d48460801300843b980090d3e0044436817e801300240108773001a1b244258904801300843b98011001a002436489051522283a004c0210ee600fc01380110d3e1f44392817f0db210a4210812d0422057c86f8a0f024600245f040218042004401f802708250086003804d0e5600840138011001a01f447c800b113200ac0148097151a195c0fd8011000e013403e88f90016008400680270e5622640158029012e2a3432b8005120a00fc02d8250812f01340108007004e00ac01f8308805300a412988250d5248b4101402b8022002c51f88990e56009c00390eb0056206460684f7037d00ae0088b3d00161cac013800704b609841e583d11f4200ac86584fd048101f60268005120a20ec2d88021009a0014482803f0bba24c400388ed0e5600444f68ab51b16347c03e404d801a36e4010803f004e004469f8afd0f6e013459d850e812737fc36b4065800e1f02026c93913a62724396891e8043001c00885a9007e009c01087d1053500860068011012216a432d803f004e001c476804d0e1a01940108341120d0086010806591d609c42a5883b0bae23f49da8357080a24743bc856e809b29d4008403f802200340928287120a01942d4804d007e23e44238b66809b1dcc364869f0e4a194a01fc5b1000e23b4032802700221bdc21b81250cde00346dc85a9120a0a64185803f1076175c2f385e9009a025c34f87251c4a194c15a86db08521efc41e81ef116a0e4c48188e9049a024a04bc01100ca19bc481800711da0194185800d004e0a640928905002219bc37b8db91076179c2f48097072600fc57e85b10bae013421b809316e248340fb891c812f25e44ba809f1689013604b801100ca19bc2d4800d1bca1a7c39280dd1b16013204bc125120a4dbc003806500221bdc337847f0af62a942d48b9b01e23d442b4403f801a049400880650dee19bc00385b1004e36e42d4890505320c2c1d48daf0e5e057441e85d70bce17a419c81a10d56027c04b857b007e03745f9802b04623aea04fc90d12f629640e24097802201943378903024a2414006801100ca1bdc337800711da009c21b85a9075220f41a8839302ba175c0d081111b720c2c049824d241a2474769814f115a293a049c7fb0782142c07d80b080cb0044143806506b60c0c0ab882680cb04944828007004e0044143800d00c236e469f809300ca23e40058439104e))) (q (q (ReplayFast.packedGroup 6 0x3c1758cb52381003e04888370752003c65a847b000e23bc481833f071a35f426e400f800e23bc0488903062a001c00782f9192623c46be88e8801f001c9b1400d800a001c16192350bf9002e2d484ee801316845458d8b060a17f439e867d175d001e00888f7001623a400488ff002e241400188f5000e00348758901284223ca003c01d00160024003800d1206003c4de8f4323ad003e00e8017120a0034004800f045a005c00491c0802f002c00388ed003209c40048011001a00140248db911f2240c135853f0771002e00b88f1003a002c07e88f520420582005c01d00320a6400b8011001a00a42d58015005623c418382830106002c0d5807704ba46148659255219615b404993b88057007400b88f1060e40842f58c608053005c02688f0803b006400480910176000c00e88f5060e397a00ec0190532003400985a9003a054c5b3401d8012024400c801314ea1c340068029123600748c586c90fc6271200ec0090022004c53a800d000e23b439a83a91b720072014c8f9002629d43868011001a001c47680290a7e26a46bd89128053002400c800711da09c400685b50012004c53a800711da004439a83a9099e23a200cc019005223ac04880030dee23d200cc019005223ac0028905002200240068ad5201a299c09b918b0d921c343a086bd236500a600b88f08033005c4788583001a006456a802902b6013c0d588f880532414015800f80060034007899b0052264a015c009060600ac58a91c0805700346dc80110012001c476801d91d223fc877849080332414001801100120034834892b0752478a00bc065002e003448040178032007400b802a80330074007801118f20064004800711da266401681251e9a24aa016c00d0032241400e899b001e2f740098ba48057007400788f9002231e4006800900322fa435983bb000e23b49be937f0c723e8c0018905012201ac09282c707dd007600e800d003201940158711005900ae018802b000a241400680190d661b24479883d0a42064a018c02b000a2414018800d00321acc364806500122fa4003803320ae216441d8c59107a16ac2eb85f10be623e41a783510ace101420c923d0d821aec0888713029100ce032843f00321c44234800d00122fa4008800711da2d444f340318056019400c86b307760044004800d000e16a4277843115f221649bf802d887e4692015c06500321acc1dd8009002200346dc802b005a024409a80bb0bb641440fe402d802223dc00c80650d66003401581ab12061c3c01688f900122fa4018890500660a1c09c40338776046a018c0190d66003401581ab11f214fc0048be9000e23b40928031203e24c2018c00d0056240c0168db900ca3eac1e688f2805b240c00c800d005636e4032800917d200443ba870f13522b741e6898a80570034004801917d21acc003801111da00ac8ff8049024a23e42178089172500ae0068db91206019400c802b049e2412015c00d00320194008800711da30b44898049024a23e4483853f1e99007600888f6803700140b14019877600240038011001a00ac48280910092049400d801d003223fa00ec01b005624140928091000e23b4138892b003a24c200dc01111ee001c47683bb0056241401882ed00ca0c2c00388ed001a00ac482804911f200240088091000a347c481853f077600c400d85d704e236e401688c7138e385c2464031824a003400280110012001c8f184f3126618cc70b402d824a003400283bb002200240038773005a2e4c8f184f31c2e1cec0ac402d8ee6003402488f90a7e0044004800711da0e4c00289031a3e36e418582711e960e4400d81770bae42e44278339077a0efc01987f50cbe385c056402b800e23b41c98059005623ac1388bbd05da3b8c7a5901b1dde065c2eb817715de052c02e81a917dd00ae003802b00b2003436480090062148401640318776001c476802b00b200343648009002200543cb8437006236e4877803b015a466425888f30b3200fa018c007001a00ac364800900b200543cb82870022018c4798031001200ac02c800d0d9223e447f8009012a001c0068477002201cc31494a5010901ce38c88e88057001c476800300120044006802b13da01cc03e800f1326266c4cc899123a220ec41e8fa318aa1d442f4835104fa2cc203ec00d000e27b40158011001201f48bf89330a4246ca03ec00d13da01cc0158009002201f404a803b23c620ec2eb8e16807716a400388ed07260044004800d0a660ea447f8bad007501f600689ed00e600ac004801111d602141d493c5015a23cc7f2807d01850216004800700220034143806303761e5c016919911e6240403ecb9711fd01ce0018011001200340038db90a52467c839809500c60a1c1178c5911f200c60058827230a02143518ad88057000c00388ed00120044006883b107a03041a8802b001e14a44c9899b132247443a885e7093e3e8c17a886a805720f41a8883b01820ce42eb89ed0e1a0044018802b0b2616a42d584b100e620b2031c0630bde119a039c0110012001c47682eb060a00fc02dc401122500fe1c99191104236b2015c70d005620c2018c5d700120044006830b20e624d449b8933125a1a4c1ea8e170ea224a4262843f10aa503c554402b80120c1447e8e171bca43bc2ff86a50512018c23340118012) (ReplayFast.packedGroup 6 0x52246bb82a2802300944818015003e43cc012800d002e002c0038011005223e40248605011623cc090803e8053005c3158040802b007c879801511fe0bfc012800d0e6206bc0d940278d7223da012c0050023003400889048043001c154401f8016003400dc007239d003e475800d803e003c0068305003600840138a8b006d0086603800c8037003400780150036007c005800711de00840028a7b120a16bc10380868043006c00f800d0042003c00b800b004a00ac47c4027801a0c1400780150e7a3a1c0de4025860a00e409981aa804300340078021120a00140194021800e23bc00f801b001a003c00a87970d923f146038e5a801b00c4482800b003e003c012800d0962006c010802911fe0a1448080271596164c016805b231e15f2016c01f0036003c0188905004a0034005802900420a140038901004e23fc3e9802d00721b0c7ef81692366298c7f0864700c6010c78b81cd211e227c85a917909761742013c70d0e6a123a012c031120a000c007801b003e001c47790ef036e009c01285a115162acc17588ed192609e40274025804e002c018801f000e2414001801b001e43bc0db802105f20a14012876100f6012a018c00711de00c44768279086e007c6498dac80630a1417c800f003e001405a8760801f5214007800521d6058a007c00f075201a2013c01f11fd003e00f88ff003e00c42a58003120a001401382f9050a52340e88bf91fee003c0404027a90a00c400d88ed003e000c482802711d100c60188b9911e900c6018852111e900c600f8020804f462c41b80051b72017c5c0401b806223d400f803100aa009c00d8163008e521402a88f90a72001c47788ed04f2015c47f4027803e00c402a800b004e0054018801f0036058c3cb829e80af208c3459348803700c400d8057003e00c458c803780aa23e400b80ff002e015447c862b00160a4467e80370891015e00f803100aa058c023948d13f9011e003873b0fe100c6023801f00621484010404f943223a2023c03109c2148400f89fc808323cc01fc7cd021223da019c015003e1e5c479890311fe1f342c040318bbe00cc00f801700623f9460385db0d7e186a019c00711de007c00585a11516362c55982eb060a003464987470c8a022c02088f88063007c9a98020805b005c47c801f005723fc47b862911e500860038c93086e0082014c007003e0bac18282f90051007e00f802d005600fc39880051b720aac0188032807f1f140028db90d4e165c8a6402b805a007c01581470e4a1a7c09e8a1c8057007c002802b120500c62d08bcb1b5e313431a804505b2116c924402b805a005c6d7802b11e623f4a2b8900805700b400f80051b5e005401580170522001c47786a7007e0c1439881cf0736209c47691171eb605a422d84cd11ea41ac0368591150a189c01888f8807f00ac019c02d0df623e400b852711e900ae0168daf0b422a2c55982ad0089007e00f88f7007e1c94398802b0066001c482800b008e41042eb804f0df61442027c725000e2d62023c007002e23e42ee90408083241400b85dd000e04a201fc9050006362c47a40339b5e00b647b801f803e058c0028903003e23d4019872f005a3ddc416402d805a23e400b872f0c6215c4005810a806715c400f800b1a5e00b447c80170c6223d4018c5d9006d00b600f8041005a00cc0188902805b007c020802d0ae2002c57b8067169500ce17d8048806315c400f800b1a5e16c400b8631000e23bc47688f511e2000c29b8da71e923d1c4828d5100de069c024868911fa1c940cc402d8016005c3188571000e23bc175830505f234bc4768c9304f2356c47a80710a6e35c4478890311d202e46a88f4902d63aac1f8833d0285007e0168031003e001c00b863100661a9c62688271eb6240c01d85d7178634fc479403b896e382c04e4033802e001c47781ab009247fc6dc89051a7e2bf42a394828063007c00380170016015c391808b0fa20124482890311e6240430988e8803f005c47c801f005a00c439287d115c6240c11f88f28063007c2ef88f9002e24142ee80072081007e47c8017000e23bc4788901005a240c0198905007623f400f803111d100ee392869f06ee209c0c38f5b055e10845834033867e1ddc2ee884080631fcc3ba8db91859007e00b82470a42007a016c005005701844824017801623ea007c2f90ec22ccc20d400d800a241402c800d0b42357a006c005120a000c47a8a8b001e0be400688ec801f23ac47888fd000e002c4778cab00e9002e00980070b52003c337800b105e0bac00b828f0053324c010c00711de23b413c8dac802f0244007866f0041003e04888370b52003c00e85331ef64702008c00705c5003e2d48091000e23bc007801111e2005c0708029120604ec12a8fd9126e1a840158b670bf602fc6f28827024e011a015c24d0ae2001c4778091067e0e3447c85530c720ef41758e25005624d2014c01711e200444748903000e23bc04885a900522b2c3868725184223e431c853f11fe00ae0468a9a8053001c4778091067e3aac4764017802e0076003801991de0b8404840178022005c008800711de23c41c688ed086e09e400c891f13560b242fb8dfa803323a400388ef11da024480488f0802f16a41428acb05f202ca008c90311e2001c477807f0121003e04888370752)) (q (ReplayFast.packedGroup 6 0x121a006c0050012000c0078d3500021bdc482800711f200340058469134626ac013818e801f003c0008af7002a002c2348013000a36e457e801723fe172200bc0010006002437b810c802b000400780090e4a299a003c0010006002437b88fb000a240c0008007050a005400c8826800f005c00585190002003c0068469004e001400480110606198c2eb80071b72006400d8cb10e4a3a1c0b78435079e2b9a00dc00901362414002800100061bdc005846903561b248dc4019801e0014001800900020c0c34f81ab0c01001e0018001000e003c3538827189a00ec7ad401780161464004809b120a00140008003000e003c359871b0f0e005c3538827189a3d6c3fb803b096e1f143018cc0802f002404d89050f0e002c38d80051b722cea00ac00105f6003e00788fe8023000c00480010df20042009c0030002002437b88fa8023002400080030dee12c2007c0090002000c0078bef15610036001800d0001003e00289030012000400186f700162cd447d4005801e0014001800b0012000437c86f711f6422c47b400f801200041818b3d11fd00160008c0711d22074001800b000a002400086f9261623da002c005120a00240008303167a301c806800311da4d4c0e340038012000418188f5000624140028a6706e2003c65880790da21102007c013001223d40018905013600445d389bb1a06003a008c0010026002447a8003120a299c04d88f90a72002c2348ab10b5e1c341b88005172a0c0c7fd868b0d1a004431585d90a4e144a008c0090136004c00089bd137e2a541f04001800e00640008009000e23bc54a80348003002400388ef002201540008283002e025400a40178012004400080550506001c477801b002e17ec01a401b8012004402a80010506001c9af4017802201540058469000e15a497c856680030044003801b003a000400b804b003e18bc2e28b40803f006c00e800100220154004800b08d2167a00ec01100aa002c234858518ad0006008800b000200744968935166a24e200ec0090136008448240018022002404d8905000e23bc000893080370024008809b120a002c234800711de006c00091e28037004402a800b08d2168400b826911822eba00bc0111b160152008c01111ea007400b88f90016001c477801b120a376449689350aa6422a00dc01b11da007447c8017001611a400480051a6a240c6dc80270a3223fc2678fd10e2a23a44d487f71962182a00dc009003e29cc386800b08d2005c002801d1a6a478c6dc88f9000e23bc00d8cb12366462c5fe853f13562f5c4d4401b802e196c00d401f803a005c32d800711de241400f8f950069007e00b88f90bba002c00388ef003e008c59a93668047001c47780011271007e00388ef000224d200ec0090b4229c447685a1001611a45d78b7d00da001c477882f05d6356a00bc01d11f50046001809111f623e42ec800b0c562dfc00181dc801f000c0058b7f0a01002e479800b0012001c477800f0e763c4c008808f002b403401a401199620022007c00b002a5234011800711de003c00b8034801f007c011800711de1d040088837001d008e004948d07d6026200fc8ab0011005e00485ad0d01005600580150012001c4778f1d152a2c9401a401591da005402a88f9002e004417388f5003e02dc2a688fb11fa11d447f401f80aa31e400388ef1aa223b200bc01500aa31e400388ef000a2414001852d1aa10056004800711de169400a8f1b15623c7c01a4015801200546d785a5000e23bc008804d15620b9c01a40158b4a29c40044011920a000c964400f812200d2006c5a115620022005c8f3001243ac2d5882f000e0c0c1839362801323c400488f7001e005400888ed05da001c477833b17be04fc1c4800d209a0a940178b7b002e007c0ce8009001618c42b980250a9635142a0868f17f9005647e8015001223da00ac01111da005c00782ed000e23bc19d8389003e0674004800d209a002c3188d5b00e201bc5bd800104460c444828119004a008c47c853f002a164c35c86331bd50096176833b0446356c0378071071223d469785370029008e012800b000e022c0244015a172008a004c00d005623c400688eb000e23bc00b800d0022413400a8009192600a44828025275e23d40a388fd05220cec0d1852f014623e40d587490a9e0a946d08eef244e0c44029821a8053001c4778009001a000c000892a801323c400a801100521b840048007002200a4370800d004a0a5c279402991fe00a42d08a6c8053003c00a800d000e004482688ed11de0cec17682a500a2011200accdf0b4a0044006866a80230034005800711de004400a85a504da00d200ac02d002e152c00a805511f2176401e8028802b0034475800711de003400881cf002a103c13988f111fa2de447440158022073c016854b020e000c482872503d223e4392800d11d6005c2ec8539001a103c00388ef11e2152c1488014805b007c17f8011151623d2015c00711de00a4478838d081223aa014c02512050046008800b000e23bc014805511f231e40078273002e347c47a88ff0bb2208c345820111ed00a60148011001616bc0c8801e8053004401488f911ea000c48280490156007a014c011002e03fc00888f500221cbc007948d001634bc2d88c7911e2001c477800d081e005619d82730aae) (ReplayFast.packedGroup 1 0x12000c00086f711f6003400280090006003c69a8011120a001c47c800b0bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835596 : (runProg 6 (evenMask 217) (s1835596,get4 s1835596 0) p1835596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h58 h59 h60 h61 h63 h64 h76 h105 h122 h123 h125 h128 h191
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1835596 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1079 u150 150),(R u65 Z1685 65),Z2359⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3417,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R u57 Z1235 57),Z1837,(R Z2484 u128 128)⟩,⟨⟨(R (R Z760 u8 8) u12 12),(R (R Z4027 u12 12) u76 76),(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1412,(R u71 Z2000 71),Z2639⟩,⟨⟨Z926,Z4103,Z926,Z926⟩,Z1531,Z2201,Z2760⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2928 57),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),Z1727,Z2379⟩,⟨⟨Z618,Z3501,Z618,Z618⟩,Z1277,(R Z1874 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,Z2042,Z2666⟩,⟨⟨Z955,Z4123,Z955,Z955⟩,(R u63 Z1553 63),(R u124 Z2252 124),Z2784⟩⟩,⟨⟨⟨(R Z391 u137 137),(R (R (R Z3182 u61 61) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1168,Z1757,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z653 6),Z3642,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),(R u6 Z1909 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z856,Z4065,Z856,Z856⟩,Z1486,(R u57 Z2078 57),(R u124 Z2690 124)⟩,⟨⟨Z1003,Z4143,Z1003,Z1003⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2301 u61 61) u173 173),Z2804⟩⟩,⟨⟨⟨Z457,Z3351,Z457,Z457⟩,Z1204,(R Z1795 u67 67),Z2450⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1370 u123 123),(R u70 Z1950 70),Z2594⟩,⟨⟨(R Z894 u66 66),Z4083,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1511,Z2156,Z2738⟩,⟨Z1045,(R Z1639 u128 128),Z2334,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1696,Z2363⟩,⟨⟨Z580,Z3441,Z580,Z580⟩,(R u121 Z1251 121),Z1842,Z2488⟩,⟨⟨Z781,Z4033,Z781,Z781⟩,(R Z1422 u76 76),Z2005,(R Z2645 u123 123)⟩,⟨⟨Z933,Z4107,Z933,Z933⟩,Z1535,(R (R Z2217 u105 105) u123 123),Z2765⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u124 Z3098 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),Z1736,Z2383⟩,⟨⟨(R Z627 u69 69),Z3521,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),Z1881,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z828 65),Z4051,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2049,Z2677⟩,⟨⟨Z979,Z4127,Z979,Z979⟩,Z1565,(R u124 Z2261 124),Z2788⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R Z1769 u3 3),Z2413⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1918 6),Z2571⟩,⟨⟨(R Z866 u2 2),Z4069,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1491,Z2086,Z2700⟩,⟨⟨Z1015,Z4149,Z1015,Z1015⟩,Z1616,Z2311,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3373,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R Z1213 u72 72),Z1799,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),(R (R Z4015 u12 12) u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1374 u123 123),(R u7 Z1962 7),Z2610⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,Z1516,(R (R Z2166 u105 105) u122 122),(R Z2747 u125 125)⟩,⟨(R Z1054 u69 69),(R u1 Z1649 1),Z2339,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R Z2906 u128 128),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u70 Z1100 70),Z1707,Z2368⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,(R u121 Z1258 121),Z1848,(R u57 Z2497 57)⟩,⟨⟨Z792,Z4037,Z792,Z792⟩,(R (R Z1450 u61 61) u157 157),Z2019,Z2650⟩,⟨⟨Z942,Z4113,Z942,Z942⟩,Z1540,(R (R Z2222 u105 105) u123 123),Z2770⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R Z1744 u66 66),(R u63 Z2388 63)⟩,⟨⟨(R u6 Z635 6),Z3557,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1306,Z1889,Z2537⟩,⟨⟨(R u65 Z835 65),Z4055,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),(R Z2060 u72 72),(R u124 Z2682 124)⟩,⟨⟨Z988,Z4133,Z988,Z988⟩,(R Z1582 u127 127),Z2276,Z2793⟩⟩,⟨⟨⟨Z421,(R (R Z3210 u122 122) u128 128),Z421,Z421⟩,Z1190,Z1777,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1350,(R u70 Z1935 70),Z2580⟩,⟨⟨Z876,Z4073,Z876,Z876⟩,Z1496,Z2130,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z1027 u5 5),Z4156,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,(R Z2326 u125 125),Z2813⟩⟩,⟨⟨⟨Z493,Z3380,Z493,Z493⟩,(R u57 Z1220 57),(R Z1820 u164 164),Z2468⟩,⟨⟨(R u71 Z727 71),(R (R Z4019 u12 12) u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1380,(R u7 Z1978 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z905,Z4093,Z905,Z905⟩,Z1520,Z2170,(R Z2752 u125 125)⟩,⟨(R u6 Z1060 6),(R u1 Z1656 1),Z2343,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R Z2910 u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1721,Z2374⟩,⟨⟨Z610,Z3491,Z610,Z610⟩,Z1269,Z1852,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z804 1),Z4041,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1454 u61 61) u157 157),Z2028,Z2657⟩,⟨⟨(R Z949 u67 67),Z4117,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u63 Z1547 63),Z2228,Z2780⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3178,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),Z1749,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z644 6),Z3613,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),(R Z1900 u69 69),Z2551⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1481,(R u57 Z2070 57),Z2686⟩,⟨⟨Z999,Z4138,Z999,Z999⟩,(R Z1586 u127 127),Z2283,Z2800⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3320,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1196,Z1784,(R Z2434 u127 127)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1356,(R u70 Z1944 70),(R Z2589 u122 122)⟩,⟨⟨Z884,Z4079,Z884,Z884⟩,Z1502,(R (R Z2140 u58 58) u170 170),Z2729⟩,⟨Z1037,(R Z1635 u128 128),Z2330,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z513,Z3386,Z513,Z513⟩,(R u57 Z1229 57),Z1830,Z2476⟩,⟨⟨Z735,(R (R Z4023 u12 12) u76 76),Z735,Z735⟩,(R u124 Z1405 124),(R u71 Z1993 71),Z2626⟩,⟨⟨Z916,Z4097,Z916,Z916⟩,Z1526,(R (R Z2193 u59 59) u171 171),Z2756⟩,⟨(R u6 Z1073 6),(R u65 Z1673 65),Z2351,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2889,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),(R Z1687 u105 105),Z2360⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3418,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,Z1237,Z1839,(R Z2485 u128 128)⟩,⟨⟨(R (R Z761 u8 8) u12 12),(R (R Z4028 u12 12) u76 76),(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,(R u124 Z1414 124),(R u71 Z2002 71),(R Z2641 u123 123)⟩,⟨⟨Z928,Z4104,Z928,Z928⟩,Z1532,Z2203,Z2761⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1127 7),Z1730,Z2380⟩,⟨⟨Z619,Z3505,Z619,Z619⟩,(R (R Z1291 u58 58) u154 154),(R Z1875 u5 5),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2043,Z2674⟩,⟨⟨(R Z972 u148 148),Z4124,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1561,(R u124 Z2255 124),Z2785⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1170,Z1760,Z2409⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1322,(R u6 Z1912 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z858,Z4066,Z858,Z858⟩,Z1487,(R u57 Z2080 57),(R u124 Z2691 124)⟩,⟨⟨Z1004,Z4145,Z1004,Z1004⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2302 u61 61) u173 173),Z2805⟩⟩,⟨⟨⟨Z466,Z3352,Z466,Z466⟩,Z1207,(R Z1796 u67 67),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1371 u123 123),(R u70 Z1951 70),Z2598⟩,⟨⟨(R Z895 u66 66),Z4084,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1512,Z2158,Z2739⟩,⟨Z1048,Z1640,Z2335,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2897,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1701,Z2365⟩,⟨⟨Z584,Z3443,Z584,Z584⟩,(R u121 Z1252 121),Z1843,(R u57 Z2490 57)⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4034,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1428,Z2011,(R Z2646 u123 123)⟩,⟨⟨Z935,Z4108,Z935,Z935⟩,Z1537,(R (R Z2219 u105 105) u123 123),Z2766⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),(R Z1741 u66 66),(R u63 Z2385 63)⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1297,Z1883,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2051,(R u124 Z2678 124)⟩,⟨⟨Z981,Z4128,Z981,Z981⟩,Z1566,(R u124 Z2263 124),Z2790⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1178,Z1773,Z2415⟩,⟨⟨(R u70 Z670 70),Z3665,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1923 6),Z2573⟩,⟨⟨(R Z868 u2 2),Z4070,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1492,Z2117,Z2706⟩,⟨⟨Z1019,Z4151,Z1019,Z1019⟩,Z1618,Z2317,Z2810⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3375,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1214 u72 72),Z1800,Z2462⟩,⟨⟨(R u71 Z721 71),(R (R Z4016 u12 12) u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1375,(R u7 Z1965 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z900,Z4090,Z900,Z900⟩,Z1517,(R (R Z2167 u105 105) u122 122),(R Z2748 u125 125)⟩,⟨(R Z1055 u69 69),(R u1 Z1650 1),Z2340,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z2907 u128 128),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u70 Z1102 70),Z1710,Z2369⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1260 121),Z1849,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z795 1),Z4038,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1451 u61 61) u157 157),Z2022,Z2651⟩,⟨⟨(R Z945 u67 67),Z4114,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u63 Z1541 63),Z2223,Z2771⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R Z1745 u66 66),Z2389⟩,⟨⟨(R u6 Z638 6),Z3559,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1307,Z1890,Z2541⟩,⟨⟨(R u65 Z837 65),Z4056,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),(R Z2061 u72 72),Z2683⟩,⟨⟨Z992,Z4134,Z992,Z992⟩,(R Z1583 u127 127),Z2277,Z2794⟩⟩,⟨⟨⟨Z431,Z3317,Z431,Z431⟩,Z1191,Z1778,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3706,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1351,(R u70 Z1938 70),Z2583⟩,⟨⟨Z878,Z4075,Z878,Z878⟩,Z1497,Z2132,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z1032,Z4158,Z1032,Z1032⟩,Z1625,(R (R Z2327 u105 105) u125 125),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3382,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R u57 Z1223 57),(R Z1825 u164 164),Z2470⟩,⟨⟨(R u71 Z729 71),(R (R Z4020 u12 12) u76 76),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1386,(R Z1979 u167 167),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z907,Z4094,Z907,Z907⟩,Z1522,Z2179,Z2753⟩,⟨(R u6 Z1063 6),(R u1 Z1659 1),Z2345,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R Z2911 u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),Z1722,Z2376⟩,⟨⟨Z612,Z3495,Z612,Z612⟩,Z1271,Z1860,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z806 1),Z4042,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1455,(R Z2033 u8 8),Z2659⟩,⟨⟨(R Z950 u67 67),Z4118,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u63 Z1549 63),Z2234,Z2781⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),Z1751,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1318 u122 122),(R Z1901 u69 69),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z849,Z4061,Z849,Z849⟩,Z1482,(R u57 Z2072 57),(R u124 Z2687 124)⟩,⟨⟨Z1000,Z4140,Z1000,Z1000⟩,Z1587,Z2294,Z2801⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u12 12),Z3321,(R (R Z447 u2 2) u12 12),(R (R Z447 u2 2) u12 12)⟩,Z1198,Z1786,Z2435⟩,⟨⟨(R u7 Z688 7),Z3769,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1359,(R u70 Z1946 70),(R Z2591 u122 122)⟩,⟨⟨Z886,Z4080,Z886,Z886⟩,Z1508,(R (R Z2141 u58 58) u170 170),Z2730⟩,⟨Z1039,(R Z1636 u128 128),Z2331,Z2833⟩⟩,⟨⟨⟨Z516,Z3388,Z516,Z516⟩,(R u57 Z1231 57),Z1833,Z2479⟩,⟨⟨Z739,(R (R Z4024 u12 12) u76 76),Z739,Z739⟩,Z1406,(R u71 Z1994 71),Z2630⟩,⟨⟨(R Z919 u3 3),Z4098,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1528,(R (R Z2194 u59 59) u171 171),Z2757⟩,⟨(R u6 Z1074 6),(R u65 Z1676 65),Z2356,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2891,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),Z1693,Z2361⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z3420,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,(R u121 Z1246 121),Z1840,(R Z2486 u128 128)⟩,⟨⟨Z768,(R (R Z4030 u12 12) u76 76),Z768,Z768⟩,(R u124 Z1416 124),(R u71 Z2003 71),(R Z2642 u123 123)⟩,⟨⟨Z929,Z4105,Z929,Z929⟩,Z1533,Z2205,Z2762⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2943 121),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),Z1731,Z2381⟩,⟨⟨Z622,Z3517,Z622,Z622⟩,(R (R Z1292 u58 58) u154 154),Z1879,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2045,(R u124 Z2675 124)⟩,⟨⟨(R Z977 u148 148),Z4125,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1562,(R u124 Z2257 124),Z2786⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,Z1763,Z2410⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1330,(R u6 Z1914 6),Z2568⟩,⟨⟨Z860,Z4067,Z860,Z860⟩,Z1488,(R u57 Z2081 57),(R u124 Z2693 124)⟩,⟨⟨Z1006,Z4147,Z1006,Z1006⟩,Z1614,Z2304,Z2806⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3353,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R Z1210 u72 72),(R Z1797 u67 67),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1372 u123 123),Z1952,Z2604⟩,⟨⟨(R Z896 u66 66),Z4085,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1513,Z2161,Z2742⟩,⟨(R Z1051 u69 69),(R u1 Z1644 1),Z2336,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2898,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),Z1704,Z2366⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,(R u121 Z1255 121),Z1846,(R u57 Z2493 57)⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4035,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1433,Z2016,Z2647⟩,⟨⟨Z937,Z4109,Z937,Z937⟩,(R u63 Z1538 63),(R (R Z2220 u105 105) u123 123),Z2767⟩⟩,⟨⟨⟨Z368,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z368,Z368⟩,(R u71 Z1144 71),(R Z1742 u66 66),Z2386⟩,⟨⟨(R Z631 u69 69),Z3524,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1298,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z832 65),Z4053,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2054,Z2679⟩,⟨⟨Z982,Z4130,Z982,Z982⟩,Z1571,(R u124 Z2266 124),Z2791⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1181,Z1774,Z2419⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1924 6),Z2577⟩,⟨⟨Z873,Z4071,Z873,Z873⟩,Z1493,Z2124,Z2707⟩,⟨⟨Z1022,Z4153,Z1022,Z1022⟩,Z1619,(R (R Z2323 u105 105) u125 125),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z474,Z3376,Z474,Z474⟩,(R Z1215 u72 72),Z1801,Z2465⟩,⟨⟨(R u71 Z723 71),(R (R Z4017 u12 12) u76 76),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1376,(R u7 Z1971 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z902,Z4091,Z902,Z902⟩,Z1518,(R (R Z2168 u105 105) u122 122),(R Z2750 u125 125)⟩,⟨(R Z1056 u69 69),(R u1 Z1653 1),Z2341,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z2908,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u70 Z1103 70),(R Z1715 u2 2),Z2371⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1261 121),Z1850,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z798 1),Z4039,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1452 u61 61) u157 157),Z2023,Z2653⟩,⟨⟨(R Z947 u67 67),Z4115,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u63 Z1543 63),Z2224,Z2776⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),Z1746,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z641 6),Z3602,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,Z1892,Z2547⟩,⟨⟨Z840,Z4057,Z840,Z840⟩,(R Z1479 u125 125),(R Z2063 u72 72),(R u124 Z2684 124)⟩,⟨⟨Z994,Z4135,Z994,Z994⟩,(R Z1584 u127 127),Z2280,Z2796⟩⟩,⟨⟨⟨Z440,Z3318,Z440,Z440⟩,Z1193,Z1780,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1353,(R u70 Z1940 70),Z2586⟩,⟨⟨Z880,Z4077,Z880,Z880⟩,Z1499,Z2135,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z1034,Z4160,Z1034,Z1034⟩,Z1630,(R (R Z2328 u105 105) u125 125),Z2818⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3384,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R u57 Z1225 57),Z1827,Z2472⟩,⟨⟨(R u71 Z730 71),(R (R Z4021 u12 12) u76 76),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1402,(R u71 Z1988 71),Z2623⟩,⟨⟨Z911,Z4095,Z911,Z911⟩,Z1523,Z2185,Z2754⟩,⟨(R u6 Z1067 6),(R Z1661 u161 161),Z2346,Z2872⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R u57 Z2926 57),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z1724,Z2377⟩,⟨⟨Z613,Z3498,Z613,Z613⟩,Z1274,Z1866,Z2511⟩,⟨⟨(R u1 Z808 1),Z4043,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,(R Z2034 u8 8),Z2660⟩,⟨⟨Z951,Z4119,Z951,Z951⟩,(R u63 Z1550 63),Z2250,Z2782⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,Z1752,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1319 u122 122),(R Z1903 u69 69),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z850,Z4063,Z850,Z850⟩,Z1483,(R u57 Z2074 57),(R u124 Z2688 124)⟩,⟨⟨Z1001,Z4141,Z1001,Z1001⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2297 u61 61) u173 173),Z2802⟩⟩,⟨⟨⟨Z453,Z3323,Z453,Z453⟩,Z1200,Z1789,Z2444⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1360,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,Z1509,(R (R Z2143 u58 58) u170 170),Z2733⟩,⟨Z1041,(R Z1637 u128 128),Z2332,Z2835⟩⟩,⟨⟨⟨Z519,Z3412,Z519,Z519⟩,(R u57 Z1232 57),Z1834,(R Z2482 u128 128)⟩,⟨⟨Z749,(R (R Z4025 u12 12) u76 76),Z749,Z749⟩,(R u124 Z1408 124),(R u71 Z1997 71),Z2632⟩,⟨⟨(R Z921 u3 3),Z4100,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1529,(R (R Z2195 u59 59) u171 171),Z2758⟩,⟨(R u6 Z1076 6),(R u65 Z1679 65),Z2357,(R (R Z2884 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1695,Z2362⟩,⟨⟨(R Z526 u67 67),Z3424,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1249 121),Z1841,(R Z2487 u128 128)⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,(R u124 Z1419 124),(R u71 Z2004 71),(R Z2644 u123 123)⟩,⟨⟨Z931,Z4106,Z931,Z931⟩,Z1534,Z2214,Z2764⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1733,Z2382⟩,⟨⟨Z625,Z3519,Z625,Z625⟩,(R (R Z1293 u58 58) u154 154),Z1880,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z826 65),Z4050,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2048,Z2676⟩,⟨⟨Z978,Z4126,Z978,Z978⟩,Z1563,Z2260,Z2787⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3204,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1174,(R Z1768 u3 3),Z2412⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1336,(R u6 Z1915 6),Z2570⟩,⟨⟨Z863,Z4068,Z863,Z863⟩,Z1490,(R u57 Z2083 57),Z2696⟩,⟨⟨Z1013,Z4148,Z1013,Z1013⟩,Z1615,Z2306,Z2807⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3372,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1212 u72 72),(R Z1798 u67 67),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1373 u123 123),Z1958,Z2607⟩,⟨⟨(R Z897 u66 66),Z4086,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1514,(R (R Z2164 u105 105) u122 122),Z2745⟩,⟨(R Z1053 u69 69),(R u1 Z1647 1),Z2337,Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z2901,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R u70 Z1099 70),Z1705,Z2367⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,(R u121 Z1257 121),Z1847,(R u57 Z2496 57)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4036,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1434,Z2017,Z2648⟩,⟨⟨Z939,Z4111,Z939,Z939⟩,Z1539,(R Z2221 u123 123),Z2768⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R Z1743 u66 66),Z2387⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,Z1303,Z1886,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),(R Z2059 u72 72),(R u124 Z2681 124)⟩,⟨⟨Z985,Z4132,Z985,Z985⟩,Z1572,(R Z2271 u76 76),Z2792⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3209 u122 122) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1184 u8 8),Z1775,Z2421⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1925 6),Z2579⟩,⟨⟨Z875,Z4072,Z875,Z875⟩,Z1494,Z2126,Z2710⟩,⟨⟨(R Z1025 u5 5),Z4154,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,(R (R Z2325 u105 105) u125 125),Z2812⟩⟩,⟨⟨⟨Z490,Z3378,Z490,Z490⟩,Z1216,Z1811,Z2466⟩,⟨⟨(R u71 Z726 71),(R (R Z4018 u12 12) u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1377,(R u7 Z1976 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z903,Z4092,Z903,Z903⟩,Z1519,(R Z2169 u122 122),(R Z2751 u125 125)⟩,⟨Z1057,(R u1 Z1655 1),Z2342,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2909 u128 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1105,(R Z1716 u2 2),Z2372⟩,⟨⟨Z609,Z3488,Z609,Z609⟩,Z1263,Z1851,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z802 1),Z4040,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1453 u61 61) u157 157),Z2025,Z2654⟩,⟨⟨(R Z948 u67 67),Z4116,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u63 Z1544 63),Z2225,Z2778⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3158,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),Z1748,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z642 6),Z3603,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,Z1895,Z2548⟩,⟨⟨Z845,Z4058,Z845,Z845⟩,(R Z1480 u125 125),(R u57 Z2067 57),Z2685⟩,⟨⟨Z998,Z4136,Z998,Z998⟩,(R Z1585 u127 127),Z2281,Z2797⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3319,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1194,Z1783,(R Z2433 u127 127)⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,Z1354,(R u70 Z1941 70),(R Z2588 u122 122)⟩,⟨⟨Z882,Z4078,Z882,Z882⟩,Z1500,(R (R Z2138 u58 58) u170 170),Z2727⟩,⟨⟨Z1035,Z4163,Z1035,Z1035⟩,Z1634,Z2329,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z512,Z3385,Z512,Z512⟩,(R u57 Z1226 57),Z1828,Z2474⟩,⟨⟨(R u71 Z732 71),(R (R Z4022 u12 12) u76 76),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,(R u71 Z1991 71),Z2624⟩,⟨⟨Z913,Z4096,Z913,Z913⟩,Z1525,(R (R Z2191 u59 59) u171 171),Z2755⟩,⟨(R u6 Z1069 6),(R u65 Z1670 65),Z2348,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2927 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1122 7),Z1725,Z2378⟩,⟨⟨Z616,Z3500,Z616,Z616⟩,Z1275,Z1869,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z809 1),Z4044,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1457,Z2040,Z2663⟩,⟨⟨Z952,Z4121,Z952,Z952⟩,(R u63 Z1552 63),Z2251,Z2783⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,Z1754,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z651 6),Z3641,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1320 u122 122),Z1905,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z854,Z4064,Z854,Z854⟩,Z1485,(R u57 Z2076 57),Z2689⟩,⟨⟨Z1002,Z4142,Z1002,Z1002⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2299 u61 61) u173 173),Z2803⟩⟩,⟨⟨⟨Z454,Z3327,Z454,Z454⟩,Z1202,(R Z1794 u67 67),Z2448⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨(R Z892 u66 66),Z4082,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1510,Z2154,Z2736⟩,⟨Z1043,(R Z1638 u128 128),Z2333,Z2836⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3415,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R u57 Z1234 57),Z1836,Z2483⟩,⟨⟨Z755,(R (R Z4026 u12 12) u76 76),Z755,Z755⟩,(R u124 Z1410 124),(R u71 Z1999 71),Z2636⟩,⟨⟨Z925,Z4102,Z925,Z925⟩,Z1530,(R (R Z2196 u59 59) u171 171),Z2759⟩,⟨(R u6 Z1077 6),(R u65 Z1682 65),Z2358,Z2886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835596 ok1835596)
