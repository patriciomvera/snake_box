import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477597 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8523833451) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 136903762026649)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 138554169589866) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 69825364418639)) (node (node (lf 100615985488019) (lf 14630469637) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 3246987285079943315464) (lf 16712016103)) (node (node (lf 4228112411) (lf 704529) (lf 4228112411) (lf 4228112411)) (lf 106115288719541) (lf 1728595) (lf 1144045712428351662))) (node (node (node (lf 303109) (lf 141304224522429) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 139650460008506) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 122610245066955)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 9445602264933595480224) (lf 51682952740896)) (node (node (lf 119307817394327) (lf 10200743943) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 106115288604825) (lf 4280059004650550607940) (lf 974947))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 917576) (lf 128104447402121) (lf 128104447402121)) (lf 69823216672799) (lf 6241820749)) (node (node (lf 46732801155093) (lf 3211625) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 1613893) (lf 129757942939812)) (node (node (lf 10404368998033204142098) (lf 704519) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4353710854812276670486) (lf 14832738501) (lf 139104127639725)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 990910679573217428) (lf 8389566517))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 16643981398) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833759) (lf 1135028616763703452)) (node (node (lf 7822230220957683957892) (lf 11274616837) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 6241394717) (lf 10200743953) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 14966972619) (lf 69826438324303)) (node (node (lf 99517413499043) (lf 12080185396) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 5973401673) (lf 4464643554372395663416)))) (node (node (node (node (lf 1335429) (lf 8255266875) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138605) (lf 1794139)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 3984766962290204688420) (lf 17046683760) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 141300197744825) (lf 139652943790286)) (node (node (lf 819742003734659206) (lf 15704342533) (lf 819742003734659206) (lf 819742003734659206)) (lf 1482805) (lf 1663051) (lf 136355080093864)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 5704933395) (lf 508967238281003088))) (node (node (node (lf 1351813) (lf 140754468700348) (lf 1351813) (lf 1351813)) (node (lf 31338833158153) (lf 119859653066816) (lf 31338833158153) (lf 31338833158153)) (lf 35738356244511) (lf 999920078253867210)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 4765294659) (lf 6913024035)) (node (node (lf 119309428007061) (lf 12080021511) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571364) (lf 1053962173398221003) (lf 62129722712141)) (node (node (lf 4362346525) (lf 105563317338136) (lf 4362346525) (lf 4362346525)) (lf 7084382990303170461848) (lf 4280059004650550493204) (lf 1007699))) (node (node (node (lf 756683911430455428) (lf 140754603065534) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521225897) (lf 14227783764) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 8389369885)) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446959) (lf 11953832472922519257092) (lf 56631493189671)) (node (node (lf 120407060603027) (lf 15435874311) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 1695823) (lf 1957999)) (node (node (lf 12013838499) (lf 116559507521576) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 48934106488855) (lf 8121147479))) (node (node (node (lf 385041) (lf 3227907) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 128657491050586) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751483038) (lf 6376087639)) (node (node (lf 47830433718291) (lf 12214255621) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 12684861595) (lf 12080021521) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 11611218085) (lf 126455917625396) (lf 11611218085) (lf 11611218085)) (lf 68723570860061) (lf 48934106505241) (lf 141303956185273)))) (node (node (node (node (lf 1597575) (lf 563017031416119388) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 4501428942933745811482)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 141300197728441) (lf 6376104025)) (node (node (lf 48930482233367) (lf 16643981317) (lf 48930482233367) (lf 48930482233367)) (lf 4279896855820162596884) (lf 113813212455107) (lf 59930564976683)) (node (node (lf 10671579287) (lf 917521) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 14698586323) (lf 508967238012370992))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 3837174995301750308872) (lf 136352327729216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956087) (lf 999919527894007962)) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 3615931174303144902723) (lf 15906709701)) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 7315497029) (lf 68727060930637)) (node (node (lf 106113677910173) (lf 119856968712216) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 121510330785989) (lf 679987))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 14227996756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117039) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 3342715) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 14295802051) (lf 4353900032388126785574)) (node (node (lf 120409073901723) (lf 917511) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 5302214727) (lf 62129856929839)) (node (node (lf 801734203301724323) (lf 128654135607336) (lf 801734203301724323) (lf 801734203301724323)) (lf 855787295844155546) (lf 4353854988144777773078) (lf 8523800631))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 139652607492186) (lf 129204361715875) (lf 129204361715875)) (lf 35738356260921) (lf 6376054863)) (node (node (lf 47832446984211) (lf 12885426181) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 126457663250566) (lf 66527500755017)) (node (node (lf 14832378013) (lf 12482723857) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 7583965263) (lf 140203773485263)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 68723839311901) (lf 5973385241) (lf 140754200363192)))) (node (node (node (node (lf 873787397950718084) (lf 4612235521360850026556) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 128655343566906) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697964) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 141300197630113) (lf 51683221241936)) (node (node (lf 3246879176145877778440) (lf 17046683653) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101716973740197) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 14966579351) (lf 16912449553) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 14698569875) (lf 958563))) (node (node (node (lf 1368199) (lf 572024230268092478) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 704584) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705591) (lf 8389369947)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 13624729795) (lf 15839592644)) (node (node (lf 1269787) (lf 589831) (lf 1269787) (lf 1269787)) (lf 4353710855362368127014) (lf 14832738507) (lf 16980484331)) (node (node (lf 864779649745649808) (lf 136349643374616) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559987) (lf 121510599237781) (lf 8389599349))) (node (node (node (lf 1286277) (lf 141304291885304) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 14630469718) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 1089553) (lf 117110136316053) (lf 117110136316053)) (lf 797232803100295312) (lf 43435608825923) (lf 131407277777063)) (node (node (lf 981886983818403986) (lf 16912449543) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558581) (lf 14027448519) (lf 69826572574799)) (node (node (lf 10773096719422698307588) (lf 139649252048936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738222026805) (lf 5973401685) (lf 2039929))) (node (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 292768064398032928) (lf 8523603999)) (node (node (lf 84023517546408279781031942) (lf 14227767301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170915) (lf 40136939708425) (lf 66528037642281)) (node (node (lf 8117414157133615939732) (lf 589841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 7583965257) (lf 1144045712696983758)) (node (node (lf 56628003266595) (lf 12214403126) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187757) (lf 8120901705) (lf 8523849851))))) (node (node (node (node (node (lf 548883) (lf 8523833435) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 16644776148)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 141300197744829) (lf 69825364418591)) (node (node (lf 711652314142883974) (lf 14630821978) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 3837319124235667931144) (lf 15638257833)) (node (node (lf 4228112407) (lf 1187926) (lf 4228112407) (lf 4228112407)) (lf 101717107974313) (lf 5839167571) (lf 62129856946281))) (node (node (node (lf 565253) (lf 139104127525053) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 12885491776) (lf 22542605918217) (lf 22542605918217)) (lf 1564735) (lf 122610245066907)) (node (node (lf 3025491222364862709779) (lf 3211553) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 9445602264933327044768) (lf 50583441113120)) (node (node (lf 119307280507017) (lf 10201653272) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 4362346527) (lf 98966247473176) (lf 4362346527) (lf 4362346527)) (lf 136902151184553) (lf 3394597273064513765396) (lf 974931))) (node (node (node (lf 79791760533807327459983364) (lf 141304358756543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 16643981384) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 8389369941)) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 46734143692867) (lf 1892455)) (node (node (lf 102815008792731) (lf 1106006) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091763) (lf 15906480325) (lf 16980484301)) (node (node (lf 3422871587) (lf 102265856147496) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 972894631594852500) (lf 7852433461))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 16912449622) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 1135028616763637916)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 6241624093) (lf 10201735192) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 16040714443) (lf 69826438324271)) (node (node (lf 11611185315) (lf 116560312827956) (lf 11611185315) (lf 11611185315)) (lf 33539064504349) (lf 8120901719) (lf 545000433077911608)))) (node (node (node (node (lf 1597573) (lf 8255135803) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 139650191573046) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 52232909840411)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 106115691323553) (lf 122610177917086)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 2213861519564692815892) (lf 58829979623499) (lf 1925227)) (node (node (lf 10805829783) (lf 15436226662) (lf 10805829783) (lf 10805829783)) (lf 106115288719513) (lf 6107619411) (lf 508967238281003056))) (node (node (node (lf 1613957) (lf 139104060407996) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750325284) (lf 126456722931776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956091) (lf 999920078253867162)) (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 6644342851) (lf 7181459523)) (node (node (lf 119307817394313) (lf 12080701492) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163571348) (lf 1053962173398212802) (lf 62129722712109)) (node (node (lf 4362346521) (lf 10201137176) (lf 4362346521) (lf 4362346521)) (lf 9150449853405433594024) (lf 121510599237843) (lf 1007667))) (node (node (node (lf 237585) (lf 140754602934462) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 119860995244116) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372719) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 11953868503918561476612) (lf 61029808136231)) (node (node (lf 120409073885339) (lf 15436144742) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 5436465223) (lf 62129856929895)) (node (node (lf 11476983971) (lf 11274993704) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 52232641372183) (lf 8121147447))) (node (node (node (lf 647185) (lf 3260675) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 14630649946) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588483047582) (lf 6376087631)) (node (node (lf 30238650343447) (lf 12214902838) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 14832345243) (lf 12080783412) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 12148088997) (lf 128654940913716) (lf 12148088997) (lf 12148088997)) (lf 35738221977645) (lf 66526426882073) (lf 141303956054201)))) (node (node (node (node (lf 1335443) (lf 563017031416119356) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 12482953274) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971885) (lf 4501428942383386017818)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 141300197728433) (lf 6376104017)) (node (node (lf 31337759301641) (lf 16644087928) (lf 31337759301641) (lf 31337759301641)) (lf 4279914870218672078868) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 12819095707) (lf 1187952) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 14295916739) (lf 508966138500743216))) (node (node (node (lf 581639) (lf 572024230805094494) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956079) (lf 1810525)) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 13356277955) (lf 15906709669)) (node (node (lf 7969822186296669536392) (lf 12483354682) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 7315628109) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 4501284810151336230954) (lf 121510330785941) (lf 4501537042519412064306))) (node (node (node (lf 1286289) (lf 141304359002305) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117023) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 1089543) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 14295867589) (lf 4353927054535982366758)) (node (node (lf 120409073868947) (lf 1106032) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 6375989319) (lf 69826572574823)) (node (node (lf 1351717) (lf 11275206696) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 4353827965996922093590) (lf 7986798679))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666533936) (lf 8523604055)) (node (node (lf 47832447049751) (lf 12885991488) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 44535120453701) (lf 66527500754985)) (node (node (lf 12684861589) (lf 12483436602) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 5436448841) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 139650057355316) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810925) (lf 66526426865737) (lf 140754200232120)))) (node (node (node (node (lf 1089541) (lf 563013732344234044) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 12483166266) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697948) (lf 121510733439179)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 7121298999747529801888) (lf 423388948413939744)) (node (node (lf 3246879176145877762056) (lf 17046741118) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101716973740181) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 14966841503) (lf 16912621692) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 981901281160872082) (lf 958547))) (node (node (node (lf 1630343) (lf 572022031244836926) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 14630469704) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705583) (lf 6241869853)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 14161600707) (lf 15839592612)) (node (node (lf 50031738724379) (lf 1105992) (lf 50031738724379) (lf 50031738724379)) (lf 4353710855362368126998) (lf 15906480331) (lf 15906726093)) (node (node (lf 864779649745617040) (lf 138548666662936) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559979) (lf 119311307415701) (lf 8121131093))) (node (node (node (lf 1417349) (lf 141304291885248) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 15435874390) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544912) (lf 47833655337027) (lf 128108608413863)) (node (node (lf 981886983952621714) (lf 16912539772) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 14966989007) (lf 69826572574767)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 48934106603593) (lf 545000433883349080))) (node (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 139653412798566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 292766964886405152) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 14228168788) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 48933703852103) (lf 62129453998121)) (node (node (lf 1302559) (lf 1187912) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 101553901283135817486237712) (lf 1144045712696983726)) (node (node (lf 56628540137507) (lf 116560447045686) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187741) (lf 5973286937) (lf 8389615723))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523833403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 12214730806) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 14564360344)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 16643981424) (lf 7315267629) (lf 7315267629)) (lf 106115691389105) (lf 140202699612367)) (node (node (lf 819738705199775878) (lf 15435874309) (lf 819738705199775878) (lf 819738705199775878)) (lf 12550824083) (lf 3837319128084159971336) (lf 136904835915945)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 101717107974297) (lf 6107603027) (lf 62129856946257))) (node (node (node (lf 1122437) (lf 140754468831452) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 116561118134336) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244535) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 9445602263833815416992) (lf 7181492323)) (node (node (lf 119307817394325) (lf 11274616839) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447573) (lf 981897982156300482) (lf 1941613)) (node (node (lf 35736342732825) (lf 100065759117336) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184537) (lf 4280059004650550607892) (lf 974899))) (node (node (node (lf 79791760605864921497911300) (lf 140203773386943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 16912449608) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 6241820701)) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 46734412128323) (lf 57731273252903)) (node (node (lf 120407194837147) (lf 14630469639) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957927) (lf 15906611405) (lf 16980484269)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 990909030104334484) (lf 8523817079))) (node (node (node (lf 918828892453732484) (lf 3195139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 17046683734) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548590) (lf 1135028616360984732)) (node (node (lf 17044108140563) (lf 12080021509) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 11274616849) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 14966972615) (lf 69826438291503)) (node (node (lf 12148056227) (lf 12080300084) (lf 12148056227) (lf 12148056227)) (lf 68723570860085) (lf 5973401625) (lf 544999333566283832)))) (node (node (node (node (lf 1204359) (lf 114248139091603012690067514) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 105565599039546) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472885) (lf 4501428942933745877066)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 141300197744817) (lf 139652943790238)) (node (node (lf 18143619768341) (lf 917509) (lf 18143619768341) (lf 18143619768341)) (lf 4279914871868140961828) (lf 58829979639883) (lf 61030211084363)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 136902151184567) (lf 5839151171) (lf 4169459615997977296944))) (node (node (node (lf 73735) (lf 1153060608667254972) (lf 73735) (lf 73735)) (node (lf 3837174991453258285064) (lf 128655746220096) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356211759) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 5033746499) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 12214255623) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 1679437) (lf 68726792478797)) (node (node (lf 87045020344130017658339344) (lf 116558433779736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433495704) (lf 119311307530437) (lf 811091))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 128105521160329) (lf 126458065109076) (lf 128105521160329) (lf 128105521160329)) (lf 106115691372703) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 117111747289283) (lf 4353927054535982596166)) (node (node (lf 102815008776339) (lf 15704342535) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530086) (lf 6376005711) (lf 69826572574827)) (node (node (lf 12013854883) (lf 119858042454056) (lf 12013854883) (lf 12013854883)) (lf 855787295844221098) (lf 4353854988144777773126) (lf 8523800679))) (node (node (node (lf 385055) (lf 3326211) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 136354072559706) (lf 129205167038635) (lf 129205167038635)) (lf 9371806279240076607646) (lf 8523604059)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 113263053914246) (lf 62129454243913)) (node (node (lf 10805813397) (lf 12214255633) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 1712209) (lf 131407411994831)) (node (node (lf 12148121765) (lf 12080513076) (lf 12148121765) (lf 12148121765)) (lf 68723839311925) (lf 5973385289) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 563017031415988284) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 119859250413626) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971869) (lf 122610379350227)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 141300197728417) (lf 6376103969)) (node (node (lf 3246879176145877778452) (lf 16912449541) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4279914871868140847124) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 14966579355) (lf 16643981329) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 14295916691) (lf 974965))) (node (node (node (lf 1122439) (lf 572024230805094462) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956063) (lf 6241869909)) (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 13624713411) (lf 15637979301)) (node (node (lf 7969822190145161576584) (lf 12885426183) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772796951) (lf 3984911095072614334532) (lf 13429788191944845393964)) (node (node (lf 106113677893785) (lf 128653061865496) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336230938) (lf 117112149942421) (lf 1728691))) (node (node (node (lf 1417361) (lf 141304358969537) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 1106053) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 954875284410613892) (lf 4353927053985891008550)) (node (node (lf 837756402579759250) (lf 16643981319) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 7449731143) (lf 62129856897103)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 4353854988144777674774) (lf 7986798647))) (node (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 15435956326) (lf 129205167022243) (lf 129205167022243)) (lf 292768064666533920) (lf 6376054815)) (node (node (lf 84022336846697872777953286) (lf 589829) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405043) (lf 48933166964805) (lf 57731273269289)) (node (node (lf 14832345237) (lf 12885426193) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 62127843418185) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 48933972287513) (lf 136904768684216)))) (node (node (node (node (lf 73733) (lf 141304224653533) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 136351925076026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 121510733439131)) (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (lf 15906349229) (lf 9445602264933595545776) (lf 51683221241888)) (node (node (lf 84122774184073) (lf 1187847) (lf 84122774184073) (lf 84122774184073)) (lf 103915996995749) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 8191210140627843104918) (lf 17046683665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 1744981) (lf 958515))) (node (node (node (lf 1122313) (lf 4686022498755334094910) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 15435874376) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705567) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 14161633475) (lf 15570862244)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 4353683833214512447510) (lf 14027432133) (lf 15906726061)) (node (node (lf 864779649611399312) (lf 139648178307096) (lf 864779649611399312) (lf 864779649611399312)) (lf 105016045559963) (lf 121510330671253) (lf 8121131061))) (node (node (node (lf 1679493) (lf 141304291852480) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 15704342614) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866527) (lf 1135028616763703500)) (node (node (lf 6641530511650192507012) (lf 10200743941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912512144) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 16040730831) (lf 69826438324327)) (node (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 66526426882133) (lf 545000433883349048))) (node (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 15704391786) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691421881) (lf 69825364451407)) (node (node (lf 100615582834835) (lf 704517) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 57729796874311) (lf 66527500509225)) (node (node (lf 2214846487) (lf 14227767313) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 14027440272) (lf 1076488969238724782)) (node (node (lf 56628540203047) (lf 12214517814) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 8120901657) (lf 8389615707))))) (node (node (node (node (node (lf 1204357) (lf 8255266907) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 136351656640566) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 16644776088)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 16912449648) (lf 7315365933) (lf 7315365933)) (lf 106115691389089) (lf 140202699612319)) (node (node (lf 819742003801809030) (lf 15436128358) (lf 819742003801809030) (lf 819742003801809030)) (lf 6863008549520194945170) (lf 3837319128084159954952) (lf 16712016041)) (node (node (lf 6375858207) (lf 14630920282) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 5704933443) (lf 62129856913489))) (node (node (node (lf 1220741) (lf 140754468831420) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 12885606464) (lf 57727649128487) (lf 57727649128487)) (lf 35738356244527) (lf 120410684874907)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 1597507) (lf 6913024067)) (node (node (lf 119307280490633) (lf 11275395112) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 2214830105) (lf 102264782405656) (lf 2214830105) (lf 2214830105)) (lf 136901614182553) (lf 4280040988602572242964) (lf 1007715))) (node (node (node (lf 684626317392527492) (lf 140754603065566) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447385737) (lf 17046683720) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 8389369933)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 46734412161093) (lf 61029808365639)) (node (node (lf 102814874558611) (lf 14630838362) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 11476967587) (lf 11274879016) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 990910679573102740) (lf 8121147495))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 126458467762266) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548574) (lf 1826911)) (node (node (lf 30238247673875) (lf 12080685108) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 56630687948871) (lf 130857387475110)) (node (node (lf 10537361557) (lf 11275477032) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 99517413531813) (lf 119858847760436) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 66526426882121) (lf 141303956185305)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 12482838586) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 4501428942933745877018)) (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 141300197744801) (lf 139652943691934)) (node (node (lf 18143619768329) (lf 1089648) (lf 18143619768329) (lf 18143619768329)) (lf 4279914871868140961812) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 5839151123) (lf 508967238280806448))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 3837174995301750325256) (lf 12885819456) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356211743) (lf 990912328639266970)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 6644359235) (lf 13060772241828601151522)) (node (node (lf 7969714099905612644488) (lf 12214919222) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 7315529805) (lf 68726792478765)) (node (node (lf 88521357631641) (lf 10201251864) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405299277976) (lf 119311307530389) (lf 811059))) (node (node (node (lf 630801) (lf 140203706269886) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 128657088397396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117047) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 13758931139) (lf 4353927054535982596134)) (node (node (lf 120407194820755) (lf 15704580202) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530070) (lf 7449747535) (lf 62129856929871)) (node (node (lf 12013887651) (lf 126455112319016) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 3468384250458863616022) (lf 8523800663))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 138553095848026) (lf 102816082649251) (lf 102816082649251)) (lf 1581121) (lf 6376087583)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 126457193447558) (lf 62129454243881)) (node (node (lf 12684894365) (lf 12215001142) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 5436465225) (lf 131407411994799)) (node (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311917) (lf 8120901717) (lf 140754200363224)))) (node (node (node (node (lf 1597603) (lf 563017030879117372) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 126456320278586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 122610379350219)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 141300197695665) (lf 6376071201)) (node (node (lf 3246879172297385738248) (lf 16912523388) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103916265447603) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 14698569923) (lf 1007733))) (node (node (node (lf 1237127) (lf 572024230804963390) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 14227767368) (lf 92919941079177) (lf 92919941079177)) (lf 34638576148527) (lf 6241869901)) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 14161584323) (lf 15906414757)) (node (node (lf 7969822190145161560200) (lf 12886007872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30239992635415) (lf 13758980293) (lf 13429788193594314162220)) (node (node (lf 725166411895472272) (lf 10201464856) (lf 725166411895472272) (lf 725166411895472272)) (lf 4501275802401721630746) (lf 121510599237829) (lf 1720498))) (node (node (node (lf 1679505) (lf 141304224751809) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 1187845) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 1630279) (lf 131407277777095)) (node (node (lf 981871590655615122) (lf 16644104312) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 7449862223) (lf 62129856897071)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 1777753) (lf 7986667575))) (node (node (node (lf 1302663) (lf 3326217) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 292768064666468384) (lf 8523604047)) (node (node (lf 84023517438318590189256710) (lf 1089608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 57729259987013) (lf 66528037642313)) (node (node (lf 14832607389) (lf 12886089792) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 7583965261) (lf 140203773452463)) (node (node (lf 56628540153895) (lf 105565330604086) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187765) (lf 66526426865689) (lf 1153058409375531192)))) (node (node (node (node (lf 172037) (lf 141304224653501) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 121510733373595)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 9445602264933595545760) (lf 51683221176352)) (node (node (lf 119307280507029) (lf 1187975) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995733) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 17046839422) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 51132995510293) (lf 1007735))) (node (node (node (lf 40134926082057) (lf 141304358887647) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 15704342600) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672815) (lf 68725718605853)) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 945866985711370435) (lf 15839297700)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 4353710855362368028694) (lf 15906513101) (lf 139104127639757)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 990910679573217476) (lf 8389566549))) (node (node (node (lf 1417373) (lf 141304157634752) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 917590) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833775) (lf 995415378645057692)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864788446778294416) (lf 47834058006599) (lf 130857454854342)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 13893198023) (lf 61030076833839)) (node (node (lf 11342749859) (lf 105565196386356) (lf 11342749859) (lf 11342749859)) (lf 68723839311931) (lf 48934106603545) (lf 545000433883217976))) (node (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 136355146301546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421873) (lf 69825364451359)) (node (node (lf 100615985504407) (lf 1089622) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 3837319128084159971396) (lf 13282196226605859799080)) (node (node (lf 6375612447) (lf 14228267092) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 14027423888) (lf 1144045712696787118)) (node (node (lf 88859811084653856798556166) (lf 119858981978166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665325) (lf 66526426767385) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p2477597 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12841fe8972991f1d743674c8d86fe1f8a645c091011e01c448f80d9065a04b417d82f50211322631984c10b89321e2c3858915c9321617c82fb00312b2e4048aca990721444124c8181de04620d2c1a5017e0452432c8cf10c92bb6576806e98ff03bc19e4c7d8af21e2263dc2e3067531e6400875d08622ca263bc1a3085e11e263ac39d04b1314e049809106e20d7c629897698e702fc1874b7f81822dfa638c1ab0d4131be1ec847498db1f1c3f04c6b8b0a31a631a85a090f321e40284c6786be2232632c09301220d5c1af849b088625ba631c3d7102931861f2881498bf11242504c5d84ae08344b74c5b8b06316606085a498af0df43ef486388460f32430c86310c1315627185cc98a725bc628c44f0945313e060830e989b1c9c408441b885620e220cc41b00be1062625c5910c5531263fc8814988f0e24622c20d04ad2d9e2088b6698870e241a64c41963e149261fc8471096114c5934c3d8a82135261dcc370e861d1457c8065187310444144c37904a209c2078af8986b0dcc01f811a95f3195c57c4c33889e212a618c40d065530be37e8c2d86f61f8a5e2c5e7178930ae401883698531ef41b88b88984f178c3ef4c2590062fca611c7c718431bc43ed4c1f900a20da60ec7bd1119306e3de87dc98331ba43ee4c178e9220ca60ac6f10fb9304e3e587dc982319a434e4c0f8dfa1f8a606c1f10671302e21c8b9a98130a640324c078bae1f7a602c4311069300e37c87dc98030e7c3f84bff8ea620ea5fec43106712fce3e88bf297f710c45cd4bf98bae1fca5fbc39f0fe92fd61cf87f297e710c441b4bf18cf62fbe215883697db1f2435286eb17d7138c3664be986ee2e7a5d7c7c50fb515362a68bae97cf1bac3f14ba98046007c5d44be585ee0fdc1944be38dee1f8a5f0c36b111b1f2c3ef486f80de21bc4464bdf87ca0ed25eec5790d412f6e334860e97b3108c5cd4b3f8f822cfa5ebc423106d2f561c387f497a7100c4154bd182a60f525e7c6f30fb92f36206882897971f345e4c75310652f1e1678478978b1f243ed4b6b889e2daa5e1c66917652f063398836977f110c5c54bbd841a1b825ddc2fd08b20f3a5dcc2cf04612ede3ba8846976b0af40414bb38c721a725d8c3870fe52ebe2a78832975b0e643f94bab8cce20ca5d4c6430b452e9e3a98834974b0bac19c4ba38cce20da5d0c01f003a046a2d4c7cb172d155e41b85571069168e2d1879b0b512276467889c973f1ef43ef4b9d85fa0ff41e74b9b8ce61f3c41b4b998a4618ba5cbc7b90fbd2e5617e834f172712441e74b918eb220ca5c7c40d0702127a5c6c403079d2e2e17e834e97131f243ef4b87864e1afa5c2c67b106d2e0e011801f16fd2e06269806496ff160c2d34b7d85ea0e1c1a74b7b87be20525bcc5210c612dde3a2806496eb1c145b9c3a30fe12dc61cc87f096df112456e4b6d8cda20da5b5c2f507020d3a5b4c5230c612d9e207806496cb0bd41c1835096c7215c3f94b618af2141a5afc021003e0c425aec39d0fe92d6e31c881496b30c0417f801896af215c18ac38d0fe10c2e185879d06292d56429882496a7215c5a8c38d0fe52d3e38087ee969b1ce44134b4b89ce17342ab86cc9693135c2e64b47881a12925a2c2f5070e0d425a1c853081a209a5a0c7bd0fc12cfe17283e506192cf6171835b06212cee2a08064967305dc33185390a8a1c8259bc4d30b760cbc2058b358812019258fc539163d2cce35e86bb0a861352593c567164d2cc63bb856701052cbe13a8722965b1eec3ed4b2b840e1c143714b298f8a20d2593c2c101052b5e3e08ad6964b14ec1488064964709bc1ea4b2183ee1b3a58fc53b10492c763da83c10c552c6e13283d0963303cc0788b1783f607f4568cad100092c5605c85a49627074c35f4b11815e1eda587c5950f6d2c3605c831096170f3c0cd862a9613054c3154b0781de0cea582c1f706712c0e07785d09603151438d4aff878a1eda57ec6bf0d721c1c0f74afb8b32165c00c4af98caa019257bc40715c12bd6181830500312bce38e8723053a14ec0324af1857a0742577c85110952bb6443886780a2219c43d4aeb8e961b3a574c863017a2186430800495cf148c3904ae5800a014443088cd10f12b8e428884695c31d0439f806495bf1484342862895bb0bdc1fb83ce95b71bac3ed4ad98fa210e441a4ad787da204a56ac7d30d992b4e28e84be95a301bc43288cf110d2b3e443806e959b0d943ee4acb85d61eca564c4b50e352b1e3e587db0fbe1bac3f2c365145d1f8e3f287950fc52b1610386e295871bac3e387dc958308343714abf89a2170a55ec7bb0fbd2ae60ee832c956f03642e14ab5957228ac51789f70dd62ad454d836906d61f6c1ab89c513521eec55b8a2495732ae45028a7506ca1f8c55dc6f114812ae655a835706ca0dec1be83711402276c4e089a50dd61f6c3dd89fb156f07ac06c832c956b1f8c3758ab38dee28f2558c1eb0d792abe4f486eb13d92a7e54f8a9c954b0dc44fb4a9f953e2a940f58aad93ee2aae1bd89c095532934553c6eb14a12a9654f836906ca07ac4e24aa38bc617e451c4aa193f2179c4fe4a9f86ae0ca454eca9b13ee0dc44ed4a9b86be0d944ef4a97952e2a662f785e314912a5e5298a958bb22982549c155000e0192548c027014e059c0aa807100c9) (ReplayFast.packedGroup 6 0x36363a48753108e267a642c8db123e32126aac7011baa348464e805300ae37346aa899b0cca1f042c8896b0f6e36cc17b85231b7e18c26aacd21193a01cc02a88db123e015c32887390d721aec26a8d8d002e165c5738d5504ed37366ea87011a42260c3198dcd1336194439c897f1bbf1ae42c185d919cd36363708ddf1b1937366ea8701132634844c18c9d00e601c402980570c66203c33285910f6e25ec6f5899f0ed6211c42786df19ae21546e684629bd719cc67d4ddd8ce633f26eac7011baa37743f74de98bca338a6f3c2fd0f6d37764c78dd51bba266c4c987270ff6260c3198ddb19ae21544b989771bcb0f7c40b4de38ce6332a6f0c7bf1021377e0e28afa9bbb260c3f788511bb7267c6ec89929bab1c0402b80551baa1d1c02986650b6e1ae26eac983131e264c6ea8851133e3766339874d10021f3c4194dd59a4219444bf87010fe237543e1896b073e18126ebcafb0f6d375669086510e021fc44c985d71baa209c3928605074a0e9c4bd897712ce1bec64a4dd593063484328897f0b0618cc4118ce70d71374e1c9896e9ba306ac23a4dcf900a2b626e6cdb916b212e43184dcb90aa1fca6e4c7f91a49371e5ac87b69b1b1edc38d871d0a46073c6c64dc583d61afa6e1c801106937060f5824e9b7f01c40298dbd816605526ddc7391a9d340e3e38d0296b3236c48f8b589b7301c402982fd060205526dbc76b108d36d63e387da9b67236c48f8c850f6d36c61d0849a9b5f17e43f14dad8bf21f6a661c3070f6d324604980910846324466184a29923024c0488c909b5706ac167847a99eb1d2467a4cfb8bc233ea6d4c66d1855369e10386e09b4b1bc44bd4da38e021b826d0c5ff0fc5367e1c3832b0b661eda6cec7531651366e2c586690bc617326ccc7b71b2f072435f4d21930e18cc4bd89830bc234826cac5e11b27138c6c8c57909fd363e17b87b69b1b2bd413b4d8b8dee17cc5964d898f8a361e4018d7e9b0b07ac4b587bd0fb5360e17d87b69b031f146bfc66d106535f60f58d7b8e061af26bcc42b10692d1e049809107322d1a6bbc013002e166a6bac7030d7133ce19d8b190671314e1ab8c5319e625aa444c88900dd35ce27185d29ae31bdc3ed4d6f884620f26b6c7ed094534863348d209ad7162c2e84d6985ea1eda6b3c75d1065359621c88369ac735843f14c5d86fe31744b34d618dee264a6afc853186535763eb8d478b1619a42e84cd780ae014c331899b19ae11244bb8c9d0c66247c02b805311b619942c887b715ea0bdc1e3896b0c620fb43e085231a8d356e1eb881a9a9300540a98cae99af327402b80531a92335c42888551336264c42789770cc619946ad898f0e4e164431987b705ee355c4b54d5b8b22266c64e8633123e236c6aa83cd15ea0bdc6a7896b1ab31c946abc3ed0f82206a6aac91f11b61c543db8d4f15e9354e3dc8d4d8ff631326a5ca9f0fb9335e6a48d4b079e353466b87b69a9b18743db4d4b932e0bdc4b587bd05fa25bc1af83050606327442789931a9201cc038805500a6352c6a9815707a2353413c4d5385ee25ac3de82fd12de0d7c3e5865112fe35462f787de9a9f1ed42918ae7079618c26a5c2f712d61ef417e896f06be264c02b80530cca198c6a58d4d8ed62b0c4c54d4b8606247c46d8af50f6a01d4039805700aa1df43a3827907a2187c26886d78d721b5c25f4d49993a01d4039891f00ae015402988db104235243da8af506060bdc1e0884f0cc618c429184b50efa1d1c35f86b90e0607ba6a4c82100ae014c3328d390cc5351e4c78d438ff6205264ecd431326199c3198c9c9a8b162c5814c9d993a1a626a1c9830bc225ea6a0c7fd102934fe3fe88109a7b21540498091089e0e342514c618ffe318269dcd33171134e62c887b69a6f0d942d44b7b8ffe2dea69ac7db1a67179c4bd4d318ffe0f9440c4d2f80ea01c43474d2d807e08b2695c7810e3534a617b83ce9a4f036409b4d2587da348e3e088149a4333ec4c94c51812602444298c509a3f0bfc3db4d1d8e96346e35286cc9a33108c19c4d178af217e434c4d1585ca0f641864d1385c60c32688c1f70455343e069832e9a1b07ac3844d0b8bf21f7a62bc5fd18ad34261d580d90759341e2f78b2c999720046654d058e021e02681c7bb0bde2b6a680c5f119c533fe060831099fb17b467dc5790d3133e617187b299ef0b3c2394cf58e9a1c6c4c74cf3812602441ab8365168e25da678c05700a61992677c97b19db1f4c62a4ceb80aa236c0e481ee99d331544bd4ce789821682672cce112f5338e0d5869c99c31f4c2c18c5499bf04d44b14cdd8bb632ea581c7d71605336e167822e99b317742c187c90ba133562ef8cd499af01c402980b502ad33563e18c5a99a70b3c3c54cd18b061682667c093011e33361c88c4499971d344194cc98b320552663c6510c5133161e0815499870e344b74cc187220d4265fc643102132f61ce87f09977160c2d24c5d8126023c1ab836b18b932e62c187b2996f084c3734cb584261b8a659c1ab17b932c631a85a4995f149c3184b6d88562db2656c42b173532ae293862e99531d743664ca78ce620ca652c5830c861692651c1ab0229328601f85070af2264a64fc789193b15e44bd4c9b85d60cea64cc38705ea0ca264bc74b18f932561678c938af21e4a648c4230872)) (q (ReplayFast.packedGroup 6 0x110c4fd844914ae1f44211885714a229543a98db58ff220d25b9c4b30dc5221e51b8b731da6221c51b8e6d1d39221e51b8b731da6215c52a885514ae36d44fd87d1110e3a7a770c1e904b13b7e38a86ba9da73b4c5294e6d9cda2dca76ec67b10653b6e0f88e8a9db30e8c7374ed78dda28da76ac7170c5d3b4e37b8a509cc30d5c1af8e609d9f17f45f44ecd83d21aea761c305079d3a7e6e98a48910f2dcc4438a511d3e3b32754c2330dc13a9e0b2849e910f3a9c528487b8ff23b1c3b0806f110e233c43d8ec30e5e1cb40284ea78e922dcc75484931d9e295c3a98a4d0dd224fc47d86e10dbe3a441198ea709661af2754cb730f063aa41eb83f707fa278c52a87c11d9e3a6c52b4ed18e761c6c29b86b89d531d247678a570ea629345b98ecd16e61ba449f897f11f60e8c24d86e10dbe3a4410587f51d4e13ac7544ecf96e62154766ca530dee28da765c195079d3af613683cc910b22140374eb3852209e25b9cdb513f62dcc52987cb146e3af47594d1b89c6346a759cb7314a6398c7594ec98a0a141c25484ca9d8f1924762c3f510293b0e409881107ea0fcc32380509d830ab415583388883110475fc679106d3af61d08395135a278c2ff8be89d7702fc1fa830e917b071c1e6488180a222f44404eb98cf63ade2c585cc9d6b1ed41e74eb39b6a27ec3e58dad146d3ac63fd8eaf8e4e204a756c63914953aa604181b30c0939ce26084fe96e71c1c5b98db513f629243eb885510ae295c52a8dd310aa295c5248a3714a236d44fd87d7074624fc47d87490ea61d345268a4f0e0a1b7c37084d703e2082c1038e7313c63a2c4d68ead1d513a2e17187d701de3a2a756c85514ae19cc2f0897f11f60fec57983bf0f6e16042e64ea994a215e449f897f11f63aa47534eab833e1a82754c4eb0972020c38d81b30e4a126c16287929d4f2bd400c83cf1d4b02d43db4e7387ee0bdc19587b7097639ca751c66d19953a8638387f49d3f1d244248a570ea63a765ba8a4c9d371fe4409486590ca001274cc6391a9922d646588b49d2f09cc1e64e9581720c3a749c3fd104d3a460e681cb07993a3e13c83cc9ce72bd473980189d1b0b8c745c35d06793a263fe8e878c722042742c1d306193a0e07789ac9d03332c5274e7f87ae204a73ec7490dbd39ee3ea81fb0d521b3a73cc53b0e8d39de13a83cc9ceb0bdc1e64e73814e0f3a738c35f0fb939a60c48165036d30862f38c209ccb39943664e57952e1f6a6daca4905fa0e245df8db514a625fc49f834d041239a452b820d149a395c737c7070fe1395e3e683891cad39b63768a509cd708f42514e6990aa39a26dac7d9152e36d2734c849109615a40cc80829ccf162c5254e658f5a174a6dac3891cc60bf41a6820d154f29345538db49cc71ef4730c9e31cbf07ac5f24e5d81c60d4a72dc3d5079a05a45794e598e721c7272bc85710aa294452a8a570ff2374c5cd87530846293472ac20d0699394e17584390769394656c88351c9f10ac4fb4e4d9c9a1f443eb8a649c9b27f43e78a0a9c971f243e589fc9c9329ec3e78a5a9c8f084c1aa4e458b2219444148c4b08cf18a414e8169163e0192232c46700fa1192721c683106d39060778e3f8bd2174a71ec457164d38ee15d82789c73196c32c80649c6f1244241834c9c6b018403184169c67066c2344e318af21d2c3768e2f8e4e1e22716c5d919a138ae196832902e6037a714c44d01fe0d3a713c7d51c4b1a943d94e2394320f7c5164b339666388601586bc9c3f1a943674e1d884a0ce270dc1df0d7538661758e178faa2c12281c03f0a052ed601c8bb49c2b009c01585c29c270b9417189f49c23255c0414e0f802a383600b8cc29c17162c3d94e098c5618b425e852695971f5c5654885919a2212703c4b50a4d38162718e038cd22d1a700c0b9022d37fe013802b0b8937f62ee8b2c9bf7213c4238df98892217a6fbc97f1b1b1f246834d5580de03d444588c71135314e172830c98a3214c1ab8c5318a225ba674c0e30ba5339622c8354968f1f4c2e6410f9326260c690810f0ca225fc2ec8d5513161f4c64e863319ca21446c68ce912ee2d1c69e896b12de1f0c62d8963074a25ec3f884e30dda1c1c4b38df383ee1b4a674cd21021e35544c589830ca225fc2c185d90fa633a4690810f130619c42378c9d1aaa262c4c98ce510a23634328897f1be625ec428884b0b0617643e9891d010a015402988d70af2138c37684ff0ba61b4c26180e303e22c6439c896f104e11645a284169beb1e5c4194df39326262c3e9807300ea263c3be874b15c6267c4008ca699cb3484087865112fe260c2ec8d551316267c3398ce4821f043c4c94df185c62c1a6e9c7f9194d37363fc88109b3f1c94678c2cf0f25043e4cd8c9d1aaa262c0878d8d0ea6267c66b89730ffe01cc42a80710e92213c231897700a6015420e8cf10c6634944b582f51b3d043e6aa898b130625ec27186331b9a043c4c586ed12f5043e3e9891d0122023c04288d70da61b343d686a712f617842bc8cfb021e174c338896301c62c646e981349bdf138c4bd4dcd933633c44c18d5513161f4c64e86330b6e25ec27186ed1b9a1ea43cd87ad1bde36343664def8fce37b64088dd58e4a1ae26e6cd55131633c44bd86ed1306138c2bc860112c6175c3e98633021f14142e9810f0d45) (q (ReplayFast.packedGroup 6 0x1c8c65282769ebf1ffc3fd8a189ebb392c3ed4f5b8aca158425f4f5980ee01ec3454f578332041a7aac9a71e7e26927a9c55b01293d463fe87fb14d1323e35287cd191d3d3e31c8a689e9b3d0c7278f3f0f9a28027a5c42b087227da727c8371e7e393a7a4cf3f140a3d1e6658a029e8b06540aa4f43941a2fcc4fa4e21805238827a0c00b1df63c8279fc7d11ac93cf62fd8f3b8af23ce601f85049e6f15a43c08f3580fa1a3a799c029004e0cb2346c2f90f6d1a26346807f0d113cc603d80770d1d3cbe3ff87f914413cb62c987b69e5706640814f298f521742784cf0f1e113c9e0cc81088093023c0244f25809204da791cf2313820d8c4d04f2386f20d844d24f218b22134429185c50e363294317873b15213c7e0038009060d3c7600982b704ee01540064f1b936203bc4ff4f13802e073c292872292a73c444a98f1310213c6678b86630b7d3c5e2e181750b7d3c5617d8b0e9df732743278efa9e27204c1f2863913cd3c463fe87ff14293c3e2f185fd135d3c362f189329e1718e44554f0994c217944dc4f0793ca178c4f74f05860e00dc01c83529e0700a401383309e0300ec01c86e69dff072c1a64efd8d7e257e0e3895e9df7185c3298ca500c93be62f086f509c61f4c2e685d50f5a038c36881f103ee0d4c502495392a634fc50a4ef7884a0d842394ef593f20bfc18088cc9de716442688e5f8a4612fa652c71b05221c8a610c7d512b52e760d5837908f5257e14681ee92b70bac21283611609255e56484d30a4a1c6a4a9c6391429253e1b081f7045e010c4a5c5e51605251e3e38c2092871764652493f8bb6338249dc7b91c8d00664878018926723fc499492f91f624ba495c8f31255249e47589269247245c491491f9226247a468c91b11a1233e48588ce919b23dc46648cb91ce232a463c8df118d22fe48388be9163238c45848ad91de22b2455c903115524de2218b9c8107236c04148a991b622a201ac025006923561578e5e809300940244047804a011a021c087008501060438040808b021c0224043805a010a020c02d0081011601680448107235404140118022020a007c00f0105003600680828033254c00c493392860062497c93f003124ae49b8018924f24bc00c492392b6006248fc957003123464af8018919f253c00c48cd92760062465c92b0031231e4918018917f252c00c48b1924e0062456c933003122ae4a380189153247c00c407980f2006203bc077003100ee01d8018807300e400c4035806a006203dc07b003100de01b801880a322c402840059162001243bc8b110ed01be463806e90db231c436486b918e21aa434c8cb10d1226646588989123232c4484875919621d244ac8cf1159223e467888e911723344554883919a22a243fc8cd11292036468880c8d5f22fc357406f911601ba028c88300a121f643e805090db21fc028400590da0012435c86b000921a6434800495771bac55d4cf38faa33ca778c7d50da52cde0158b369ccb1f4c7324ca58f7e32925a5c7d316952c660178b18962f00c458b4d498b32352261fc03b187d3aee3e08eba88831f442204eef8f823b1a776c7d71c81374e3e78dd2834b0dbc0d2441b900a106a775c80518152fb63a58bec972b11645ca4e478f8a1f7271ec03b1c7938a617f8e4698c30e2c7144c298f8231825c6c2f7171930761af8c1c9663178c61441d980762cc207bc02f01ed06b604481ac818f007c06340218042076207cc02f01f103d601780f483ff00c40ff420180620802274c03309d1132601184c88997008c2654043803a010a020c01d008115ee046857a808b007402240c5803e0312774c7f915ad3b9e42b8e929dcb0e645f24e5f81263b92667c3951cbd30f60158c3c8afb1c146674095812a15f2276c03b09d913be01d84ee89e300ec2784049806a01222bfc0950afd037601380dc81bf009c06f40e1804e038216cc09305b10b7604982dc85bf024c16f41bb812206ea0dec0910379011e01a8046836f02440db4b2780762c9a081c0370205041e01b8106820b00dc082421b8072086a10bc039042d042601b810889ab00ac26a42db81260b6a0dcc0910371087601c821c843300e410c41ef805207ba734c0911cd1381e29b8e069dcb0a2c16d4ee385fa3952769c73b0d753a7e0d5836f08e939f60bb86651cc7018c2104c158a4218a257dc5210e41221e2118834819329440648887088627ec2248a570fa224fc4bf8445088e020c7318a55182a108c49f897f11f620d46e18803149e292c3b68afa982b24fc4bf88fb0e921d345278afb1496200c60a4afb8a421c6c3918b2f15c20f2457d86570c5d398e443844914ae1fe460a4e618a421c6a60ac4231cd903260648a53155230541ab83a1135a375e2fe87e2982b03245298e63110e112452b844313f6398474f40c99db2221c24480c914a6398c224844313f629445298a570fa228dc54b8d7095eb14843b6871a8193221c22189fb0892295c3e8842310ae29543fc8835110e24fc4bf8445088e020c2248a57182a1c14528885709121fd4247848311f61d243a68e7d0dc2293c2af84eb040e1c8c768860515ea00646eb83c904da019432e80c902f139b65cd8a48982b221c244844313f6112452b87d1149a39b45298e631cc2305451b4e9f8fa22aa43ee4e9d8a4215aa736ca4d110e) (ReplayFast.packedGroup 6 0x1d454885c50e72381a603c651104a16446ff83b1106e10ac6038c3b0e72263c6658992980f19444148825053a1644518841702e6301c2e0503388222d9c58f85430c5e40cc2e24fc58ca216446ff896708ce199c7e25035861e1f7c05c85d70b813f2e05f9035151e3f2c81fc67314c53f2e4198fcb0e022a1c3a98a78a06b40d44cf903b14ad40d681a903f208319cc524446790522094233862aa07f23ec4bf8c3b17de28927dccfab0caa195c7dc503d95c2209a81ad035207719444148825053a16446ff8e450e721d0c032903982d205cc31785c5206f158470350358ca220a4412829d0762014c4c1841719222e6a819c0a71e8940c63a68dcea05f19143208866a05b0dd46a8502b86ea1f74814c6fd146d409e18087b6a04b1d4c6e74c8783aa075c64350238c6a161462c50218e021af280fc701145540762bc85fb0d3131662f88c58a03717e44f0501997de271280bcf910fb940562bc874d0f11404e4c4894915d940460d5811889eb2e7477b89bd0726282a279c4f509e61a62807c3750fb9342e6858a3aa01b06b435141f583ea07cc568500b8c6e15ce2b98698a0131af435c829b03dd401e2fc8a40a00b19b45e45003859e2e72620c739188238e4412500183ee323a7ffca0b184228d27e3ca23071a27e27aaca7d0af228fa620c745104e0a6414786bf0e3a1c842688563188102fe7d68f43017e3f1c52a8a6f13e2298c4eb8a8f0bb220dc79f842b141228cc7aa8f8f15153d567aa83149f9720dc79f842b14120c545194fc79f8e2a5c7e58a8d13b23e3c4f94fcb9f8e2a5c7a18fad1ffe3fdc7e58fad1e863f1c54b8fff1fee40046658a851f1e274a800c9d11f1e29fa7ffcfff0dd21f6c5364fff8dd220cc3a48fff200218d4802874d200540163ed8a84a00728fc67e8a7ca003293c6658a509fff1ce438d8ffd904a209c58f8fee9f8f3d0c7e38a6514ae29c44f985d90b0631545328a570b0618d42ec87f11ffa316c4de4ffd86ae0e9451a83d90b423fec6294fc79e863f1c5248a590c6a3fae52f8fd599fa28e27e3cf431f5a3f1c7e48ff71e863fac7ea4ffb89823fe60e986bc9fd73fdc7a18fad1fd6359c79f8a03062a32b45164ff78e72209441386b90a823fbe0bb865e9fd73d0c7d68feb1fdd21ae435889a9feb085c7f9c017038a2cca7f7c8371e7e10ac500831514553f1e7e48fc69fb3160c2e64fc98bb2178451b4fc78e023d545358bc914cd3d562c58f550b9a138c5e48a409eab1c045268fd714ea240e31a8cfc817f3d0c7d68fc7017e298c54785351f1a0c546568a328a6b1c045438bc914f102fe7a18fad120627645328a7113e602fc2f08a46817f162c1728c551eaa28d41b683d9133a257448c87ef0c0226f452381ab007e3f2454187b3023230d462986ab0d5a03a405f81d303ae218435e86bb10f2130439286370a1615cc29a4fc98e723fbc35c4f55862a282c2c58fa1160626f262ac70114f6315452349039e863eb448189e713ca3d542f089e09eab162c7e48f55062a3cfc4ed4f558e0227a467689e092073d0c7d689031fb2175c2f28fad195a3d527eec2cf06da11ca7ebc7011479240e7a18fad12063f624c3c35b1609240e7d68fdd120632b45144903930e240c7eb4fe988720cea7eeccad1fd23fac7ee4ff18ace13b27f5c58b0b9a135c60b8fe69fbb3f743528ccb14e93fa67f48fea9fdf16dc4124fe98b1620cc3a487531fd23fb65a48fe69fd729f45178993121e3eea7f4c907131628ac7dd8a729fcf1c0436f4fc79f8e27c4613ca8b14c6309c4eb4fc79f8e27cc4df89ef1e0e27b47f2c6f9175d3f1e7e38fdb951a27646138a649f8f3d0c7d68fc71fb3260c47f883708563f627e3cf431f5a3f1c7a18fda9fc7164c26884be9fb73eb441b842b1fb6309e1ba8c269fb728c47ed8ccb15093f8616387909fbf10f421d8aec9fbb0b947054fdb9226265c7dd8a7e9fb3289c7dd8a5d1996297a7ebcfbb1fab29a46658a6a9f1b3cfc5044f559fa63eb41d88f8d1f423d527e9c7f3071a0e4c4d44fd18c023f3e1c987f29f973f2c4f54fcd81c60d3a7e5cccb13d93f2665689de827f04fc5724fc792ce238c7e2c837085627147dd89d11996274a7e1cb9b151d3f06432889701e93e863008fa09f7f0dcc6294fbd811a02243504fbb9f56196c32c8fb995c22d9c4134fb7945230844ff4fb5930e0044006800f11553ece2648005800a22da7d8ca570f9e29227d7c3930fe13eb6402880b14e13eae412882908222b827d4c43b1aa93e9e44c88889f4b18143f94fa385fe08627d0c3a50fe53e7e0d68f9d90da22927cdc9e70cd227927ccca4b0cd229227cbc8a103593e561eb8c529f273e4c1bd8371137d3e4e4e2837513bd3e467c8836906ea276a7c8c9bf06be27027c7c3750fbd3e367278f8b900a200c50a4f89900a393a7a1cf431f0f19b43398a589e8729943348a709c9f393c7a14f8584ce1c7a7c1c63914d93e0621283df08e53dfe13a8e5a834f24444aa8995150a26e434e8699034e06847bec5770ae22bb27bdc0db08160caa7bcc0ef0ba93d567aa89bc9eef3ddc4e0837f13493dde1b5836913413dd62fc89c69ee71f6c3e287cb14153dc60ca81569edf18e45384f6d831e06da7b5c4d30d7d3da615d82bf03a13d9e10886e69ecb281c50e8f3f15193d8e04085611ec3)))) (q (q (ReplayFast.packedGroup 6 0x18047cf88a31355426e189909b018d228e33988dd12c210ac21d843d07ca30a477788130c8e427443388a2a13b1ccc4db508991160dcc8448a48a13702642c785d08a9b219c2a68acea11319cc215897d11f21abc21d843d07ca30a477788130c8e426c4338acf211220ca84dc73314a1424e05f83b11e5e41f44458375212e424a84cc75d14ed425e53090958bc2290a849c0bf07623cbc83e888b210b0ec4797837520a210ac21d843d05ca0f946148eef0c8e0dcc1ba899512aa244452188a3111e219c842908b83ae0c4a451c8a3159e06b42b786a0911710ac21c84d91116175c845897516a225b2845c4d91116175c17283e5061e02e484585fb146e16442e090918c6630a2445c88b211f2604846c6731f79222e215843908461824845887b005e00b40188935125a04641c6819f09461fc416286e9045d21ee1f282e51d76414c6298b5f087610f4614864701360edc5af8ebb0c8e21e444286771116075443d8262a11718248454f9f8c0226ba2a6c677192215343238f9f0d41422e1f28c5303aa0b94187905316be10ec21e8c291dde204c323809b10f221b44458893018e02743d983b70e1f1c3c13150898eb22942357c935127a3e8449044d9887610f417283e518523bbc319864721062d7c6299053061e0754440886d0172224c26c85d70d2242242fe80c7000602743d980010d5d422652990878b221702357c93b0de61abc43dc87b1065136684182e516be414c436889307ca0c3c05c8867087610f45cb8a5312aa164456786770b8a1304521856f210a02ec01f8ae509b21402842c0c7013a02642e88a60a10726545cb90818bf225e2572cc5320a60754572409f8b1e027c2e8507f89a216fa04dc2e520a60c3c436809b113e0502153c83505ca0f9415383b28b0f07542c345898b1202f42d2507d817e41d63218c28992319dc6484535910a14d456742238bde2e5a05fc0bf044641d44f950338ca2209441485912066119a83ac9f120ea20146038836a0f727b43a989e8a0f327ac3a689eca0ef1d246e7504f9052413c4135075900a25ac473842b13be3ee44f689eb0e9a41ce4198c078ce6279229ac879098a2192111cc07044614d454750718856418a2c3c5870b122192837c5f117d13ea60e582769f1b10f47d4453593ae3e341ba8a8b06b628241b68a33100a0c5453186730a693e364028f8d146610ac835cb9b14c53e366a88a8b100a298c3398535062a3e32833c8051735415607185d08447301c05f8223100a202454183b11236267c7dc859d169a1ce471a882515f20a3c14c8ae71063135435f422390622764111836d20aa28d2832ca3520c70f6474f42238446276482a8a3507b233dc544505b8b062992111c2231a2b17645324c55946a1094505422385ca088c4de80c120aa28d41ec830e844727648168a8d14ca160c4ce895d1232415451a8425084e10a450583930fe21ba45238d1503aa075c62a8701151219c453d857911122b3c271902f04461a9c43480bd1975088e28282230da141564cf891b18753f2e17f830111a120c64188fcb20aa275482d8f92a0bb19cc824505b92ce238c61d50559f9620c41ba836d1462414482a8832a0af41245305055932e244c82c8c37150a2b843a68a7ea0a319cc5304fcb90623f2c6a88913132e30ea262c587098a16827e5c8311f9619cc82840f785ca0c3c05e8955132a0cec7608fa701ed41462ce8a970fbe29827e5c837085635445184c918a9a1a62418cfcb10620d5c1ad836d06e6414482a8c911f96415c1ad9063104e20942078af911d6419c18a505790664156339898320b941464fb8fd30fe2289c2eb8a230ce6160c2e684e3203d20c67e5905b1062414482a867320ae260c47f905915c2419282ad0551923324441b5055a0aa3e544145055a0d620dc2118f3f0c66208c82a85d90b06316482f849f20db067c34e5055906e108c79f9054a0a3416c1d8906d1f9620c48358c5307ae0f648288828a0d73e54413483183a620c48318827104a103c0878af900561b04833c701121e1d4c4834831a0ce19cc8358830a0db014c02a810f082e20a2835c73920cb297c3a68a5c9063074c41890650d7541a63a98a2a906320c4339882707ae33dc52f506785ca0ec47278837085641943f883931352419c39c8a2d199628ba833c82707ae313a832d01f0ea628ba831d06318761ce44c9874d131d418e39c890b0e9a243a830ca2d0e9a28ba82ac2e518a60c441eb80c11052415482fc3a5071a269282dc8330ce620d482d8c9120bb23fc61d5055893a0a5c82a505b906a10ac51350598cae30e282bc827104a103c087905591fe2be2829c3e103ae314a828c8f3209f1d1457c4fcb9f96413633989caa0972b8480cc26b0e393f2e419901911c6259c4e9874d1f9541262c185d0a08f03bc4d04fcb9f722742613c2e507c6030c1874c07817e301c4028809151e295c54186510e722092603c0bf1f96301c6135045831e1282821c011001a00e244ec03f045d225644e889504c60edc04d8140a0731cf435f4e45807e141a603c3b1180e246c4cf8a570b221944414882508ce0a7461d87392072105a603cc071c8a294a7e2c5770f11391681589c8980f16443288dff1f8a301c1ba836d132e30ec5184c078ca220a4412829d0b2237fc1d88c070cce3914625862900ae) (ReplayFast.packedGroup 6 0x178c7ba42a781ee0a9c45148978d2230a2153c0f70446225c07b82a70cda342c26cc8051dde167440284d920550a9e2ce8805106e1364153500d8d7e3e764af87209f2f257c35d4f658c8a030c65d4a958b32409a0bec69d0d3205f40d685771f3915d62bc8cfb02c21a820d3c0e3067506062ba87290f1103de07b859d100a0ec40c088330e923e5c4ea8a8b1222244c4aa89951eca2a14665875314fe29dc0d3900d14da29842c5907d212a223e402883710661d6405f888f05ca2a541f081d7213541f631d813b0c1d2a5621e843b00de22942158a94a01b1644328902d0f6e0c0417f90071e01069e1d888051eca20cc542875314ee332c53f891313aa1d24806902d14da0dcc639905302163c24402883712aa26544198a850eb202fc488843b10ce18dc0d3502d8b2219443db862906020bfc2918f00a01b1a242c887b706020bfc7a08f009f2f3e5c4e989cb0bc61f6c37b89c6a00f3d8c291868f1fd306543174f9786ea300c7cb4fd3835a01bc4524f97a00e3e3a5f4c2150dcd24961ba8c02915f083c1a6478782ce029c06e4181830241422c3c1670b89060607b81810bf229142fc85d70cda4134333837514760b941d885910ca237fc2df85c1189618a405c8167014e055425a8537061e01fc03883d70a4e2b8441541819f1e413207bc0f70b0e06044ea89c90bde19144e98be9100a20cc4b28837087610f4492875900de22942f7842b035a2cb43c386a083030604457900c9f1b1ce441548af86e6201441b843b087a20cc837891112aa26545428759115d06060c08fe8952b06b47be86a0830320144198837087610f479f82e5205a24444aa899503022a143ac8acf205e0f840eb8a610b060c4c05e8f8c8b0f19cc2c389ca915f2b3c829902e913f135c28245878d22227a1f1c3d9076903de40283b11f2e03dc79f8f65138240b44fd40f781ee27544e485ef115d03de07b900d06e619dc33c82e50be20304756906f122225545038dcf150a1d6c2c38ace81ef225c07b808d011226542f786a281ef19cc33b8679205a24444aa8a0708720d6c6e780f707b20f8c1f08a850eb622147be88a1035a2a543514f979f2e3f4c83e900d06e6201441b843b20de414c2f8810b034d3f4e7e9907d93aa41bc4e450578e721afa7e9cfd3201b3b3c5294c7385ca0f8c6394fd386e619dc33c880505ca17c40608ead1fa620d4837891112aa2a143ad858920a6309c18881d50a693f4e06083730cee0b94837891112aa02fc2c3cc590b0e0c42112c2250da53e5e7cb89d51fa627227c6cf8d0ba13f4e4e38d8b13a53e5e7cb8fd31fd3294c1ba8a510df2391a7e9c1811f7a2014419883706663e3c4aa8a850eb216247c690569f2f2a5c44f4ead811a0224351489f9f1e41420c0c5ef152902fe21e843b159d01b603680bf07623cbc4f98181180e3cfc41b883313b610ac44f89de97f30bac7f4455588561c3a0c0c06d13de02fc1d88f2f13e626fc0c0837f17f106064b4892911ca06043238649180e3cfc41b8833087a10ec78389e50aaa219c1f388130e6627b2457cf910fbd06064b4892911ca20544088b7b07ce0fa46038837087a10ec7838180913f0c54380907a8e1f0f7c6e8454d92d60034008800f1195060664888850a9a2284297900c80db02fc03681811ede30a21dbc5e314c9060603680bf0e1e0edc1b9835b00da02fc0c0889f013627fc7e889b0913f0edc1ba80bf00da1c4243dc6431d591c467c18c28876f01b405f83b70e1f026c4e6456f9e8620da1dbc06d076202fc79783b7013626144a289011fa514062fc8a3a876f0604153809b076d12c67de8c910d3a22140af8f96876f10e44a2898513fe3f4443d89b0854f026c53683b112a61c941f28c5303a624ec152c6e90d75060683a8a4b013718e4614406da0fa0a9c4ec8a5700da0d6c1ba837314162a347e889bc80db41f41538a570b22276430480bf0302295c3578a8d07ca0b9418780b907623cbc777899d12ba246461488130c66191c2e08a650c0226f405d8ae50b1a414c44088af18a6075417283b50766026c036870f0f65060683e82a7017e295c4ec85910d5e2a3430483e507623cbc6148eef1026191c0c042638ade137c2804187830e19c456741818c6626744ae891905ca314c829830f03aa220405c88af0b8217145328601098226f452380bb15ca163426d8263076e060404d4263854a098c387871109611abe614863307ca295c1729034854f41f405f83b11e5e1abc153889e9cdb003c458489fa09a20da153c3b11e5e39b4153835706ea0dcc44f8836a107003c48f489f8ce641447cf87f2854f182441b80018ce623f44c080008283038c08c4001985219e41f290530c8e3bbc17282a710da000444f8141076940ae84188370ce623f46148691054e1f7c4aa4fd39dde20dc153c6770cf230a4323905310ce0a9c5674897a056294a357c3b1017e3cbc21e843b0d5e272c777892512ca3f4c44b8ace8ae7191c2b9489791c225941f28c291026191c44b4fd38ce620cc3ac89d29eeb41341f28c291026191c4198eef209a249447089651396155444bc8670e66274a2aac897159e1554050c5d50b9a028407a4bf98bfa2e5a451cf75172d222e17f83011e091abe83e83b1017e3cbc4458357212642245fc843906e61abc7a58fa113491abe21586af1fa6)) (q (ReplayFast.packedGroup 6 0xf64172830f017213d44ec8857146a0db41ec8c5303aa0b9418780b920a621fc544892d14ae309c05e817e8d2b138c27f417f93b20b3c4ce895d123211ec239817f0d2a109c53286710a6924b64ec8263125a19447a1491790ea21f243fc9d910ae28d454482cf06da0f64172830f017221fc27ac5d709e921fe42b8a35122e295c54489d9059e21fc67e8a4690ff27641b683d918a60754172830f017a22546139053133a257448c864110f23bdc23d81a3148e21fc53244f593b2267c5ce847b09ea26f40cf8f24922f215c51a83d905ca27641b6830f01722a241678b9d08f613d44de819f0c02245a496c2cf0b8218045ce89bc91f31a640bf86a2914b15dc2988788914300047ed489b89b600b243fc87f10c2136c05045758982409c52341ad83a62c3207bc5910ca21702000c1ad0002228c00080f7100a2e6c4e540f7800203dc0d6904d0856271421c89c1071a30a421c89c1084620141d886330c7227342c889d311c620cc665874913a21edc18082ff1e423c12000c1ad000215d483a9041183d22561b98c4e8aeb15d4339888b98521a463218a488aeb201477783e51852204c323864311f225f449e8a510e662e447ef4001835a203c036800110b5098e2c88f42805b16342e6400181ee06b401680011e8502fe1ad830e800319b44028263017e13642ba835b000115d682f8c290ce63e7c4a089810cee19e440286470c9220d41f288050eb61d4c56787f510261ccc2ba886689b319cc52f40bf8ce63e7c2c88941185219cc32489810cee225405f42638cda20141b9800118520dcc33986770c8e1a4434a8ba11302250480580be805b06b4016826301362512131c263100a20cc3ac8837035a00b440283b118523bbc4a986470c721ccc48089851fbd098e0d6802d013629aa016c0f700da06b4131802c80df02347be402d900a3cfc82f806f006600b449089510c021fd43748939128215e42f0850480df201479f905f106e10ec21e883309b21d643a9806f1115225631986470b8223f405c83e110cd222e7cf87f507ca30a477788130c8e1ccc47e8701202501be4028f3f20be136441b8ccb10661d643a98749087610f444585d70c021f9c4b089b300de226c36f84d70141222e44589790bc23ef2445c7f5087610f421183b100de226c44585e11fad222e05084d70fea222c3808a0091171fd42c88e150e0229cc779888b0f6d15d6380890489b3297c40289b70c021fd441b842309b22902131c60901ee06b4131894101ee06b43048263100a20cc52f8759199620dc4c08574911f1c043fa4263900a20cc79f883704c628144b6892d19961d642ba42638bca0e341318033005e1752131c805106e20cc2f2874904c6332c3ac87530aea0234043898912f23f9c37d889e8aeb0dcc59f81d520a60f94172830f087610f44028eef112a02fa131c373100a0b9441b88330bca1d2421183e5121a2644520803f0aea3be459f830f14ea074c0ea80bb1fce1af426b84c10b9a098c2c68d0a8aeb201441b842309b33be43808a74835b03dc03681ad13ae413426c44e9826604d40b681b889b3215c2ab89c4835b03dc03684d909d229540d68a33207e155e2158c1e835b40fc543846f122a26644ac8805106e20cc21e843b0eb201bc4528a450bda40ac0d68a6289d3215c2ab8574895f12bc2744575911e15d43398fe9144d15d64028837106610f421d842b0eb228944ba8935144622142f688a1144e06b62bc86a10aea06b2447c805145e10ac5cd8a5e8aaf223c1b9880505ca2db441b88350aae19e43ad905318e62d7c8318a2512ea24d451185f1110a21e47be86fb152140b618082ff12552db62158a2511e225d449a8a230be215e437d902b0cee2db2815c6fb0af217c440288330eb22db605f900b1523131c722488fa0e228ba26cc4d9152229bc5b68a870cda24544cc89590b3a2014531858b111e29125b6ca870cda24544cc8959100a20dc4198759017e29145b6900b86e631cc829886696db17ec8054a9180da03dc42b8b6d15223fa62158fdd87b23f72548c06d01ee215c5b68a910b3a201451488f112ea24d43368a271446162c447c5e120fa223a5b6c80514d62db45174a9180da2a4407b41a183422bb2548c8571522201441b866d20e228a2548c857100a10ac5148975126a28bc33688330eb202fc51185fb0cda25d4478837318e6414c805886689b313645488fe8a04f15e4722500789ae12fa7f4c80520d53dd601f85790df61412548c4d9100a20d407b880507621d247ba85910ca237fc41b8b9b0cce3e7c3148c4b0b8216fc29b84b50f0e035c0668a9102aa015403f80772096381a7bac06d01ee215c40290631736289a26cc0f709b201b248bc049026d0f8617283e1211513662158439100a0ec426c8673144e215c53144d98b2220cc3a484d90c9e043c3298651122e28240328a8719962a043db8ca506020bfc291892289b320cc3a485911bfe13645198e4f145e332c3a98a2d145640b43db830105fe401c4954711832a1a3a26cc7490b22215c5438a0919962a043db830105fe3c8449142a79fd218a207bc0f7054e1c441538a61212a0a9c07b89d509b2201482888370b3a421226cc4d90e2341d452944d993aa13643884d0b90ca02fa451d07513910a9e15380f706ea41341bb835f100a20dc21d843d1396) (q (ReplayFast.packedGroup 6 0x19a448d88ab10a22b8c42590db05822a4c22e83c72166020a549cae310a2212c16087b511b6016c02c805d1e3e11840418a932167158c3184f1f90a2212c78f8ae305821ed423190b300fe064c413877d0e2618c278fc449089e3c7c85990caa1b341b447f87b500b2002c004805d000e203c3328e150c0223dc86c88c6a1cb215449550e383561a8a870c44910aa212a56ac4e315a9437e3a48dd2a1bb33ec00c50db8f6a002c02e86670ce6246c423884b0ed61dd43bb85270106064c31850d98bae00ac0058009000e00a435e87010e0e1ba445f88b1003242de2718f3aa0db1ed40058009000e37fc47d90b71246190c83682f505fa232c61488eea1af190c40a50d58f7e434e3218b7aa1a30fb440d506d800e002400590b7124641b447987b51bfe23ec3df86430056002c004800700522dec45682f711960fb4867d0cd103541b63da8dff11f6001c004800b216e248c3df8643005600a4836885512361fe440890cd8e4a1afa836c7b51bfe23ec0038009001642dc491906d07ae433447386430f7e0bdc47787ff102943363da8dff11f6001c004800b216e248c83683d711d623fc184830707820ee4867891b1096433433383a5218a231a867c7bf0c863122866c8eb0f6a37fc47d88ff004e0094005805d000e212c42486671e4e15a486288df025a06cc041868b0ee632aa836c8eb11fe009c012800b0012001c86588cb060e41b448d8449109621243338f270ad2431446f83a5025a12740d982b50105432e1cc8f02a0db23fc33988eb0012001c1848307218a237c1d2906d0212062c223849ea18b176485dc583160541b633986430bb2009c01283a520da04b285bd0c5216e215c85a8828a16f42dc48d88ff0f6a37fc47d85d9218a23ac2c1867311e62c0c46f80590016002400390c71156432485d87b51e4e04240c8862aa1931ed40dc8189215618aa863c80317f5431647f90b712360bf44778805218a32b447950c590ae0c5485b891b0f6a37fc47d88ff0ce617642c188f72187002c00480070e0233b445f50c18eda3d8285fc5610c5d42de3da8dff00b601644288829216e0bd417e84171abe0e342278b51109215a430290bf01fe048404182b5094542fe013802506a604b415f81b3010542de428882911fe1ed46ff88fb0bb2160c02c800b0012001c47590b5216e42cc1dc884b1e4e42ac85d90bd9606231a85dc027004a42e6097812d0fda3882859d0b500b2002c00480071e3e0c5c85490b3118d42de4288829216a1ed40058009000e199c3348ae3109622ac1dc82c10c56064c23150b58012001c20683fd060d42ce4758f1f1e06103447988ef084a0b840058009000e24cc858c363215f1f5c58350ad831a212a854c851004e009400390a91e4e04b4855c18f037142a6571884b0582118c0cb818d0259429e3398f88a14b1ee41bf8b88a1471d2c56a50a18e7a1cec032509f83ee1a9c19e80f110d142761cf909b81b20caa84ac7d30ba5421e3e99086a127138c776508b89ca139c5685089882610540324b3b904e209420984151675302641388250d7605dc604508789c6421637a86d0a0fb10142038e3900ca150c412506b829618ba21dc5830bbe10ea82fc5e50ce23de2829c3cf051e0f52826cd2907a60ae4759504b83d61aea815c4590799402e0f5873d0e760ca4196817300c93f7e1c3834c9fb71f0c1f2830e9f2f0e5c5f24f7d86760aa419e44db8b1a136c2e94f25841a0e4412a4f2181760ba41874b818b82170c0bb8b80966b3dec59a4aeb8d4a2baa783c6b30d6a151a77cc00f002200da764c0270056171a685c0e3209119f633e883298e716143074c53814a0372613c75316d9301e1ba86fd12752fbe1b78c4e974312e42af84ec814317a40504b779066332c3a98a7296db0234045879096bf1d0c5bb4b0d999629fa572c739005200ac35f4a91806600bc2e94929900a2fbc51748af86ea0db4518443b8182169a0bfc5e10143138c36687ad0b9901b6036817f13e620144b4892911ca27b405086790cee10ec45789538eb620d221dc6770cf220144b4892911ca10ec457c885087b0f9c1f488790c8e1cc440843e98c920fa440a43e185fe22ba050c17f13e620140508836834315e42fd901d0ae61a8432481a0814305fc4f98805106605fc4f989bf07c227b44f089e50bc210ec21e892912d21d6444488990ea627a43a4843912a6228405049538ea627a43a485790df624f601f892d8a0a228626b8fe687cf0f9c44bc733102501b60bf89f300da27c41f08857180e21fe2ab89de8d5f0de40d5847883e71aa40f986ce8aeb3e5c38e44f59f261f721f0c17f13de27b4783817f137e1be43ed42298f0e17120bfc00102fe276427a8a8d0aea41d452b8a89148e08a42f08a6484530dcc4de8601148e30a42ce86fb0af20f944ce891905ca191c32486af01720f84189887d045222d476445758aea41d452b45759142225c45089d904c613d454683e505ca0c3c05c8a8910fe18044de8c2905ca0f9418780b9148e1bec31985750b8922861f282e5061e02e445089d909ea2a341f282e5061e291c4ce895d123224b43008a65137a3aec05d8c290c8e226c572492d817221fa450c5d710ff30a4357c633210e3dba27acc2906ea088c52b8f6f0b221aba0bfc00100da2a3c45089d910ae28d454482cf06da) (ReplayFast.packedGroup 6 0x12c44978ec90bae180447f88c701de19cc86d8dff0b02174286dc8ff0ce6436a764c0590056009c02e85c31d92164433144b1a25612c289dc1f71d1512c60048007001612c446388eb0106246c49990c38ce64312258c009000e002c01490c3221e244c77288cb0f82020c48d87f911d61f4423788d30216190c47f85830ce611045cd843f0962169289bc7c11025443e8618a93004e00a488788e707ee0cba899c2170dcd167e2cf84fe9e171d84442489787e6225a23fc00b0012001c23f8f0aa26300ac013912f8ca244962c885c4a21f23ac1af87bd0106246c87c8e46a0471f0c81150c391d6020c48d88ef100a10e45cd88fe98db1fc42c186732185236e0138025000e0e9409b813303660422245cb4f120d121e325881088ff002c00480070c86443c2c8892e810723ac549802700160024003802908fe31b424389230916108c421844908a2114c04188db11ce3f6e196847d065d236e003800b00121a1445588ff0b161f5c2b288ef0ffe1f0489b88db1ec6233a46dc2eb0f660ce435281f10dce241a2d5cc291195122e00380090016121c491847f11d6122c48f87cb22621ee4892448b90aa2122243c47f10a6212463680071e4e23ac243913112260024005913311960d7446f8fdb10a644bc4718b7506ae00940148451043a122c127448791d611fc63688ff000e3c9c42986670016002489d891f11b61604424845108a6020c342859b1e1a42f40138025227a20a42d58133090e04ba89ec027004a120423e812ca2770024003800b2266232c17188ff10a6016402e88490846114422980830d0a42bc46f8fa11fb6197c240882898db11fc63688eaa26f0d7c1ad89131db2238a636cc6d108d44ae2ec88fe98db0024003800b18da232c42988551246247c3e087cb2262449288ac0f30ba131b6549802700520cb4197913708fa213223fc8eb08fe31b489588e7001600240039115123e3c343e5800b0012001c8989133172e248a89bca93004e00a41968491065d44ae475800b0012001c23f8c6d222a247c3e5835f0f7a449687c87dca23f1a1c314511588a6002c004800710aa212c3338199031e23fc7ed894b118d3f6e0138025074a04b270ac0c11fb531b62c088db95261eda23fc8eb08fe020415d84510ee61ddc46d800b000e002445f801911d6242c352911f123e44c437585810f36002c0048007222a24bc6368e14a23f002c004800710aa3b6445881f711ee421c47f48db9216002c0038009117e447c4259137224a002c0038009117e1f5446d8e252256248c89988cb0f8624bc81d868aa2731ee43ee51379526002c00480070ff620244919137115944560058009000e160c49945c98faa0da4601447f91d6016c00480830ad2158c3ba8771043a09e488a800b0012001c00c88bf2272242c3a4805b00ba447c892847f0e8e44cc2e488caa273002c00480070dda23322e4c00b000e002445f86a510961f543a4800b0012001c211913911c63b6448f91310f7a0cec36687e10b9224ca89cc7d503ee44bc19c5137889244d61fe83cca2672a4c0138029081a0cba898ca9306ae0d7c896512f95260d5c1ad912d9e66239a23fc7d50d4a00ac012800b0012001c01486c10dd244ac4918827109611fc23e824f164222c2895c7d50d4a2a4c01380290ff644ac4898e250f82239c1cc832ca2571f543dc87b2a24b002c004800705d6449422488aca23f1f5448586a500160024003885310aa2104491891f224a1ee43fd87b2a22b242c0058009000e00643cd8581222a214c491911f1a99445602c8007222944a6224884aa24f1d1c35f5115909644542248154a24b2a4c0058009000e0bac17188ad11ce0fdc1e6511f8016002400386330c523c2a88ac5810016002400386311156162c4994c6d8bae31b2549d1151525442e15a82d89723108c333884e9527002c00480071526247c5c8892705ea232c3de90f9223e1f6a5c8c00b0012001c549891f0f962e44885512390a630fa888c7bb1975432e3a4883aa16b0efc13b4f0390a6209a5c8c3331722002c00480071526247c1ab90cb06be24ac47390b51e052e460058009000e2a4c48f8923222222b417b82fd119623ac3e5835f22151a063408b90a2231ffc866800b0012001c549891f0f72444440851218cd233ea88fc009000e002c549911d923e446e3e48932a23308242258352a217002c00480071526247c3da802b004e00a488585d70d7a170c37488fb0f761f72866c02b0052433288bc92708560bf445650cb801600240038a93123e0dc41b290caa22b002c00480071526247c3da802b004e175c2f785c3125d444e139871ca2231ed4887c00b0012001c31986431bfe24ba088c19f01c6009c01285d7022204bc46f510d900a35e2885c00b0012001c549891f221343e43f151078cca18a2882c19b032a0f42856d0ab215a06e2881c7bb111b0d9444651018c66205287fc2cf0d5d43f602d8025005243ee12a825905620b6a87cc6e91c4143de3928788a1eb07dc3ea86cea1e70e9c3f950f1859e43be3a9878aa1db0fb418750eb859e3bda874c4e30d4a428a873c5df1605436609b813320db062c0dc4a9391fe001c004800b21b2248c8368a9321b718cc0058009000e006467d88f6a197249c17a88e6a167162c6764f1f89da1b9a549c7b50016002400386670ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x4252483c8550fe123fe3218cd091ef215c3f848f38f9e4172475c6431b91070e3828f2481072e6c499405d8c52016e2b4871a80571dc4342884e80530acc16d402787ca204a00dc3710fb9002e2ee8b8880130e2c0814007921e002c00380090106244c47588bf004e2b94485802b00521d2c02d86c10e4a006c3f8885711e643f40e1401b805200ac02d86c10e4a009c572890b0016001c0048083122623ac45f874b00360e441c688b100ba23ca02dc0090106244c47588f70016001c374802715ca242c02d88be91f70b3c3c8405b8d4a016a477c2bd043123ae01580292041070e458805d859e1bbc3c5405b91fe138c8514059824206da013c009000e002c0418913004e232c00d8a9300b600ac02e802912461f0402c891b0032388486686e90e0e1c0445888bf0f9a1d4c0368cd3115a24ac1c68443069a086404082bf056e1afc3a387b70e460f54313852480b301640418913005600a40e186be91cf0afc10c402780362a4c0138029070e0cb20e1ce210e02239c00d8a9300b6017400387470f6e070c1a6835507261fa4795884a8387002c004805d0432020415f82b7109e070c39148e780360e44737870710aa43f202cc0070012002c49190cd00362a4c02d8059004e00a4227845911e61074477832f0ffe2b5c46541c38c421492041c8f7001600240038083116243e40e18dae891707c41aa42a98ffe204a0e1ca9306ae0dd48964083801600240038083117e070c3e388cb0f7a0aa487c87da8553002c00480071e190a8e1b88ac30031070e00d8a93004e00a41c1832c82230aa408841c1838607041864111854611ca041c02b005235ea00dc00b0012001c00d891f0222175c24591088037122c00d88e7010623cc5498027001600240038029065a0cbc1ce839f07ae22c44638dab003111fe2c190928223243c08888eb0f96244c003800b0012006c4738a93004e00a4196839d11620e7c463832f07ae020c80188f28223001c004800b0036239c475811105d622b447d89230f3a1eac549802700520cbc23f8c6291f72a4c013802911bf100c19741118036239c04188f311d62a4c015802700160024003802902221094456832f07ae100c4918ec908fe23ec3df90ce82230444245c01b11ce2a4c1ab8f32844f1efc31e8d408223006c473808311e62a4c013800b0012001c014811112260cb4197839f07ae3744463411191d60cec19c801b11ce020c4798a93004e00a419783d708ea11cc08882270fc500962c2863d0b49006e00d88eb010623cc245891b0862454200dc08300b2241c013801b11be009447582e311fe1f5c47983590916246c218833b01c63c8409649078bae23fc04188f311d61f5c1ac800b0012001c8a18c0d11fe122c48d8673010623cc47584310fae006c46f82e306b2002c0048007074e1fb4458833903ee241c86586e0981b23fc245891b010623cc47584310fae0b8c1ac8c0ca15b0b3c854c5790f21122e0418309000e002c004848b115a42a485680270036237c01290b92152001c47f83090106016c02c81091e4e065c86d9149109542b6549805b00b206e40c68189229642b28a8c8eb11fe1f5c00d88df05c6020c479835900b2009c012833b01c63c84097514f87d6075c186428387d60c341418472a15323ac47f87d700160024003891f0bc6020c47987bd229d3c860cf81b9031a0624790448b91d623fc3eb801b11be020c479835900160024003848b125e42a42eb8601228542a6003800b0012122c49788ff2152247c3de85e322a142a600d88df010601640138025000e3b2442890ad025e313e0848f27032e212a245c00b0012001c24590751245122e0058009000e006c46f90a9189e1f0c47f85d922a2244c1d388b1010623cc47588511842122a8a8c08311e623ac47f87d7229f0d643ef50a98036237c47f808311e62cc448983b100b200ac0058009000e00a483a892321521fb435e4f21810623cc47583591526002c004800708ea31bc1eb8f20a29b200c3368bf2a2970f3c8a4c8510841451e13983d4a28b201c3d94917922e01028a1cb9f123d45063218d24a27f0adc38e41a785c60d640d3513d858211aa898c27308b60f52895c27907a5238e3eb82e306b210bc079833a844f0b140f8802500521ba4113825311c531be1ac842518dd443e3a68dc2a1b723ac3eb82e3010623cc1ac8a930016002400380e30212064419d8197084a3c861e788ac989f009c012800711b704cc09b818b0211236638287f491a71ff4692401b91d60b8c04188f306b2002c004800711b6248c26f801b125d137e1f687c1189d006e475808311e6436c217842d000e002400588db12460fb43e083591d92175c47f88f701de1f5c17188d911a6006c790830d067a136c0e08865030e2b3c26f8f78a1b7020c47980070012002c46d892307da06ac4758dff86b211d246dc0070016002446d893298db0aec1ea48db91d6002c00480070fae179407788db125e44c46a388aa91b723ac07785e5010623cc0d5835901820452258c7f30fde1c1c1d44083800e002400584b11246443c4898083123623ac63688db118e23fc2f28dfe98db0024003800b1266175c42b8dff11be0e9430088fb18da23da6ffc6730fa2002c004800701de430c49791311ad622aa258c009000e002c887891311d6020c48d87d1101e) (ReplayFast.packedGroup 6 0x46c43e486730ba21e6c4bd8cef13161f240498091011e01c469a87df0dfa0d5c62e91af12ce095c4b18015041a042409a4d3599de262c3e48091011e34d43f187bd06ae31744b58d2712c546c68d887c90ce617428d9c6330ce6345a8d8c7c90dd21e6c69a4cdf86ae0dfc66f51af81260244047807300e201d41ab8c5d12c604d409b80a50212036445482130a9a095c1ba8966a35b0d5c09a8c5d12c533be69986731b4a1f243ed879b19dd46ae06c85c0a353081c12951a78e76133c38d8567097d469622191a502ce2b728d2c381065539d62018e74a34727d45109001143123be1a888ef069d46863e68dc2a33f05d461e919d802a037a8cdc2750e41464e196832902e6464a8ccc2f70652465e1ff840100c9465617c832d06521aec35e81730a86464e14e8064a3232acc53a518f90de2322578c71305362bc472d518d86060c14493518b8e0a2d728c4c2c108da01fc3bf518787aa05a47b851858bd233b28c1c5990b2e249a8c0c54502ee01928bfc2f7213545f62028826a2f72b8420a8828a2f3082c370517788a6212a8bac85322e71ddc2288848a2e321545ba516f92de003c0068011124d42fe2c890bf189545b62ec9164a2d702c4795516992c6003c008800d118d459e1718359067145960d486450d39458e3da834d06a2065c081516182e603728afc9e119da27928aec74b13d5456e70c87d706720cec0fb80ef136545464df89e913b6277c61089dc9c33296c70c8a12a1fb0cb40558e2aa19f138c4c150a1859a2bb2016c4a900592cee039807100ea16042c885cd0cd23ed2003c007167541f6003907c966b001c59a5089800e422277cc0071df12d7e0038b5ea09f001c850503d800e40f27ddc0071f75402e003900a9813001c6044b81800e2e02233c00708cd410e003904e9f73001c7dc4c37800e30da819c00720853eae00390329eff001c7d54c41800e31027acc0071efd01e600380789df7001c77d4077800e01da01bc007006d3c160038f0480f7001c03d4039800e00e201dc00700753c060038f009c73001c71c4e5b800e396a715c0071c5530ee0038c3a96cf001c5b34af9800e2be2592c00716492bf60038afc80cb001c0324af3800e2bca570c00715c12bde0038af69e1b1ed43178c9d0c6122ae0bb816b07a1218e0038f0d219e1ed401c803b00f622a439c8b5f0e86149c49988cd10c617042df8f5901ae1ac431488c70dc622ac2f288bf1c0b162c7024863800e3c343da8863123e233449990cf0e72233c00c88a916be1d1401c803b00f200d487e85c50d621b8c8a5c8bf22371bb487450fd8b76036c0b9882910ae1fac3f382db04ae40227acc00700f6433c39c87430a4e22a45af8f0d0f6a17040b3862f1eb1218e43180189dbb200c76e4f0d919a006432888ab0c6644844994863a2a63c3443150cf9266433c46650dd8bca1a72867d0cf0ca222ac334863321b9433e00c88251056452c495911b1156454442888d1219e43f4401866d107145464158825229624ac00c891f22a2175c8a98862a2b314dc29250b5851e42d28abc29505b5454e003803900761ba43759156a2a31ed48a885c0a237001c03b882b2236209400c8f3110a220fc48f8f011e1a22fc3758862a2a30f5c17080b9063e232c3de8371061d3cc60038f30a297001c206848309220ff4782511b8f6a18ac58e911782d2055287ec431222d375e13f829e90c71f8c88d87db0f721ef449188cb01060bd44958365124d020e0038039006e375c8a980072296214c468801900ee01e44938083115a11b4431915122aa43f446890770e3945561468276a19f001c8675151800e452c4298857123e249c4688083115a103403b807908da218c4158dd70f8a00641989151000e00e401d9155125e341c68186e922af1b8c45f5155800e22a471c85bd20714546468801921fb40c446748639bae452c42988d110ae247c20690fd0652001c6eb914b10a6234442b891f081a01e445490fd05360cac0f58b5f05b205b424d40839bae452c42988d110ae247c00c840d05ee2f9419580070f8a01dc4548863105605d48aa84230106001c3e288a90f2e200c4558af90ca2079c49788b10bde45428aac00705ee2e341e68157051a2be2431c2f70e72218c3a688ce9baf452c42b891f00320d5c1ca83971162231c37c8dd6a297001c2068079229645541ca82d9052e209a8aac0072296103403c88a9179a209c14b854505b201940ba81eb0661454e17a8350a2a30da43ef514b800e1034454914b16be209a8a5c00700321034454805f228612941cc83950702247c45889270f961be45e68e392293341c4975143881a05c4414513f82da1282896c171036d444e0b58156a2130d7c6094dc1872a370287ec2f7115a0bd449384390f8a1ce4467910f003143e63b586e6a1b70d5c3f150cf8e921d4c78088bea19b3c343ed50b989122e32431c00700f2233c75988631b85428e34184351075417633986988aa7174c2a985d0a0430e242218ee29e67113c792c38906a53c8607781149d931dbc8894e218ed621225f8c80b17e10b2e1658b9c9c0706440814dd18cf6332a6d5c0e306a935ee3198d248917122c3674d41857e2122606c219057e44fa5c2c859093d2b962c5867b0ba12a4e32184df0f62316248dc4591091244e4018b84921f162c701490b89c6)) (q (ReplayFast.packedGroup 6 0x335e17087bf018233fc189835d07ca25bc17e897298eb014c63a80e10122023c03883a724552cee03a807300e21ed43fc87fb0ffa1ffc4cf898f1f6a25cc29182fd1e1a18a44b783cb0cce1c8c4c1883f218a39bc1d38962895313442e240e799ae265c08791ff01ce260c254898b0fa625ec2718b3b0b8a13442e091a912c601d4039807118ea15343838093011e1edc6e3896f06ba48dc454821d060a094c4b9923983a62cfa91bc093011e48d60ef81cd04a52cee4bd91a912c617ec59d51ff99ae265c07391a918ea014c06e859523fd46a63838f3c98eb1c1c049808f18e936961af85a89a5f0364677c39b0659337e06c860699af260c2f184a913161f1c3dc8da48953039c407807300e201d4381897b1a5e46a491a801509a2164c6be854d0f822d744cb8983062232743db8cef0b86181c66f83070952335c4234cef8e06014c06e85b919be33ba188c99700ea01cc0388d7d0a9a1c0c35e81d30b7e171430380b919be25bc171835f062148d6697897b01ce1c0c407807300e2015403a805709da1b7c3b5898f0e8e1fec825854d0952265c8b88ad712ed12a66b084a8a40f17e45f151a98e06024c04781df235136e638180750b2a22a4562c4ed158934be0738075133e34bc90385930b2a36e445484ed1656265a697c99f0ff2039c039807100ea1edc91a854d1a5e009c4b94d2f933e1edc03a807300e2039c91a854d246e134400a8d2f07820f1c03a807300e215343e080e7012602440298ee91b9a25dc319849b0b8a0e8406e4d2f933e1edc03a807300e2039c91a854d0f82373431986391f6a34bc3155237a46e25cc8ebc30523ad48de3fc8026a46b3214918c4d11af931d60f58c74804f1f04013521d83d6449e1ca832896bb01d40878b5d0b8a134445484ed16552d760298b5d0c0216ec6be80dc96bb1c0c029888f16ba0e9c06e4f3d8c020e9c3fa4db98ff21ee440840e792ce039c4bd86fb1325327e339898281cf039c4cb880f00aa015c64f8f3d246248743db8b5905fe36e417a84d11e1a07bc2919126a4631ee49038810a43b1ee4039807100ea487279ec07300e201d43fe87ff1f6a25cc6f7c5911bcd327e07389970f72259c4b787cb06d21f72254c749193e264a116c1cd042d039e4b3807301ce260c116898b0e0212a426b86e31bde16b479e8217244307343db4f3d8e021b7c3a4897b1e7a374c4cf4f3d9a7a264c64a89769bdf259c116898b0e0212a426b86df0e92260c407805500ae1ae43a38dd30ed6267a254c99312ce25ec9188f3d12c5039e4b380e7111e262c116c99312f648c44b185fb007e15e46f7850481cf259c918896312f601cc038807506ae48843808993131632544bb8399071a15344b787d503ee0b8c2bc85fb007e08bc116833d1c8a141416381d509521384073522192f6259c4c98579244248d442a87eea46b01d40398071073215343e0838d12de264c4cf87d100da25cc91a84910912327c3a48753131634cc3705235969e262c4c192338ea6374a918c9930c0225ec2bc8cf112ee48bc1d2899f0fea1c044c587530f1148be42a8fa0a1a343444bb522d8122023c038922b821204b2914c5e31a8d489e13a871ca44b1f244c14d358126024402a80531a6a1292911c205069948866788976a40f01cc03880750c8618e4903897ea43f1124424521d9d0e3ed290cc0132431486e4298bcca4330714715521781de4856171833ca42712e42765211807e336a075c37d1b41039e48e808511ae03ac0738ad08ed3463c3b4520f88da126a906cfa1175a0372905c01501b94826685812c850f0a14143847a95270dbc54952078b223ed2902c2f51fbd23ce2ec88f2a4071edc900c5990b2e22a28ffc0a90f6d47f63e88b069b8f16b42688dc6a3f71ee43ed51f78f8247da8fcc72719a547de1f682e3061d47d68e68992a3e7138c73251f18f021c725c4c37d1711060e41b81830ba147be049808f00e601c403a87db172e1ba437886fd06ae262c4b38c4704b225bc0f5835f0a9947b63df83f10c9b193440a464b8f7e192c26385a0a1431fe441b42c9859242827d1c34f1f460d4a5c5c459171547ae3df8cd0a3d31ae435f82450e11479e05c812ca3cb1c043f851e388d647860e583d4a3bf2d1423551dd8b2e1eda8edc3891ca92c262cc8b08a3b316642cb80df115207941974bb9807e0de45dc4dbf8c561edc17b8dbea3af0c0c45451d58ffe0f7c40951d381be0cba8e8c74d2219473e2918628a39b1f146b851cb84ee1c8a8e4c70315810c5e19183170d7a2ccc8e3c4b70f6d471625e85250b3222a28e1c32d014a38aa8e0c355047e0d3a690c6511a4146fe0a983d29b4b36943ed51bd8bce33b26f0c7271bc146ee31e8810a3731efc65f51b78cce33826f7cdef130546c6218883aa35f1bb463e51ad8c8637326b1c1530c5d34ee3218d4c98bf024c0488c5e9a6b128c224841e9a673a4410b4b1181622c42677ccef0122023c03891b499df01cc038807506ae0e6c2a687bd1a7531766998c5c99bf024c047820d071e095a62eccef131631740718d350dd21c0c4b387e30122023c66f4d3598ba038c4bd8cef1316358c048808f235931764bd8cef13161f240498091011e01c48d88d3512fe1eec596800b0dfa0d5c62e896712c6095c09b8135041a46ba8dac137026a46be05281089a6b) (q (ReplayFast.packedGroup 6 0x44c02b831109aa23cc62887010d76024c2ca87b7021e02444b1c8571049024e3808da511510246049809100e601c402a8053190a2d640e481ef11520e8c182841f241d0c464798c510226024c048807300aa01d400b84b50622258c62f88571326266c0428727131e2b24390878104ee42d438082f7078a1aec0f783a309350c4608984b311e6314403980750e4a25cc4c9898f0efe15e47f3831098bf471c0894963802e23cc628811300e6015403a896315921e0438087f10d760e645ba81ee92c731444c98579022613444bf85ed096623cc260807300ea1dfc7f3898b0dda433c27f48f398a2044c4b18015002e12dc25a87b710aa34f4087805500ae317c63a89730e8e486c479830698eb043c5aa87211336263c04287271325317e039805504ee42d462f496398a2215476c89671a7a25bc087811300e6014c02b84d518ea258c3da822d19d635843588b551a6a1fb42e080a92419358603a86bb130613b44b986e3131e262c0fb86a5210d258e089805709aa314442a89630fde32862d687b692c73144089805709aa215476c8967245e258c2fd84c10dd2328263ac85507322eb464287f10b761ad41964c51932e17e4628899b0f7231d2698c59112ad31466988c51132d34c64cb899f0f8a34c44b58de30f721eec4cd897f1a4235844c94de3933e378c4c94ebb8cda37de31c86989bc7265c6e3c5f9239935862068f8d1ac134c64cb85f90f7a34c44cd8c5123ea267a6b0c98f1bc6260a628c5f91ac231443f14d31932e1ef42fc8c75a44a47ba5aec72d15d9044e08989828afb1ef42a6431193161bb44c982258e961e22089c11300aa015c112898b0d7225cc4c78747062215f46ed88511a621fbc60086048afb044c112898b0d7a0c446d2805500ae1ae44b9874700ea40242be896f1b8e135c276801509762d744bf8c750b063bb44b14dc780e601d43718fe7046a1dfc6dfc8511cdd369603a8017038a13b43714d3180aa015c35c89730e8e043c42888290d7a335c2df85c50c021edc054832122c10c460898993044a262c4cb86f718ba015402b86b912e61d1c69089970d7a01cc038807519ae17143db83210392153480487bd0621335e03a85950b2613b445481c50dc531766fb8996844b044c35c89731326446c4c741138dd2260c2f08113132e043c380898b0fa6138c1128c5d0d7e079466b85cd0b02160c4bf85c519ff0c843db4cd780e601c403a86670cd23ed49008dbe98bb31744c942258226265c374898313261c044c582250d7e31764b990e9131d0896380898b0dd2264c38389670d66257c2f084e30af214143e990e9131e1c743a482250f21044e4c185e10dd201cc03880750fb21f24089870312ce264c66b86b319fe263c6d2899f18ba180c30391b31a62079406c85c50b2a164c4544da580e6015403a80570ed61c7438d895f038e09dc17b91c50f6d361625e852499ff259c4c187c90bc201cc038807519fe34c6645854c99ff260c3e485e1193a1c9c67f899a993b021464e899a99ff1f8c596835706f60dfc1b4897f12ee258c4b7840d05ea426a66bc6e902261c0c4b389931306015402b86bf0e4a25cc4c7874719ae25ac64ec5790f1233c4073874912ee267c90d8853193a211a66bc7c90bc2322e3de8f8e82271ba44c5899319ae044a4b9c7250e7225ca089c5791306138c3e485e10fc6340c3ed850506ae25fc3cd87bd12d6322c84a811312c5335e3ec870913061f242f086e91b09321e17e8459069931961b487e298b70bd471591c3002623ba4b9c0851335247600a815491e7214c1fe8c5e8b471efc8d640e78df64052047c7f917f50216479808f010a039c4bf87bf0c86014c039807100ea2044744881b0f3e3ed41eb85a30446265c1cf91d90f6d23ce047808501ce25fc3df864300e601c403a83571d12206c7da83d70b470ca40f29202811f039c4bf87bf0c8601cc03880750a9a023c86885a306ae039c4bf87bf0c86203c6e6899f10aa34d22d1c07500e601c42a6899706e225dc073897f0f7e190c614881b12e60f5c632408f811e1e7c07391b912fd023e073897f011e17644c1408f923a25cc2d1899700ea01cc038854d010a039c4bf87bf0c86260c62d8cbb1c5a258c05c84c1190e1edc4c1807500e601c42a6897f0f7e203c048808f00aa014c900859919ae33fc09680e311e6267c69e845908423a441a64cd78122023c03883a5072625dc4b7810907da0b8c097830d0fda3fe2643c9830122023c039807100ea3ed46a380e3025a04bc1d387ed20122cee6bb87b6923b01d403980710a9a039c4bf87bf0c8634c22d1c0e712fe1efc321881101ce25fc3cf8222810b039c4bf807300e201d404289970bde168c2a6891d12e60bf46d2896e923b01d403980710b46235c2a645a381ce25fc3df86430b45235e3ff8026810b039c4bf87bf0c8601cc0388075010a0c1417d89731a621532042c0e712fe1efc32180850b470bdc4b987ff10210d261ef90ea810b2cec4b380e712fe01cc03880750a9a0d244b18373018217c417087bf0c86247404288d718b2168c66b8ebb190e131c4bd434980ea01cc038854d01ce25fc3df8643101e434402980e1012602440478055074a04b467f834905fa107c24d4cff80a603849164b3b81ce25fc3df864300ae014c40786650e0e48dc4548b3b1021) (ReplayFast.packedGroup 6 0x1ee460952838faa34728cbc053232d4a06029909b065a2cd493fc29924fb05dc20e527b853a0a6c19852798846213a93bc05315c21c7293ac0530b2e019457c85170c5149ce0298407080a0ef40328af90a3618b2736c053002239b26edc05306a21b8c6ed86e0a4e30df43f1526f9a9a29ca936c16b20552b6e3e38adaa4d728045038d03140949a622d83cd0576213a765c19b1d95499e37186df24cb0afc10b526383a608aa930c5e119d9497e3e6883aa4bb193c317525ba4ae16642cb89230ff2234292cc7a90ce62c0a92bd257151e1ff453852578ff2200c5375255950e1fe454452538e421c6c15d8276a4a335dc346524f80a6003c006801111594936212836519e5492e2ec8ce114754926023824ea48f0ae413b524580a6195432b9089207945ee029917b1049490e02988571f7149061d18ea0a47f19cc5e4508583ee421291ec55f0972149291dc0170a3e09e291bc1df1ed148b61828303119548ae00a8102a44b1ddc427502b832240aa907c19b032618aa906c14b07a5480e1b589da959b1c948ea48a79106229a3e5c7cb15994806230845f0a9947fe1f782cd08e516a654d85a8a3eb114c228854ca3df065c05b51d98e4a37328ebc6331b9903ee07d8076a38b1a1c2a651b3840e09528d6c29907992bc602985230a36052c0a9806515e201e28d3cb7b13bd468631e8dcca2bb0e341a651558ff220ca8a7c7d70b99446629184eca22335344f550d193ba0bac4ed50cf8a72149a85ace8913cd429e2ec86690d3142961ac836d138142560cb8462a11718c4314816b02a9417e02f8664a067235c506502b815a0552809c363084a1c3a7fcc053001a3be27e9c9ed22ba27a27d4cd1d15013e3e13783cc9f1319d40184f7982d615043324f6384120d32651c0c106de328a7a4c17308413cfe1c883d503960862794c1991b713c3622f8e509ca71dc44234e518ee6212270ac2c10ef9380e40487b2998b0d646624df180a6003c008800d1245378e15982569bb7065c5934db9857e255e02989569b6721ec408443d8ffe10f26d5c21f1b5535862378d6080030c2400041f58f9a07d2549c7c31525317e1ae8cc48ef71f3462f477980a6059c03246618ef202043bd465d8cba0184330417d9f7a05f26d5c82f00d936963fd8de082ff1f4c0bf4d678066422a6b0c7cf214d0006417800083eb20046b34031806207d269ec8051e91144628891a69a6b0b9470a40a18fa6028221dc7c3087534c60448fd29a431f5c7944d13920a404a67ac3b11f1133ae4028e5099af1f144194bfd8fa22ff2662c7d71be1137e1b784de912f1f0444b4ca98f7a442264fc36d229d0fa63ff83e8993b1f5c82f43e78ffe0f9a642c5eb214931663e18c58912b1f0c44a4c838ad23d8a63ac7d71ef1317e3528ca898bb1d748d04bb58bba4442489c7cf122500963df802496b31f3c572400b8f76002a2c4c7c30b11267e4028f3e933720147294997871244624c9c2fd2055263e15b8fa89317073c85a4983838e45524bfc053001e003400888be92f7014c007800d002224aa4bbc0ad1c0525ce029800d0022003c780496f93aa083453b496b80a62ed24abc00f206523ce0f786be91530ff441443118702113c1a6411388722e92087c1ab1e41024e0f88ba480a7014c4bd40919b56174a042c01303ca38aa03ac3591a2501c65b984d480af10c402ac1f722cd014e089807109a20c44049809100aa014c02b8d211056209442e80750e021aec66b87b71b66072420b8305115101d64c98579022613044c586ed12d501ce18187b680af015c2f0898280af264c4cd8085131e0244188885b022601c4268899f012601cc03a8057021e14944ab8cf50f0223cc4b789970b5a2d3a087c99313360c44089807109a2267c2c8896f0e921d4c4c58973021e265a4b9c07509da3f9a4b7c311133e01c408984d112de266c3fc8973106525be3e887b716b225ba4b9cc9f133d23ce4c98311133e043e3dc91cc80e3044c02b84d5096a12dc00a897f0bda0c444cf80930122264c2bc807300e201d44798fb512e6263c042899b021e1edc0388053198a3c32087c82b104e043c42e497380e201cc03a8113132615e4188899f12fe17b4049805709aa12d44798fb5096e005c02a872104ee1edc1e58f0c91e719b431a86988623044c04989930622263c479898b0dda15e4260896b9306259e2f0869491e7044c039805500ea015c3b58ac90e361c7426a85250b22317c3db43119326024c042899b0622265c37b85f9012225dc039807100ea23cc4c58983185a259c381904b16621532479cbed13050c460878c828127264c3928973131e024c4cb88f3130631443de896b0622044c26886f7193a36cc6dc896698a31f2437b8dac91e7265c37b8c5d13050c465f6898a812725cc02a80570e8e0c4442880928623043c02a805712e61d1c08986b11326024402983110fde1fc441488f309a216b43db8db323ae105a479c11300ea25cc70386b1012201cc038805500a6015c4bf84d5062e12dc20b87b707820ee4317884b1f6a199c481409191e60244188c9730127263c6ed89828123314408789930122263c042896313350216393808481230c44479807300aa01d4048878101261c7462fc1cf11520c1413b4093822623cc188805709aa01d403980910f0201d469887b68123)))) (q (q (ReplayFast.packedGroup 6 0xd2c42782f5070a4c6498f932301fe1b7c3738215263a3be499785611fc61a142b0855b05ea30c432e832d06563c1c141532f8dd21f244e58a27265a4cae1bd9326a6474c7c1c282f50f92229c991932b265b24943db532b8fb24c6a994c85f108d4c9e3ec9325952e1f8a991c0d926461f643015323a6324c7c17a8385114e0d3c2308b6b009203540dc8134a64307b48c986bea63f1f1c3e48a5aa63b1f1c3e48a5b070a0bd407e835101961f243ec820d1ad2249498dc0490c0604ca1dac3df07694c663e287c914c94c5e53d89d91afa27ca98ac459109d4c4e17d82f911a14c463da87118c5e1c44314530f8b061f3c3d9530d85620b62985c54510ae4c2c250849d02e20e9403282911cd20f42985c545052e019445582af05b14c261d1849d093e0b5c0b880649e171d8c785530787162efa982c45310914c0e06a832a914f08341a844718f761fe43218815001611c45cd42838816102403241ff83fe18aa110c591189607fe314814b0a360192010c3ed022211cc3e0830d050608840ff88a700414c063d986a719e54bfe3918ca5131d4bf62cb8599117d4bee2c5894a9d7b101475e52f987060bd48c952f7a5ea26a41b289a4a5eb0df41b589f6a5e719a44a552f19012201c50a52efa2c6081401c52ed904e209432c9088a14f18d485352eb841a3ccc07f8ac103b22ef2974c1d106522356147827a823b0d5c97392e906a23fe437384eb1266040c370834d089e04743808a60823b289c1ab837106f627944e581dd03a22354196811d049d4ba618082ff12e61b9c2758932a5cf117c91252e58df21e22970cc170e3915be2ca8593126615bc21c89fd08461ed42158a27124a29841c6834d0426296c2c8882f1e864b8452c52e390ae3eea970c80b25bb20cc3a98a5ea5731cec3808fe70dc248f40e587228adf20bc2c88a59101615ba8c3c1e50d7d44e66e78a12924b249489c918713f944e61ab85950b2624cc3da835f06d60da44f289af1396036455c492594be4ae44928a63230e392c89c52d18b6a0cba8c3d2d1124a298c3dc859114b2461c2ca85931266284c3da8639254630a41eb89e50702079419452d1944e2494531918714260f7c3dc8591254629627cac271001d3dae345884e924b461c50985950b2624cc7b581e513ca077c4e5837503a64b440f18e390f6a24947ca882a924b07944f281df13960dd40e287d90d66297c5618a5b0dc21b8c49287c51c9629940ec84611c520d340cc80ff22460eba492c9cb124a297a7b5d2d10b2229648c38a131016160496789e505ca3dac96e873914ba4b8452d87c71c494b867b592dd14be1d1496792d1230e16542c989330f6a4b7c0e882070426272c7c88e4b18054b7e0e592db04f54b7641585b10d7d4b6e0408f691e3d4b663bb88489ed74b3c4f28f6b14be4ae42088a2706e24b5296bc7cd00013dae96789e516be3dac35d840f144e0dc437492d595461f8a969c213040a1c22968c5950b2624cc3de89e503ca4b3e9678413082a3daa967c7b5065e4b242d992cd96be20aa8c3c5950b2624cc8c387b90f7a298c4f2840303ca4b245af92c4a5970f4c0c98156a5931ed406d832ea58f0fec1fc8064a58b1afc26985b1258720ac960c407257f101403252bd9052209495dc40716bd4ae637b8a38a56f142c5764f6b80ca2d7c7b5529b8652342419751878b26461c374929b14b64adc7f8c6e11fe21b8a95bd29b14b616542c98933040e272c37e8a38a5371bc451c5187a5361f642ca8593126616443da87dd0fc61f143e38e4b14ca296c22c8e290426461c95a8ff901fe3c2295ac775109e1594373518788b209bc912918713254abe1f68eaea5374a6c4fe835f255e279294dc3570b2a164c49987b5253627941ba83711396289c10292b388860d3294dc3570b2a164c49987b525660d441a6916308860364513929b06f6272a959c357038a08145f292b193960dec51352af86ae0d941b58a27135e0fdc8bf52ad89c619ec51d52ab8f9e4432954c15700ca064c20292a784d20f32952c3c9248d4a8e3048f1116b5460631a8a6c80a7014c8c0519380a6464a8ccc053233146560299194a247014c891400780a6001a83ec05320f92cd60298b34a113014c8444ef980a63be25afc05316bd413e029904ea07b014c81e4fbb80a63eea805c053201530260298c089703014c5c0446780a6119a821c053208540ee029903a9f73014c7dc4c3780a630da7d5c0531f553dfe0298f7e9883014c6204f5980a63d62007c053001d0036029800c8023014c0084e3980a638e271ec0531c79396e0298e5a9877014c61d4c3f80a630fa5b3c05316cd2be60298af8966f014c59b41d980a60762592c0531649011e0298046964f014c593406580a60192579c05315e52b860298ae095ef014c57b52a187a60f34889c19322252f3e3e38bce9d27214c749529f80a6255c0068011001e00ec372529d80a6194c3278064a5371ed42c98595065a077401b529981b205bc0b8909b0f6a170294bc37d0bd61f8a94ac5e71ae54a4e3de837115854a061c280d9250149260299248a107014c00890829c23014c34286871c214a46432886705ce327a947c8491b720d52946c0531c721d1a945c05303d6412c35e8543232535c62f98d70a5132a242188a2ea50f1e543cb8ba6a50b1f040004c1386ca) (ReplayFast.packedGroup 6 0x50460e8806304f512069d18481026a0212a07cbff00fe005c0099407281b055403084d4a81704743e98a76a81320ac2418824a80f1a14316540589c61dea9eed3dd27c62992a01c7f910022a02a00c39721354ffe53f8c5d14ed4ff608e91faa133426453f53fb9f261f8a9fcca8d165a295a9facf9300154f06040807f06520cbc06f8f97070a11aa5ffc3031a722ffa9dcca4527ea2a1a9d4c39d065140fe81f8a8e9bf319cc52d44d989b22a225ffd3a91bf2005c00984230d6a1c0438384d52772012403085370cce466c039858127823b9c5e98825215603843f387e9026e4f4c9f793e927ca4f8c5ff53f789c629729f2d3e514c94fa653d8a5b27c3376453953c18cce1c1c024870100264fa49f085d727de4f0452293f594c62a0488d8a78a7df4fcc52f53c1a7be1c0421193d127824fba9f9ca7527e34f9c5a353ef906e4fb65238a5719c229ea9f5ca8914ea323c53e53e9a7d229145318a79230a26ea9f4c42327be4f449e0883727c94f9e53a84e314814f965238a7b230a26f29f1c7cd1c914f86040807f27c211ac7938ee5074a038409953e18886216c7e74d159a2a295a9efc7f90ff62a0a9e0d3dd27a14ea61818d391bf201fc37493b90aca15842b4919b27964f6430186670606108c3748703009201cc31186e70396084c9d483d3090211f41fb83fd236a4ef49e08a6314aa282486289baa7832a5c9e053dba7be2a129ecca9727b62a3c5458a5527b229e29edca9727a24f6c9ee91fb27bf29fc9e78a52a7bb1f4c72453db951229d45288a8527b31f3459653d7a33619842b553b98d6a37e4181801709aa4ee429b919b0c5a19841e486d903a14f563a68dd2a79720ac41283fd10b937e61818081002e116434293cb1bf21ad438087070f6e086c2c881d109aa0f2429b862ca7a74f4c2ec85e513594f4e52485f1135d4f465248a5f14ba4f3e3218da4a79b4f343eb87d514b54f364fe87d314014f2e9e1851325854f0e31683bd105537e61818d390d0a01fc6fc8bb70d6a112422c8303002e004c21186e909aa1c240308537233618b41e483bd0212074411f8241065203849e153c9950e4f1e5458a63148a29e45f68a80a78b29842718d1ca787180c54b8133277a4f045198a0914c633144dd53c18f824eda9dfc9f9140a280c7188a00a77b27c44f789ed13d6278c9ddc6431aa54ee635a8303002e135429b853d0c5a15ac1e484ef0db607429dbcf5d140e26e462f8a60a76b2b5c408864314494ece08e8a070fae29829d8c40700c94ebe17b878686732c5c19c53ada32e48329d5c19703220f529d4c2bd08d54e9e0c880ad02114e9653c863d14cd4e8e0308063083d4e864f98e4d273f1f04036539d826e3a840244d51823a35428e7c597239d4e6e0f5839506614e6608e8222a6ab003c9aa48df85ee237a9cbc591217e381c3175395a6260cba9c9c7bd1d2a17129c8ccd10b42161452c538f80ca0a0c98151b383ba46ca9c6c76b109d4e2e3db82f905f600ea9c4c20726b94e1e69d8a02a70b1b7c3738703042d4e0e7c887e2992b1bdc64a5381a5ee1f8a725c1e70661245e0d481ab122d047608e8e4a827f04ec09f537f857a085a9bdc72515ad1f2631c8d248f8f0c0417f8862823b1f2452f87c713961be408e937b13c94df60ca82fd07aa3b2c1478278a6f70dd496a4f3b93763cec543537785fe01da9bacb5526e720a4492c41116bd1f1e3e387c9124a296a996c1b709454c7e22f846100214c662e18f1701b93cce1048352924b3ccc98c87c9041a4c7c5248925265a0c0417f82fd1266284c52f8a3926ee13ac2599375268e117c9129373135e0e3c1a9868b26f218cc3288c2914c54de62e2811f0b7d4dce37b9372a6eb4c6498f87c9041a297c51c86f726e94dde98c931f0f92083452f8a390dee1b9c3ba8777268e4dd69b589af26e70ddc6d0536b871e4da2996cf330f924cb298fc11d0f922792799c7c9023a279498c87c926d60d5c1b88377263e083451389af1e664da49989362a6e3418c4d9536f88c204041aa536b8f924dac51c536d8aca213a9b5c5f317c6297a9b4c46126cf03fc1a953658e4e235a9b1c7030dc14d862f989aaa6af4d4c9ab535f9b721b8a9aec7030dc54d6e22183cea6b31c0c3e2c1df166504763e287c9023a29922ffc6fd0bfd4d5e0cd856905824d56006801111a14d4e2b4819b0582003a2ffc5ff19194d46226896b05ea0e042258ff906a14d3e3b7876d1ff14d362919252a6971184427534985ea0e0c72a5347802200340078932a68b1be43f1534390be212a08ac0b902294d060ba80dea67f3abc539533d84ae095414982daa6771dc4427533985ea0e0c7b1533789a616fa997cb7b14254c7614982d8823b04743e487c714b626bc17a87d9265e4c74513844f23b6272c1bf8ef8a65f28e437482f50dfa272c991c38325154c763e4811d135e0df43ec8ef99e121f8a658c6070b81047617a87c9070a4c6498e931f264603fc99893331df232c403d82130dc21b9c374856514720474997932da65a292299ac1e506594cbe2f987e299634c8c07f931d05ea0e1498c931f26663be499884eb265e1b9c05c80d90696213c3e48a490fb21e8c3ca8685152e32c452c5333842a117c1a6532fa63e4c6499180ff26621b9c106932ea6631dd43bb8ff8a65f4c7c99193190dce)) (q (ReplayFast.packedGroup 6 0x53ae50f8a8f1516275c08e8daaa94352843ed8a1d151a4a144f754a1823a528453f8727150950361118481281a1644269939729a22ffc1118451089e1ad424094bf0f6e1a1442280b312e60c1c141833127360e64384540d88a2113ca6894eb281938664fe8e19139553b6141832ea9d751fc2c085970b3252248c193471246233c456892f0fae0bac3df94eb0e02389c4bf54eba68e1ba46fe9082a81b534426094bf0d0a00440068df1268e24bc8f5c5d90c8647aa111d4d1044611a4040868f281953a614f8064a9cf284c94289e4a9cb27c483189baa9c751dc54554e1948629dc7188a84a9bf04743ee54dd8f761ee452a450389c6140aa06d4d1044611a40408e07090251ec31443b595061c9c54442238902108c11184d10b224e5c09c94bf108640ec3db947f05c202cc4958923076a22b2111d4d10d6a1204211940d10861a1442288251c0e25aca53947f0dce088c86d87b70c5e0b84059813917fe3d14030816910624c7c1838331073e4ee4a6c9417142627d45078a172126269aa6dca4f149228dc526911b14a153661da8a23145a28ac900ce31145d436e2cb85991246233c49793cf0031088ea06884529a21a144b594a70dce381c421882509021ba4a058a9729aa1edc31780b317fe3d140b490db060e480422f931f1be225ec708892f06e2088a86dca970d6a1ba419890db27b5535e5138a231456446c51754d58b2e1664a69c92f165a247aa68c07f1c0e51121f1c2e507c5533e08e93daa99b29540058a62a9974f74a2954c98f8601b2a63c9ed13d2278471889eaa98b2a3c3e68a78a987520c3ed540d89025034a6185970b3251ec03b8462a98718ac31481931c0e53060408462a81b120423094bf0b2e1664a5e940ca97f1edc3158629016652f2843c1f7210d52f670384b500f552eea57846ca9730bd419654b7a8ca01b2a5ac591295618b2a59ca0b06be27caa58d0af14c52e5e08e8b96a95f020434754ad9436235c4f654ab97fe1702a54cbff272d529e25984eca94b02b408154a38fb6475451854a1823a287446b89eea93f2a043ae8a78a93b294c5218ce114c1526e3829132a933003400c5497806e23baa4ac3c70f6d524ea408dfc95d707dc5754aa5954a281c1ac8a30954b2a6c5525491944a0d944fd548f9bfa17cc51c548d85ea30c2a45c6850c5252262cb859900f5521e88b882aa90b521440288011431521651088091505520608e94811519520e08e8a770f9a2a325ffc0a717fd52063e78a60a8ff3d7c50f8809150151f617585831c4d4f6e9ed8a8aa8f7165c2cc8078a8f3295c5238a7b127e2992a3bc11d14aa37f453154479bfa293aa1ac06100c61072240c481288e518c007943528eb1ad4a2e5461a896282c3ea8a7aa87f20dc54654358902511ca31800f05660ae4160896b002e108c37486b50e3a0744a308e0705f20bfc9cb943f02d2059441584ed1ece50d438386010fce1fb425293b928e74544a36937128de51cc50c89d1184228b2a39c74b0e4e235ca38ca0d19a6270aa37c9f7140650a44e0546d94ea274c50289b72276297aa1ac96b001e0ae40e882c10bae0bfc17c871d0dd250d2a35d43315095196a3294698f721f044f754358582005c2768f6727934f24a1a946595161ef44f854358f7250d454253c9a8ca4f22a33ca45150229e45318bed150d5196a1a8f5d1509518e0cd8193189551862c880130b822ffc9cb545f823a1f4450354478902005ca2386b528ba003c0a8819b0c5a381c28d84d4a8bb0c0c15e945b84de0742a2cc45b08ba003aa01d0c513714f7e9ef9402a88f1204a23545780da405c50e54559e5e201450f5453906e20d426c87531bf1514650e8a1120de269aa27c2c105721c72a26c7b90f7e294aa01d403151d512e3e687d1140151262f78a56a7ff4ffc5465447802e135435a80610a6e50fea1f94458336064c316543f8026003c4b58155057218bc3da81d0a78f118422f800e97ff059c0aa448197fe4f1ca1f8480a8874f743748707277251043e0806d141e28845098a17280a2862a20d43113d9425e5519096a87f164403f80811a3e11b2a1eca8b143e27c408e943b8f7a01b2a1cc11d0fb54f1e240859117fe01fc009868515be18a485f855f0ac605540b3816910564f1aa1bc2e517bd4f1e2c885c10bae50ac9e387e7108d4f1e37487b705fe50b49e39435a82650ce53b8a4314fe446c530543193d250be4f289eb22362782a16ca8528262a1aa15d2210dcd120600b84810a261352a14c2cf0e96509e393878aa84b04cc09a816d01c14dc650b8a2b26e227a2a11ca5b144e4a4c4f2540b823a502c5305421a0c626daa0fca510b06297aa0aca4f0d4a2932a09c7b91eb9503e227932889031ad45ff808100fe005c009940f08da11a417f9413282a20c41c6806100c6055431686670ad21c6c13d81d103e20d2c4b193dd00c21c1c024801308461ba49dc8f2f09020ca4070941f0266175ca10541fa7ba4f4c9f6941f0f7e01b45078a13142e505c8c289a689034ee479784230902175c9ee9421906e4fb2a0fca4f191e29329f6d3ed14c950565ff807f0102503c23686b5282a15a438d9410a83b2d9c415541b850650661c08328a82f284c2c18a10a8230bfc00b84d525a65042a0ac07f002e004ca06d40d0c59504e17f86b50102005c57a821309aa) (q (ReplayFast.packedGroup 6 0x545caa1c5911ad1364611195570ca6164466195431b221edc6de86311c0e158c040884710aa118a6c8cd91279a088c32885bd0b2215043748709212e556caaf9565a8ca1f6c9b255639a9a2862ab0ca1301de269aaafc2832735556e661955aaabb138c9414d918b22330c111929d0ca21ad438087b72ab611446c88bb7091a120c14f81cf04fd556e42f84632ab30b04423554388be550aaabcc3d0445554e54b955314a65544a7e5553aaa601b4aaac7bd0f76278aaa9cb2d142154fe7ed953f05f254aaa0dc2f528354d862fb9360aaa31f0c4f7554f90a630eaaa6c7bb19a1552e1758e26aa93275454291f91461551e5198a79150e4a4c4f85545870a52e2aa1cd912a834f0c3db553f85f63f6aa9ec56900212bee1358afb001d54ee68f8197032601dc18080b6aa733c24a9c8a6314662a2c5c489baaa733c24a9c8a13141a269c5c48a1caa731ffc40a953787ca0f7c4ef553585060cc2a99c4652a63216c5d8552f810211b2a96ca1f141228cc53c8c2113ad52863db952d1e2a02bca50552d80f2042417c94a1825e0ea2a31c4b509014f0e17f830100f54d5e2f18a629b23330c703800d0901330e03f81931c0e18c260ad08919851206240863095ff29545318dfd151512060b5819302a9088e211848104463054a2793571b2213442c8946329424f0ca49807b124623443fc95290e021e0457f54a18b224f0c4228aff95fe1c729e1c591292a312a9abcf8d080a101c1dd80650a6e1c826c8cd910336088ca2793c30902108ca7a871b0ad24d5c0088df10ff23414a9453c3982a088c6c888450e361c743108afe9b23305411194f51b214b5e8cb832e9b2318b41e48720982b088c24084c10d6a513ca5084d128c6134c60a93c32942134424094630446513c26086b509a63054641800d249e108c49187ff1b2211a423688d1166a15343e095290e021c1c96b897eaa530034841811d28193646a5094630446513c24084c10d6a13442698c1519060034466803b12d61ba487c893312fe138c2f08d91003130562c8944f08461ba46258629182a04e45ff81550a4222b42e081690bae20ac49187ff2a5211a42368b35286e1532a94cc15119a00e401d86290a4243e4499897f1b260062a50c223289e1204a50819b190600447e753c3904a50749e154d1801a420c08e8011125e2a5c59654a1844612048e78fce982b166460a800c9f9f53d47e784d4a787210c23451bd8aae28c27e7c06324a5088e24086b529a2088ca508fcf104a20ac1de8405080e0ee41fe939700ca14dc2678d63278600e401b8667108611ac1a887e923793f3e1118fcf0b2252549cb540d974623427e7c4810d6a088ca5094d108461ba47e787010e0e53d46b1940d27be54a4a3094532a1d54aea308927119e00644588aeb117d54a617e84430f6e165c97e892b124623444678019116254963ae91f8a81b358c22c948b22de00444bf8e6d119e00649e0c7d515d53f3e24086b504465284a6884230dd23f3c9ef940d0886540ca928667292652f4a9385970022133c31783c9077a052c1e38a972782019414f82d727064f6aa93c83711a15496a818b0929d2165c8a4891eaa3337f449954e9961252f4314540d8dd23f3ca68940d08d5528604082b9056651ec7038d630c5e01e41de814b099e53a2a49c00d0ac2358aa06c4550dd23f3ca06866729a2524c8ded4f51ac6247c03d94ff2379524e17e91dc9ac716646b151bd925e24cc46691bd117d503658494bd0c52165c48f892f292624ca7e7d4d108b611647e786851c2200440068a9727665026596892e9f9f116422d94d1161252f49d9948b0022420c0e0d3471bfa24ba010c1c10041088e11194090446534435a8481281a3f3c26884d3294254642368079297e548e3809442aa331c0459a9442a9433f3c26984d1281a51fc11194d10d6a120421186e92a3211b4a818079297e5194a508667106e52d29b2ca1d14fe4d9454554f39ee6175c78780cd0b8152d6a818a8d29661f72a50c6b504463f3c269848109a25034a68951908da01e4a5f94650102381ca8186e9296a175ca50870329e64ee2a8cd47f08465464a90d3ff2a3f546ca8ed48328a5546e5418a47151229ec5f68a64aa331ad42698b350dd21c0ca8bd48128ca53f4a80d0970fb552fe1418d0f85f6343a59ac2f507022cd41944503947e27445398a5d0a0626d27e7d40d09023f3ca808701297e199ca3f842328c220dca8755159502282453c900113ad544e40a86432a23293c7578a50aa1f2a0c547950d948e2a247188a7aa97f5344236947b297d542ea858a550f8627c2a85c7c10f7e278aa3ed50b28fa2792a85ce1300022864a0b89f51c4e285aa3ec9dd13b627ac4f1947d13d15426a819456aa0f288454789f3076a235a9ddc8372775538653f94e115154eee9dd8a8ea37b160c8de550586622ffc31753bb9506295c54693bb1511468e50b91a31385540e08e945f15193f3e111844b281a1ad424095010e021c1c10c9443071a2d1417a832918b652e4241811f1f9d5406a0694fb8dd253eaa7fc77f12e553f650e8a8d1b562752a7dd481152e4f6ca7cd1fb165a2952a50d465294253de50f8a8f000227c283cd07913e553d629b84b509a953cea4187db143a29fc9b2ca8526ca27baa78ca170ea6286aa77d41b070214dca5c8bff0c59) (ReplayFast.packedGroup 6 0x21740708443091a123c2449503053e0f243188667212e0424301956d02625674546880114fd56765968b891002293aacdd54d108215aa9ddcafb09a209342cb953d198612d411185412775566615c82b3053d565e5268bed14914eee2cb80170846199402f814b02ee18c489586672a9a4f7ca8193baa257115417e912aab2718c4aabc16b0cc954f625a85970e42513c56483c90c62066ca9e554d88b61a140085495a92a18c2a3ac26d0e412e2652b8a6526c2553257dc24d044618cc21195570ca24a745c48afb0e065624a3a43b985660ee2a3ad3df2a3a562a57dc2232aae19445c4929d0b7a09342a086330dd251d422284470886540c35a92d70e12519484b959315ea2bec00695958fb6247aac9d4652a06562c80b93d594fe2a1453093d51515562e5418a89151a354c54754759712088caab929d0b2209342a08def0d6a1c24a3a8ec92b1551d6a3a958f88d6330e0cd8cc2a8eb020403e94750d1e352403c4b898446555c94e86510b7a194cabe824d0a8218cc22d8459089211740dc86b525ae5194ac787030afe425c277959315f63a74006934712f63fe448f80351711564e9d9909728ca1ba4ac8c7db14fe2a146a68a8aab1f093422c82232afa555c22e80490892194c0dc85bd0a821ad496b83ab026e4ecc784865128ca108c374958f276e27baac7c24d08b21ba480b4e9d8d0a1dc474e4b89825e2e22ac6c44908b6562e16e83b987721eda96bc2f725ad5626a27826d2ad31c7439085210f0112162428a8aaab7280c3938a04aa77150417b8fdb23321994003942989122172603caf9080a410a242ca7f13aa29dc5429429146111b63a58cd287730f141dc829e849b088c2a084230d6a1214a27824d2b1255f460387010e0e20c402485910b7a194494e953b08da51840cb818d1b2204bc89d806d2ab61f04ab4555baab627ca89dc9f51386277450b8a132276269aa9dc5910e0e1c04a27953b1ad21edc57d8fcb27860c0445689230a9a4f8c9425589802e1204641819b0021301e1118c070b2230f2a73d4e714c9561e30b871b0ad21e02abec5b71879301e1268485289e088c21184c10dd230f42de8651253a301c232952f08da06346c894652a121c0c16b878110b21c7484b957d051e12941d093b6aa135194a844c07a89e1ba46b49465180e1c0ca4190970fb656165218a772b072a14ac0cd9314c155fe6e98a12aafb27cca2a951caaeb00d41274c07a8ca55d4a41806d143e28744e18a2113ba301c507557595ea54ec006924f21060474036424d890a513c35a82230a8218ccab88481049a1c0438388310092164432985bd0b6e194494e87b705c255d4abc957d08a62beca9c557d8846118c84a818d025e4544abd8c292a5955ee4fa89c306b6456aabccd9108c655de42a8bacaaeb108c230844f1ad24f0c17f8301205a493c46580191fba22c2ab8c617108a1c6aaa8ca1d185227ba126c223090a1204a2786332aae164432985bd0b6e194494e90972aa25194ab895730e1209342298afb0f6e54e61838dbd16f20032126d46508c64254a9c818d025e0934098557395ea1c0c3db876b294e08b43735571a89e118422781b915f61edc9e18301068640b49a39083006a04dc5c4cb8922d1554611184850902555c2de8591289e15046b495510e12557c6c88462aaa335a4381876b0d1a4e2c89944818b2e1202a68d55114a52f3e1b48bce9b231edc34682fb00ed120600a8523090112161118d910c2a5344242870103361a3c040952f08d235a4a21956f90ae30eaa64ca2114ae53244f9552194ae27cc62c89bc890b5344242948508465482ab6d43f297755543ed4485a9a2121426882231b221ba438194812aa6066c30a8d692975534624284d10966005c00a8d910336088c30a86b50a8218cc2608843108a1a143db931f12d60c1c37380070cca05d40bb833129a20e7ca6d93d327721efc66895179472297452d8e3114bd53461ab86e929432a5c3f193da890b36440cd82230d6a555c2de8651090a5284380868f288654bc1c394b8a943121411195570ca236440cd86b50a82108c37494a129061a3c84b93ff010254bc2348b3528ca1f6aa50c4850446555c3288d910336185437487030d1e545c6b4952e890b088caab929d0ca216dc2de86531b22066c30a86b50a8218cc42188450d0a1edca53896b0dce534438387f300925284228847d090a003c6eb54a18f6e0d0c0cd90ab2942118aa68c19b0dd2425c38494d12ada51947ae9364aadb557c78a82f92ad701e423154d18336199c199845f278e0c0477a90831a2e0062a31c07929a136461118d91002a165ca3155679422295c00089e2aa7f294452b928714994446614911113d9547e1978329070a037aa62c5db16593f6e0ba8177065d364635a82230a8218cc37495570b7a16dc3288d911fb61c0438394c508ca54fca2154c58e021ad4211951f298a559cab4ca79150e4a1c5475567aa661f04aadc9ed250e27a2a62c707298a01b450c8a1f1a9a286aa62c701298a1c04a9987cd24de29d2a99ca21185227caa8fcb352a653f6e328947f0b7a1ad42a084231fb61c24aad84652abe547aa97c07f2a5d556ea3f94572a3f547c9b25457870652e27edc6510b7a1ad42a086e90e06556c23291892a063f6ca3294569fb752fc7ed82f91e01556e38186510dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x588c381962505060bd41c08537069a1b6438d5625a8ca4e8ca7584d50b221edc88ec2ff06024474b105623a5be04c43849625274613542c887b705fe588ab12c28308120bd429b872124a6072c62156219f960bfc18088ad2c0b4a1446540098f6a568c00495d0a5bf50d420c8d690b22135281aca25146623fc5134ab59b720d4a125c131049620ac55a903525be538c0b49604a7ef29cc51f8f5527ee13faa71c62b0c5e1a147035035956a092c41583d7104a553c09884c10dd22b7cb1086670d0e20fca5387b72b721c6c38e95cd05c214dc4c5940b211201e418084d52c4a1e6ca718a8513da2a6c81a54e3a12e538cac0ca432b0229dab12d4e3148629dc9308a60ac432ad456f824b1056553c09884c10dd218ac9c6862902d214dc03290892baa088c3db93772bfb538c84b9584a9c7425ca16ca9b0fc52ad612588251056553c09885810f6a16442cc8a97285a538c88b953d0cce1a1441f94a72bf2502c26a87091c6a57f455a8a4314ee33b4530561794b62c0c4d9560d960626d2ae8c7b506aa255cb0b8038aa7b213cae0862ca9c71644098802b2c1550b61258591152e1ed4aa7813109821ba434392df271a502ca7a87210c5a56d455a9584850b1e44142878896c326b44e490031449092e098824b0d0e4b7c5b087b50b2250b29b0d53d26c229242f589aca85b513409884c10dd253d4390862d2b6a538c54b94132c19222e4458a12a23f290c53b8a6109c61b4a5b0c24b0d0e18ac0a78077028a447c29b806502624b7c9c684c10dd21edc4258d9126ee1c24a059465212e217cae8803d2c4e425ca168b612c3f425ca0952df8d0e01f403f86b51c0e18a43da85910b32213c03b877d0db213540e8806325bd581e00681492baa019278ec3ed141937064fc8a051402280c5f689fc9827420c6f8897b182645ba125d6070b22092c56f84d30d6a04c426086e90f6e587c42f9621107e425ca5395b90e3a573438496231b8202a417d800d1e3a1704a3282af0c0e0e84127803d2c4a50b2b13c7db15155896a0590970fb62d865b08a428d2b27e44fe85790d29370601c8079006a0c1c13b82d71b81588e6b4830107123c12b10c59115be312c427938d17fe02cc6dc87730e12003c7fc955f1e4a0c1ab0fce21109621243b99097281638448fd8df0a7934a44567424bac0e1644098939717fe092c2e04ea782d23a9a125c5d717fe1edcae48dbd01661a1402f816902ca181ca5393c92c3e4e9cb108709074204b4125849aac431c0cafc910b107e1282b0fcd6905fe0e2c78253c98d0a1ba442f88492c3a587c3be807905f24f22b0fc6850eee38446f8897b1a6e45bab0ecd6905fe40b448f88cb06e22e7e08e8b9eac370eac0964e19942627f451384251c3158664fc8ced14011a564fc86951401581e09886e92c0e166454b96110056529cae6940b28121dccadc947aa813420c0079408ac2f1ed4b0ac20f06a9584e5268a4924c228dab08ca97289a1ba4a67d3db299e1f6ab07c7b51ed251eab06ca6111fe294a89fc173227d5136a2694dd1515582ea7a8fcf2bda003aa7cd3db299e53e2a31c68528c539a624e84a1074239a2b04ce072b821a144265607a9ea135431780612c0b36f43db5603943a275453b8a311842281ab00d45113b957fe5178425140957ceaf989faabfb0e0cad155fb85d6281aafcc9731ece3c02afbc1fd01e2359a052c0a5006d57d6a018a06abe7109451255f1943a41446b28a06abdf05547ca85690c5957b638d82bb0e4157ae1af8377134957a64cf8a04abcf57943a98a05133e286aaf2ca17133e2802af1ca9b0fb9099e13395e300f13e163b98f84abc7080c0e84b7f94c629544f88b7f1375578650f8a8714c629e454795df900a48faaeec1db03a1576e03e87812b59576603e8780abaf286c61489ecabab1dcc133871caba7053c03b55d185ae073c0ed81cd053e1244127537786024ddaae6d5cd2719573e80c8064ab9b2bd47108687107e43e438e82b712e5572e104834d06aa0e3ca5255c9909e570431455c783ce0ca2ae2c2d50939570eaa68832ab83158c70355bfa0a25662adeca0d086227d2addca1d140e267c54655b99f2a1c72adbc26b0e4156b60a2814f2b5a0192adac191029e0d540e58076ab6728d45139455194d56c6314959d0c5d56be4c78354ab5b406403b55ab97fe0cbaad4ca6314f243466768a449c27384c86855a78f6a0d541a6838522d5569652e83b91735568e1a7834d006e083c7fc55a1887227eaacfd39701ee56760ca8bfeab3713942e65599943a56364cf8a06aa7b26e42f88a5295372a6c55289daa777287c21c8a089747287c2158a3295f72874518842b27fd0ee650c842b1459093650e8a0708724ffa111c00d02a904c61118541049a04c457d8597096a54f466186b509a21c046f393bb1746017c1dc846b1dce1992ab6c8352a9b55343a9874d14e5553653a875d14f92e8ea30859708462be403293df029618c45d1950eaa7733f4511552b87320caa9ddc5972a9a525257dc131049a088c2a08afb0d6a1c0438388310b224a74ac6958895f7088c2a08131049a1ba435a87010e0e20c42c8929d2b1a379c3db8305060654aa098c24d04461504319842309821ba457d80150b2e12d4259953d19861ad426893bb15f2195c20290432b3200442bf959b2a76) (ReplayFast.packedGroup 6 0x3f2438395af2c8559163488a62ac8754b43218a4d2c832724512963b984227eaad7c6b5106201840988c3d29ea304c3db858100c61ba4b1d8d1d946e29345288a4909c634742e98a4f01c656bc390563f8c862a1ab1ec64314f158ee26086431b2556d603180611dee50d442a8399175a21241968e2b024a442c2514ef7865e0ca41cf80de98271ed431782a71b7902960528c130ca230f26f5c4131ded092e616824a982702946098deb14862a142bc8a8d0c664f5684b905d14c137ae60980a50c661ba484b94391a961ee45318a871bd62912609d3d5014a30f42de85910a821ad409886e90f6e304cb1e95b52c6e4d92adac131014a4f5461e86e90b221edc60985410c661ad4b1d94652b6958f69c6876b1df558ee2c894bf27161a34ae689232c730064b0ecd53119d304e42f884b10921a1c3428777212e0034007961d182558dea5f94ed05f2247ab1ac7dd06f6092ab0fca251bfa289a9ead0970982587c9ea56338e921b4ab17c2ff0602248ab13c8152a6e27746928a0cac3f130437490972b6a1ee46c955b5a12e50e26c9ca7914c62a1c6c98a449e3b54dc78e89dcab072874a2686332acb2dec51854a981fe3fe2a1dc8151022388c3938a1b16f628ba609c07718253bde17a8d690b32547a125c9cb1bfa2722052c6e904960294412882b1dee1c0c42e941d081a134ca1d8a1d14a627bc3e1948100d950ee08e9127aaaa34f60368d3c9def092c77b80a51056520c8938a1d14fe29dc546875d2876134c5b39451a21a28c2a1dca430982294c2f693d594ee290c3749582a24f092c052882510564f542699126a8232884a1d89f2a7ab520c42e840d2aaa1ba4a804ef784960294415813127aa1c0ca088a1d13aa2a1477b941d081a134c4f795b514a61f0ca81806c9def287441583d714620b3c77b85910f8e589a77bca1d2b6a3bdc5035411a7aa2bd4381824b014a2094415811d10ba5074206840f0822124429b84d32aaa494cb05806d002652844ee80e1263651423e3c7c70f6d5016a4887e2a7ab092c05295ef09a64c429d1c75322194c46412882b224f2d9c42e511da906578a807c8050aae41a44194f73aaaa13d269ec9c3201e27721dcca7f14ee2984a028a42849320dc12483b8849b255c7fc835284931d74a8d40a58492092c05286e927aa1c0c1264bab8506449a4cdc667132f34f488e8a18847b1ee45438a7927764a1a052c24b1ee6092435a81310dd252040528703047a1644269899b166a52a42e085d72ac908f6a84954d290251fca7a84d500c214f4988823d20562eac316423d871253d44cb8f25282208f44ab94892b622164a2b93a309394c46030944d2a1255342778661290251fc57d88330cce18b42b5902b0dd24c4431782230fba08241ab8352a6231664ae852db943600044f640a582621ad412582491ee653ec2c887092c3e4b6c68f807b014a03f465852db9c0e1a3ca7f93110c5a085496d9623815a00dab0fc5912c3e5504a7f561f9c52085403c830106a9315662a8a20abfb287c3218a10aa37285c2158a2a9ee7092403f8e07049604c47b98591054d0936a84824d2c3e4ee24cdd4832a1255344cd54a1833252829eac6e9212e57f46a5951b27a957f684b95fd1eba4f52afed0971eba2a32ad9d0511519546e3dc87e313ae0da45045509aa362a32a50c1910c593dcea508f72a0b7416c52b4f738dd2513454b8f7327b553ceaf38832a9434ddc03e86b50dd2504403b8101069e0d5ca50511d9996286a7e7d3770f6d352e54687b9151d266ead9910d2afe287a124c24b0d6a04c4374899b223a09243818af51a96134ca798d390dd21c0c57a8fcf0b225424a5f868d26264e2cafc88ad20ee249aaedc17900c953ce374824b13364474124870315ea04c46a585911b2254227e7c5912a12588c94d4d4ba9ea3f3cb05871b0e4256dc3a4910b039e352c42c84a1031e06243164d4ba89a540c54b93f91a965036b178a1c8493092c88e899b0262130437487092bde1644269805d2bfa576c42c82490f6e2e14625940d05f65194a799631943a29dc5468a85204a281aa79c59129e5503642c9503281a0c1ca3295b9001e1d2415a963109392e160b28dbc84932e1412484a0ac630d5c3ee9630a81b540c346940d262558c650e8a8d2c5f373c50355db8b22017403e95db0f022164625871d0f6e063c0e7827705ae1282b16c0d70b8157f62c887b72c4657f202ec52100b95616169829ea81b515445689270872503288ed11d2b0953ae01b80391e49447612581310e0656d42c88d690f6e519488e94eaab6b2bd4a7a8fcf2c161c8417f8e292b6a066431655859336092c35a84c10dd21c2496f958480b7148402d562b8ce6284aac2d0972b0a425ca61d465298558964f98371146941a68348a2eabe3576c5ff55bb92f6493c2ab9354a5bf0bd41c183289337092c37492df2c4a266c38195bb2a062a5c9fc9455289a3dccaf855bb89a60a0ca84499bac4a4b7c12586e92bde134c84b899b0cce0a0ca3295ba93370a0ca32859107ae18a431585210272576c88b94f3143a2a344cd8a06ab773dccadd55efa9ea13547e7871b0e4257b403080132bde01fc3c0562982d236f2b13d0eb140d588e17c82fb1b22588ab12c419286a4b7c37484d50b2234e417c82fb1b2201ecb11c07918254b7e125813125be)) (q (ReplayFast.packedGroup 6 0x4f44526890b146d59461e1826f2a7a501cb2856598436072c7b483d50c46213a6b9d65916fa0e1c071832d017235cab2cd65914f21f4c5315659a7a21f4cb2bca75149a29ccb2ad63d1b4935ceb1d965514f2298c6b98a44acab58ec9e885a7149a35cc51b51b7ac76358c8cd8721125e233445f8933078646dc316565393f61efc50454fb951e1efc52b54d589c63bc29ecc6b5014a04c48d18d6317a60bdc9ec84d500c2474cb2994fb0dd2466c48f892f119a1edc08e85ed29a9516ea2d800eaca71edc42f8e211092212c96c90db0eea5946343800ea813281c518843127fd474e17b83f71f2e474a9ecc0a517a604c48d18d630dd250249ec95f1a33601ecabe55efaa9a4f7c419557d8e3657b43c05409814a04c48d18d6317a6135429e944d0dd213bca058a97281254c63ed94e0a8132a5c74e95ed233601dca044dc19b82281aa39c91f116222fc00c85c9124d468e17b8537232e1ad41e68d2925ae054c3bc826d04d252f280cd4a102053cd60408f349c9f0baca984b778b2256c42e04963842a0d32052c0bf014a1c043838b771c9e1644328903b1056134c3db89630fce1704b2381730152017403288632be20bfc80c862b28c23ffc3a4866719d628348d889f49c9f2ddc05287070e021ad405f81310dd220c461e94f500c2018c4b195ef1056105cb1d93dd1c9e3ffc9d091a2a85f4fdc3bd8c8f285e4f9c52f542f8d2a52940fb84e31395393e9ee948516fa40ac31686672b864fb25bbc0a50e0e1c0435a80bf0dd22ddc2698e4f2afa16f4a179473250d593e50f8a79150e40945045287a8c25494b278a1f14f22a1c9dd928700d9593ea3094e72c9e283c4e18a17143627d4adac4e303ee1d4c36955358ea63012a39c5910e0e1c04ada542fa85e0e64a9a542f90b62ec4a3953a1aa9a33aa727cb7709a602943838701017e50bc72793a12a455496b058a8ea7431644ada94612a4a180489d806d0f2e4e84b278a79150e48fc531564f80da1e5ca73928513da48fc4f453a1a7422a3aa92c5912b6a54942e0564d937e2c844ed560b94424e7c4f955258b220174af88c4b0cce02e4024868f031e0664a9283a502695496a30913b28da01b43cb952514f22f245475525a8c244ec036879728da539c3e09525179227a2a92c9d9148e27cc50589bd007e0d6c07785e9022d393ea178b7709a602943838701017e1ba4727960b2a4a592ea8a8a8eaa4b51847ff9525250a27a44df89df1842276ab23c5912b624e5c703962180fe2ffab05c0a5017e1c043838b770b2250bcada55259386285c5108a1b141a549450c4e4f8b2256d4a308e4f0c0244ec8a8939f2a59393e2c895b500ba1704af88c4b0cce393c5478a33141251545f94e4fa8c23cbc7278ffeac0b22b4b028922ab6b1edc17f830112464f74b10542f96ee134c05287070d6a02fca178399297e506c141833106520364170931305f222b44588933124e231c21c953186ce47f2a77ca2d140629cc61089d09a5757b402e8d2aa85f029405f86b50e022ddca17870728e53ffe5108a7b1ffe2762a39c5911e2a1a34ada542f870e52e42dd953096ef029438086b5017e04c44188c3d2bde018c03094f5187a1ad4a39952329ea304c38380490e021ad41cc942f065a56c42c0859901be2ddca7787e7024a128c16c82af05620744a3d54ef87322fd424a91b5294204d25bbd3dd28fe3184a7786672a1e58ec5bb93eea8e70184a1a9523285f304c77b832f0b3256c205fc0a5285e1c0405f542f814a214481d8825104e150457c8299106134764e98a2f12b628122d5cc2122dd02fe0528d1d0b2204c435a84d30f6e02fc42a884b10921a1c34285ab2c8e2d44a39929d0c2e582c9dc942f2c93283c50b96491435591e42a957d0fda591c6098ea70c5d50be35a84d310aa16ac098884910961a14343922f0b221edc3838b5128e618cc94e86172c1658bca17946da8da27b2b17cc2913d1582eaf695b7001a0c1aa17cc29285d529651f8aeb138d51ce2c885c12b6202a4b0483070ee6003a2d5cbad07320a0c2dd8330817f029468e85910f6e1c1c26086e92c1602fc31985ab141e285c50d8d95142516ae2d5962f2a5916ae2d58c2922a116ae17f83010b5502fe0528d1d0b221c1c3db81312c161ba405f87e70c021fb4b23884b1092304c31782a70d0a0524a528db91e0a0d4c0e7915128da1c849dc9473061f0c3c5078a172c93284c88d8a18861f0c3ca37ca2b084a2802187d46f084a288c513911b145902fe17085910b8202e405f89c3143e277450683ed061d02fe05480bf12460bfca96430f86da1f0418756478fce1fb442588492c121a1c3428773049a4296006800f060d02fea9b80a9017e1f048a882ff119502fe05c82e12c92454405f89c5214a0c3a05fd647017e27dab24c0a901720b8481682ff1162232cb23c36d061d582e6b48f1505f256d645888ad124e24ac61088beab5f1ffcb134d1d814a04c435a8831187a53d40308c130f6e347442a884b10921a1c342960f2c161df268ec6e9098204c40528c3d29ea1ad4418806118261edc38385992b6a542c47f858100c656bc68e48ffac76287c50888ff14253476b1d950b1a3a168452687d3149158ee7e48a390bda292268ed50b206a168452689c91a3a58eaad7d6452bfa56bc3e99643ac7a2932ad7c0a52c8a) (q (ReplayFast.packedGroup 6 0x133c95f882aacf7099c25a853d09a25842ac2c2b1053d53168cb83cc9cd3216473453d7906e3e3c66594d2a54f0994ac250e5940e10c45184aad955a43261b2836913893e3e5168d0597e6280a29ec597054e0174af680108547297c5288a05218a26da133c53d014a099cb3d80a50a7a099c15190370c5e0f043db42678546099c29e80a5026220ac68294e92ce60c0c9534d05a06e358c1538d050d0a43241818f8f001d432649188cf00321c9c03c86e90e021c1c45f877d11621d2c4248cd321c9341681b82a70cce34141818e91079a09bc00785650ad21b9c800d3dd27be570ca874d05a06e358c4678d6311a21ba43808707117e22c46f39001124d0a8e29e80a51a0a59ec09880a527ae34141518131014a4f5c133853d0e0201741df87b69a0b099c29e80a5121604c460c882b298a2c2431581ff119601e403b803500f6248c0a5826d079a1c7417082fd1a0a4384425892b21921f9c3f491b501ba231c2e0959589be24baa62c131014a3064aca82a3a98a0a8cb3ac8bf1266006426086e91b2a2332acac131014a3064133853d0e0201746958625079e0c1403b868ea7af466c31295cc9cef32a44934c19860639da133c26718324f5c29e890b014a04c437486b500ba59f4b3285372582599431295cd28ca5654a39d6650c4a573402e83bf07aa09b4139806502e659d4a399492aceb520ca32891f2cea232a1dfc305077e01e48f8567d9f1a59f4a32922d2b2b0a8caca522da8ca520cabe8625079e0c149169675123d59f618182751d220742acad40b212e565280bd465060a0bf480b56658c5e57761e18720ab9b0c0cb325473833202da151c687060a054c898949284cf242c60c95cd28ca029429e81ff04da2c249eb81310d6a51cc13383cd053e0c0c17e82d7123e22fc00c8a9b1585099e31485210c5605440ff826d0e3a36e45848b1d07f2099caee892b210625fc151854ca8e7029460c853d03fe09b448595cd28ca2c249eb81312cfa0f3418182fd28e559f6052853d2cf72c743db5679ac4a1f72101c203058559de102834d048a0742b3ad6570fb9306629e80a500e63062b39c6290c5614dc0a58064acdf519418186e904d2518c1e692d307ae0fe4b3755e3a8ca578ab38ca03086228b2242c4f5090959beaf18a7f150a3ac45454c19814a14f4a7490371ac6247c08e81311216232cb2b87bd1831595e01b803906ae0d7c1a98926acab05441ea4e478f7a0dd472355cd8a7a0294a5081feaae70c143db54c595ea04c427695cca7af14f405280730a7a4f5c0528ec91bce55cc9e5853d27ae02947648de72ae61c0c48586e928ca540c3db8305202d516e2b285690dcd4f5e29e80a50e064f5ca2d9396a9431014415546384d20742a2dc1530f6e0f04181882b123e233478080191162233c49187490e4e15e497253d7814a14f437494f51ac60a9c31493d727ef1edc9f4c30329fd405e80b891ea7af1edc18194628a7b1644a6287010b321ed405281310dd21c1ca7a853d23361c6c01c88cd006e4bf449988b10e920d5427187d31be6460a29ed4c50b221ad441880610e0253d438385990f6a1604052890b02621304374853d1dce209442887e70fd258ec9fb963b27ba038402493d702a252843169425069e199c80f8ccb27dd4f5eb1d93dd03724e74081834f203e4f46a1791a3a7d229d280fca7b148e29945059093137914f6a6285910d6a20c429e806300c21c0427794f50e0e0294485813109821ba4874901f234548061718e26a3474f7c9ee85912a161ed42c0963b2a1e4ee4b369657236e468c0a883cf0c5a0f5c90051b7a47e29f28d1d1b707ae16042c8963b2772595ca8787b5234648063338eb127dd468e9ee91a3285d46de3da83cf1d22188c9eb945aa03f1644a85859901c21c1c35a87b50b02130437491b72c7659bc3f387e910aa10840dc8e91273a321c6c98503298e407c9e84503ac76140a80fd01f24023ac452089b721262812900ca4d2caa29d280fc3ed203e4804511566f909621243428f690ef943a62cc88cd25fa24cc00c90e9119d53fe03c807b00ee53fab28ca870e9a2a3aa69d2891409533e5158431140153162cc85910dd2531448594d32ca21644a7a80a5233651942c886e9152e533ab36d3d114c559a6b1f8a50aca316442cc86e92ca2531648f892f119a24cc08e94c4aca30294415859129ea1ad4098919b27961ed4b2883d503a2188c36c884eaa631fec51592af14e9534ea0585990b221ba454b94d30b22242cb34946529ea0294374919b152e502ca98566baa7a247cb2dc8cd2cb64bf2b2cd659003154f63da953cacd316442cc940b0dd22a5ca6986b50b2253d4052919b152e20ac485940b0f6a04c437493cb2ca20f540e8862303e2213c3a494bb223d468e31693d702a2468ab33c06507f24a9ab32c27507a9598e2fd84e318e9598617b83f72801242e48585911b1e0292717c5790e9638ba485cc3d1215597e48f965d919a22fcb2dc019126659665f688ceaa7b003c101945aa7b3190c52751b782a21a1ca9e51a3801e083ca2d4d07823a341a485c0a50262468c6b18bd305ee1ad49ec87010e0e20c40308ef7121657c49dc93d121b74ee4a878d73aa9a374a485cbd305ee13043db963b0b0246dc86d965103a259645be8d7301c6596c53c8a6312162912b2dd63b0f7e) (ReplayFast.packedGroup 6 0x281a80fd01f15fe42a4521542f8af228da80fca8513da2a6c5a041c18d6a0efc05f82670a82130437481c10e0e20c402494f50b2e379c318816b02a20194a3a9557186e10140dc90430fce1fa48da91a3203e58eca17501fa0b6407aa17d461285d4a9e8cb82f71ded070635a83bf017e099c2a081c115f2195c202904310ba4a9ca7a84d50afe51d42cb84b30cc218c42b5815100210706a4183bf017e099c2a081310dd25a34032814b02ee22ac1e787b506060c1431894bd0a46148413980772106003c0e0568d877e099c2a0905ead172a2c52a8a87148a29e454d85f317cd5a261df968784ce1504a7a80bf09aa165cac95675939207dc4fd55919c3e1b4c2718a3e877f02fc1df81312b22213c3a485910dd21c1c26887b7014a0c0c17e8305231a4f3449988cd117e22c46f9c4e31be50efe1338651253a164405f85410c6604c437484d10afe029448583bf1bce4f7cb3d946102a6187c0a893b9288259bc3e0807904ca0c0cb3a566f8cc213bc2b59355001e25fc9a3954d2d0d531696b82f7051a5312ac8d66f04ce194405f85410c6604c437484d1014a242ca05909728ca5644328929d04da51d430f82a326855a1e4668d1b119d59bea4182670ca24a742c880bf0c6604c426086e90d6a1344052890b28ca0efcb37967b02a6006446790971a9a364a1dfd47504da187c29090ab20a60efc1e8567b8c6242ac8298305297959d663183cca02f194494e87210c3e42ac80b9052a0030a3c39043b9a8c20ee2575ca5113da1f0c96d43b994f627645418aeb14150c3e4e98a75140a07dc9f542a3a58e0f4205fc30f04ce199c3198131098240041518af90ca221440038827109210141478749017e2b9c1dc8615ac7618543cd96130f8658468af89e88c2b58ec37496750c2a59ec3e99610acf73f5c67e8a4caceb297c7ea8a48ac2358ec9f88cd1146e346c52653f1947e29cc6708a4ea7a3283c5088ce1142d185653a941f27e10a8e133854102620c3c80093d10cca05dc0b8805f0d0e1a1430b86150c66130437486b50e021c1c3db88312bfe005400895ed054651fcb1d8d9329b6140e3df943a85471ba4b1d8d93009205c40ba86670c6622ac17e82bb1e4e21243f3812f0a06536c6d282a2ab2f28cca8f89baa7a3099c94e8131061e186430a87010f6e134405290ab060a59d261bc857186d400613390011e6a194418786670e024f74ac394792a9a4f44a428832a7a3099c8008651061e1c0433386e915f23cd4ac394792c761c1c9ee86190262130482982fd27a156164de951f8bc232ca800c30f04ce185c30a86670a8204c43808f371e6a1c6ca8f84d52d0e4002a8fc2670c3204c4268929d014a42ac82983051e61546650789c7147a27e44ad8a22a93b294c5428cfd14854fe6aaa8afea19b21740034aff95321f6a1dcc6850d0e4b64008430f84ce4fe457c90cd15fe0c3c25986670c6604c437486b507721a143438011293a502c57d549d8eee4b643738821056e561257dca97293a2bec6fe8a5f290f345c51c4afb94a2293cacb8a3687730c3c13393f9219a2a5c57f84b3002e199c09886e929020ee4a43885d000e554c381947929762beaa43caff04ce4fe479a93b5026215041878017096643341dc827f29021ad457c86150dd22d9c14f82d70e12554c6b493848773520454b8af90c32199c374840520a62c6c82182fd276a21749c294790e12032459683b89637101458d543f85ea547a9fcd0cd2c222bfe187801704ce185c33385410c6604c43748ac915ce016caf6874900221a1c0c790cd15fe494c4c1805f051e0a2c332957d1713520426086e9169a1c0c42e95532836126c1ab8397171237d49fc4b8997122a329fcd4810fba28745038805087250fa57fca970d0e5204333826d15f24fe48aa8afea19b1344187c2670c32185409886e9014a242c1878af90ca21edc855830505fa24bc48f93b32a310c3e2a0946509aa186430a929d20a60c1418750ab860609a41ea430f8dd21edc18182fd123e4ecc866426784ce00542cb84b521560c3c31451178c0246aa855c82b0c5e0a9c3db83c1222d0c3e13384b50a7a521c855830f2cf557fe42a95058942531e8858848861f1a1c2cb94e3002a3d140308139096a51fc00b84c10dd21ad426887010e0e1edcb1d8d93061e35a437487012a1623fcb1d8d93298e0f94a6cd47f2a250c3e17086e9060e5414b2494d9061e57fab3dd0ab04ce12d429e948702623cd4b3d550587320a0ca82567b8cce4ed4800c0170e0e1c0410c9001240a510aa57ca1f151e298c3e7806ca76b15a43bf50ab84ce12d42cb862f02960a9c333853d290e04c4b3d90ab295e1a1400884d109821ba435a87010e0e133c3db8de72c76012403282f707820f2c6c9950b053e531c15a88490fce1fa48da850305461fec39393b4a9af535c516567b84ce12d42cb862f02960a9ca5786852cf60042a57c267096a165c153853d290e52bc3338597002215a4b43cde7200312cc00b949b20015a1672693d6acfb4f74ae1567b8d6a133c953d2c7254e01928aec2fd22b956ae88b95aaa90f099c25a8597002a59f4b3d862f054e521aa7cc4d1212e53e2b41c9fb18fe26b2b40c2d5093608fc1614249849220cab3ec267096a165c317814b2cfa59ea95fc82b099a4afab3fd55522395276a4e8a76acfb)))) (q (q (ReplayFast.packedGroup 6 0x5194a4186e909f627c47388a0889f75194a41893b09f51216384866102621acc24287470a76151429f8d630c5a18a40a8859709de15acb3544858e1209fc098806307f20a5c1488485229239a4151448584fe0fe40988291223e0a5c02f870928ca4f7c35887250dd212142c88eaf0c66562caa68a9b148a31f45434eaf8b8a16fc06e83a1024a2164252448584fe1c24064946529061ba4a478f5c84ff4f7c09894830dd2121413f95092d121d1c030853b0a8a14fc2108eaf2b9659be333967cab97358c17e862d0c5205442cb83c92b9659bab44c291053a3aba13fc6e904fd3abe9ef948305fa0f34a8484232ad909fea3293df223a2a145458a7f04fe3aba88ed46522391216a3294830dd212129adc2fd26b543968728a8cad0f4a74625567b948a190c51b5493a9262c2257fcaff291558e652284e314c551ce1e3851d0c61301e6038824a45b362c52b51bf88ae115400741318262029435f870903d246fa73bc07b00ee01e4465824d1ced46fe57c93caa293108c9ff511f860a46fa82fcbd303da2be2098c0a50dd204c4a39914920be57d446883050b32054c88f805b2afa146c916944f03364d52afac5972bc545268a4805b2afa146c3128523123e0c14afa922da45a465c1e755f5a89e066c84154738606466c13a94f90a36148438e81e300ca1e040a5944f2b9945268a485970b32247a8a4d5e3223e247a82fd483014a1ba482f82f70d7e07948a487b6a0bf04c4374905f00b655f4291922d0846513c0cd800f1be21fe4a94522d80b655f429186250c42185c28d95cd28e648b282fd4650262520c37487db2c72165c2cc95f10a42189cafa905eac735194a4186e90fb604c405295e3223e57c429086bf20be078c0ff929d152d417e03b807920bd57d613a95cd0e3a513c3c0511f860a054ca808b090c625624a27851b0a42019488f800cabc7148c25f871b0ace55f2a7cd19b04ea0744290871d057e1e02098c131151e352ca4184fb151934362cb859911a113ee5418a7b15121d2c35283b50dd21b343c487db09f6291a098c131014a343435f51498b2e16442cc9148910f4a742e24131aa9a4f7ca4194f9110e04c2ac0d29d153153860f4929c92774f7caa941318e120294374813123d21afc0f4824329c20bf43da95810c5618c494e853910b201940bb849d12765a2aac0c2fd0782520c73495e2826304c4a7054eb8b2e18ac314814b0a2e019254dc633102104c6384946527be1ba4ac094d103be57d41ea83cd02a6052c1eb813100ca53ac2cb8a9b28cd53ae46594eb1ced57d613c947b0f6d2a6e28b8a9aab031c24052910183d21afa54dd1010c5124ee54d893aaaa7199cae1550182a62c2482983cf0c624a740bb85390cc953e633394832bdd534605286bea3a70fe47489462817f257c05f81eea35b0e5c9c7511f832e447a841c00d210546362cb859900ed447e0ba80b6a0bf003c008800d268e179c46650419156199280bc2fd23193a5ea278e969baf46b40f74cdf8fb61f8c3dc89d706fe26ea60ac5bf19be17125c4d05325392bfe28e807a95f714740084aefa89a2bfa30ac06320bd0b765188d2513dd099e69483d3057209e2098c299084103862718a42817f0a641e840a583821c0407080bf0262070442580a510a6099c410865115f24e3442795c10eea489435a8703187a0b7400b84971bad029609881c1017e03849c6884f2b821dd491282670dd21854a7c80a48c2b15043198d49092e30f42c886310f6e05441818df12c72420a24bc5970022054431840e184ce185432881c101c2029425986570b2e02fc25a8631002a055454b9481031201f403f801715f2150431981310dd21ad438195531ad2001c844885d270a1d243bf8ae70516126c5c483570fc656ca070c13104ce185457c968f080a194432b81c1017e150437486b50e06410c6f394f509aa2174318801523a603843db83cb053e125c54b93a726364e0c5298a612b6657d2485c579147118560e080bf04ce04c437487032d0e164494e84d1014a242ca4086150c3e59ec13690168c2b099cb4381c109a202942c8929d017e18c4a3a815327ed0efe4919639123d09fe51883ed13dd070605f813115f65a2457782672d120efc0e080a5017e165c57d8657096a18c48158541186e1c1c00a815500fa0b7400b807f15f21ad43198131098255f413f829f21124f74a2094c92a9a30547d186150726447c3e19040a23f01b4ab38a130876269a57dc1c1014a165c25383bf017e04c426086e915f6502c54b884f0e925344a808d692b0224444ca8a7714a6290c5308a07223e138c2c18ce10ba619c458c558195fe1e643dd8a4d14922fac51b5501952e502ca5d958095f70704052801504ce5a2432b84b50b2e02fc318815500fa01fc57c80170d6a0efc2a086330dd2520cb48957d10ba2bec00395b32aaa5402b48cb670e1255f416b8dd6ac373d2c62a4c799432288450b8a0d18f227d2ac9c0492c3555964e58a5b14ba27f40fb8e1ea03f559450e41c18d6a0efc05f82670a8204c40e0901f1062212ca7a859710a2564ab47c7b50c3a414ab46c0790ef9407eb44826715f210140e0954f0d6a0efc05f854102621ba4a7a84d50b2e18c43db82fd0796213c14f8749058a0bdc54b940b203d53465428b2d14a1407e80f955529a1555e08e8a770faa) (ReplayFast.packedGroup 6 0x1fe433b8679159e219c32483f1102931e6136806496532be40ff464d8a36151a1fac3f50c992a869a8834e8fb7018c99044f5a5f250d496f423d86f60df44d041318dd213d200dc01b151a08f40e094830fb62a8439c81310d7e0914a0881e903be2be4929851b28392a8600d8a8914f607043748a830e962a8459481eb148e15e487b86be9653006c11e87db1542554c5058a7b15061a94544874b29061ba459089d89543006c54694830dd227cc3de8dad148d1f6e00d8a89151a08f40e09483148e1f6c63c8b5f0e8a221c91647dd81a644923edc01b146a2a245468a7b252627ca122c7dd224d006e11e81c129062a843ed87390d7e006c53b8a85143a1d4c12281df03d2494c57c851b283a5142122ca1d0e7209149ff806d13de257c3e1872114a6146c328941c848b514450e401b838208f43ed87390d7e57d455094830dd22ca40f581df03d2091c122925315f2146c7c6941d00ca05cc0b781691ce24494aaa801b1cee2014456960101fa04b200dd07b003641a273bc833106a199c211862b0b3239da738c51b00ca05cc57c84651cee16642e2967e9653070411e87db0e721afc55094830dd22ca473893ff881a449e0f68af91f1939c639c895f0e42146ca0e8651224d2ca639c93ff05322be459447dd85321ce40f290890a36494a3edcaa10fb65214a4195b32b851f6e3ee823d0fb639c4aa9c2f50702103419486b303da50a657c882a9ce31f743ed82f5047a07043748e7116be1d0c3598745110e464c1ab838520574d843f14e718fb608f463cd3ff21121954594c85d10491f6e3ee8aa1290a08f4a4187091ce230ec0e086e91652570c211866720562d7c40e909718f21f6a815cc3b038250a44158411205608e435f502b9e4a40ac31587b51c6d50a68808af89ce308f437494831ce21f6caaa940d90ba40ea738c85d20762a6263cd5550b2217140b38c4a8fbb5534550940d154208f40e094831ce21f740f58dc516be1d0c32b8c792abe0e540b391930f6a266c31553ff90ba410a3eece71154208f40e094830dd24ffc5af86b30e8a105444395470fba1eeca148a10aa8f0d5c73f8f76a85355346e7926b13f531e6aa68c78a7ff5534a4193ff1056103463c53ff95f23d760f686be9d6b286c6e78a049ce308f4a4186e91ce23ad43de94409d6b07043748eb50b2216fc2eb8f5c9d6b1ba454c8f5c98f333ac63c4e718ca24fe2550c23d02622d7c3a186b30296101c8218aa1233250a45c64aa1847a04c45af84070cae052c39c87450e4a520c3748e7105fa0f4c1e782b90846115c89593ff001e42fc75a8801154139c6aa694831ce254a65428c7d148539c673887971d6939c675a880113d639c45014eb59652570c33384231d6a18aaa84c42b18b908f611e8a471512352c5468a7b14ca179c56d4fcb9f961eda88ec5232bc6473c13fc63102d6413a11ec23d290609fc53b8a850ea65154ad98832847b09fc0e086e92a1208f488e94dd0f72164438481eb28ae291406c89bb1b420df45198b350c9e56c4a93c53b0d7d511e07e80369543511c52e423d84fe08f4550500b8d661cec8c94e7f81aa0cc26b8c6a70d992ade2c88ab69543542413f94550382520c374870903d6549c81c86bf209e221c6b881eb20721afc39d87db0fba2a84ac0835706ca402c3da95292bce39fc8345529906633ac73fc6671cfe557a6b8ca0f1ae2286aa93d48317da55343ed8dcf15412fb65078a17143628645f68a12aa3b30348eb820f2ad14476a4186e922392c4e3928b129ae335c45085509a9061ba4a32911c84535a1c94e8228a98727841af89f8a91f278c1af89fa867b0d9c19e54098b32360a45fd2fd1b0622fa443c591110d48068c18d83124d221e06d8886a3af072c606514987ca0b941d9511d95461f6a757c37506fe268a73fc7790c55070635881c098930f94624427fa9061ba409886b304fe1cec827873d22923abc0a590e905fa520c8a4872523ae39fc5468a8b223a27ba73fd4832292519473f9678a1d34b1c9ad4e7fa8ca551c0a5872529061fe490086671cfe0f4c38b90e8a403052c31687130e2e396c211951ca3af51943299201151a475c5455201952e530a8a4c14b05ee465c7ed83d31df21c5c33390e89d5f04c413f904f0e7a1ceca32814b0e4a520c7578a8d151627bc8eb9149258e3be433390e90e2e14841519105088a420a8a4ca8d223b3ba45184eaf8296520c374911d258e3abc77c866721d21c5c290852305460f4c8828423088a0c0c6f895290ff24d52874cd630c5e1ed42cb83d3079e09d4211925b2a4d3be60ff862d0f6a1c5c1e94eafa8ca520c37495810fb52c3629f92550ff229e45048a330ea646c229fc8371066534c3a994ce84ff04c4359827f1d5e0bdc33093df29061ba4384950925f214ec2a2853f1ac63be458693ff0c52572c21185972cee247a77cd5531df13abe13f81310d661ac43748709199e3abc3a3853b0a8a14fca8794092a1e198477c866727be520c9eb4ef99ac618b431481510b2e13bc2b5953d2cb53abe17b806326420ffc148835707360f342118ef927fd2ca6aa68b289cd30fe427dc291079912169008a0684ff09fc9ef813129061c2424284432d1254243a3853b0a8a14fcb3782fd0dd2572c31485972cee43a2242c48509f62c36333948312772a145868a8c89f7)) (q (ReplayFast.packedGroup 6 0x6c09881c11516407c3b887732106560cb8097071f9e580a80fc13114622a2c0e08a1d003650b4b80944d203e473c56f862b0c52146c8ea87252201407e0e0942d2e025134098901f151550b6098801b2df2580a80fc633203d4e0657c861b0e8256da974d1cf2ba618aa880d5ad2c0e420a577c45108a6420a098caef0262070488092e92e225a349fc8af927025c5c0f2960f0ef94fe63a281e30d7d4ba68808aef003604c40e093810e12211c7ae884f0b32165c3da954f25d207aca6086bf0e86207cb9d8e089ebb2be440e8f5ca70344042c8934b952e047437494baa2031c2400d8aef026207049a597112e5a553c3748a992202119c315862910822ffc2b1877d0c064fe4a1681eb2e5e58a45c296cb27015cbe54c9736a7f3047499c93f8a203440457756c98ac6149a9a5caef00365cbcb64934b2e825cf2b9dc82b16be1accb9d4b87a24a221c5af8b8710555d063158aa30dd2213c90787b72c5236f441586b32a8e1f8ab9fcd1d14e95cf65519730ae672d7c41586bf0532105a9a5d72f0c56006c098862926965c9457d87b71b7a4f0c0308526ad93006cb978aef0c56070437497332d92213ab9dc167065d5b260e086e90036553c551942d182a180c0f593a7241e2ffcb9b96292d924e02b9cca5d215e26d2b9bccef27015cd60d589b4ae674d2cb968bff2e66515e0f59456ae6704749fc572f95de070457c87451eba006c577813122025cbc3288a972e631ba49c1572f8cae19549a5972504463dccaa0510195f21d140e09100ae5b1944b67568d8b32165ca44968ca5d35c94974803700722d92974c3830f6a077410292e8ae57296c3a58a5ea98301fca60572588be213a7b9c07f002a14740aa863082632bbcb9287390036070435f82452a9e047437481310b223dca098caef2e4a1ce40e086bf048a257c390851b2e521944aaa8130ae533e3431582992e4f05a4032413195de5c9400d954f0e72070435f824502615c96577811d0dd2070439c97010d7e07ac9fc57238dd2537ab90c9fb13b631644d24fb990a63ee2b8fce772e3b146c38d571b95f2186c65241e795f220840f392deae330e1408157178b321ed42b194890c5a0794ad557158e961c9c6698a0cae27159c2b184bf00f55c4603f807d0ef939863b88e60ae1f1ba4a1c4e57823a395a577caef154647ec9dc570d8f6e36440e4807703de053c30a862aae171edc9bb9709a39e185413f57078b2209fc39e90392e0b0a345734aef8382047437487092e022bbab81c725209e1c4c40881450c6618b213fc523239e09fc9a657018b225bfc94e9687224a18a428d8778adff07a481c56818d4e1aa44328d67030e1732b3dd6692cf65914b21911b195d581eadc960700f147a638482d503822c04332817102d605dcb40849b0c621c5c8f45575908e213c2298451091a1224b6d896b001e003435995749d3b020429096fb0e461c6c13b873b002e15fc2778e9cadfb194c94e904f20720a3438e5563a222558caeb56fb8a423292b7cd40f109d5b4e42582c12da54936175924cadef2bcc147841c826b06340cb81349603146c58056f58efa213ab79c453109d5bc622884531be15bbe030854519915bb652a8a6319aa27c2b75cf17224a5ba606b8606adcf117403b93ff8b324ffab72ca4d2c7a596ab71caa327f95b860f6929d18295b7e29c8630a3f7047437491faa2931ffc8a4528185ea4a02b6ecc4b224a064c5ff56dba89e5b6638e96d793061afa5c4c30517115a9e29096a6adab29542ee8a62a7b32624b498978971318645c44cafa7b22a02087ca331412298c08789ba8447088c0088caeada711846f856d188b6520c03c42a9aa6e0aa2b67c5910c562ffc2e256cd801a0044b66453d8a4614f2098c11d0261221e02f8886ad9b5b0c49156c987365b2409955e3948a59ecaf156cb873604dcb64c24706615b1e22986871099397e2cb8e5ea65f298cb22932f144d5b1649195012d8722b45bd892aad831174a2c8011001a24ba47cc843254a18c20bec17d20911e163ab878511f22b3ab5fd5b122495af657086572d772bdc41456b98b825ae4b3f487790ee22dab5cc787272d5ade2fe89a2ad6b09b488f56b3900a20cab58c65510495abe2918078ac3f0a6414a824ea527146c9604dfd9bfa4a4cb0f4dfd93c637f44f256ad95c220aab55ca2b06e227a2b54ca2b221a285a76ac14b1daa4eb2922d24522f55a9e6528220ad4b49ec94e52ef8b2e166497756a384ea07429d1ca8714664e8c50f56a182da05bc19554638606518ab4fc30307a541160cd9044ad3b32e4530569b85720f3ab4cc787224933263148cc90c595a5e2ab8a26ad2b19cc51c522385fe488a43fc87f13b95a4e04680871302138c2825691a58e39c2b45c2f506995a2639288d6acff16442df567987fe079c17b8328acef288c2f98a24acdf204446b95fca69b005c9a641db83b609ac14f566b8a463292b2dca172c032dec51555e3941e2dec51155cb8a36466aac5c51b02ea0192a80c643125d47be182950123de0032ac0d3ad0a361c829d6c2f7275a0192ab4d0891051554e1368af8a9070c0c7ac5451a336306428d92c6a7ff0c14a8053b196f62872110d29d04414d4617b91971ce148b6044808b08f1449e0068e6ca1ef39c475e93b09cef42244154e71879e0f340a58c789b5b) (q (ReplayFast.packedGroup 6 0x47d461089de987f47e452e4b21937e228e4f591f913bd131e09892870e0e1ba445193cd098e2a1c5228a6309c654b4b8b8fa8898f04c494388a3279a2cd4b1d950b0e0e07043748b211d3a30fca128e6d11da25c45098931138627d450788ff2bfa28349e881f7098e130c65d80bd0186459c2169291030d50969e681310dd230fc83a8e6c9d3b4f3409886e9187e4542451c6e911462a1c5228a6309c61f4c7d486e902624a1cb1d88a3148a1c1c4eb8a6309c62cd479d94251c47211c3b896d2914704c494396cb166a542cb0296ed114628445078a0d1c62286471194251526269a711c84b108e3c3423096f291472cd40988707250e5b2ca8596050dd2388c4518131166a1c1c943950b2d96581417287ff2dda0704ba694250fd23a743b988410ee23e8c12684f12e16040472f9163006e0714b8186be9d3b04c4b65884f1d3a117c230931f278e45a44bd800d2b29509609887e70e0e0e4ca12877310821dc47d180ff0499509609883930e0e01244278e9d08be11847fc800d28495d36b65884b108e3c3421184610ee23f744bd560593ba278ca21d0d313bd3f2ea8797091f954a1e098870703822cd437493dd2e9a1644a2192872a4a5c1c3db82ff06025812ba6d3dd02621c1c59a950b29ee2cd4098870729cd53560fb94d4a9cf542c9ee963b2c1601b4a73974b8ce64f42ba4d26d06a55c06b809283a5062862ba3c5bf2e8b18ccb13574191ae27cab9dc36d167d5bb6b3495d6ac972bac54455d9950e1d4c54755d380fe57629dfd6ed1375302e52f8a5119aa26da59ac131181616440e093bf2e764efc0e08b35181604c494e81ed2072574c3f483992d99574e605929d038204c40f690390c9e4efc3838b350dd25c3468e967b279a1a943a594a5aba6559268ed3cd1a3a286a9dfc1311816070444397410dd22cd4383830f1fbe592ca309745277e38c4a5257459506374c52e57418382413cafa573b8b7e5b743f3884aae1b372c14185b906615b364258847298238527efd54d0e962a0a59acc0b0b2204c41c382f503821c1c44387db253a01943ee85bf0fce180459a841d0652079447780370a2e406259ac59105ea0e1c3ed929d0b7e18043ee888700ca3f7c0f286bf0a762cd27efc2f5070e23bc08182f500fa113410c8fde9be71d2c5f54c0b8262302c6f98a1f27721c1c4eb97171466545c6108a08aa2f1c1c1c3973a9be7302cba08df3164304c438386e9164221547114b2182621ba438393cd108e1d2459095172b224efc0fb94a52d8b446c4e85513949e544c51b4df398165d04abc87710ee61d2409881c10e0e4f343748c3f1cda5b1450989c313ea37cc50755798262211c3f49578ad8b13c472f87ff0f7e190c40887250d7e0794b6296cd0b325c32abcc1310382211c4278e9d0fce5b6c278900b1cbe1ed417d82f900f255e2736d641142130fe42a8c3f1096211c72f845308a21d243b8800f001a4d1c8b78e6d1be62332ba0cc0b02621c1c37483872d965cec711d7411c461d2c3938e31138e5d0e6698a22aa27446c5244e23a8fe293c71187bf2a255d06a3f8a512cd2140ab9dc2f50382402c6b486bf0b32165cb9bc1e5292d59eea778a189817302c9dc8c0b2b692c8653e86a5164156d6a3f950f27e655fcaa695b50f7e374c52455b5acf63532abfd3dd236e29729f9d63b14be507c26c93f2981704c438386e92a3a51846058a8714c629144eb8a8f2b6a282288ec2f90109302e09881c12bea1acc827873b2a3a1c1c605905b14ca291c5058fff07320a0c849833101aa26f2605c1312a3a3cbc6058753038257d4abf87532a3a518488687532a3a0704b9b911d0d1a2b6490057378f6a402c1cc8a271e962e6aafac6bf2bea07b40f292530a425cdca3d8d8300f15cde3c096d8ae5f2924339817e9817286c52f8c0b1409547638381c1070e0bd46b4900b0b32165c35f951d03ca00dc5a255a399a628ca62dc2f5070e4f1c5be8fdf2b46071407f8c5aae2f215442588470ee25bc2590c9d316422812b80c8551096211c22884532de71dc492756cb90aa30cab63ca4109b224faaf4c4d92bd15ac640287b2ac1f3bac5044e4f8872393ab03c1c500712cd67e88b350c9e18b480c815503262df24adca2512b62842ad0d5a11421574e5f59518ab5b28944adc9fb12b62722ac1c5910ca2119aabac7432d6152ee08e87b2a9475c44b63542d86b627ba936c62924da18c29e2c0ef0679407e5298cbf15153f3e80f8a76826304c45218fcf14fe29dc54286e9203f502c9e24fcf838204c47e7901f0e11440607f8354a03f1ce435f96ff03be2be49a6891f24a6166428d97289f9f1c240988fcf0b2e166448f8591289a287454587ff0382006c0ef86bf203e1dc43b997032105407e0e08fcf0262165c2cc891f03be1afc3928a4314c2502c2c8944d14a6287400d86e9203e3a74aba501f8bb6528c5454fcf8262070400d901f239e2b7c31586290a363f3c3b99083029e0514a164fcf8036407c314851b0c562b7c8e78fcf0262440482781452976420a80fc01b0262407c3b88773210618cc54581c109e2397c6c89550a977114442751e9aaa22a2a80fc1311f9e006c74e901f2de6420a80fc1c12dfa006c22891e89f9f0704098801b203e1dc43b990831f9e473c3158629029e051428d942d923e01940f190389f9f) (ReplayFast.packedGroup 6 0x74c2cf831281eb56bc2ec813119c219c433a8ffb0f4e1bb427185830fa616242e98beb01ea1d5c7d34ffbab5e0f64172886b8bb221ac7fd8e2cab5f0f64b814fc18262542c23f8a5513e229e45198a87143e298c4cc8959122a282452295af14c61f4ca858a1f13e2291427186ed1f5218cc8e78a0907b23f02ad7c42506b20b942ec8ce10ce233ce71684c319e53f06baf8b3291ff165c599447f88fe2934b2187bf2cb511fe098847f11fe39b61c38d5985ea35a494585990b2e5cdc59948ff826239b43df95af2bfa28344ee88ff0982356435c486b89c6160c3e987b3062633842e986a70d5202f40c28fc08a0703d4354886a88ff39b43df81312ece11fc5068a0f143615e437688ff09821af435c81eb0e4a33c44e1447faece39b423f839f2c7604c4281976b13fa289c610975713955dae32187ff279a1efc86a8a2f11e225d449a8a2313ee138c67086ed05d619c433a97698b061ecc65d85d30d4e1aa404c8b1910ca1b4c3ab8ace8a07190c281447f9cda5da451389a9144611fc4fb5769a1aa39b2281c7ff0a055d9e73687bf026256bc50689dd13ea0fb447f84c12ec31af4bafc1d300e956be73687ff0f7e5812736c1312b5e39b46b485990b2e24bcbaec1e5166539b650881312e8a5d741cf8e6d2eaf07ac945904b16661ed439e827eab5f2924b1d81312a165d7cbab8a512a2628dc376942f13c6138c5128a112b5e18cc8e7976116655d96a7a9763abda260c390576183a60b941ef8b3f062613fc1b680b90982272435c81df209e24bc2cc80fd0602052405b5757942228941ef81310c0a2944bab87f4aebf278c5128a11026227ec1ac975d2b5e18cc8e79239a4722ccabaed51314a15d6e5088a49144a32b452b5759944a295c4f1907113595d5e1c88b60a9b32894a8583df29b15d56a60884eaea705c40ce5751831a06eaba7c9a9084a2692ba6c7b72e8f072435d5745abe627ec51289ad06c65c32b84d7091b215c563ff97450c55383631586310a72149c9558e0cae1b289438789acae170e1c3f8570385ca2fbab80d093141542c621290b0ade70d641ae89a8addb28944d695f313f62924858c2eb216152c61b1842505d652c2b72c7ff197d5b16547903f2d6558163219626ac035b9453c55f585320192715c2f50b32165c8b196071c55577e053816701bd55ee17087b12af555fe17284dea34f469c4f8557b962a0caaabcd03f127e2912a9cceeb144d525e5bd8a24a8e3285cb008a78a80f1fc41d284c78c0a1fba098c131098e3d2c2c8903b0ca21f9c2e08c4b0b7e059c0528ae12c8d3d2e26381311e9651c442895752086212c5718467104a165c39c8b5f2d9238540b49406a8e304c47a584c710a2410c0e08af910460a6435f54539426289c83189aea84b214457188250e2618b29f9d73f1435302e60589eca67f418c8b452ab802a1664b6486309e97131c09883b9aade1c1c37493dd0772592c9558a4d13d21f0c7a552aba9921d4c95589c3141e42b450652ab80da577c4f287c314914a1e51b87c313c10ee69ee956f0e0e07043748085250e52149f983b92556533cab652abaa9a52149ee957f0d4a5292943c7392be93d767ae926fa08655d484440858e0e07041c382f51ad216642cb949705ea0794042933524bf1afc848c0d516bd3d2e0368a169d3b20145e44e498c9a39da664d4451991346eaa6910c966b1d4c9554b21946a289c8348f4b0ce6497a263c131098e285c53a8a790ffe2cd459081c10e0e346c4f487c107ca4cfc4e789e9142e0f942c887b71c922804a9c90eb14553926b6592909a3704c42638b35038229e453a8707139e2c842c88a171ad2280468d83491455346e42a839910965b74327929d03da5c32590c131098e29e450b8a7b0e0e2c844f487c11c920002590c4c714f229ec590954d1ba6296a59ac4c7166a27a45efca7917be285a59ac4c714f229343df8a752c8649bc09884c714f2590c59a81c1149a1efc50b87ff2a2e55e43b8881109e21c9472f86bf03ca22fa59ac4c7142e29e459a89e917bf590c6144b35898e29ec53a8b2114e629e439385a314992c862638a1714f62c84500843928c229e43ff94529643547409844c782621ba43839287098e50945908a4513ae298c27185e12a5a48bc79d4b21966a509470981310382131c94387070dd23a74a3f94411a362f7cb3d8b210e4e1d2ca384bdf8262164437488551096211c2118e150ac618c409c8bdf142627d450784e32e01346e09886e914be290468e8a7d10aa346a74ec131250e509459a8e130382131c2c887070f6e3a74ab287e70c02212c21190912af555962c885bf0b864a74054903903c60c1a848d0912db954e62c888551096211cb6e845108a61dc4329800f2a713a768a888551096211c3b88e9ca84b04c40e084c70b221c1c3749425148a275c53184e30bc23cec30085bf0b864a7406693b92e0e40e40f18922a84b04c40e084c7250e5b2c3838b350dd24a44a3f8b211436270cb8a8a1896431ba40988b212aca5094acac9c72d8a272aa12c7c102621644aca8423284a212aacacfdd29ad55963e085910dd2297c5208a7d1a3650963f397469a371f4c42387491a352c864f68fd316414a462c897070f6e0bfc1809377205a22c445688cb2d9e0db494e8b3f03a640e28fad3cd2ac93a764ee89bf13b6))))) (q (q (q (ReplayFast.packedGroup 6 0x199c566888b0f82203c49f95e2959b1ffc17287c1144a536461486330f6616043db9239152a0bfc4978acd0a7948e6512830913f659041ac870724725df600a8017060d585600782ff278e5852a6cc309101e5362bbdc93f141d5de6407964516f6289abbbc55714ad32e63ff82e50f8232e22c6c58d0f655dd6a4287b2aee71f0c06186450b495a7607a8a53143a41d407a8a1d06123d2cb4e9771ad8a2a2ab40c7ad2d0156be3e195aea13f1aa484f54cb905e532a954c01325515dbe2fd8cb2970f3d745c353e9860a4fa29bec65126f90076044801ca617066c985482390463b9a9e0c6ef278136a608e8da8a6df0c049b751a588024692620d03b18810ce63e9833b01e603c419c417d8bb205f2bb6c7d719715a063d09680a6031f5c980494fa4c2253ab70d3e32ad9427e3eb909e9bd7017c6f54ed59daa0192b3ec5912dc14f5e41793d6a3df054c8f756358f9e2f229f6c38127d955ee3ce957aab3f1f0c65d53a38f9a4e8aac8c82f2cf954c63e0953096ff542c5bf424b823a092aa1dc11d2c693d7e7af943aa5534aa40ac46818f9e1a027b2c5d91ec950463e9959099bf047466f52af8ff64aba133c2f704cd474e18191d2a6fb567cb144c1b823a306a48bc11d2821007600e8916a61701f49be482390464c2a578c71715e1413617b904c9b570c246d54abd823a2af26c5c11d1b151d963e6876497df1f0c5f743f58f820fd2aa3d5471f21531603194c4ac8f16f4b235359802e4d62842c7d52109328e2f88ca2a3431efc8d0576b802e499a94ac11d252946c63e891b0a4b3179492c50a38f9e428a601c11d180535861d88d609fef31047fb4c57823a315ab68c7732da13f7e3618fde890312048e754378ffe50da6cdc11d1b355d9e3dd8d50a0df0474837528d8a8a4a32b3fc5e11c0949762c8925c97f31f445fc51a585ea46928a1c48f22853b3e08e8ece991704746454b41823a2d023f0c11d0fc11f7e08e87de965b0474596561b8762586a189c46f062558a6328967e954b0c24552548d87025232a2ac56509d94cd617c9334a477020491d519f8b7a467a1e0c3c12c512e164179454831306245c253e3905e4f8a8acc4b522b1014e14e8052aecb229426457598112022c23d574b8e721aea7b2c7c31ec95cde33a972f83461a720fcc1f90d9d5a7607a969d14a51d96219876510755c5e3af81fd1c3d5a764f787c314ee29fc352880928160b94b4e44679492289459889e281eb03d4233970382625b1639c96a98d72596ebb286baa82f19cc8d84fa78e72091435d44679f4e119c07a88572a1255349ee96a901ea119c7d388572a1255349ee941729ae44345098a192236283ab25c7b50b32165c47f960703be00dc1a8561791fe18a4a7a86bcaa132994a3eca7b15062a2488d8a46a82f29f426c81f4a74310aca295065ac2e280265fca17197e284a08fc11f11dd256e6ec8a4e88cf3e9c07a813112b60c54b858faf0fe20e44b2d882508ce20a43da8599053a38d420b93dd02d25324b258e0900fe0204234810306aa41940f88a17138628643778c8ea0cb4f7403697590f8627a44ef950913d5256e7d39461290a03d409887f12ade49bc83283a728825324a3e87c312b54196a3094172c364e844de906513e5596e32a865716be3022a0bca111426505c51089a713ea19cc8734fa781ea21447d381312bcf3ebc26354259fba26827d3c0f502622144571884b05823e9c92184630326509432a865715c23022a29d45313c9578651289e320c626b27d3c0f5026221443f787f11f4e5b324adc95b14993a0e7418a48a9cf0aa450689f513861f5402a4e798d7239e425f53ed83d64b7c2498258a71f4e3c37a86ed13a54e3e52086ef138d3f2e8ca81eb04b2095416a821c9a1b216c3f8459f8a761ae207ac1310b3e03d41cc890727ba578409880f50b3e0e6448391951a1a296c52f8a651f9627f46b48a950b2e24ca89ccd4d14b93f2e3a991389a1b04c407a859f073234347e59321a7da374c17a87492a9a35a47688597271e135499053ed87323fee7158d689f97501c686c13101ea167c1cc8907232a3fec6868fcaa47f07ac96f519583ca46528fac7530dda5cba7fdc13101ea167c1cc89071e5e2884a7d8a8914160bac52b86431a2a26744ae891914f64f749f68a470ce219d437684e32ed10cf60fb833c9ae7150435c459f81ea04c42cf831510aa4f74af08d73111627926b9c0f50262167c18a88551e5e4f746b989e913e648fc4f64d7381ea04c42cf831510aa539c1c687f50bae3fecba581311ae62a546148633239e2ccc0ef95009ff747d4510459f9c264f34a8580f50b3e287c53c8a5514c628242c18ffb2bb25b127fdd71728fe389c540459f9ff6167c50994071441167e7fd950b0b3e3fec8fa94078ce6579c6e951f594ae41d44f94cbf97d628621dac3b5197d3fee07a81311f832154a034fa98fe23e9e1d286049cdb296c52f89cb0dde47d2624c9b51c4e26ca5f5c67303e9167eb2289e51892299223fd4f51f390c4eb798363134503d607a81311cda11fc53c80f5150e04c453187d3148a1bb42718a091f520c4c1cf97572a590c4e5228a5514c6160c84989ba81eb11fc5198a1f13e20f64172950b14aa298c53c87d30bb226644ac891502622a1c7e08333148a138c2bc86ed1f5203d431991cf1666) (ReplayFast.packedGroup 6 0x4f7433385d90ba12c864028cac824301649e8944327ba03d433381212b5e299216dc9c5278227da090c12100b203d49e894430cce578c5908b351ffd048602c80f527a2510cab88121073a03d479a83b903d6465410e825105b60a5c82555e3a7ba2a24ad7c8050a7d55c69ee90678cce419a090d44327ba03d43338120a88703d43339571288556b622f9338aae32144ab8515f8b06199c2ec915eaae355c493789e4aae349bc49f89e0a88703d434386850cce55c4a218a6313e237c43e985830bb256b2a21c0f50cce55c43df932f01ea1a1c34286670fa6510c2c185d921aa25ecad6c45f20aa2df2a21c7bf288555c6ab8978b14c552c6a5889baaae34f343df932f0f7e1ffc2c187b305d6578a833c87f13e50486b0d812114c6419c54741218f7e0484bbc51a793e2542c32191a6a7a303d43338059144a29244f187d327a25ddaa88c219238707ac8e15501944a295c07a866714921f4c2ab53d1a7a22954a6cc85124dd4f4607a86671ab21e6cb094d59a7a253641c395171ab153665288a492c821c1c0f5963b146e50bc35e84e30dda39ca9e8ca2507be1ffca884f33871e3cca02cc05914a62984b4e8a770cce46de49f8a429d3b1ce4541488b8dda2b52090c93f024112c64cf89fc8243288c2ab8a4680b35a7433380590f42048452d8a17096255bc515888b17bf155c53d488b942e55bc5158a4d0cce214453a95af13665e0c4e78a3d059e1bec2bc8cfb0c662094392879289632f7c090c7a10f4e199c09084b12ade3a7444587a70f4204848db866720ea4c3e3d38a8f2c6a2a1a002c4c901d200128dbc66714ae3f0e5e48a50896304843d087a70cce12c474eca211792286a258c1211e6a1a943d0879906123cdc03684b12ef22974531870717df1ce4ba589830e3912c609083090f321e8403687a70d4a12c438396c5236e2a0a258c3090f321e8403687a72eb6216c5f787071f5e586c3d384b11f852fbe25895ac82431a94342868702422154701956f17dd380e50c8e5d249d32e652e8e5d268d2fbe42a86a517de11444248773150232bc6144bef801a00440078df12a0230a2090c6870d0a1a94333812117de21447018cb9143232fc9274e0394ba32fc9a34cb99972214435294d91d3a5e0c65f8f5513a24e3c53e82cf2f2253ba65cc8510d4a32e47018e9d997e28b2701c6a5197e56bc4da4cbf8e721dcca278848997325ecad7916897df04843338799265e5e2c258c7990f4e0c24b0241218f5a199cb094059ad3a04845268a5b142e1f0c2c182e500b229ec9ee96b080b312c4342868710aa25fc22888491b720ad45f793cd071a2d441a9849d094605bc02c4bef8962296c5268a17197255bc53c44b1942e199c51584b1159729ec9ee8556896328ac50b8a5b149a1a14343897f09624f3422f8a7515962fbc4288faf10921ba43a48a3d0af25e0c47d89ce97df1f0cb1e8b7b14f12b2e50b8a2b07b20b945268bef136512c6343868512fe285c526907514f221442588a730ee61ce44249571104912c617285830f86380a090d69d0cce12c409093dd1596284c5328e9d14bd2b2e0908acb144243449218cbea1a3286c51087531ba6287a565cacb0b061f0c09093dd05ca43443e1930ea1a3490cbba4acb82424f743338a1114a23a7452b41218d0a1a1c42a8acb279a1f4c1c6844f16a24d1c4248db9056a0d341a984a3060204847954acb8d0e1a1433393d115965dec5094c4d943251fc50f95fd18992b2e342868727a221543338acb074a43449a3845110920ad43b9849d07ae55bc52e880914be1f0c53196450e4e2062868d56f21a1536649f9786a1a3160c2ec8cb921a139762288e5095971a1c34286672ade4f4c5658a632c8a30a2565c7c310aa160c83a8df12de221246dc877315022b2c5049049071a39729e8c8551422225422888490ee655bc5278a510612542c52a83e51d614c3e1728cb9261e2a3a445c88b14c52b364de8b031415225600680112f0112c6b4e84b10f2a1e949ee93cd0fa61a143438a13144e4d1c1ec845f14be2254997885110923ebcbc1874914721ba485689ca912b289c44a8a4889635a749e8969d29b2199c2588acd201e2992566d00f127e291a258d69d29b22b3433386850d0e12c4bc48a5f14c6289c9a388512f0628e44e5938f0af20b3c61089fd2f23117c42487490f215e26bc4978f927e288abc4c5832f1e0e4cb1d979110a224fcbc3845f109236e4bc45791ac7656a2bc7c5832f162144bc1963b19da5e364fc8c21138d5e2e2c185d92b515e266858352af0f0034008800f1199578e49f89f8924324fc52044b1ad3a2b34343868529b20b9433395ad10a2410c1eb84b1144e22565f789ae8963214417284b1135243144fb95e3112a2712258c85105ca12c4af1978917de1f0c172892111ba45a44d0978722da0a8437782cf0e963f742148791193e01babc4c2e517de26da258c3090c0a12c2bc3d1691e1a26d2bc2c36f134956b651995af137553663338a5129b2403c52b54d9959a2954512885129b250bc51b86ed2f062724ad682cf1f5e07043c887490e962124527845f0e725b62bc1c3a71cdd5e06007892ea9b3214451283d906125364af18b60aeff1d2c52755e387223e92987c805261d57861ec8beea9b357ccaf04acd959a4f4650992399422176433393d0959b)) (q (ReplayFast.packedGroup 6 0x38c17e845907220d3a0c2c6cb007a1f64004864323d613040c286e90dda4e3c8d3950b11960e9c2818b8ba5de27e2465d1a72a16160c465850387da5d820c2c5d90c8616242c187d3152247ac5498ba92ee60fb43ec8009234e542c5c58fc519e6399476b84e32d260614369850303e20e4c6434ed79f6607cc4e34e6599e61f4c4d0896103e621847d9887915aa1ebc64f4cf38fa6139425586cc971713042ec85890fb200248d3950b0b061c1c5c583a72ec24bbc281c5830fa61764548961913f219d456a91f30986140a5c5c707234e542cbb088cba4725c82365c6cb1dad21ae50581f119811b2e435803d0fb200248d389ed271e542c3e985830d960e9cb1d8991150e58fc9f38a4123d6174c26180e3030a2e2c50241858fa6160c2e686710ba606142c48a9117060b8c1ac8b1719e6232c36a486b807a5b1c4f687d90012469c435803d23ea2a1c2ec8ba90bb2190c2c4899113a64e8c50282fd08b20e4c1a793e701c639929d1c7d303e607dc47186d322ce10b46b351f58fb2002401e91a70d9521ae4358ed7ad8e00f2435c03d0fb200248d3886b13d92d2e343845d109521aea8587070fa6160c365810b2c764f645c18a91150e58fc9f38a4123d60fb42c48e650d9a1b4c2e684c3030a1e9c3d78671162e21aa365ca87152626da01eca4d14a2278c8fa8ed70fb20024526875314ae469c5a5803d144a27241678c93146d00f63ec80091f921c1c526875314ae1d2c5278cbf144a1b2c1d38a37285e138c28284ff007a130499e86bd038a0874977d64b1bcd1b2e3a489ad06de48e44fd86cb05c62e4485746cb935a1f4c4fd82e318ea1b2cb4151f58fb200245268a5125de295c8fa8a36a5df289452889e3234e29545a58ed725dd4c861f6847aa5df28dc56a87a715ad48e66f3839125dd15de2bb86470d312d2e52a87250e4e2d2a8dbc1a90c921a725a5ca4f197e39845a58de11129469e428915fa086428eaba92c09f8b1cc47e247658dde17642c185cd03e6139c2ec90a30eca20cc6b38acf0f56162464f902ea2633af487b8af921a3146cae58d6312653e160d186a09e970bf41c9835099830bf46604921924229d279fc2e308620d6419c4e5199e21e243a589d09c9337c4701c45d1bc132fe65f830502a644c26f0c1512b9a356603e8687092e5b9a6a0c45b08ba25ea24bc523092d32fe3b982732da232b629187229697116cb6048cb885a5a02354c2fd069e3cfc1aa443da9064774465443786b2238c8b3833b2bee17321f4c8371066108c3a49482868337245314121a93e40fc41940f580fa054431586310a7239f430a866507a605d48f780f50a4e005c13c40f58a4609d403b40e18e0e412a02cc7ff100a2a3a004c0f500122984ad98a53236e29da004c12101ea2a5c02c89ef14ee502c53080e10d4a29fc1a08a07089e0bd41c08d69152a00ac2cb800918c238aa1a0ca1d2a9e29dc07086a514fe2a1435487af15165134529858312aa265448883e90cce19d47a5843d13aa1bbc0fb878513722d2c1a085d3086e0e5c8ca4437943a26544888423086e4cec4278d670ee6025c841891f0b2e5c225a5c6750ce2190c3ff85cb2ed11e160fb93c4887b0e54bab43e992aa265448886a90d4e160c2e880f110c210f2070ca530b0629dc1f48a0716d6038c07085d287d3294c50e954f1516190c3ff944d0b0629dc4aa89951222168426085a501722a148dc881507ce0fa4392873107ae1ae4433939b0dd227545a5878521e931360f5919510112cd639c82451f4e070435f412181ea01644f78121166a2a2a5efc84326712cd65428b350dd204c40e08a431ea63d747e78a7f0e72392259acfa72865202612c8255056208723d0d0b1137112c630b8af9103a3e12090c0f514a6287486a8a3081eb016407a8120877307b48d640f581ea199c1dc8a4d14b6285c4f4956f14f21ffc25893dd14f6579459a951d2b8512c63ff86850d0e21544bf845114ea21243b991b90e4e29ca1dcc3b92ade1e8425890d1142512c6ab787a127ba03d433384b1101203d49ee86670ffe2f7c96e8a6497bf55bc07a866728f248e459ac399264112c6ab787a127ba03d433384b110132a3caec96b289631e8407a866709621e8407a8667280e51e2258c4b114c91e86ab780f50cce1a1434388550f4220247018a1b143e1c2c3df8c4c90132cd442a95770f422f7c65c8a5f14c659144048de097bf175c42a85832b521efc2c187ff127e27e4bc382eb1c4e114472893f0966b21541cc844f240a350412647a190aa2254528845110921dcca8943b981ea27948af89e2824303d4333805902421e841dc8a4d142e28ac5ef89e90f325364b1e947087732cd409086a50f421e9c07a866700b232fc6ac8cad07723e9c1248a82995b1e6442d9501195a4e8c8d38a35280e28ca9d1d70b24735474ada93b8a34f419c9d18a8e9ab3278c8d389eb07725b1265fc0f50d0a1a1c65f94d901ea1e64333932f0f323564bc787ad0bb2419cad44d599ab2295265fc6a513c6277c4f5854d20ce27c44288cbea0cf1e643d383df21ad32b6bbc8a6295975834501412181ea199c02c8121142e28ac5658a4d1456285c4f490d529b229e2090c121166b284c91c80f4824303d4333805927a2510c9ee8121166a5a5c5324b35a88603d479a8e3327ba419c5be80e30b06) (q (ReplayFast.packedGroup 6 0xd0200fc00514ca289c52d87d90012007c218803d18ba297201ec739007a301c4108af904da51d4ac480f98c3e0f4201ec7391f1a14f486892c0803f00143ec800914b6139453289e5144e27f4b1d803d003e29740fd8a49144e297c4fe81f50cee19e417e8941130223f456788891132162407c8ca3135e0e4c51c86ed191e1dec0f884dd008a0d44432845508ae3fe40df94891bcd007e17e873923ba007c898958915f100f64fe8a5f14ca296c5248941130223f43ec80090c661904322801f14ba07d433c8677059200f456781fb8866317201ec693130223f4817872b0f1d007e17e873923ba3e3454a92932be100163ec8009007a001451589e90f86007c8d38a792c860fb40eb8d4314e5075e65f80bd08ba25fc34287712df614844238723165e4bf447c40bd997e00ac6f0897e803f28ac3ec800927ba29ec00f80bd14f2590c6e440bd8e92553439c871b0e3a146c13681d6803f29ec00f8dd314f1007e53d8a75282e280400f82fd0cc21ce43db91dd152a57c430d851b2585007e50082fd27c21ce43db871d04ea4bf2002c7d900120014272801f017a12ac517874b145902f68348a34803f1f64004800509ca542c3a487d3007a130c41785030c86007c4f683ed03f60aac05e86710cea26444a8886f1192350c3b342ab855a0aac8b340bd85c6190c2ec882f0fa6160c4718a910b9a1b1c3d987fb017907ee1f6864303f61a143438437197e350c53e443792ae00447fc916f202e33920fdd315140902f67de86990a9e463c3b3401f8fb20024272950b0e921d2c21e801f13d632fc05e8685238902f665f884f108e11742a696fb0a4210da00fc7550eae1d241f683592eb2160c3e985d91522238c8f5864306b2567c05e801f1eca222445a84c90cce213c211916703f647fc29a44c98bb21f4c49f802d0aee132221ec74b0fb200243a485a713d6276c17e8459152a10f22d3c6430bb2160c54985890b4e355c3c193d88b4f1f4c54887550eae1d242d385d10ba6199c271931513f1169eb9b8d548a072a1c4ac8999122a27c441785d92a161d243e98583076218243a587570eaa2a042818a0905c60d64471886f101a4c043d986c72d0203c42e9450385fa116454a91dd2906248a261c03d0fb2002400284e52a16130c2818a8911d641ea281c7d90012001427295d889871d5c3aa875310b657644f98a93137a1764321858923d6160cbb9899d12ba2464523893f0c96130cbc1867527922762272c749234e140c544954d0e721392281d1a70e921d2c3a98fdf1d3a139638d871d29ea09b413a8afc895707cc6a0843b8d0a1dc4b7d8521108e10de59782318e46522447c41f3997e00ac6f0897a83af4b04a144185a0a609e2087c3ed2005026635c84c123d500c62bc8030808b0bf41a6403185921e42002c03d0fb20024002803114461bb451740318b0600c451a867324c2288a018c1d70bb2277c3e18975126a23c43e991a7146640d43218cd50b1226a401889c503e628bc43088b3008a138c49f86d30ce23e22022c1d72ec900c60eb85d912ea23c43e983a71446138c49f91f30da619c40f88b19190e27da002c03d0b06001401889f30ce6010e93089e080631b2c02186ed0dde271c01e86cb00861bb437480050fb2002401883a7171617642c182e306b2043c5234031807a176436580430dda1bbc00287d30fb2002404c803101820dbc0d58cd5194610ec08d864101c6011427284ab005a1b54339886a8133160c3e985d915220b8c1ac810f133a02644de410f8fa619cc5fe86c50b99010e0eb803d0f861b2c00287d30fb200242ec8b83021e10dc0c2804309c624fc8f996930da619c433980e303e22c647a58a0a808710dc2c187d30bb22a443e18b832ee6075c4e3850327b20db416781f30c821d940218ae90b4d075e3e984e51ae1010e43888790086075c11847658fa633cc2648ed7116e0ba464f80508a07160c3e985d915221f0c5c185a10b1233cc4528ed6886f160c3e985d915221f0c5c180c106de06ac66a8ca30876046c32080e919e610dc49f8c350ce6276221bc04503e63eca0c2c5830fa6176454887c3170626f44b089a10ce61d92087c03d0f8617645c180050fa61f64004810f09c624fc56a91f32d261b4c33886730d4e038c0f88b191982282a087c7d9001200f4002810f074e1c1c977803d000a27e42c187d30bb21f0c5c182e31cf64f645238673086210da087c21f0bb2043c060836f0356335421d8f21023619046798045127e19cc91c8a0a808b011443b84c8821f1f0c2ec8b830fa6160c4de89610ce6173427384e51e7e00c691c89a4800b1b2c01e87d90012469ca85800500621bb44f04099835617643e98583062603bc87385d30aa6046433a86c5008a0cfc438842d110900c68d389f123d617643218cbb11ca25a43e98cf3021e26fc4f084e3127e47cc36986710cea0264018410fa34e27c48f584c10c861c1c4f08ad50f4e37b2002c7d90012469c365803d030a00143768a44800b17644cc89150fa6043c4eb836d000a140c50493a303ee03c490a450385fa11641c9834f148a038c8f940058fa607cc2ec8959122a26ec9df8b7f018206ac651864119e630d4002410f8bb2266448a87d30b06043c1d38a452b52364c27191f30ce233cc3698b1903e2321c504410f937603041b78ca3021e) (ReplayFast.packedGroup 6 0x5dbc4da48b785fa11547b148b386b20d844df48999056151c960487786b231ea438c1e90d811b1e36394cf0d8e07d4b38486b8abe18c2406c51725811e0e35c882b099e4b023b3c65715f22d7c7664765856a095a365c29d0841139614c8e9685575af460340f9806e00e41a8408581f251d2002c7d9001200140428a4905562154224884b0aee2d2c52f86852c8a298c6d28cb885570214002956f149259143ec80092ade298c3df8a5f22722994ab78a630ff21efc27286cb14ca0c0c182893323b20aaa365d6910d27108ca654577889221541fe88a90caa04869848822810b001404283990fb2002417b83f706563b940f68ccf02422154abb84492bfe04947d24121800a02141cc87d900120bdc1fb832b1dca07b40f2956f0aee536c002956f0fb200240428ee503ca07b41cc82f707ee0cac2bb81210172250a2bbd3dd07ee0bdc2728e7100ca1de42118447088a05d41da8df126aa1fe45e043b58a4252243174085800a1f640048085076a215422494a31db2212c42486851b721d942bb8005010a55bc3498a7514e64f3c53c4693800a55bca858085076a21543ec80090892212c33388490bb21a4c2c194a30d0a36e43b293cd0d961a943fd87671a7633e44f647678c8636945024765871a321a365c5d927e11a4e6708a44876b021400287d900121a4c1da80c914a2293c4e48a570dde323c0f8967508864572349ca7527c229ea1dac0052ade02149ee93df2a161b2c1da8a8e810b0014ab787d90012021442a8449197e075c5a5802b10961a4c44a8011001a199c49f88cc810b0014ab78085149a294452a923314ad0216002956f010a29d453d96431bf210ee67e8a3c810b00143ec800909ca4b1c21d8767010a39c460c83050f0623441558725237102163b2800527ba1f640048085084620344f98a0b13b20b8c4c3480d88461d9ca6544e590e213923c1c767000a1f6400494cb08462034a2887832b992036002843b0ece532c21187650fb2002427292c71ce20c148dc87250556203403d807912be47c2406c7d900120aac41847658fb200243b287b506060c14435880c8f07052c82747658fb20024002956f0f0613949638e71088e1114435947926aa199c3b2486b90d610ea3c1c27503be21c43c194f88ecb1484a44876489cb1cec28d84e5291255f2437d3dd106521ae2c193dd0bb219cc6e985cd0ea64f9a3b3c43b0fb2002400280850ff2282c3b389d903ee21ac437827510e24b1c73883d30296413cac4806490e31cecae5486f8ff227cc0428a0b13b20d6c3d593dd2ade496c27292c71a3239c23b3c7d900121fe43b3886b8f6a0c0c182880d91a2148c155904f029618c433394788ecf1c1c00287d900121d9c13a81df29f23b4c3c1d04f258e48323b3c7d9001200143fc956f24b613949638e71088e11149aa852128f2199c3b2c6290c62052c332443b800a55bcabc42ab8a46353c79b871a810b110c17e838d23ba2a545df834d006e3a44a2883fb209d001621d87d900120aac0028085007a59b2155c43b14921d94b2282ab0ecd1dee0f593a88ecf298c3df8a5d1a9a297a3b2c7d90012021400242ab887629943ec8009000a07ec53187f9144e0aac4fe8431299504869ef93dd02422a3a3abc6ef08d91b2eaa68ca6887b10f453d46c7aa9a20ea362c45702022df2349ccbf001e51646f0466185ee100c33096b51d7a00e403c8077006e477a330caf917a61cfc76a461b8d0e5b9a2bbca4d14a2293c4fd854fa782272221dc54f0fb20024002843b0aee021417b84c90f6e166430d81e50cc2070435f872529b6192c77b86c50d2629e2325c0610c951b1632187bf1ab51a4e5438a4522362a02330c6bb0d7a150c953864b80be1d1a30dc5990b2e0064467918311624f0445f454f800a1f64004843b070e321c0f88577010a0bdc2648de7152a153c2cb8c5b232a4cd434286e901724c543a494db2822186a320d11b1445186e4a18a788aef021417b8cbf0956075c3db91dd099216042cc861b0436191400c9183291201dc45885770dde23348499169073e140c805851b0c821c6a322c2f703ca5a8a2bbc2f70f6e16642c084c923ba00648c188b1125e176437782cf06c207dc32285770cce08ac0e986bb1da61cf482791971fb6052c77c464585ee132445885031da22334320c7492159186e1c39517232a153a2d3d19700ca052c13345778b2e166485e91828a9f0e1c17b84c91bce2a544778597006d10ee21d87d90012001404290da887b2a245418a0b2782276221dc0050fb2002417b8085055610ec21e4535a1fe2762281c39f0985139639d851b2bda55f469595870a2218c40a995f089931c1c1ce928a89870bdc8cb9199065607b406a8064887b1edc8ee8599230624ac491808f11a110ee17b81e504ea53e439e83418e764eb2155c3871ad238ac42d951d1801021617b926f0806469c0fd80850556207432a865715f2417c77b91990b32054c88f87e9171a0994ac786c08557100c5e98b5f0e861d140a593ad171a4134137846b033601fc704408583f6100c17b8387010a4654194905f16be052c82641fb8e72417c00fc6bf014a1aea002c7d9001200145248a2713ca1f0c00f91a72c8a298c1f681fb007b32fc01e845d08764d1a0fdcd4314b900f665f802b1bc24d1a00fc00513ca289c532801f2c8a)))) (q (q (ReplayFast.packedGroup 6 0xe8c455849b0e2a3aa211dd2390dc65dac25f83a3099e3a8496386650c0a126c0ba823b0259496e532911f951233ec52348bd81ea478c0cd815100fa2e64002911f030a1ed445e511f80fe005c276911e917b001438080f523c6001403e819b02a206149f48305173248e403f91df097222f415351e3800a1c0400280f5219e1a3a89cca3308622822867c5650ad21b7a5ccc0f5000a478c92d8b99002e0c0c3db8623261201f40cd95cd0efe13b489c4b99a4b603d45cc85971e612e6600290cf24b6478c07a92fd02a2066c03b8b990e024d7a5ccc08517314d7e8678de723c64bf4002925b00ee01f43bf91df0dc212e410b8767054d4c0652f941f0b99433e8f180f5000a433c3da85970c464c04984807d03360f54ae681cb0efe3c7a984c00f04de0f5416084ed1ecd4c0686785990b2e3cc407a52fd8d1e03d2867d1e310b61edc18290ce830b06141ea52ef856a0ac437052bb856e0aec37051e381ea0014040945b0aca15a436f870523c61edc6f3822ca3c7020403f87b52912188c10991e2a31f463c528511f8606005c009807d088e1dfc89c4e7d94821d3451f4c8f82a6323c5844e099cfa3824731c0611cc507fe30a866504f205dc88f40f581ea00140ff92bb0e0200147de81c511fd4a9e29092a6a57701cc0ff52a78eda2cba949d2930c594a7e2b1855f196d4a4e181865515f24b046a4c26907a507fe0ff80f52912496c3db947300f5323eb6f8d4881eb001438080f5000a005c0098fc481eb07fc00280f5088e11fc8f740f581ea11fe380800481eb11fc0ff800523de323c8ef80f5238b165c2cc904081eb05440028d8f01ea18c425c93e8991f054464780770b3247128f7cfa512d62c9c37051c5800a363c31586311cfa14e42918665208205d418290d1978247ba23fc0050e0207fc002847f06061edc86892430dc225ac0a891c4a4870b043bf51c5800a07fc23f83030f6e43440e583d3258219542cf50d1860649cc9c0827510560f4c0a58ae088ff496c23f90d10f6a165ca3d803729fe00e403b9243055611ac3f48350a1a3496c23f87b71bce0f1c31586310cae4344a7f84b9238a0b0415e86e6a1a30f1492190d124ee01dc89e525b8b3255ca23fd0410b2e1edc23f83c70cae18c486884b923bd476608281bd0339410601c803b0dc511fe314862b02a23e9425c803a83ff001423f923927fe07fc82091d895a713ac5695041810218543808fbd24b630d435d86b9038a150413c9040a4b71db4a418fe709d63c028ecd1d9000a11fc91c93ff03fe22f630a8c350e021aec35c91df096615049f4803b258e22f28ecc1ff000a11fc91c870123b21cec8279691029622ac3da87170c6148e6411903590ae2dd20ffd03503fd483651c8a411bb228fa81ac0050e023ef485e903483ff00140ff8597161247fe3808fc483ff2c24002862903fe4fdc25c870123bd07fe23f8b09000a473c0ff83f9183200e401d91f58e021b8a8f8c857115147669ff8c9f1d920044007803b23b1477e37186df057e1dfa8ecd35f2bf147163bf949aa31f1d34527515d8dc208440e59655253d44e637395f903965952042c65525822be432b8ae104da0212898cc59135d43de89887b521ee1cfc28d882b2bba18b2898c7b716522c743a0882aa1b70e4477150d195c2353a7d2c6e31b721b7a595c70509da2cac7d2447f800a1c0423f885b21a202047de90bd000a1c043f88b4f0c0a40d41cf97831f5e39f469950d188fe216c9ff90cf800a1c043f88b4f0c0a0e7cbc18faf1f8a005c80484cf205d417e2cb8017239e53a27e2c4ed1f8a2cca23fc0050e0211fc7de90bd01021e0c82f9034a17b158c2af86dea0bf195457c92c12d1e379c6995035961218a42cb960711fd3ef637085670dc537866f092bb0d711e0e9ac876729122c24315862902961484a5e8cc088ff00143808fbd206a1e0c0fd847ea06b0014380865515f25a3c6f38ca3205f1354a53976a8f072c242cf814b16be1aec35c8783294e3f16b0386e28b3f18b470485370b3d11fe39c974b08fe1ae27dec0050e024d643b38b091f4a53ac3a287829f4b13b401c86e29f130c4cbc24f6388ba116c211854d1a8210dc4bf8055224d22de1c888b689f70bdc8cb84fb0e8d3d2e28b85469e7f29ec51a8a0b13e601544ec405780ae2a3a77cc07d010251ec0ef953c9daf334c4e74ed593d254c45394e658c961b2a5e8c30517a1378635e900912be0c0c1e64dc992ee0f52670ca65141633844f94d71802e40226adcb0904de0994a7580789a330a0c204851b0e76494a67cc3a32b8933ce9a3978712fe006488d88ce99cb09b4827872099c3317c4de4cc199461ae429d80649973446c5014ca78b2e522401b95d099471af414d86b8993f323c0a893ff2b9a01da647c07d00fe125a63dc3a71d4103d603f80f498bb518453c8a8f2bb22e149dd883498b70afc3914aed921225344c68aec986b15143a3482390ae208c4544c0788d209325e0d69b07a5015e53c89f11466275c02b8a08975307dc5fe4b8b8bda17ec4d64b83944a26b41b189fa96ff1c1c1ce8c4c96332324516401d803a1a82574ca0f215a270a549c9572679261e4028bca92b34e3c53a89cf0df628f249ac27907a124be1c88e6e923318c4867862a91f306ac1bc88cb807e0462464d7351eaa1a8245fca7d147e) (q (ReplayFast.packedGroup 6 0x7cc7d58423249e211c11087711dae10dc00691690022153462f8932a49f199c342843712fe45a49a396632f0d394e320833d0b22394c425884702621dcc3f78463032644fe318862b0ca616dc6604e53a07607cc7d58641067a1a143438e5310921dcc9278df122de25ec80991689ca70cf40f98fab0d0e06ec81d8e530832011c3208591108a118c15c82b30f6e3bec38e8723227e413c31280a902f14aae50f94e51465478e51589a9144e288cb3189f6a2ef287c5199033a9622822729c1f306870e7473741f38c8207cc1998f0d06862d2c22c802b086d0d0e2c8864103e635a47868fd1067a40ec1a1884b00561a1c9278df112f60034893801122d2003ca9b900300310d0e6b48f0d1ca604c43f883430f6d394e23084230d0a493c4bd933f0a9907ce320833d0b22394c5a582ab197e01cc8bb90330dd2478c424802b03e61d2400691270022006416790a92f0d478e8bb86411ca632fc1558b4b067a478c42387711ec625fc3e9803ca3c71a149e68f62a2ef16446c78e538c820cf48f1833d22ee40cc0988641108a394a819c7ef0fe218041d44e538b22394c30087ef03825bf42df4e53a0764544a9683a90fe20704b6d872520660fb472988d7226e1e9c6795177867a19048bb91e39096212401586870ee625ec4bf85aba24e16ac9275177867a53042c886410d1a13c47798f151a3b3644ab54cf3942634744fa46418b221904342884b108e158ca4a8cf29f5718048794ed7873a59e2679c6410d0a560c19e8591108e158c318813910961d2421196cd02625c2c3f8839112b2478c9dc943728811906320877d108e1a1c008800d001e33ca729c9b314b6285c8588a009a3b270c8438a0e97a328ac5138a23138a421c4fb4641867a16445e8884908b6117c81d947f0c8218048798bf51a3a4544b23952d0b7e18cc72946418566117c22d84230b221edc76b833d20764ee48bb96490c8233e276bd03b067a16447d54641993653bc3a5864113663c8c3874bd1867a1d24160884b17a240ec3008d1d019a3f445fa87ef21e616443db86e90b2213c40e085bf0c2e3f8c03c83030392454435f91e32d1254b25e8c59100fa1d241608db9056a0aec5e8884b1e5613c476b961516fa0d4c03c8391246b134480487ed26313b5e2c887b72076212c19e8ed722ee0c0c03c870709a2328c73c5177808e44fe3838b7f246a0c1a76bc59119f20bdc18180791fc6134431286170b8a45841e84cf992b24ee4b248cf9193653bc39386410d4a3b5a154d64927720cf41544bd1867a16445e8903b1f571edc78a80a9016635b4319947f27725104729c7c12c4d35b62c894e3224934762c887ef0382170a67cd6492772147464d4641945619045134c9b9a3a29d228ec95929de1c9c28e89cf19a628aa28ed3cd12b2529219ec85522ee0cf48b98ab5002200344ab800f0a3a00ec87c4ab58d0a2eda28ec855067a45cc8b8851d22ee48bc0069169224e2ad48b793470fae03bc1b38cf91092108c2248c9b249d33e6006800f002200646f888cf0e4e1d2482086e918fa5e1a5bcca3d0aef1c9c63e451d90aa15dc7d5433da2ee21542c887b7067a004c181851d001e1a1442385632115147642a9177067a14742c887b7060640ec0e482f9002648bc2288849056a33e45bc87ef0d761af432596090b6e304a67cd13f01b9147672e800f0d0a394a19ec5910f6e45dc42a833d0166147467c8685217e211c32792aa99f3164442a9177067a1edc059851d01523c54917800d08a2212467c82b516f21fbc80485b7272d2de62c881c10b8a170c8968d6c8a3b3974006868516f10cf68bb8591067a1a1403d851d21c2422a19ec5910f6e45dc9178855156a4cb472e801112fe0cf476c88b0867b45bc9179169002224cc07787d505c20cf29d1d08726bf138c3d68eeca16f179437790b6956b45dc42a96cb089e0e344248f2b15694cb68bb922f265a33e40088cf299f30e8c42a845119f20b5442584a302de3db2996d177245e21549af845100f2212c42482b509e24cb45b884d120114cb62c88fe30382185c2e285bf227e1fb4996535fa24e00444bf916f00324f044675309889e0e347d1517790aa1a1c8bb52fd8ede45e291cc4ed1f4947d6599900903de018c26a4e55841a0e446ed8e54a3c7283450d89c3143247e450f4e09941e286c37d89c2926b42f425c8fa48c371dbc39141ff800a08ec0ff807f0d0e11740a88b4b21c24e34428861b002e0c0c1ea81cb09da47d230dc15108ba1a1c03e807f0c3606142cb82f70c56382430a893483ff001438081fe9ecf005c00784ed0eee3d9a754ca25146e5dbc4d641ff847607fc342800522ba3aa400a800d0eee116c5e882b709da1b928aec303001e51643bb915c9d5308ec0ff8685000a41048e28fa51b1e00440ec84b30dc2082c80441ff8476001479d81ff0e023aa28c6d6a1037107fe002823b1e76004c2cc81531612003431887750a42144c57181fe9e77116c9124ea9800a3aa411d800f0eea3ef485e884f038a23fca4a4b6196c22942798c9d71e762912754c23b000a41045cc91ef244a00425ccc77509d61b7a45ec07d00ee0c140c2423b81ea478c0a8819b117a57348c680050e0203d45cc91e31bce066c0a888bd2b9a2b740c78199000a1edc1828f310a460a9c11d84b30d7a1ae4804904f00a6) (ReplayFast.packedGroup 6 0x138c2f086ed041202ec68f81d7152a248c79884d12e0e0e440d2420983e621449dc8039806a0ccc0f985911a3e35a40eb87b7152a00e41c887e912b248d48048ef5003222c4463893309821784813403983ae011c01a8209152a16443db8d691a3e07cc428821d00720aa4421883f1e823c12154c1f312b216443db8035152a35a468f8851043a0ccc19e813125221fd426084d10bae3bd400c88b1204e231a01cc03503e60cf438381a50452134403c8039267908761998459197e01cc0158574841300d42c88d690b2200d468f81f30412075c15486850d0e210c10e87e70fd606941268a952012134403c42ab86da2682154c20903ae04c41548ca304490aa619e81f303ae0824428947f043a175ca2094d70b2213042db95c908460aa4a108a1a85535104a6b8ad70e4e29cc52e8a3f1eaa138c37684fe845308940f48259052e1b02112c59104510876a2087c10b220894b23821d0b8108963e085bf043b18ccab142099bde00d20ebc03503e6164430083930fea07042df85c3019a379c09886850d0e210c30b84f1049a3f8c1f08078834b1a143438843049a08241a9834d06023caa01ec6850d0e004201ac1f310a20aa401a803d0177164465f80730b5622746f8403d83e621449dc80358b220aa403981f310a20cf405d8cbf0f6e12ac0eb803d0b56227410e830505ee5e1c01a8011115a138c2f080190f820fb43768579034a1c1c8d4933d0fd639cc98c41a590a2164403985ab197e22743db830500220064376833d09560bdc456843706b200d408482e1224e0b3c15588c70c021a5474a812e81770cf45c88ed51722510419e94d7279a0ad41ac82e308da46a405d82250e4e1ccc3988a5d147e26d42f080ef11920cec3388675085a0694576422586b20892444c7c1255d02ee17183591322243452f8a4127ce26dc0d580ef067610bc2f08f21017603bc2f084db01de327458b921488db2e44a2082b505c60cf4a6b8359279a256464d846d0e4e24244a6898d14ba28fc4e884e303ee459c216842f210a50443aa909f111111b6aca82cf08da324c51f4c9b94be29049f38a7d13a61a948424b918b22363c154492b8846459a456c5ab197e153444ec6850ee25a9a01ac00d002200d234ac1b902da05c42e045ab80fe35622bacd59086d08961f68225147e1fec89b42258dda15e411289b514ba17ec37682e3223631f407788c90e922e4419d42b593f232e44fe42ab83ee2272154c2b5055204c430087f5074e0cf455b859112b20aac5158a2f144e288c27185e10af2535c3db8e732ac90aae15a82a9026218043fa83a7067a2adc8a893cd12b20aac5098a1713ea283c4e184e303ee459c2119633109d0aae15a82a9026218043fa83a703e60cf44288ab722a254b44ac8591193615d43db9565098216ac15589ce8b575e342bc85ab1842259c4e545ab93fa178434a45758f823e2215ac1f310a20cf415a91768a3b530401542b5855204c40f9833d0b22011c15a8a2b145e283451186ed0af214745bf857513be213c3e087490f121c9c516802b0ee65c543db8cf312f5147651189f7144e26a4515935f17a10ad602382a9026207cc19e8591115a14742ba884f056a5c443db8cf30c625a1c3898ecc856b0aa419e81f30262011c28e8575109e22b44288591056a00ac3b990a50f6d0ad6023859128fe510415a85631af618a215ac1310b221d946dc877d1c1a1fac15a8bff04a653842e045758b2215d40c9968703d216ac320c73d0d7516ae6618ca28aeb53042c8846312d624ac15987eb04a607a4b43929d295514764568e53055204c419e85910c82454428e83a90fea1edc2ba87730ee216ac679913e99f316dc6514cf3828a053c8279747060d15d619e884f084615d43e0872529cd22b67298047067a16445bf868d0c82147478a8cf3005613c47799201116230844564cf39e2a164434694c109e23bcc68e451d9ca61904b3d86a50e9614746794765952636e43b2492ba982118c4b58de2855307cc428833d0d0a1a1c41f82a90c022adc9968cf913be28342c88c290c6616fc2e08b77096a033406b9647249e24aa996c60118f654b267ccab70c02164467c87b71df6170406680d7060e493e82795b8a3c703342e14cf9956e1804a2087c119f231ec7c4d2af2cf52ade3008591235603641cf96a50c020e7c55b80a50fe933e63008c7b193532e665c8a048553199c19e91e303e6214481986671f1207cc7298591067a214433386850d0e20fc1548efb0f6e0b847a081bb0ffe0f7c67c87252b721c7438d825b0a36189492792ab884a0eca927c6870d0a45bc90089272baa106405495da99f3011c9e68cf9136626944d7896111ba26acba78c210bc21bb42bc84e313422dfc18987890eaa0ce401684fea06740cc50f4f899426285c4fa8a0f2cc6269a67cd013160f06ac4fc89fd0af217a435042a983e6214419e93b929ae07cc729833d10a233e470993cd2c9251043e08f890552556c3938425136a2c1c52e5169943e282421292aa99f333e476bc04716fd33e6b2493b9193633e4a77874b0c8228aa729c9b7140a404c50d4641939e285c155c349140107ce0f982ab125e394a155c1f31f5619042c88b4b055632fc0398ed71096212401580bd0cce1d2400691692f0e00449a3801901431bb40504ed78c8216440398cbf1696))) (q (ReplayFast.packedGroup 6 0xcf61278591224a56c4342833d002e149c3db853b1b2d0cf689280350b2216fc30380cd01ae4de412795b1044651ac132833d0f6e330424b870908be3cca137c035044651ac01a824f2a9e4df4303826f272e134c26882230b2213ec3468e772cba05245af44fb806a553c84b8667044613ec3cd87bd2c2113ee84b944129ae0b461b887de84df164460a912501ae5cca127c6870d0a088c312824f038240dc26884d3272e358c0a5806504ca0c0c0f1800f04de51648e986bb079a13ec3654265919e0064499914b1199093e89280350b2216fc30380cd0c4a088c039824f067a3842127c59100e6449401a85bf0c0e033409380d70252088c34284f10d0e116c03c8265097e145c660885f00ca1c2442481e905a236e4127433d8d0e1a1401e897f067a4d1a132d1250b2216fc30380cd04ca01e2312cf53044600d42c8903b108601cc312903709a2358cb2f46258b2244942df860701ae03345af880d11322cac03c862503090efe83e8828867b5964bc342658b2212fc312851705460994b7580648447088c19e8aff04460efc19e938d09021dac2c88adf2dba13b46d886de867b088c2c887b70ed60efc34286871df60cf47a084ed2bf236c4054912495ff1dac423938d006a4a7432896fb1ab2217c435c45312e5088e6bd85910f6e088c57f83bf006a356470686290c62194c94e80b31b7a328c03f84d1294e4ddc435822d0dc5383685e8e070d72192c6604d7b84462bfc1df80350b221944aa786291af642f47034de3a5ee1f7a562cf930fbd21ae562807684472bfc1df80350b221ba438187b71b62378c31986530c9e1944a3f8d59212e394c43587750446114c70682f528ca3bd4a1c8a7f150a1c9c5454ef5a87220445454e0da53a16443db8ef50e4a1afcb3e81e31c1a02cc1834ef58e9254a484b86510c9e4a749c1967d05061afc14b87e319be0d5c0d9849a90d700d46ac8591109e503c6b6822d044636f443586e69ca700d46f190970ca22bfc6ac864f0ca636c438180490dd20efc2c8885f156a211c42582230e92064c2308197031a3834b3e86bf0e4a394c54289d51de7334c5184e538fc6337c1ab80d90259378e6d885910f6e2bfc1df80350c5218ac05996dd2d9e44942df884f0db2378c72980769dab2a1cad189d69ca7181c24b812926d1378e00b81c92a4e5b226d8c6b1014935ee2c8862b182a5b3c0a297329adb01fc0c98461123218c400b84b9226535663bb9225108e114442f4d1dadba213a57fcaff067933ce3bb9178867b1a143438f67067a13444584b89944627e487589c695ff00d433386e915fe18cc3288b8899734e0c8f44b899712425c9fe8c9d950e326e68b8a449713290c5308cfb15092bfe3748035212e2e2457f80351c221a14343883f20764ff46f84b898eee1a143438f67077e00d42c887b7193613b45c495f8993716442688497224a2fa425c95b0971302a40598d6c892f00542688c15060d0efe24b83be95ff1a14343897295272b4c00848ad88b62e2403c43bf915a00d42c88a931e7601cc38187b7060a2bfc319929d0c9e19446fd8775077e16443db82f700e600d42688011169611740a8885f017e0a8c14886be95ff16443db82f7060a3cec01a94e90c5218ac89285bf15fe2c740a8814b078e0374008852712e6212c09481251936018c42f910b0935326e3db8b2b8606218a549c8ad006a164434286871ece1c0c3db83051526384401e978712e6449c4318019119e15e43a48df10e4e4b92549c5910f6e0bdc18280351bce22b438190970d0e1a147b38f530dd2116c96c80791526134489285bf0c0e04a406b8125101a217c5c8806503de145c92e86bf07821c94595849b14862a141628c9297230fe4169849a96570bdcb98480d96be20ac4068898803b00742824a93a53a193c328861904ca0a8c42f48ad8b2222b4464c4d100e623243db48ad915a164403986b919461edc94694eb11930c1482048c7836636c2456c6850d0e457419e45ab953a1f7a19ec6870d0a00d465186bd11623e94b3e81ef007a076410ec20b26c506968b48a32806b00d419e8591034a08743b585ab118e1a1445694a71fcd231e3b5938d0552120427690f90dbe50ac15e949a915b08742d580350b221edc3b586850d0e3bec7b389730b8a56c405496ae8b5700d424bc5910f6e1dac0398cbf060a2274780803d092d08760d28035067a164410e87010f6e16ac45684d111620aa448c94a7247202cc371807d165608b2458c6850d0e48e2456c59119461af494e83190392171405483068b57164401a87b70e0201cc8d38d8f060a41042688ca30d72402494e91a90b8a192c06e457585ee4b5c1ff828d07a5087601a8591043a1c0444784d10f6e16dc9cb80b3208207347de94a70dc5087601a8591043a1c0465186b90fe24a7442885c50e8e14ecad844ab89721b7a236cc7d14450ad627686de85531dd4baa4229950e394c517421d806a0cf42c880730e02223c3db8d8f19461fc4300830520124a74112883f008e4d8c57f868704162a4a0f9d29d09a25afa0d2c591006a347c0d2839307220e1c3808a95246a41020d2c591006a347c0f980470e0235a454a90410fe2134480481a50451082622f92d883e700d40ebc601111d02ee106933c807325dc1aa4035806a07cc4288591007229e45438a63148a) (q (ReplayFast.packedGroup 6 0x18645d5946b16472e4458dcabb2321186657c86191635188e3da8623164651ea2d5d5550b552eae3428bab19e6116c424885f0dbe529c6f04bab88b60494343868517563d9c18187091df21eda5d5cf5328f62eac05292c31e9655cc03c4bab88b6212440f8bab02a63b0a5d5c45b1092207ca3d807916be1ba422d8035152e052c31783d109720adc373946b17235554a1c4b2580fa02048f7938c919b23343184b1d84f2264a58bc45d109d083e22f820f05fe0d5257fd46528712bee5528a9d13dd2b7e5cf89e8926757ac90189a2923327bc50e88d7151523362af84b912312276b8888cc89ff19445af8bd287cf27c46548a0886774f0453b42239f221f7a0a7ce351055049642f8848806b00d41f384ff143a088c19d8131024a164444e807d029e194c94e8651209e04a46518a8b0d7613440e981ed03d2247c4f789d504324dbc59f835b140d053e8e786290c56146c0a2814f00ca413c094891e919b064c427489d824a164444e8adf0ee25bec94e489d824a00d41f38a43150a15e41118a770dda420c530909709c62274329929d209e575244ec33b09fe00d41f38a431ce65b3a27fc3e70676049401a8221197e227427f88b59c06420a456c1ed20710f9e1f38223067622b43dc88cd0262049401a90971f4e22d453c8abb1b250f9e45687b9119a00d41f39464919b0cec0928221197e227427f8e48916b1304b3e86bc8d4f2b6c543458d8b225a6431543e784460cec09881250b221944315862907ce146c0a292e900ca2b8409444ff8ca21d04a5043e78b221944b9684d32e525d2a19dc035119a2a1401a88cd1486088c53b8a61212e199c27d8035119a290c2bc822314ee1bb40928e11197e287453084e30676233c54589951222425ca0586670b22167427f83e7098227bc60a84cb8c6633ea1f3c7ff05ca16342bc8c290c92191c37684e309fe0f9c43e88b509951636353858c919b049419d88cf006a425c3338223119a22b2467c8531f7522b601a9097077a00d484b8223101b28f43688a7489f71e6c67644db81fa213219dc035212e088c34284f1281604942c884db1486384453b8a61150a32fc3b984e30dda15e450e850509fe130427d885f1e1a580c10f833b1df6305219dca0705d628c42128a8b132a24444f7946518522a94323864907ce219c439833b01de010227dc6510b2244bcb148e5f2b62181c28d80cd01ae01e457095ce89b7088c01a909709b6199c4668035044604943428687212e136c42f826f1846291451197871a6e3c344fc426f92fe09bc7868a0089b740ec3288035024a164426d84fb101a3052426c385069d20366d88fa68da31bdca1c458f82e6080a27dc125006a088c3428687107e163c29190970b2213ec39c87b72b72218c1808a9d0da21d5637887e28da327e452089e10dd632a22c7c7390e3513ee5158a5b166227a226dc6510d0e164465f949300e600f443187b6877b2aeca1c424f89c603bc77684db23e61eb43d8858f0eaa1b44857842f162d04960928223006a51aa0c4c2d71dc104960928651044624cc1de81250ca20624a3f8223049e04c494e863328ce2044392849783da1aea1dec035024a1944a328223031218cc5f6911128cd062601a9097024a1944327929d0446062422483f9077a0bdcb3083cd051a2eac4ac8cde877b00d4111824f024a4a7432781890ca211249ff83f9092e5be417e899321d249a43be82690c3e159c7f1807a831300d409286510b22217c1de84591b1e06221dec24f10950996024812c8313519427d412983c61aea092c1250b22093c3158629044600d409488cf04ca0ef4b2395c10a6e5be42e093a70c0e125c141955f28020e5c02481890259125e84b8496877b088c12785910c5218ac092812904ca5b3cb888d1c84cb1124584814b02a22bec1328303001e144cb334129824a16441278629006a04a442f83bd101a5704b048cc32df2118a406c223049e0ef4098803511590ef61118129006a217c0928591049e18a43158b0902a22bec1328303001e158cb7c884d077a2a7c40689338f724ee2406d0970fbd04a601a81250b22093c3148223025204c445695c11c0e12d403f884f2a82118a101cb5f00ca20ac14c86ba8253093c09285910c5618a41118b090296054457d8b2b0252080c1de92cc84072bec1e692c10a2625fc9a39787001e5962094c3c3164a20aa092c24f0b2218a40408e0700fa5b3c2c8824f0c5202047038035182a2034228862b0446323c0a58d5b224a16fc66087870e1204a409282d51722126ca758b1d04ca48dc10148cf90a6560a406c035101a217c2c8824f0c520204703807d2d9e116c425480d810202542c8824f0c52381c03e862b044600d489796cf02ce029c4068b5f00f21afc35c81df0e1123363cd87b92b5122b62c891250b7e56c430380d7198118961aa8a0689f7425c2d5424f806a088c34284f10cce093c319929d0c9e194430b8fe328d613ec64e946b0b2222b4312868d050607b46878264915b51ac3dc8f5e8c4b1ee4ab144fb849e186494e868509f6516485544fb84461a14278824f0c2e3f8c3438265115a003224bd46509f50cf61cd928a84df28ac69b8a78849f1644127833d272e134411181c104de125c05987b689f7370427d8adb183a27a227dca7514822a1c3789412892f3d14132864b2e99) (ReplayFast.packedGroup 6 0x34007961c8937176469b43db9c2200f43438685001a003c00c803d0d0e1a14006800f006a22549a385d922a62cb2169c365001509be007800d006a2254041854d02bf0d7c0054155806a05540af82d32c7609ba169c035000a1dcc1ed426f85a605540af8035000a09bc710885110aa32fc24d87bf265e126c01a866702aa32fc3b9815f000a09bc710885510a20b4c2a590d513ee1f5c6ad8fe6952300bc6aa454b942657f450d8cfb141d126e169815502be00d4002826f1c4221443338a6314121f5c6ad8035000a1a1c342847f1f490b4e0aa815f006a00143b982d307b708546d142d3806a057c002815504de388442a8a2514a20a844e48cbf1422214452a83df21d627ea150c70525f909be01a80050ee61a1463b415f84de055415083db197e00d40af80091f7251342288a9705a6190c59687df06ae0f84a3d8d69155e30a468e42d382aa00d41378fb902be32fc00484b107b50a861ed8155197e00d40af80091b260f6c0aa8cbf006a057c004826f1f7251342288a970ee6199c2c1940b08de0a842588643165a1f7c93586e906ae0d7c1b58aaf232a3b4468c8fd919b22a4434c869d01e6152c0cf8d310936057416980649a3b286c6818a1689632a1c6818a7887b7055465f803502be00241378fb9289a2a5c553415f806a05541378fb9289a11442378a97197e0f6c5298a851516190c0af82152aa20bd4ad387b682bf00d4529864314c2160c4aa82a10cce4ecc503904916061a6434e80f30ae234c40af85a487b709bc01a81551f72199c1ed8a5f2c8a521a1edc3db023a055401a8a970ee6199c2588d5b17d112c61ed815504de00d47dc944d152e1dcc3438685165a1f7c3748fa525fa4aec7c887230c42148c9c543db82aa09bc01a8fb9289a2a5c5288d1d287109be01a8155197e1a1c34283db001212c41374e53a0ea277a724ca2514aa34dc4fd426fa89a2a5c42f8f0d04de37f459686eb14be28bc50d8a05150e419c17587ff2ed937f655494048963055465f803507b6002425887bb0ee61a1c3428dfd0dd21ce47d3974b2b7257549a68aaf03a651ec57c80790f6e3e3454a82e107ae2a741864dfd8962055465f803507b600246cfca971659356639c94d12e9512c60aa8cbf006a0f6c004940b152e29445268aa9006a50146fe8f0d09621dcc39c971e9973434c54543db82aa1dcc34283db10be388463bc2bd057243e488c87228c33475450843db82aa1dcc1ed86e9257639621edc03519722a140aa8a31152e1dcc34283db1e1a085437384b10c310f6e01a8a530ee6199c503916507b608744ea43db997e2874212877305423f741ed89ef096249121edc42512aa24441678fdd21d60d8463b89ef07b65c7c0378d9e9973055401a8a970ee632e43dd87df28721ba497e92bb0dc22b148648723042a08442919200997300d454b815514a234746ac8cb92aa9356601a81551cae347637486f925fa272230cc7390a7a13b20aac03502aa1864002885522e518660aa80351ab23474004861927b5347601a8d1d149235646c9cd9314b5107e24e84a3258e0a0c14e816f083d1866429845107fa18644144e03806a2944526954f289a2b6a68ecd59006a2a5c3338d1d1af624826f0c93f14e935ee3dd8adb1b1628f268eca51149a28dc2718d1c9ab300d40aa9175289a356452e8d7b14bd356601a815522ea4f6c6f08d591b1937860aa9175006a513454b8a5314a21b463688a369b832844ba28a548c474fd451341558c4605526dec9a1160627026cbc7d7140933ce21190fe97bf0bac3eb87b2916310947ee4623806a00143bb81ff0d0e1a143808fe723de22c4a5392d90b2e24d435c8ca310a21edc3258c351825055601a815519e62f7c004845b0c46363a5efccf3006a2f7c52d8a491b27340c52f4d7bac8a35345314bdf99e6055401a8a9717be2aa43dd8d7b14ea1bcc4e995ad14ea1eec5638a049af71bac37c8a2b139e56b44468a0097bf00d45ef8d8d14a12f7e6c68cf302aa00d454b8a25149a092c56d87e3289a0d949378bdf13f534765a3879b15b533ce0aa8d1d150a00d45298a610b062a5c34386850cce180c7b38a4328f615e46b487b7140e2c0c4dc8cf300923aac6bd4cf38e0633ca6bdc2fb021204bc18d91b49a3b34746acc6e91ab2290467986fd13a5356e26b8fd89ab31ba437b86f919e6271a68ec155006a2a5ca1c8cb98d0e1a1401a87bb144a3d9ca3d8d69195727ec5f6c3650fc52eae5178b31966227b25c8cd0314b52c8e212916682ab00d454b8b9102aa2c8c0044155972200d454b86870d0a1ddc0aa86331756217c4248209057a47bc9b186e919712eae31986850d0e3d9c33380350caa2fb45d5949c97db1ddc67986e1201208548174bab806a4d2a279ca4109e64c0213ed42f14a1055634286871ece51ec3bb8b91006a2a5c13e944d10be21241048423057a4ef49b186e10dce1ba427684b9002a18bcad8810902aa0594ac993b684fb1a143438f6728f61ddc5d5827d10860af482186e70f6e0f0427684b90c5d2eae3bb86850d0e3d9c67986df294e402213ec6850d0e3d9ca3d8777172236c438197330f6e018402f827d05be0b0c10a8307002a02cc6554b91806a116c5c8883f0eee2fb430c8baa97db2a5c9de946b29ae519c1b88b969757428c4144b9188b600d454b884910be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c5188a8b14a6190ca2681812761092e2588463007a1a1c0988623049600d40f3944d152e05543ef835711322acc01e8131232a52246b44ab39566394c5064ab38fbe0dc44ee89eb2a6e190c6a14899a89a2a5c3ef835728fe581417a91951132247c426834d2a220d3a44cc461263e003407c44b18d0e188c0f384b08f070bd499146878c46079c1258155007a1a1c42f8bb710964c7c23087830c86152a343c1e7049600f442f96f9176e5b4a311c1e708c6092c01a944d152e00f4512862302621f7c1be837106f626b44f189c905ea0cf2311c03502aa00f442f8bb71566212a231c24b03ce00f413dc4592685092e01a81e7289a2a5c125827b08c515760a8845d079d119e3fd8d4310225cdc1f78b5c88c728145638a7484f7092c01a81e70302364c5288a2f140a126c543426f83ca4712125c03503ce513454b8d7b03ce217c01a944d152e00f442581811c92367c374824b150228b469b8a02849700d4724824b279e28ca125c15508c61f7c1ab8a9d06ca092c8ca8d7d2306330a0c0c1e710be00f45db803502aa2d2c0c041e7aa9e079c01a815504f609bc004803d262a1164311855d0ac60bf45298a610b0629dca058a970f6e5a34949814b0c3a2d7c44c8db10d760714521835509c633a20f3c467145e297c137827b08ce29d401a803d152e1a1c0988b31158a1bcc0f389d2958b00d45968a508d0f119c13d826f158a01fc01a815508b21a1c5984ac5807a05543c196f49567118444a41e783ce49ba233c26f006a2a5c5598d03006a2a5c137827b158a2acc01e8131144a119c9378be706f627240f3c1e703d6585a559cab3006a2cb45264ac584f609bc0aa803d006a4c5422c97110d0e508c01a815504f61164137803d262a5c443439555152e2b6c01a8d1d14991a1e2018e75171a052c0a98687287e072c3f2c28d04f109ee13d8a8504de09eca19467183d60e6c19446238efa2c5c841427b806a09ec52489fd07b6289a13dc27b140a188c3f2800a8c4700d452844e789ce19c213dc26f006a2a5c13d8dfd165a1bac6aa8a2a84f72e44524426f82aa00f413d88531abe212c5db8453268e2bbc8b7801104dd09ee3118a5f150a09ec5d5491f801a255c343478388c24f1c98f94988c472b143c1803d006a05543118a5314c228c450e827b13de3b0c4ea8f65173a247c841877524f23f7248fc9ef13aa22bc54a8a3108c2213c3a48ef9123d2e762138fdc923f0f640bd82cf12aa244423d8b9d033e26e407f8e29033a247c0a29275050201bc3c8484d85ea2132311cac50f0600f401a8deb144a09ec76186229dc31d447f04ec3a392323c2b38ec303b137ae562827b1dc20df41b88f931ada268a13dcac5152a1e0c0aa80351ad2165c13d948900ee060213dc2f5006a084c0f281d11bd609ea770c035152e55543ef4d6da3920834647936b03b1323e1069362909b03fc4264ac5806a2a5c5628a51150a28bc8818a04958b00d401e81550f060aa40c08c8f1462281c5628aa506c227bc6b689d4958b323c3c18a1d1462281c01a803d02aa0aa40c08ee11ada2b144ea82cf1df615e45214efb8f223be637d8a429deb281c049c42501252b16212803502aa06049d9874901262b12770ca1d146210944f78ec31fba2752647c035007a05543c182a90302323c54e8d6d1559323e64787bb006a2aaa2a9c88510c203c42a94181801a0602562cf1f0b2e2b126b6c7030ece412c6b6859e9d871c0c3b3859f028a2d7c0a78202991f1e0c01e82a9006a2a5c0aa8895144a27ec1b28c8f2aaa1f8c37486f9139235f43b3904b1c0e18b46b6c14516bd323e01a8a2513f60d945554b738e062dcc6be4ac582aa00f442793631ad919c63388fd895572a5c3ef4783807a05543c18333262a116417e8775109610dc0a88bbb07aa0614960881f038e4a4c29b86be8f0700f40aa80351556108c22e915f108225cc3c18ec307563b845628c8e9dc3012430191b50372195c0b68b0902124c6a761c03505ee100c6c785972912079459988df065236c492f83ac958b2a5caaa8ac49d571bdc37c89c69c2306ac4d547838e061e0a647ca611462281c4f78cc513712aae55585990b2e1ed401e884f0eea212c0aa80351f8a36c40c08151117a0f541e781c7103e1afa0c0c00f03012aae01e884f0eea323c4258155006a01cc0c08151117a18ac3188aab096a207441086bf051a0f420c0d083112a0044bc38d8b0031055601a8181000a1ddc01e9225057a01f40ff81551c21395eafe88109c2302043bb9225057a3c7a701c5ed0d45364ea26932e9af735ec56d86849af72b6c5264d5b946e0d945f14aab95f253aa342ca7514f234ec53946758cea4452125c365155506061258685006a2a5c0c080091ab629d455d8b2c9ab700d454b8685049606046bd80089aab0b4c5004d1dad56002a343c2f5069a5c641aa41818d0a060453b8a850d0e32fe3768a428d0f32fc53f8fcf148506063428b1b049600d46cf4031830200c2125c03514a61a1454b824b1c062892125c685006a294c54b846f155237f422f84672672092a342c07d010200f49128f3b0eee0af478f8155802a055437343db86ca5d9a0aac5970972422a01ec0350d0a1a1c0aa803d001a003c01d83db000a34663808fa499b3340c00c4b658a9a2d9489343db82aa0f6a63bc0190a97) (ReplayFast.packedGroup 6 0x4e6c3b3928b206e1ed4ad84895881a1bdc37586e91d5628f46be8ccf03d64e6c81b88ff0ece56c2435c0850dee2a6445d47a18cce0024a8186d50dfe0024a81886b112a1ef433388990f41225633380092a06225445a86eb199629ca45acaa3287122563338899112a1ba437b88b51177530c3ef48b58b22175cb1488c926f922560049503112a3d1a44cc6510b2210345c3882b09a6134481b93970d6e2d7ca5f8083054e052c17c95aa912b0024a818ccb221227aa435c00910d61bdc523486b80121bfc43589f30f7a52d2435c6510b2200242068b871056134481b939716be1adc9ca814b2b6120366838a568f43332c4f546ff8cce0024a8186ff151e4f7c9eb46ff8cce0024a81886b0dfe002440686672a061e843dd899714ad1e8633387a090d7002442e915e901b0024a0647fb933e28723d0c9970012282c51a944911191bfe4cb8a8c8dab2a3c6658a808da30d8c4dc46a79ff2255c5b246878ee65c9213dd38d08be09ea342c7032095188e22c884a8c2b27141bf89a8890f1cc424345cb86ae2e5a2cfc1e5003d15ee53f8eb1150912063bb884684a3047436641558d4a2f7a01ecd9714bd00d662c89a8801300d401e815500120014128857b04f600d4004800504a21dac7f381ff007a4e34240859f09d916ae52a8a1113f629441a489c884a300f400482510af700d4002870117323ef42cf8b33152a581a128c0350012001438081550af609442cb85991f89094601a8009000a09443808e0d007a18a43188615186a05146b980648b3f00d40ff8005156a0aa642a82a88af7004491c455d8e0a32f228ecfdb1ded12c64088a5484a300d40048005007a2144571884b176e1dac12881930e02410caba859f00a63022233c7d713f1094612880350012001401e8851176e3462128c0350012001401e8ae30ed621445db884b03b2064c466859709d908c6b768a1084470f9469141e7a0c626e20c0ca2b147a42b44e740bdac5e29e2042ca99287100ae4fd8a251ab62942004c155007a00d40c080850056294c0048a1d271a1dac0f38af50e4a02f4a2696e51515079e0c08085007a00d40158009143a294c0aa857b1462079ca268cb883cf15ec518827b140e4e348418193031a12043b58a1d14c2079c28d8231044627ba118cd9121125c6cb8f8ae102f203543d04223940e28c49d98aa505d638740f88f1e8057060401e823108ce1dc401588470446113c42f4223807a0604042823108ce14743b88155108e00ac2468489096204c42908035289a2a5cb7d87231306263c9238251232a088a258c03d0302021411884670a3a14843b8807f006a513454b8155271a2bd455a96fb0e465bbc2418983131e01949b195470fbd119e01a8231010a06040aa803d096209ec233844f152e5134553880d0d4e16ac2ae8643152e2b6caeb45ab849a0d5c9cc4467807a05540c08467096300d454b818104625134258803d02aa15ec1dec3bd101915ee9c6876b10d512c60c08035046251340428a97007a12c40989601268612042bd8ac713ed15ee3ef8357153a0d948ca92008a97223450444b1830208c401e876b2651119e01a8231289a02149a18481278e11846f88895001a190cb6144378396085a118c18104621ce47304231830200f4042803502aa08c4b81827ba71a1dac2308972846306040428035152e08c43b5954f166a16aa118c0850302055439c8bef1b625b620f3d4452e3618c205ec7392db636c45f740858302055401e8035017a021445a87710a422cbca44948b0c6218540a58b0100c90216118908308ba021205ec18102aa00f413d80bd066611640158c9f086d02f613d8181007a02f43b88dfa817b02f422e8449006a09ec0aa8a971be245bc69b8d40817b09ec01e93ff0302327c01a815503ce02f401588950022003c66c42318ee208c4423427b807a060413d915f1082021604290f684f700f40c0884f0e7249cc38e95531f1908c62908b2f2912522c594881d04da1c7a0f3d38d0ed6117442389730a424a9cb7d8230830306040f3803527b506060c081e7006a513454b8aa7077a1a12125c11d15022a1c3758e1e830306040f38155007a092c13d854b089e30ccb7c877508ce12c452f963f143630a44f69349123e21344e98c85136d12c60f381550302152c01e8c332df21dd4233827b049600d4a2686430962558c22780350abb0e044268ffa88cf0ccc23384368a9709ec125803d006a079ca268a970a9615742e58a050fbe0da41b589d30af626da2e5c03503ce5134125827b0a9615745559387007a00d41b4836b1a7627444da857b8e0635f419e904b1c1a1ed43258543220d157632195628aa727f41af89e48a9709ec125803d030200d40f3944d152e05542248dfb27fe1dd42a583f705ee1574008800f0c8631da2a5c54b1406319c4f5454b8c861f7c6d284e7940a0d7c4f644b18022152a233c44f05fa05442ae8185042638da13dc1e704f6092a231c87d10f221a42a980f11ef909ee5438d8b1489092e01a81e7152e00d4528944d0da106060f3803d006a092c0c0800908c609ec5034463806a2a5c0c0940b0496294c0f38a61146229dc2738a7f151626544aa8911289a1a943fd8643102a20448f68d3b08ce0fbc396842d2e2e07f43af88670daa22ec46084e30af61bfc34c83610b960cfa0c0c03503ce)) (q (ReplayFast.packedGroup 6 0x200c83e4d19af0e4d1c007800d0022006468c897f0dda3ed49aa867323d31d4c56a87a72c693ed668c897f268e0024b3f8fb49a33003c0068011007634628f1c44f06a5474e0b98828a37319a458151b58e9243d28d3c669127d46068c09786a3231e5c66b51838de25e1a8c0c5e1268d45e63dc9153a8720044007800d22a60062353c3710d4e249a8bbc05f04da49da8b7c5f928713d1e7a38a6295531eec554516994ae190c547515d85ea4a2a8a5c635203944fe3368cfca2673f9c93286e2a23315041978fdb0b7a197a88aca0b14ca295c87389bca2130bd48d651078bf6427a881c3911d4140060298177200143de02981770d7e40062a084b520020192871c59309a2171402986bea1a72614004899ca15f1ff485750c98ce619a4857ca0b001227fa852c4d30cc5428e5008a0b28c21d4c6c3509f8af2438a83ec67b2c6941b62c59184a0cf15043314f7d941628841758f7ca0b7017c33150438dbe40be3a491549fc32a3c3368a6e9f9f338c4d64fc5ae6a28b27dcd23d0e353d1e7a389ba9f1f1f3c2ea4f89960627da7a3ca331e8e28227becc55146a282c53289bd1e4642ba15ac4ab217a0ad27b7cf6f151d3dae531863914b13d9e2cb91c504263fc27b2c56119093d2e81f899e9e93165c2cc9041040e3fc27a3ca8f207e3d1692c8bf29e8340fc5814c81807e06ac6404f3393763cc65048a6f1af6298a790c9fb14ae45345254f1385d647f2782c67b1fb13c0682d80091755399e1e983cd032644f25d5ce671756292262acc552c3656f219fcba52ac20cfa77dcf1b14b13bde4ff84311451399e5d58e669d873d0c4194e81935e338c5134e61873e46341324e538fa220d2724d0531e920f3a6fec66d13fd2ff60f88bfc88374f5c7c787d1140a27dc4fa874d0835138696084e1079d33ae67595bd106937ee4ed89a513ee41c44fa4deba9a628bc4f688771409367e400880314d135261818d489b2f571c0324d93941e407450d4d7b81de1f5c2f28d469ae73a245384d5b8c0216548f14d558c0204dc09985c71a8b05c4836424f8faa17a41274d43acfe29c26a0c7c1102134760f68064965707147f84917922e2a32270c3051655137626e84e115a134468c08a529a0721ec537863514a933a602992ec99c31c143f849218cd2248266cc7051ca9229e46c820d114e1c14091933c9973284c4fa89dd1d16269a64fd0bd0a4d316e4c78c5a990b06643454c778a82197a593cbbd239211345934bef951a52cc3ef4bdf8f6a12fa345c68b00121a3a00dc00900352c065d58b010b492eae2c2858314b1082e10582d504ad2e463fe91b8960321ec31a8a6e958b2b5c51a4aa7948e446c53d436381b2295c06a836311a22a9c3218a8f16be2c02553c39f1512035406c80050e021fc442d8b5f1589234652b88cb94e218d47a1925a86c728d45448a5713b22a343dd86f92875050606d8a4716ca26f45c88a351756232c5538a0b06c62f7c197877b03ca276401f8bef02d617ec0d58be71e2e13444688141016d2f9e2c98be697df171c2e084d117cf16544684bdf96ca26f45c88a351756232c5538a0b06c601848cb8a2118aa0bac8578a64954f036c1c38bd529720cac35a81770b8d232e5d58b91146a2d944de80db00c2175c0d588cb14160e1c1958bdf211229c47a18bb3151d232e5538b65137a29940778b91146a0d8c0d585d7148e2f7c1ce88cb13b12f7e5d58bdf110e36c45c88d0c97bf036c030903b21122f7a553ca650bae2d944de8aa714e12f7e3f5832a97572d944de87b505ea4c4c50584d1110e3c5c53885d7154e29925c8ca4701b60e647bd8a890f6a4c4c26888870b8a18cc5328f4319f52e1e1cc8f7a96cb46a40248b5d81b60e7c3009299026d2d2e3d69086966b0d846884b3194ca3d0c49f4b298e4a324a58bc0050e021af47ae81e5238a1edc6b493132ed612e456987109603295c319863514e249bc415885d000a1c0435d81e5063a47143db4ac5948e295c5628ac7000a1c0435d81e503da471457c87b7063a20aa563cf4319f92b166c58a8c9577103442b8826956b2ad446c8004956b0e441d18ab5047628d41ce89f314160b8c52b83a7137a57845104ab5873a0e9c53889f3137a408c52b4535a14e29c2127c6ed049d13fe5058a21084a338208aca0b146a26f41b180ef09fe04548588a20822b2a244de81ab080608ec328882b022a2acc1ce853495670bdc195919901b60a6c03241158476100c328882b0b2226f42a181150b8913fe2118c55171a08ec0a584fe954f3d0c6a24aa5839e3c4c38e853b0e4525ce1f68cf69277285446b89e6923f27d446b89da91ff07343da8fbd0dc21dbc38982a7001d233641f8841033923069a3897f1f6a59fcbc348bb80121c8c0e78f61248e020403e8f6a916b413c35f81ed03ca494c29c806491335c149a6486b90d629344e788958df2341a435cd030a9d1e861b58da08dab199c00495030daa24ea37fc1f10dc91b5637f86d5150e28143d08a510f7617bc59687df0dd20d5c1af836913da274c45a8abb14e91e8636a86ff150e00245448a7d100228143338651113227b465486e90012540c4cb95c3106e0ff49e5842316be052c1e883cf06064aec75946d58cce0024a8186d50f42002437f886b0f76295ca8186671d0121ae042889510d522d62068d7d199e) (q (ReplayFast.packedGroup 6 0x3e6c62c9783136219a44d753bfa20e26c29dec9ed1346277c88389e0a76f07fc32e93b18746215c7374121a58e215c0904e69879e39a49d7c16b00c94eb60688076a753473c5848076a72b2eacb1d8b012c254ba652b92e914954e1e1c3919503d64e0c17a810311dd4e0e17a838711de01f40cb821924094df617a935ea6df134435e535f8d7a1aec2a19192a6ab5a840db4b698b2e2da29a6c2752d3d4d2e0e883cd03e224aa9a3d33d00fa1d929a1c97702064d060c58178a67f00341088f950ede0b0a99cc6bb0d7207b42698064a65f26f43a689b4a65b4d3c38d8ec90a2a0032994d0cf1f494c8e381928aa1fb1ed487e531b8ed6471c87c4eb59d6a2a228e5c0810eda472a935c53b247a49aa98cd2af00f20e54980c7050c0a1fd297dca8f29f62042974c27d1d754b963368a46a5b31ff440952cd9e22204a965c44707994abe848904ea54f111c0065091881603549cd429b881a4e6c848829aa5431b7cb8991dea1172a345308b5914d92f360ba939a853710341ca908b05362f3294cc6e11f7a1dfa5e6c40d2736422c03c934117990a6e17d8c310652033c14d80650a8a2f32845c70321154a4e2cc859700ed4a4631a89fea4f328141b589b6a4633e2c419508b8e72422a860c00d126a4302845c853246201e41ca928b1afa0bdc17a82fb2116529c8ef508b8f6a520403f90bd219e422c7a19273132e26f45058a6514ae0dac005527585f20beca7f52318e0a410642b8b7080f71d34542407980f6365c2a18d7c80ef01dc03c4d97872a3dec1418d9680f71c0c17d82f92462410203cc07b00f20032939ca8d14da281c50e8a610cf6267a787cf0f287149ae38986dea4cb0514317525f8c7224ea858ca171456280485889b2a4b7215418a524f94c629647b588d313c948de53589ed150e48d631c88d285170a2c16c5203ab624ebc31752018bf21f7a8f9c1c5042d47b651a80091451471e4c78722a05b0024816871d0e36491c031923ca05b002439d873d247a491c391475d925e20bc383820d2392323c72a8fbd0e921ed417e902d0eba12e451387cf238e3b7451451c78e22207442d5183a53a5afa3aed02d05fe283438386bb0d7207a425984d1096a494c8e48005145a28ac514875d0f9a19b4b5942ad90660ab441b51818e0a00028bcc707120d454e01d8b70968f19ec5a3512b941627f47268edc80e31aec35c82350b6e150403851278e72432e41286b918131504604508393a20e44501501788c20032806c67b127d3db6bbf8a509d4b5304424856910953a3e0ad81bb02f139d61cc8b629be3150c2df47dd810211aa28ec6610a3a004c49182f708061f746f88d631f1a1ce43db801501560cac3f48c3d0d7137c617b8ea50a39358e17b840307a6099c02f80630522197c5e94d0f870e0caa3eec51d12460bdc201859501a6343c19581ed0fd638e42e046618a3a0054009892310a2215c11d859106c62c246b187dd0cc240da4bdc9b514d24bec50146c7a29a299228ec6c70a3a2f4c3a28739080637c449180f92bbe099c00b911d03ca1fa459946c781f2100c17b877b0a3a2f4c39c8df103fe248c42888570656237c1c387e903ca25ec3db858109763d0c72691330d8e4f926f8c51d17a6248c2018b5f0e86036c55988df0fd61adc2e34c8b936629d46598a3c91a316fc2e085430ef11476491885101f20bdc201881d06c64a8428e8e39051a0ca488c87e90d81147628e81c7051a25ec468817506561fa44bfd1c70d71234606f8065065615043f486b886c7194411d40f985ee100c1cf917f06520cac0ff80d501962344146806501f2209c2a2882881f30bdc201839f0656032c194917f03fe035446881c712f60a34032885710a203e41b18f431c9a25fc03e827915c2146438d8749106620e44018ef692ff0bdc0ab8bc108d634a24bdc07b00f201dc68c48d185ee100c4bd436388060bdc3bd885710a20bdc201839f06c60caa07cc85108060e7c8bf81ff01f2234241dc579214d03e6201839f22fe07fc4288f4301f120e641d879f107103e617b8403073e0cac06580d522fe07fc19484c30ef607940f68b5f01f22f4c26785390d721c049f188ef01fe055c694912b0846432c38d497ba59639d24abc2791ce9248e17b8403104e20a45a68b5f0e8a05ac7ed81e504cd15367f884bb0dc500ee42883991576103490d803b081a2aec1cc845196be020e3598e7e807700ec24f884b02e23db201dc45308a244b4252829705b1003e3368556801b346484191811be200ec8938d1921064604008800f001a248c4bd808319161532491c03b224e3464841837b0076449c68c90832302303cbc346a78e72403201dc957001e0044006803b26ba25fc3538d19210646043aa97868d4f248c4bd821f1a32420c008800f001a0d943534c0796be1d1439c84071d1d249e39f971c8afb3464841892312f646040078011001a00ec4ab89270e9215f41b287e30dd21b948c1897e924f248c8a991788afb248c4178ff90022003c4ab800d124e15f4603901706a115f668c908323020d5c1c1857d0fbd45e668c908312f620bc08e8ff90022003c4ab800d2b7620ec2118431124e405c1aa51538ce64d1a491cd192106248c8c09152a0fb161462c49239a32420c008800f001a1ee43de8923010615326f8d1791be11b4e3e986d29f6b) (ReplayFast.packedGroup 6 0xbe403b89fb1dca43f406a8065209e40e407086bb159216ac3f38749144a55dc6e78a56a1fb29345288abb2a161e543cb90050b56289442a8a570ea6568441a50058e0e011c6264ee59576542c5288cf31422338c19482f9066202a403b82f50e021aec35e904f09660354980913299e72aeca8586c51dca140c8cc82f725ae28944d695df073a0f3c67989c89b7f2aeca8586c50f32338c19883290fe202a417c8dbf0dd21c0403b8065209e28dc5269039159229243a48ad499c70e1c1cc8ce29b7f017ca858dbf07323b64198816d1cdf127c25282b305b136fea8582f5076228946718e6f0b55338e51283b1073a16aa55dc6c5157620c639c8b4d104a05dc032829921ee20c255dc6c515761c04b62974b0e72147496086b9105653d43638f9c957729444288a570f2a1e5c0028a4d14961d4c671883292cf3ed452846c5a00a1b140028a4b149a2aec4b38f4d10a236fc52b4f4d8e7e209458f85410d4d36fe3ca879719c63f0a4b3ca370e7e1c1c35c84c114a209f4376896714912aee802873f0d8a001452587970a3a2aec87e924b139236fc52b866d1e9936fe1ce8dbea49743f44fd90050e7e2aec512851d14221b146108a4ca1fb401439f851d05ea1edc55d8a2514221b1400290fd0e7e018c4288b1f1aee494a87eca57085654fa842c017097a494a802d50b0e761b140028a4b149a1e543cb90850d7e14dc2678a511a0643f48028a56a1fb0014af6871b0ee200346c887b521fa0e7c19680ab0b3543f651b89ad27a643f41cc909f14494216a8581e5146e1cec07089c90d8a29343cc924b0e92303438d851900ee0bec3db80b114922d14271908513f54f16336860ca6cf1e6456a524baa161b1439d8a37149a03844e486f50f322b545244d798cda48c2362cd792a161cec38080e10d721aec29b84cf03ca01dc76897632bda1db40068ff10d8a47ca6bcc7950f2e1cfc3808ed10d721aec89387490ede1dac29b854110ae295c3908d79105628944c5895f19b230144fd4d798e7e2aec512851d14221e543cb871b0e921dac6bc8a56a26f1c046604fbf8f2a370a7d6c30500ed3a761c793669ae7005c7f84be79ae62a3a2c7ca210e163a745f383090d72134c7d68a8f2876194407b858f1f193eb635d81d317ce2764510859d1f5a26f49e2973b14693eb651083e50f821aec0e98be71f7e27625f3cbe7144216748818a0b226e1ae435d84d309a2074c0f481df00ca01dc06885c10c66196c5478059167e492c7d6513794421c2c74ec7251d3a235c5474fad86ba26f25f3ca210b222f9c7d6943303be5d2c35d8a8f0e4a0f9489b5433944216447d6830928662a3c1f2943b0e4a44de89b8a8ea8771ae435d976312be50de8ac85630e3950ce39c974b0d725d8c4af91590ac63962835c3090e1641aca10859117ce508ca198e9d151d50ce18494210b222f9ca11872514e2203c3fe94299ede3502a11c2750d724fd48ac919aa0d70d5c8d48391137a282ca1180730f6e0c1403b84d10d7229948278f210ca6148c835542394161ed45f38a651c9a09d40ef80ef03a207c490a542180e61edc8048305283f134403b5411919240226b8cfbd0dc63fc4a538d70a81f005c00996070db21aeaa06d56f14e2167442b8a471f5259fc53d4fa98e023ea45a75407881a07b4415863315f23d0c34c47dd80fe1f72a02c2f707a54ffeba08a20a7ef340c40853f58e3a158c39053f18e3a1c8c29d85249e37157c39145d38b9a174c3348f1aa28f11548a353e981ae05dc2e053e18c020e7c06c8132a78b295c9dbc601276d492e52b860124964ede1d287f4a49705044f991319a4a28d288fc1151ff70e1c7fd511580fe020423441159e02299488a81151e8541f641d8a649fd700145984fcf8c6a29c2695cd2b0a6e080a790cd7b14e1338e428866d14ad2fae21d8a748d8f07fc32e93c510a24edc28e86331e862eac36393d32a4224845f58fcf14492fae7a193e122621f3c76e891308462fac199843127d12fae62c907d136e0e447718753136524869e989a3114f338c4ef46c7914e07fc32e93c510a23d0c9db863317d61b1c4908a2f14d6453454446c78d8e2962490ccfb1242288a5f5ca0513fa33ec4fc4921947627e48a68a46916f0f4c1e6819308d5229e49081ff0cba4f1442893b70c660bf445b88a721464f747a18feb1e422a245f58a749fd74f743858f4314b2299440395c29e433c8488f8a669e4324fc51d8dd1148d24860ff865d278a21449db86331e420bf445b90a3114e3fac490512b944e288c49f8a2a924307fc535892114bd229e1d388a69fd73d0c9ee912b1fd6492c49f8a470ea63b72895ca6714b6447e8908a3ca1474f245284f2183fe19749e28851276e3c840ff865d278a214440e911f140a27fc50190a322561c143a4871b0dbe14e491e511f83fe18cc9e2865d10a23d0c88f8a5914d633ec51d511f83fe18cc9db93c50cba21447a186c7223e54ec517511fa29a447a363c6c7144d4fa651389f7218a26a2790cf2114494f468118a70a0fb27fc4ed907d13494f16bc193d1278a4edc0ff865d0a3a18cc9f493bd18b216145148a3b220e29aa9f4c9b719fa26aa9f2c93f13550ce6acd8338a7c3279c62c89b0a7b3117422d800ca7a307fc5288633279328dc525912114914f160ff8f9903fe197428e86331756)))) (q (q (ReplayFast.packedGroup 6 0x378600280eb1bc22cc64288a7b1662291a6f0d63b05ea0e1c0028aa90f2a001cb8586e91ad235dc47780e31bc2351c53487990f2a351c6f98a669bc31e546a38a3a99573d0ca3c4aa995522c166558b0514d532ae00484d8960b19a452f4aa981d61eec542879b155226dc2f88b050e024fba582c0eb0f7e2a1c3e189ed0f762a1428e8a1b0f2a32ac47b8b050fe132ae07587bb150a2aa44db85f10f8627b43cd8387140a2c0c52f4aa981d61efc54387c313da1eec542851d14361e545548857160b2144517855715112aa607587c313da1eec5428a5f148230043808de090d735ec4dd459b9f362c0a26dc8251fde209a24bca6d1a2214249e2415b85f20bec03b40eb94a2056caaa80eb05ea27ec24b8a4d0dd6136c5128365264d136e0ad955529ba136c52b8497149a03ac17a89fb081a214c90d8007104e293c5af81752736153a26dc15b2aaa03ac17a82f7092e29343cb95a11b3a2942075c15b01d6295c24b87d909b6006c525866d149a1e543cb8fc281d703ac24b815b09b61ba4a6e95550b3621ac0f592df153e4c9a435c15b0fb2125c38484da8b37214c00388270e861acc43540eb82b62a64a6e9555081a289424b87d909b61ba43848cab02b655543ec8a3729ba1034512841516be125c26d801b0dd2166c07589ac8b37515c0f580cb1ad21afc25b859a916b035488c44db916a28940ad94dd09b6294439c8a4f0e4a125c5268aa90eae2722554c8b502b61f64a6e84db2aaa1d0c8448497155207ac97c9193153e0e6c81544db8d7222d426d815b29ba55543ec90cc89b722d4512815b2aaa412c4e48a5106f6125c52686bb03ca1ae43ce879509b643fc4d693af160a27ea9d7c0091ad20e1425b88ef01fa166a26dc15b29ba55541188009092e293482589c90de61ae445a8423275e35a425b84db0b354ebe211815b092e293437994dd2aaa1e644fd95f321ea28443a48f6d08062f4c6948ed1275d136e0ad955509b628943ec89ad26c249c2995d0f513914c960659119870a0caa70ed11910553236004865e916b056caaa94dd092e293445a8a51081a209c4298a570ea620ac3cb823115f2360452548b582b65554a6e87d90e8a1d0c8d689ad0e72125c554936110d607ac64689c890d72944527840d28360ca44fd839510d5125e0ad94dd2aaa294445a8a251c3a0a6c3a1874513921be44e487d9092e46b417a89fb06d24c9270ec15b2aaa2944a6e88b5144a387454c86bf285e10344138853280d3876528815b2aaa537445a8e1d1449125e3ec84969c3b1a144e4840d10561be454c8c3d096e35a463289fa916b29440ad88b513921be49954d6389662cca5b9c2fb019e0cba45ac8b514ae00240ad94dd2aaa1c0c34281eb0e722dcc1038e1d14220bdc6b188df067a577a70ec15b2aaa53745b981f10d0a1d0c0f592f913f60d945c5c79d0f2a38725b9c1eb0e062dcc59948b588de056c3ec94dd2aaa1e54417885d124649bc508800f1495001e491873922f62d34003817711692d860678076892f4d8464689ac84631d1424b415b94a2514452b8b8b2a16294c428943b28e200240ad823116c233cca218623219e4c2c3455443a01244cc8fa84eb294d33ce6bb807296c32e2ca85945114ae294c4288a4928e21fbc2eb800914965e0c49789ad19e627ea118ca5328a2295c5c5950b10a2510c5088b6113925e0c497823096c3510c5128b8b13c60f64a288a5714a6542c4289471043e51ec7d78b60a8f728944f1943b0f2a27ecaf9916728d707c46b84b8ba8e2514452b8a530f3651ec51b800914962e2c4d68a490c0a19a45ea946aa8f751c4a288a570012292c5298c011492214451b94739a064482a38d43b0e02294aa35cb0313f5519e37d90aca8a3510c5128a5302b6293c3a68795221a332c50881ff289319b452554439492294c0ad8a4f2886376452b54458f2a332aa21d43b14a621547d4543f81c62d62a1dcabb14a550ce428930190962124925d711214715a4345483d9e8620f2696c66d03e933ce3cd91b89577292451b86c5800a292cb3f8a4c82b72aeca85815b0d8a038426481eb0e0e014c82787b50d7a29440b494f50c5e340c9e446c58d8a2aeca85815b232e0a0c67987011a5a594cb85885b00121dac36f86e1247a4bfa696cabb2a161b140ad828314aa29444e48a25232e0d245084cf3800a2aec68190a299c73d0c2ab4bb99a3a0ca22d5c6fb03a62ee20adcabb2a1633cc0f28ce305f601dc190831905ea0bdc36281ed00ca07ac024815b0e02223c89987f10bae135c25c8a490c0a16ac42d876b117516ae48381b514ae04b433980e31f1d056e55d950b19e607ac0248ce306420bec18c82f505ee272436281ed00ca074c0028a4d0cba59d42d58a2502b6294451b86fb1a5a27ea671c6c51576542c67981ed00ca07ac6df89ad19c61c049254ce39576542c3628cf303da01946df89ad03d64c045088ce324964c0e302888ea4972724528924b146d4c0655d950b19e607ac36281ed00ca36fc52881e503fe197487e8077135a2aeca8593010f6e12ec3028bd522654c0651b89c92497293485b8a48a1fb36fc0678147065634a40bc83992ea13b9617b82fb24a612d403b415b836a05e4096819102b536fe1cf93029a5b26b41b38d2c99e72aeca8586c514a233cc5088ce31b7e0cc419480a905ea) (ReplayFast.packedGroup 6 0x176e554874d0bb5313608a944d01d61eec3e189ef0e1a103413394ed06520e5caef8d79189a34426bcc73920ae356470e4d1181d61eec3e1811513de099ca268a7f19262d7c7ed8b7299270454a2680eb0f761f0c4f7870d081a3c0c19d870d01d61eec3e1811513de51345548a8d0e9a176c536941d014a3d7219dc115289a03ac3dd87c313de1c34133833b1551313685c892296e72aa408a80eb0f7629fc3e189ef289a1c3490d8a8d0e9a281c3ca88a714390ceeba58a7f081a25fc35d874316be2dcc03b86bd0966506c626833b13a931362068921008e313219dca07043e499c19d4c4d881a0e5496f8c4d05361aea63bcb5f0d7e31dc4154bdba1d627525ebc41500be1ce47c690571fb6255e17c8ee492430e6c73f470d822a513407587bb15521f0c4f7870d1a2229b4521912114c11c36004885d24dd099e07587bb022a099c0048a6d14c234445549121148518963868c92892f35a4ad3868684cf045407587bb151a099c3e189ef289a1e6c3cb862514fe1ce412284972ec5189608a80eb0f76189454648a78872370a312c11501d61eec82894451551176e3ca86091af1169e37790f484cf045407587bb289a1f0c4f781ed03ca099c39c8403209a1d0c2d38d1114da04e43cd879717b62982133c0eb0f761f0c08a89ef05ee5134201892303d607940f6879917a62be42ed885d04ce05ac03285410a721ae43748625114e248405a91131ee2213a490c11501d61eec3e18d8f13dd229e17b8403107e210493489568c4b275474b87210e364a943a4876b0ee229dc8eb800d21ea06443124267822a513407587bb0f8627bc49185db10ba07b45e98af914da18cc20181e50f361e5c5c6826710821c6c2848a610cd218322edc0eb0f760454a2687c313de248c0f68bd315f229b43ca879710a62a3433685db17ae2e322edc11501d61eeca2687c313de2f4c57c8a6d0cda18cc3cd87970b3704e43074115822a542c55480eb0f86176c4d1859b137e3f0c453883110ae21447f789e70c6a2482453c0eb0f860454815800913ce18d47e18f4d13ca176c4d185df1af6276c92d88a6a05703ac3e1811513d627945548dd913e53fbe4f9823b2ade27744ef86af859e10ac3574fc393ca3e6c339800913e53d3607587c3022a27942ed89a30bbe1e6c7a6459b81d61f0c08a89e50bb6268c7e1892f13b6542c383912713d6177c554879b1bb227cc004859a9f8703ac3e1811513ca176c4d1950b0f2a1e5c42b885113e6430c33989db1f8641ec41945db822a542c07587c30bb626fc83e885113e63fbc815507d8e0e0e9c6709127288140ae07587c313ca00144f3867b155227a4806c7972c693fbe07587c3022a27cc2ed89bf074e1c1c4f2950b0f2e23dc4ef86731f862fec4ed4fc38e0e1e5472a82fd10fd176e07587c3022a279455487950f2e087c2ed89db1f8627cc339963513d21c046b8821323ea40242598c170dbd3f0e07587c3022a176c4ed950b2c761e6c00488511f363ebc7a6c7012c2120c67a688308bb7087c07587c3022a0ccc94385db13e600247e189e90e0235c4a218b3b839a2cea7e1c7c313ca1e6484345db822a03ac3e189e5250e176c4f48005201a279a2edc0eb0f8604544f2950b0e0219cc2ed89df074a23da2edc79717e5045608a80eb0f7e3fbc00494fb0476287c2ed8fc312fe471481f8d69133e594a7f7c0eb022a1efc5228a63155251cc5374fc381d61efc08a8a63148a03ac3df800514de469c53c490f873a07ac3428259052e3f0a2edc0eb0f7e04543808a79148a298c2ed84e301d61efc0028a6f121e29e27f0cd031fc233f2041c083209d3f0e0f590fa9c23322c5154b318cda4f5a4bfc0172eb9047e7088a22822b2cc41c382f5022a447408f87010e0e4e0c477810301621eda08fcb31022a18145ea41159662047c1c38115232a25fc06a80cb16be01dc11886b91cc3133c032497f870e4654b8582f528ae0cac024881f08a22df4096818d1cc1114607e897f00ed04565988115105e047c17a83870a3a1e543cb87010e0e00147a18451266a4e0c8c6939d0fce001c12444518a3a04545988387023e1c040028451082a2d7c844832701961afc267925100ed11464178f4305ea1e543cb8329264a11440f681e500ee1edc8428248823f0bd41c3840d10ae0c54a468b511db20ca438081e5023e18126dec40d10ae4104228882696630454417851d0f2e2cc46de8c55173536f608a851d10ae55bc003882f1e861e544cb4b3193fa1474509811508722aa43cb94cb0a3a284c21c87011662297439c974b1f4e1ae45e3d763217a4562598c795221d045628e8aa9022a29945098851000e0d0c4e58b3113fa36f46008b710fe226bc5138357035610945e34dbd90a20d0c52e87011a2b5cac7364b31822a299442883431396001c52e8aa92e161ba4380803b2e5628e48568a26822b2aa40758b31022a1c04b858851148e41f45388f671ad104565988701155203ac6de885710a2345408a839f232a291c6f0913320fa29c458b91c509664e2a6f0c1eb0d0a2d7c40f8e7e9b7b2cc43808c010aba58ec93792512266135c3ca879b0ba532ae4e686691b792cc628e80eb19562cc40038de128660d0c8a98ea51c2b38545718df383361a2a6f0cd15281a10f4bc18114966300145984cab800a378449788511955)) (q (ReplayFast.packedGroup 6 0x47fa255c7010955144e06e80050e020a4c255d1c5054e18a421ed0cf0d150a4e38080170f89037e06e8005001208ec21e882b186e11fc18280610a2e38d406f807724ea0a4c232c39d15710a4e00480dd000a11fc18285130a2e01dc21e882b047630dc71a927527a61edc313862100c202847fd8e4d08ca476400692bb042212ac149447f81ba11fa255c74919d6447a21ec0dd000a002429d8701060b0c142558c9e860b158c3bf96c900fa24d206ec0090142164432880dd20760c14b14912f0c021f9cad8843d10562d7c3a280db044a199c79a93b5056a5644a84443d860a58a406e912f20761f9c42b881f0d820d8e0b98299064e105a182c30501ba40ec3289647272e03dc30087e70fd6134c1b1816904050d8e0048651272e0d8c9ee84d1008e591c2c8882b16be1adc3db81490662218c68f81cd04aa10f468d913a86c719442c884d109a63fc410187b7039a05244314305a076215c0048a2f145a28d46ec8a26841319cc35040dd8cc219442c88009041218041b1912f0b1a1e1c79a90bf0d1e483c18280dd22c2017c1e8807304f10c16328801306090d8e3288d9e8413194474340a184120024a4281ff06c6180445f80a110022a245538a64814329f454189b514ba29cc51f954d0ce602821b1c20900124f7ca42836303fe3a1e2c885bf1b3f4e5c0a584d316be4b0a584ca2d100228d2495c9eb100227ca45fc209001252140ff859127be0d8c28e96b904120024a4281ff0b224f7c03988bf06c61f9c18280770f6e24ac25994bd20be0a9c994492b80ee1644004912f254212e490143058b2200240a98305161242fc79a868f241e061245fd03b03fd08265698d9f05be2144090892b1d0e120433388bf1452082438290fb0fde26c42eb81ab0d4215e451d48bf95a60b7c4038d9f024228b47a888511256120433388be9ea32b4c6cf82df10a224ac7a88e870242201c51688490e92433487dc3a719c13d465698d9f05be2144495848108ba116c422800d180f15947f3448190962edc240845d00190826428851d0e02444c679944320120bf41048459180e2aa216fcf5105be2a02495cd9f15a61e7c28e8851024202b487d8a73140628b48a990eb125545f68d38a5ca2a72b4c6cf913f90a2444a87dcad3100e367c42880ad1d0e27fc87d8a66824321444548ee708921514090511987a62f0413c5113a57a38e43a2917ca1f7296451d86ed2ab943ae36392bc815b0bf422c8623109215a4b88877d251e0aec4c983d5080e02b40ab4d9f9b3e2a0c4038a7092571b0c4ac80051b3e3a1c3d390eb13a227ac54181f710a224ac87a50eb8d860014875492b8e9224ac42450eb900e1d2c83ed07d1475433651f946713a1430e15e821aa17309d43da81d10d664fd2856c7d52a6930163ea86c313be27cc83d8c04a10f10c423950858e0e1f1283ed4671399413643d8d24a0571ed466c42aba05626a415589a2a05740ac1b9836f138940ae4ef8379137d3fbe0758a57149a1f34ab34fcfa0c65092743ca6b100e29f216fc80714dd0b0e3938e8685270b0c0e8829305bd3f363b8877300193e765438a331376441c5224f9b9e22589a7b8cfcf14ad3d6e31a913e9e9b1ce435c974b2d8a53d428e8f9c86270c4cb7989de9e57408c4f64f038a1a4ada772ca350f9e289a5f4c4ed0972005c7b042b985722fa4909861a9d7b38843b58db703361a2c7528c830aca32da74bc5fb134d39fe84389e49cd30d3c1a68f2b0026086270ec00d01fe11347d144db904e38d426d4dfb9476161451b4dc3944e34464fe89cb14b630845094ca78f5a162c51d89cd13fe421c5334c9393fa162c4ff4c7794ca162c5384c4dab42295a5d4c2e306b62ea2604c0eb2acd2fc6336899e816f02dc03b45278c5e18ac2b08e0f0a4d2f5e6fd8a0a971f27947cd8b739606268a37fc4d70dfd0406424819b108d00de080803695a74bc450c880b14d1099613286049553302441247c390aa487a19dc84b08a60032133c2f5069e2e3c0c5935481fb15140298e68808b26fc1bb89a10f7a3e4c7c88357023a099c022800900da270c17e89cb01fa275c1fe89370296054c3e18ebd15f20cea3e1c00913b2274c6ec89d086772b8460c853d2cad03f61ab8f911f2626fc1bb89a1008a00244ec811d0f7a099c03689c305fa272c33985e313a62b6c4e7896318c24c1c1a6800d01fa084cb2b8ca715a61f0c32184d1139101164e6811d137e1ef44e989cb0cd20cec17e89c300da01144eb86390f87345c4e34045823a1ef413388531abe21242b4868b0366011219dc9cd139604744df87bd04ce0cea386c8531abe31842edd0a310910cee2f1811d1f9a351a022c4a3093e04743de8267052a442c986804510922762022c11d0f7a099c00080451385099e227844313b200044e141159512286c5358bf114bd03ae07587c30f760454a2689ef04ce1c34206833b05ea506219dc115289a099c2ed87430d7e0454a2685db00c20cec07587bb0f8627bc386840d04ce36c463b45db822a513407587bb0f8627bc386840d04ce176c7c68d5917ae197a2edc0eb0f7604543e189ef189a0bdc17d82f90f6a29fc2ed8b72914f1d3445345db8676045464986b1289a1d145af80eb0f761f0c4f7870d081a207457c817102ea29b4aaf85db151a2aa45779504955301dc7ad9713108d) (q (ReplayFast.packedGroup 6 0x1e4342424d801229ac5029021089e286c9a4809b13d9070600c8a850bc645d442981c1049a27b460e8a0487c31d0c26986590a8d09361d0824d25d5070614d92ec807b29049f38019150a29d437885e3007a4ff4543403d80322a1453a803d10a6136437885e319da1e6ca1c403d80322a1461d8d9b14d500660e0803d00320014187ca6b148229d47028a5e8383006452885ed1481006601e830f167a29ac0e086010032281401e8a750faa0f844f68b13145e2cf4535800929a630dc42d91670fee07dc1d389d2986f180459e8a6b0b222064004830f007a03743288ae11a552d1e46d8a74967b00f46684b13861e00f453a860114820e943fa81c114d6236eb3f8a5e9033035c32985c0861f1804520803d14ea0c3c543962914d620649178a8914be138c2c585e1168d20661878a8723520f844f68019007a28bc50289d314ea07dc3ea93f322ce44fc944426b8b26196471c87412b6e09ac9fa8524861f46a40248d5b07c227b400c8a050c02203c3e08929061e02e42e388db0c660e9451783ed10322c4c03a430fa3520f844f687c1003228144e9835b0092356c1718601061e236c1d28b3c861f0f844f687c1003228148d489d306b60b8c06b830f245e2cf68768a2e861f006401e8a7507c227b48d487c1271e28144e989ed061e413c35f81d316791b4e3a486d292532a1c3fe9255001229aa1f0c01901f20e7c3008ea081f303641cf860100922d7469393e1031603e408482fb09a6426cafa832c81f34f841cf86011a4e062c6ad8108803318046a08d5b01f227b406c8d830b86164c0f2801881f3297c1848d411ab618041c987f50dd200f453a87d312522a2461b8b63150e1f0438392db05fa110c1a681f127d60f8482780fd01f130de494803d1a8218047e88a751482216cb148c369b3f164c03b49299fa20e4c300800910a2372c5358a87145e1ff44948d249b070364aa24d41807a18041c987f50382346e5358cd194ea332652f8c9facfe290261bd67f14d52ff630087f4962f18e46e64929801218e453543e185fa0e4c01e8f2d00ee09d49fa871d0f0246fc1f044f38142570a11dc115080a2bdc71c8824822b20a432d903c81f3035c2e3403d807a297c2f08a40807b045449a803d14be13642798a5101f22a1c11d885a81f327b449a803d15121f1442b80f91252286a279c9ed03af0e7c0eb4115822a0e940eb8935022a215c5438a5f14a208ee8f5893510ae59a401e84d90f8a13ca08ac03d162e08ec5448a5f14d629440758701145e0c2431a8cd1098204548a68a051bce40ac6799008822b1f1408a423b8e0224d401e823b10b65b1406e4b17945e00f454487c50c02223c1c98a0505c6223c1ab8a5f17fa368c3a494169573180406e865101ee035cb56424d889e212436c877526d2093249ac7011f5e2a9a01ec03d126a2a9e5a797830e0218046008943a8863fcc6b84935807a22fe1c991e4807b002442a8851145e24d44a188bf007a266e1c9888e917f2a1c3e088be807b29ac54386390ffa00f4692881513da0f5c1cf917e807b00f45358a870c72297c3348a510bb2266a4a1c935001229ac4288a870c72297c33485d70fd61f9c30080eb14a2250c01e899b89e638b24a1cc8705fa116410a834f01fe4cc47fc936d0dbd24d60048a6b10a22a1c31c8855145e286c49a860101d62dea49ac851150e2154517800914d618e43fe8d25117f27b41cf888e90c721443f747c595121f3c52f466186f24042310ca8909b23d1452f4409800a1fd42c880dd001202846d884090b7e18cc3108a83151e2a2433089f28c4300143fa80dd00123a8420486211bde548a310c0050b2236c42df80dd0c4229f45408a7324662972310c6330dd20374050862114f229d44f486618e4e3502310c6a500125184aa680dd2a2a59343e0830f0e4e3732204c0050b221fd46d885bf253a037400487f310b6188420481ed19322f94a30899b0261188606e80092a1d163606c90d88a770e8c42d452788724282289cc45091a4d22189c313134a276c1b789f689ff277c21889f2897343244fe447f8012216a182c601074e2362149ce4d1069037e52b8a6512862a3a06ec0df0caa195c57c80dd000a002411d87010e8a1ae409491c50f6e0a4c86791df096630f2149d1c500120a4c2598f7323bd0a4e8e28c9f00ee02cc318426f894a12740c6912c81bf09bc06e80df05260e4c002800904761ed42cb859900ee084c1a8834d01fe0c1494f911528b6215c82c8cc8860b13b492195f884df0a4c3db82f50526037400280df0726002411d847f11ee09bc31490cf0e2109be13783048527037c06e8005097243ec42b87051e920e9c004823b1bc20a4c3db8307016618bc1378526897355bc0048e4d01ba001411d80eb18aa13fc380851300da25fc8e29267271612e427587108a2728648878a1a89ff0374004823b1c9a53240028701162e25fca7a91c524ce18a42b294a689570e4446c433f89fe28d2137c53b029d037e06f859901ba0014004823b152a360c3db80b30c5e18ac293903700c244da06fd56f01ba001406f800904761c0419f8b5f1826080c41586bb0f6e09bc71a433f81ba001438080df001208ec07585130956005c2c690cf1f7a18b40f881cd0426581c0b381691c9a3154197806d05560cfc4fa458d81be037400284ab002e) (ReplayFast.packedGroup 6 0x794109941b1fb6464c0e883850e2e1c5480c8f1f222a0d520a4c73900120524162ce87150d052600d8027028a425c17a873d209e1cec2d482c4828b009c07a873d0292154c0a28307153116a63dc8b9728720d5c55586f925161bac4e74553801258c21a0c64319f905160a4801b028a009c16283410b9646521a0c027281203d4004873d00ee148c13f8f371e6a3d82183c59103e63c545d342c5801229dc5428e05151905260a2800901ea425c0a495bf151905263dc80090e7203d402c87250292282c69b8a351022002401380f50e7a413c39c863322d216440f9888701b64c4c35b8b370b810526013873d209e1cec5cb8357058a0da40a489d30e062aaa0a4c7b9004e50e48e686e9232a052213fc59704fd052601380090e7203d402c873d209e1c94409881107ae18cc2d1814900ee07cc51b414982920bec06796a102f10b163dc8a05239a27e20a2c0090e7203d45478a1f1e962822068cbed1465009e06882c5004e164439e80f503e6037c94e8009209e1c043db81af11fe0c1c0a49687028a1a3a068c73928ca009c2c8873d01ea07cc06f8009209e034440c85d706821f7ca59855329862a748e681c08683540c5469051068115f68e68a0e81a3002401385910e7a03d40f980df2a061ce4a3280d12a4a53f4a5b92db1eee300c4e140d18e7a009c94e8591058a1c0c06888ff0f6d034639e80f5004e07cc94e8591209e01dc0688cb081bf2a54633402780121ce407a80590e4a15f406f8a8b143a009c4f740df81d6002439c80f501be52bc3928739001203d407580591cae1c9400480f527fe235c2d440df8e72002416280df0c0a14ee46c853b169d037e2be80eb00121ce407a80590e4a407c2f782c50e7203d439e904f0e4a1c0406f81af23de346495d92ef0c364cfc29191f4835f14843b691c71f79037e00c8049001206bc56f94c91c9a0e4c07f91e701bd2b7e07594af00b22b7cb22881095bf03ac3e7867300da559cafe8cfd141d17be2be82c500121ce407a80590e7a1c942f78adf151e2a2c9ac903f14c60a843e78f451a3236749dd8836828b413c0a292650c561c4ca2a8fe69e8b14848e545ef801217ba2bec0090e721c942be85ef93e627c42d4c5a313c515f600487390fb203ac16280f500b22b7c5478a55287a17bc38185a923922ef497e85670afa367483789ba9b3b08345318b9b08463a7256fc0090e7203ac07a80590e4a59ba406cfbd268d0b16004873901ea413c39d872512323d447a287d928ca0b149b08adb136627a41bb8ade858b1c941628a4d14f2168c53d42c58dd620347d686eb0fb2519442c80590e4a3fcc6ce8423058a0e842d18fee9fe73c7440942c58e4a107c16290ee9f5b1baca3b4f518fb251940048f451d0e3d4450b8f73801238b27a8c59111ae27a456d85d710325ada48cc73901ea1c9448c8f45a95a2a1a702d23314c1246670289189d2f3a5c50749198e7203d439280051231381639c80f50e7a413c392929d03e6246400493dd1c0a285c53c8a7b13d237e494290a10846546c21c83a31402488c74dca9500ed38160048e0514425d045474e058012016471a8e051c5938d63a9903f1c693a1e81f8a792bb238d65318a45261e222a716ca212466284a702c7cd0ea616444198dcf0cce312c0a484b918cf347c03b4ba78d1a01da555c3571556274c8ae8a0506ca0dac5179091136d2aae1bd836906fe28bc5029109136d206e0a4807680b301647978a1e8b1f28445288a57189a293402c8ba683e7164429181f28a4f03acb87434195162a3450e8527140d0b4e2c789f281eb03d463381fe81eb002439282d318ce03d454685a314a503d663382d30e720d0407a904f0e76206c08e94650012199c5558e05214252ca702c11d0cce052c00490e92142589240dd04f06821ce4004946510b2319c0a5842310360f5c1e883cf0e2e1ed417e862f15560d5c59e8a9c90370d0439c800928ca0b4c63387251d3645a440d4d41ab9a4d4c5974c67a09e052c39e8c6685a70d0439c9465209e052c39e873b15160b4c52a8c678b224a74317852317df34ac3db42d385a627c22d4cc6714110b4e0a585a9141243a416945a98bde319a169ca3306e25d9a07ac341209e052c004873d0e761ce4b4380f51a8257349a68423258e05dc3168521237e16a45048a3314aa298c1698a8a8b532a5c0758bef29024284ad985a909713506827814b16d234ac39e87392752350403b805302ea16648684341a09e052c39e873b232e0d049a687171c0a18c45b4859900ed3816827814b0e76465c9a682f717823b2c702800c86830d04ac04e0585ee52243db4d41a7525224290863102d6054c032851100ed34ae1818fac98e7274c37e8a4098770dfc3ef4c378cda31ca60ec827167b151424f849d02e20a5c032477fa7124e122f1d21b0a8a209a159c2b32639070600c8a850bc6290430181c113a61bf4632877e9627036490d839725da49ec71c477f9482006454289d30dfa178c5029439049b006454287b90f7a2a1c4f680d92919070600c8603074200f40e08a89049a2814810820d143620145ec8f251d3a048c3818c8f1f7a082c9a7877e849b07045448eeb04991fde381829b2095093601e8019150a178c50d966113da1ef43fb41c1807a006454285e303822a1c3dc824d0fef2a143ef835f13da))))) (q (q (q (ReplayFast.packedGroup 6 0x15848ac4149819e2d44024904f0292035c1c98d548293164c2ca87b5019e2d440418145209e1ce4392814904b52d4642a8b508293164c2ca80770f6a2b7c10d8b111712040c1078bed08b205225f6c8490fd23e8a5c4c07d08c2212442787e91cd12c463b98771278e34640a481432b992a5663e9742898f48dc517425b80ee020c0a2873b0e721c9492d87ef0d7a0aac56f81d3038a071c10d81370ee61dc44208d1906aa4eac0a4cf1d029227b44f489bf134642dc4f041378e4614942b0931524be04da10dca8714f2275c52290b7137504de7ce93bd167e28544d386691b25033e06788550106051439c8725152a006409b8a5b139628e45138579098d04de39c904f028a020c0678855152a180406b93cd0092086c12d813701c61fa45c48b10974f3c4478e881697134e9ca1085950b2601dc08481972b992c46a8c85e11a8e27345338fb71429086e39c904f028a020c0678855152a180406b872502e205bc0b285c70b8213442ca8077269a454410d952c952b2a5456f4b0f9622041256fd24f144d2a5654a84b9194e125c3348a67212626c254acca7092e17841384497947626ac97989f8819f020c0a2904f0e721c940248959019e212c42487490ee21c5438990a309e232140ca818f1fc604ac12d946d092e34ac1ea48c194b20bec4f2449798fa278450787c107ca4b3217dc7c11d11096e06b8601025d04ae53c8a0913ae298ca6a8a44819f012404181450e7a1ce421190c3019e04ac2248e5d08a600343b888470cce158445d87230f6e096c2c082fb14f228244eb8a6313764e8c52242fb85f63a5c8a489a30bca279217dc271142627947b58c2884e34f3483296190ba233b407789aa8257012486180cf279a020c0a287390e4a3ccc095915104373c740a4c7c1259904ae0418f630ee2211c2b08565165e1c8c7f18077078a2c3a067d04f01ae48bc30087ef0d661ac478b8d5b0b8e1ed42c9807700a605ac0b881d1269a04bc13890948107052417b82f5019e051439e904f01060e745bf81eb200a3a841a187070256048c093833123521af40b494f511761dcc3b888cd1181020e0a482f905f601dc17b82f50f6a033c0a2873d209e020c06d84d10b861714300805302e2086c3c28dc3194e2a5210dc39910aa39ba041c14905f60bd406781450e721c9410d839f0092020c48382f505ee125a555c6692255020e1cf904f01aa020c0b7939d025a1f9c627421b8e7205140a482f705ea0b8410d80ce8f0b3c8c4d489c506ce27da10dc82f1e02086c30dc6052aed086e9e98dc10452370c10d8cab0c3627d450490d513ed186e30d90bb134d186e9e6861b14561e144d4461ba0663c8c1678f8084374f3425c821b14b6284c4e5858f9842289a10dc6691956299c3c289b083773a2452c41498436033c39d91970c361f0c2c781490f6e16040a287390376306442785a90cce4f4c68188ff20ca4f4c6768a5f135e427c51348ff947226ac58189f8837706ec39d80cf043615fc8cb861b02921edc2648145209e1ce4861845d08b6210c322800d0b52197487e8077097612f42b541bb819e086c39c873b232e186c3e1858f029213240a2904f1092211c861845d08b6199c32281bb001a16a42b080eb0cba1c8c1e4817901724e5230dc7730ee21c5468c845d0799086e2c781490992033c30d900b0fd20e6439d81450f6e3a946c287390e4a086c47f8849108e1c8c0cd8f948c37163c0a487b70b0213240a2861b06ae0e6454a4a9d9712283a54ad3cd2a32386485885e109c6174a10dc1450e721c943b9871504361c4447fc5a901d6340c13f8f328e2307940e8468f94aa5c34508461b8b1e1fd48ca85a90c0917bea60933a8b533c5479680768b1f052426481450e7a413c39d87390e4a140c8d68b65092f03ac681952d04ff3c444084149819e1edc264873d0e760e1c8059193232a4e0c47780b1270e01dc28184bd0292117c62d8496829309dc68c87710e45033e827873b04fe0bdc8cb850302920e1c64c900b0656033c9c345538cf627f42188a26898f1bbc678414984fe1cec8cb8149098e140c0a2904f0e72163c2a984230b523c546cf45a99e86495c68193d329963a042ccca0b1e4226f22a9cf4705ee495c3928d29028e01dc79685528b1f363c13f455381d64fda263c2f704ea079460c945d116d052613f82f70e76465c39c81450e7a413c3928b8707320cac3bc83cf0846340c92b814925f509fe39c814524ae413c13f8141098e2e1c17a94611e8653ca263c27f028a413c39c84c705ea0e1c8058d0c898f050492b82b398aa532a13fc27f05ea1ce462e8739028a1c94075925727ed09fe0758739028a495c39e904f0e761c94264827f2016464c1598283235a0cac68180cf270e2044a308a8f14f24eecaec8834860f2a1c5478a6314f23ed453742b38992343413fc0eb24ae0e641c38fff2a5a204413f83070c7a29ac4e686ef05650c1ea30858e856729ac4e690f1145109fe9d28a4c835f1294159849e8293495ca6541458e7a03d4013814502920c1c0024149828a009c07a80090e7a413c3808307281206bc0a493190732223c8ca91c500ee35a4291827f0e2218140248f270d1e063c0ba812c82931cf407a8027028a0c1c38080090e72216c49a84c6828b009c07a8009209e1cec0a282f5029235a42cc859700ee) (ReplayFast.packedGroup 6 0xc062c8881884d70c04135446585f2119245ac2f5116930163e78edc9527165c5494ba78b2238aa5c4cd4f1a552cfe17e9146962f1dac38d45958b2641fa180d381252505662c9830081a70bfc0ac407781a601da0a3c14700ed05360a68076819b033403b40cb819601da0a9c15300ed02ce0598076815302a403b40b5816a01da057c0af00ed02ae05580768603165403b40a7814e01da0acc30100ed02c60588076812f025c03b4015802a05620abc01502ad041600a81048027004c0ac4aff8026055a081c0130205042600981088bff26ec4eb85ff14892b7e07587de95af03449fa4aab936e26a44d08fdd134d137e0ef924881ab0dec1be836506e2275c4dd8a0913e20354a2b44b18c6a5cba11bd2711375034639c8a6303762a2c06889bb150e29e43758237252e28ca11bc7390376298c54580d1137617ac5438a79209e1cec54586eb28ee2b6c66f946501b6557a068c739150e06ec5458a790dd6413c9ab823701a22b6c3f1946506d212c2068c2370e7206ec5459357150e29e437580d0846f1ce40dd8a8b150e29e43758a0928ee06ec39c823710be1c94827814515164d5c1838e23150e29e437580d709be1d24424845908c21a2c2b08c830e46071caa28afe89bf2a1c5458a790dd63b54a2b8afe846f1ce40dd8a8b14f22a1c82784df046e090671a8a8e846f035c0da844f0d0e08dc99d800d01fe31840ce87b526ee05ac25442378d0e113c1c582370ee215942b08fe30e464f0c3db834d0b2a072c03b423787161a2c6428e1d26d23184096823704824dbc9bb4687810201f4345868689bf2a1c7d68a78896342444eb41bb8e4a1ce40a2808300ae069468180eb09be12c448f81bb14de2b7c51441bb8ffa06ea48fca550ffa292a258cd0301d6247c258493b94de19a4531491f9a0603ac40881ba89ff28e43e98a3c89bf340c07583a322f2495c4088306849f28a426f89b0834b015c8d480570e0e020c0a287390e4a0694127925b123e0c1a127c057034a440c2eb84ff1bce1c1c04181450e721c942638d1f0f6e0c0403b84d10d7a074c56b824f026e29144f089ab1446283c1b78b3e849f24ec53741a58106051439c8725034a175c5558313098e2b5c5628901130a299c4ff8a3b1452093c4d84ad794c627947b58d57144d2b162c5866904e104de334857922421a8431c813695571ce40a28057074645e418380830e4a247e48f812b94d604ac538491f9d121f044f689f313d23ed44f241a580ae490439c81450106131c27f904f1e2e13443928bef034a247c7b58a39135e441c513491f95562b143f6891e958b288c4608a288fdb404c3f64aab935626c4460c63922411fb650a8e97134e162c8dc44ff80ae1c1c04181450e721c942c085950b2646a403b81df0d7a16b48818ea1279a0e8c27f8a79141229144dd8a6309c6390227fd3cd0b0217d427f87fd14ce28ec77d8a591362138c71f45f593ce276c4f089e5134617ec8dc417f8dda05fa27fc7c115ae28a431c8aaa85a741ac169447d9066403ca7842d9803226da067c0cf010627cc39c8a8f0f820aae0a2872517cd096e53891bb14ad086e2fa802480af033c04181450e721c944ac8057150e29e4aec8c7d1489015e4ac925700ae086c4f6907b18fa278210dc7c104363a24535421b8f82204431c812b94ce48cc52c4057a4ae50a44f940558e720514067925701061c944ac8055025605245628739019e1c940a2808312b201540a4812b0f822c5c77b4055a8c2495c02b825b043651841558a7513da274c02a8a048557096c15589c121e22802155cee9180a27a212dd4611e7d086e8348834829344e4547412b89fe276a067c083028a1ce439280cf1a06086c12d814902561fbc42a87ec8257052412d821b0e720514067882f01061cf439286e91712215472e8dcb083e0b641d2866705563c04b1d847d10921d24095827111812e2668187ec962327a46ab8a2a8293033c04181450e7a1cec39c872502912b7e6ab90b4955734fc51948bb93ce29bc6ab8a2884cb47d425b900884b7086c0678083028a1cf4827873b0e721c9413281498292215472e82d904b506ee0dd8a7884cb340c13287ed974e54b2132c60510aa39740da83a5083e0b6473784a302e6114c132800d0212004c641441f90aa3974423884b0ee2114c68c42ab9cba411400690a3190615846bb88bb0f6d096e42a90e10f864b1c82290a28437086c0678083028a1cf439d87390e4a18141c9814910aa397422782d9083d086e39c8145019e020c3928b510293052453c8a55037729bc53191a71489052607581bb0292340c10d8d5713cd086e0758e88829328a45558a24826f28cc0d589ba819f033c0418145209e1ce439281490c02096c3da85950b2616b403b8b11026e1f9c3f68b89108e21248b181032c2a158422c92fe826f01dc04181450e761ce4392925b0d7a0aac56f81d3038e04dc10d4b118ee61dc49e38c4f24b62b7c588821a989f1f9c3f68e691095096e0a480cf01061cf46f387b71a3e0c0403b84d120121f9c12d87710e262fb62788fe284b722ec424851f263d0526067904f02921edc68f8f170602507a0a4c739019e2d440418145209e1c943da85950b2601dc0a486b10b6216d43fa839315be086c588825b08b23d6212dc4192686096c2308e8e84b71ed4427835525fe)) (q (ReplayFast.packedGroup 6 0x7844d38ac50052215cab78a150e020c5467489f4837315e482e402994362b1438081e100f2283c0148e970af2496c0dc4029941e286c50f8079005228840048a152242284a014c1e1158a1c04014893083c32b14300899b158a1804476802913ba01e450681e1143e2ddc69241e1958a18040f082091441078650689f5158a0c144e18a1b059e00a44ee8d9d07ae2ae45c24029958a00a40f0830501f1144e4d380791e9507865078a1b0af23a5c4d3802913ea01e45098e8f20ba28820dcca2120ba284a014cac503c200a42dd918b1c12270c0dc89a70982283c50d8e97204d00a656283870372011c4d381e105ea0caca5c829916ba175c5f487050aba4d24622851300512fa65078a1b0af213044e18e091c892d761c3888e83730e1c17a83050c023f4406c909d009204cc5ae8d2701fe12540dc41e1870e2b145f486011fa203642e381e10b852fa65628b458e8228660ac8d688e830e1c17a82130e81078617a81590b66372c19594b91c6e20840f0927c8e830d345a28163832e040a03cc07914350586300920a80f33b545088633158a2864510816100f2191c31b8a1f142a164406e81630e822fa44fa8d1f0f8e3d148e785231c852fa650c8a2102c201e431b8a151daa28443238a1f2076058c40f8ab9134e55bc7918a0c82c73b545088ac5143228840b080790c8e287c31b8a150b2203743db956f141a14b4319853d1cee034c4ee89f518aa1f440b1916703e22dd63808d7082c7288456283051e4d058676a8a110c660574324863b02c2058c50f8a150b2255bc06e8a0d15c21edc29e80d302b627d462a8dff13b9286676a8a110c66002450a8639143e21444128829142619a45078a190c02269ca8f892514192ba637d8cf094332b140048a150c72287c104c851169d01e61048a0d00f2287c42b86331efe28646ec8a1280f308245068ed514222b1403c860111db0e944474079934e3b545088639142a01e44e18633141e3a5c01f8ae913ea0d9c50995611ba623b4700912491db3b545088ac50c7228542c887b709a2056c38088ec95d33b545088639142a16443198a131bb2286406f8d1f239e148c6418e4283e7037c8e78523219e390a03cc209141a20bc76a8a11158a0e8c3828b75060a23dc0238a1f041618e450a8079188e083424682d7069a034c0f9929880f32b1438283a3060a011c10588f7143e284c49880791ba61d243a68a1915ea2fa436f49319426374c476cac50e921b840f88cb88413283c76a8a11158a15e47748209060a18044768f151d0123b65628e0915d215e44e18cf10e4a1d6c3a488ed12e224c456788670e02223c6d186bb05020e7c79fc1c503dd08262bc89a71d2e06ac1048a129e2b17845094ee98eb23ba47048ae89dd319dc2bc8ac5060a269c74b8c709dab2b142ce86352bfa285471680dc9d0319e47c24e2d8e025b125d4c15b0f6d1ebe3778e170f5e43d2562ca0f158a28440028a15142e469c5094b85a29a2852562ca17158a270c5c28a1b1e2a269c79f8a0e970b28347168ba9143e285c50d8f73141e285c5c28ed514412ea65d48e699c7e35a2716ca0d1436283c5d48a17142639a45108e2d1d02287a5d4cac5142e286c5d48ee9141a270c4fa83610dde07dc50780f92422269a774ca0f1e2a269c50d8ac513863cfc50b4ba9942e2b144e189f5143627747a88a2117523ba45064f5193ba002450a8f5110a2215450f87c11e3a4a8a7a8cac5138627d450b8a1b0dde283c50984e32506286c5078009142a31044608a1e9d1f00246bd8a14958b284c5078f5113ea17847478009142a46a45624e8f9436285c5108ee9141a3a3c79089a69ea31c1c50b91032352283c5098f51144219cc7ac80d309a21ae40dd81f514313d665098a210ce6285c0fa8a19034a328435c4f51925e440c2eb8391001245e44288a15026e286a76ac0091daa28527a5d107141d33a66bd8a12822b0454674917a9e7f42dc5094e69801259fc50a4e339e6a38cc7344f27934e3c8e5098f21a4b22fea78aca171e2a28440028a151426469c5074f159436285c9178ee89e0b5d8c00f4ee99442284c7168a1f1f6a55bc50a4edd8ea648c241dca1310762842747ce8f142a285c5078ed5acfe284a747d1a900090c06300830101ba2ae4b1480f715c20d8c052974a9d0f2adc0024e8192322e1650a8a1708de2e1248cc7d901ba246432885910a7a387606987b6970b3e2c33687cd08f92b4e70e8ad296ef287c02c80091e2115f67c58b85100a20bca428b770af9395e32893108afb286c3cb857c96ef19443ec85d70bfa2ddc07b89a70a36035c57093109c870a9c3454e4182b60cba71fd2cf03ca056271ac4351c8538ae3ad84331069388e3818b2723b5387600494849c0b413c99c4deb80f2412a6f2c7272029374642888489b97084c6e0c1590f6d36ee2bc8a8688c71f5c23143398faa0ce26d9c7c121d902b600480ac96031674580453f905e14fa132c15904c9367e2f286a09b3b0d648434d93802e43026c2c82f2bdd356e3398f8e9aab512ca794d4f8b22460a69bc08f1e4132c63e28dea92e70db44b9489d832a2272655c0eb1b65329e00b908498cf1ed49014c5d8f9e374255ac0091569316e3ff8de4989f1f3c78244878f7e121a33ac7d70ce922f60a688bc90334a4ca7447119b7634aa17cc2f90e21) (q (ReplayFast.packedGroup 6 0x1adc61a85d50b8a038c03b84eb144118860d082d9105e297c2f284d92a9a1d244508c748373068433a954d05b220bc3e2810d20c2297c26c90790372281431087c10bca1d2437f84d70baa038c5df8c8f25b51bfeaa687491fcd06e62f2874906ba06e2310c2d90bca20bc3e2874906ae0e3450281b981de485437f85d4821b20bc086907908de203c0d0867514be216c047970b14090436237880f034220bc33a8309098e216c310810d0fe106864178675131206840dc918f17fa18043f783a510b506e63a6867514ba06e43fa874d13122a044a68a5d034206e44c689d1074a0e4c830967112e52636417867517ee41e24a6c1a10e9a297463d81b98b3a1d344c485d71cfa32bc0dc49098df63ce20d0c82f159641e4997874d13122a044c68909129a1d643ad80a114ba39f4339889703412b2e417932f159641843a6954d0cea1d2458c89d11afa3f9c0f584b31bd62cca58cc82f265e39f437d803f0e9a3d5473e86752a9a20bc9978acb20c20e643fa85d7125b1d244964acb8e9a2624417867508de216c56589d1163241e4b85967121fd2c663a68acb13a226240878a80959720bc4c4846f10b61d3433a821f0fe229747909082931303744c48acb113619b43a6882f265e39f42fd8b189597037444d8675159619b44c490610e9a02845fe83931a092b2e06e889b0e9a463c31a8a5d224239f24c4c74d0cea215c18a882f0fde175c47b83a501ba226c7a18a5d0b162b2a4a4c51d001e00a2482c5570051226e535874d14d119d633a87012a9919d6588874917b221445718dd10202099c380868b1f0a29d433a94c12226346a33ac7011f0a296c588826714022f643a4885102022b8c3458549279a199c0908f8b1c260374533858b14ea29cc3a88949131224140508d7b13663e846d98fc901d6351c33a889b01e22b3c43286ad0f653e161338b1101ba3e147a84f8b90a20d0c01d4f8596221c043a58a5d01ba29a4b3f8db29ee728bc516874b14553db687f89ce9ec73db45264db39b6629027a8c2d91e9729ac52f8f459af62812097c6010d2a03340974f2b93d62744501835b05c65ce271ac9e7134635ec4ed426f9c72014c14b826e84cf2f64588885104ce00647e887011a372c4406e8db30af2346c708c74b1eda45f45344d1b94ce296c8538a4c84cf1d2458888511ba22b8c227866701ba099c38283910fe6175c68d8db31c221d2c53490b314b9346e5208a7514d642cc52f426796221d246e884590052113c21180dd04ce1c047e98d1b1b6611343a58f2b13a111367e78a2a84cf21445d88e690c0906be17a8267035e11349aa4b118e022c425b2c7cf1c692d1e514863914652c46050954d19622d1c6d9870700923d640048f4516ca29cc5338a2b0e4e18e48838b111ea216344d94b65809202843a58a69145a3d3c88389b51a4a27ac7a5858d8c020e7c5b2858c9eb33f7c53d4f45968e36cc6588f4514e6299c31c91212e553d463938caa9e8b1c1c6d9874b14d23d147a5d17d149d3d167ef874b13a236cc9178f2b936a42dc52e4f2798523f4a6d9ca3d0e9628fa5a3ca412a9a2a240048b4714d532c653c8a870e962a025ecca891fbe1c0453d4b618e021ae2585c72701cd2b061c8902b19c2083442d820b03e64a624a3cb61016d09361268bc10c5618bc2b0800c849b0544585403d94be0064542824d07162b045358009151232c401e820d204215f45ec835301c6290454285e7023a251c53a91c909ae1752658ca4100322a142f3824d19612b065208019150a179c1268ac11963274c37e94389583093400c8a850b1629042f3811d0b9a50e426b93e70dd22b020d7c40d035e0ca233ec079110a3c2c33e462183fe00242c88a2f05b2379c3108a04821b04340048309101e131a086c02905ca1f041848a2f05b20d5c3e28a89000236cc1c88a05196204346374f23a20e28fa5c0ceb703da2e042e1832b09a2056a75bc32d1d6e0cc278ac6690ce647b2774cd3903fd3b5637685e7201a50e249eca2f0af217ec49e89c49a1f0bd46874eb7a1c6056a67fccff082738e42098eb699ff38fc67f8ec596be036c20a85c50d6e13447204cff9c7e3b1475f8cff0d7d3b1671f85c51d7f134c73b4eb78cb638e45af81ed1d6e0cbc0ad8eb989a21afa75bce3903da196c5af85bd0d7d3a5e17b8e8f9c7e1eda740c9c113f2519c4fb4e7f8f2a1ef45038a3116462872479c0630e8623ca704ce0913c9390e3e8806c9c13277c4d189e11c1200244f389ed0cd2547a704c9a313b6277c79089f29bff29ac79582d884a707a41294df382ce269a6eec17307a10a4614883d09a2b345452e4ddb93b6278473f89be9b3b1c9c3ab4831800e20c269ac4b32011349e7fa8d7099d31c145de4cb9905e1f1496d4c83905e277c7728000886b10d475f4be9870a426a31fc63f1d892e161ae8d348adb15b475d4b5d8aca157c3144ac58f9e3ae2341c5e11d6d060e34181829543112c226800c94430bd455049c381c6298c9ab8d46934f269c0c88afe934f588c0c8815693371ef4a1c483b9bb60d3233fc703003501e633f8435106d00a641d8a21141e286c0148a1100f23774509483b801228545078a1b005220ea498ce21089e3af2476cf67101b051406f88990d75144e2b08df283c308346478391008e2032014ca1b005228340f085128053) (ReplayFast.packedGroup 6 0x22242fa88c112a224324a6c0cb016d22265148a23168e44822fac7ed07d61d2433a81b9017a18ec48389490012125c2fa8137145117d60dc83eb0c7600243a48675017a25242fa867d948a24ecacb45f5808e1fb41f58675037202f431d89070012028424b82cb0bea22244d8867d121e2732444c7490cea06e405e83eb0c76241c4a487ed001204dc24b47ed87d61d2433a81b9017a18ec4838949001204343cd85811e02324c4a6858b145229bc534895113621fb44448d8f13cd25465348727147615e41828ae91399253652e8a631ed635324a4cae31ba210f60cd843c927b175c51d89b1196628a2496ca39135e32cc5134909996627e2483c63b017a19d43a48909120e18ec00481b9121b340c486892d14d2448452e492d9a0603ac6a68a63224229ba486ca3f146e369452249078c7600241f580bd0cea1d244508909120e288c4d58a39147629142f281ab1785241e1f587490cea02f431d8909114233a400481b9121a241c4d789b1026f178409b490d87d626a40dc83eb138a1bec05e8749127924265718dd110a2117c0cd87f1001a0d1c2b286e4920f17ec0dc85790e9202f46748009035619f44e589cd113719a4350467d837217ec2bc80bd0cea1d2401f863682370de401f86fb035617ec2bc811b1c8a441c05c8c888c6f1bec31b463b821a19d4523863b0cfa276444d88a1137a00fc0dc810d148e276437d8a650bc215e449680bc91430e4c5fe489b821a291c33e89d90c7629942f083eb146a02f433a87491416393444d89bd0c021fbc42d80dd18ee3d0c7f6489b86c2043453285e1190119f631d810d07d602f433a8305008e26f433e890f13e51d8e5328f431b3d18ee0868a4707d602f40dc876301ba18ea3b1ca4714ca29c47b891208c7728d48b4885b220e24d44de43eb8372043433a863b01d63f045418a5714ca50341f5463b817a043433a93b70c7645c44de867d0dff37ac4f9467d821a299405e8749191e4d8c76d8a0a8c7719d405e93b7037204343a486e103e218ec1ab838d073219f41c687490dc23f9c1cc8741294e02048f986bb0e4a15948918009276e1bfc4d189b105f626ea3a0c6bd038a402237fc399071a1d2437081f108de1bfc51c8fc71d16278237fc855169e175c3a48fe709ae15e437f890913951bfe3a486e103e21bfc4e08e8b137d1bfe2bc84d7121119f64de8a651416393490b90788c7719d405e8749276e3f9c26b81b9021a223c48385d7148e26f47ba89d88c6f227c36f46219a563ba21f5c3eb151d17563938c5a87d745a46a640bd8baa06e41f5874b021a3d643a480bd19623744211867510a21fc452e862120822d5c1d18f2a8c4306e40868f5907d61d2c2ea8fc5136a1d2405e8cb115c6199c7aa8d9e8bab0fac08681b91eb202f433a8cb110a21fbc00486011c2236ca1f5c10d03723d643a480bd19622b8c333867510a21fbc0048a6707d618047b189031b650fae08681b91eb202f433a8cb110a21d246e884230fe226cc1f58f730baa0e747b645d5936604340dc8f590012299c05e8cb110a217540568a011af6296a2eac10d03723d643a48675017a32c442887f107d63744211937087d70d5c6e8842320821f0c5ab83a31402384c8ad89ce817b06e40868f59001219d43a4880f07d6175431087c3043602f401445d58baa06e43a58675021a3d6431b863b001219f231dcbfd245e0e9c1c9967a8bab06e40868f5900120fac3a480a10f863dcc2ea810d03723d643a580090cea18ec4da839f17fa19f67088a3e8c771d2408681b91eb21f0c7b980090e960fac791463783721d2c4da810d1eb200241f586371e463dca31bc10d03723d6400483eb0cea1d243e1821b1e4e00a2310cf73037204347ac800907d6299c31089b30356296c2f28c108c4306e47b9810d1eb200241f580a11a4a06e45398727021a3d64004867501423f4c1cf8bfd1955177e0758e988bab34947e943eb9e9e18e43a58a66859734944448f4e837319d40868a8905961d240dc800914d60b6452f84c724b63d12165c10d1512002453587490cea06e4543863905b2086c51781ab05962f542eb8c1114bd0b2e16c810d151200247a5421b8732241a0dcc8511ba22b8c3f88101001229ac52f868b1ea215941a386e5193e29d20d0ca510c6a302a086c82f03420b643e280c1150e037444d810d140a06e452f80ef15c906e60d082d90bf62902086c10d0342030454382d901ba226c33a8b5720c219b40d590dd14bd04360d082d9105e1f140608a8701ba226c33a954d16ae41840869079001e286c3368a7d0ec626444868951014218ec31b867d106e21e421183eb21b60b2c4e9410d8342030454380dd113620bc33a8b5720c21f144a440c1821a463c0d082d9105e06e483c80c10baa28142ef81ff1136086c73e45df85b22e1401445d5821a068441781b90f8a55343a485d5191e2baa2eac5d5071a04348c781a105b220bc0dc9079018207fc44d85df0bae00922efc6750fe91756086918f03420b6441781b920f24184abf83ed143607fc113889a8373068416c81b9140a297c077810d231e177c2ea81ff16b2226a2eac82f2bd200a20dcc67517aa04340d080190c090436407882f03421f1416c80192a9a19d43a4810d20c2297c26c85e503720e643108a0505ea1d045c381591fce4df499c81ed09ae)))) (q (q (ReplayFast.packedGroup 6 0x17c4111956f17c1088e0048a8f1a3607fc1114db3801227cc6d98055151a1ef44ec8a890df252d26d9c0091b6619441828d1a9b6736cc00487030ece2a3c5468a5715064e626d9c0090a69354e383801a953736945af86c0950700246d981451b8a36cc0048a8313e6354c3ec867f028a1c943b393df151e1ef454d4db380122a0c4f98d530c66007c0f48af9253a2a3c7088db31519384600481ff2a6537160768a8c9aa701544ec837515192a0e1ab80091506354c0f681eb15f2015468d4d539b8a0cc2541c35700122a0c54680550e0e1fc40dc85b9000a1a143b380ed2632216a541c0090fb22a0c0f68af91a352a0e0ba86330012007c0a28b5f15062a3c6a98a889b8b014c00f4db38fb236ae0048d1a9b4b36c46a8caf90012194452b80eb0ece08c402a89d913e62a341ba8d5090334a4c40c90370c5d15c62b8866b0d312f8654680eb17c2282a6c8c2a70d1618a26a1c6b919461d1a68dcd4b151a32ce5448cb1148d21ee523887b1a962a345448cb18dee45ba43dc85d151a2a246588a47146a001c6598d1b1fbe362c52b8e3f0826171406d887b16be37144ec4d1b8bf20c2461793169a0b38fc20980d90b8932ce6c58a570826134cab444b18cde12c2658ca8d13e658943de83b70fbd32be39c8b4d20ae209487b8c3c993f5aec4124c898a361cfc32a96649903258ca54834e98ef27344f38dab1429302e00b890c97cf19444154bd9a8821f049dc433f853205cc03240a5803e22642c88e1d067e164400487b7039202a407b85c310b602943f7433f867e40ec00f97630a42226427686010052146c2c880091e8e39345ec8bf71efa4a1470481ed03ca2f9a5fbc1df03d22f9e032881b2d0d2f6600f97630a4222640048f350d16260c38e87810e0247943718d91046a0ea219fc601003e5d8c28d88990b22002442d8651048a5ca43db882b0cce3cd4069898b0e3a1d2419f8c5510712c6640d93ad272e44ba2a9c55310652b960ff8cea91db495c0ff80588aa720d42a98ef68b3f05142cf811a8b3337645344141ae961ce44af86b9286e1c8208dd2930f6d033e2cc8a6480ab033c4f989d900aa046c1cc89bd148e23b4380888f01da050430248ed94ca29ec85b8a888237033c4f98055137a291c53289d9146a046c4768a7b2cfe2b945388919aa860012476c701151203b458c81418282381208dca89019e27cc28e8a3500aa26f452389d906b638fc08d435b81da291c7168c0a819f03b41ad8a8f0e72033a1adc35b0e4a033e02a89bd148e29942f089d915121bec2bc90b7019e39121adc7c1101e27645238055137a29942f08a890df615e45f390b71c8a0514067c7ed14f501564768a0b123203e44f989d906b6291c53285e1151203b437d8579019e2f6453d81f709c601545fb8e730d7d319e2688bee97ef276451a82cf0df6498a5ecc0ed11da246407c8bf6835b164c2e085bf01ae2b8495f40cf91da246407c8a8901da4b8c5478a0b13e627641ad8e4d2a4a1f041d28a4705c61804532888f019e2f645f784d10b8606b435f491991da291c29a80ed181631d45238c0b10b62a9a29aca5714ca291c54480ed0af214d48b48c0b0e0233f47a181ff028a596c5b048ed948e246452b8c6718ee295c5328a47151203b42bc853522d21c0467e8f4303fe23b2460c8c11e5d14d6ab7853498cf246452b8a4718ce31de7f58a7a98cf2464076839318ce2a3c63ac7011e99319e407885b23c930463a08d70981729945e1ca7b000a350a48cc049178616347e88a4714ca216c6058a7b1232350a605cbc301da01242c68bf78c020b4a5e1c8a10e022a243008b53148e29949ee8bc317b316441318f6f19f52f0e3008b53151e0e4c6f3960b170b03645c04b4b96f600a2111c02900b2088a58cd169220d0b4e4f9870105a6223a483cde705fa3cb40ac8275121a4fd44834ae5941629945a5970114c92b360c98afe95972bcc9a6498d85fa3ba24c4cf8100512546942964e921b1c7439085630a49241e73188ca821b1d240868fb90dbd0af61e68e67116e0af437048cb879a115c22a800c918307fc92b48899c9a20ca252c4311ca506e61ce8ea081db06e452b80ed094a22245238a8913b21bec05e8a830aee2a3a444c707073a29943f8947d1bd6216a252c1b914ae03b42528a4715062a245478727017a02844f995070f8220443198f6f0b2222244ec870714ca51f470688c90f6e319c2e244a595062a240dc80ed151e1c9c05e84a513b2291c444c6fb18f912960dc80ed151e295c54183052a1903b606e80ed14f6299463b8f4324c2291a076ca570e022222074c0ed01d22b420dbc8570732103424e84a5031a450c0db488981ba02f44448a35151223041828a4714ca3d0cac248c19512276443d8a469113037442b8315276e1fbc5328c771e86175c56641b98372232a43dd46714691fb62608b6083732a0c54493cf037118ee04094a68beb21ec6a643eb810201f43458f3a8373002406e8a8e817b0fac3a48675037202f431d8949001217d451c8f6b144e1fb44f28889220e26ba3f6ca2714c6028416545f58fda1d2433a80bd0c76241c4a480090bea2914504893b0bc21f5c7f64889873e2ff448645f58bea06e405e863b120e00244448a3f14761c9c74480eb0f820c1407c89e091131d240dc80bd07d618ec00486751292) (ReplayFast.packedGroup 6 0x1b0412282f512da0d6c08c46c1932a17f44b04119810e022408c80ef130119d64ca85cb8f721dbc29bc35b29bd11ee4c8804d00d6013c034804b00ce0854576808b011a02f423d86c10f1911ee392872713321c04865435b848a0d6c4b482f512da11ec1b3896088f709141ad896905ea25b41b0897508f626541ab8991042a0134035804f00d2012c0338aed043e03e4075897d23ca215c69d899886b7091423d899506da25d429b885706b6266229bc24508f626541ab91e488f70dd41b4896905ea25b2122c21512f209144ca8373932202f437d8b6c854b18e4351424592f21bf412294df01d61ee43de89991d1e25a2122c2a5133a25e4122835706ea0da41bd837f12d225b44ba896103ca2dac999844f18c2511c00689811732179c8fd870d13310a964bc86fd009a01ac02780690096019c10a8aed13221d345b64245848a25a4152899513221ef437f435b842a0d6c4ba837312c2260423d897d276e48bc33a8dd3133911ee2ec853686b70fb41b69758848b09144ca82a5842a264405e808b011a1e3c5b68725054909161228999210247ec2e5935e848b0d6c840824486b70d5c1bd8329081a25d2122cc0f12f108561228999042a11ec1ad8763118226543dc9081287123061cc821b0fea175c847899c86b709144cc897506b626543dc837b29be1dbe37e897886b709144cc847b042a26444ba821f12f201241ad897d1c0a1634030896106f2441cbac922d0c720f7c211898526a225c21adc245133225e41ad85368ec72644360c6fb12f114de3218eac88f71d8c122899912d21f0410a847b07ae1aec392814525b2261223dc47b13221d8c10a808b011a14dc35d87490c831c943c745378ec6085435d814524d61c8a23dc969048a266410a808b01121904370853708f519063b182151dbd14de10a92bb0ec6087c0e582170c8209b49ad85370eda1c546dc86c1029a050c73045378dbe14dc8278147028613ac00645378d821c6c259853702a648f2320c1cb0c8209da23dc97507da0db423d4763932225a410f895f0ede09144cc8215011602343b1899516c21d0439286e10e921e3a3b7c6b7048a266410f876f001203b4573872111821644a7a48c181be2fbc4b689710fa24a123b7c71d0e421db48ac47638f821bfe1ba8c02848b0854893824512ea215c42989951322267437c86ff1c8e25a237fc40d1f1a104c683897c848b085439c821f08de14d44ca837b0dfe08c45e9841312fa002c4c04231ae9608c439c86b92ec614dca7a8e391ced07ee0fd82448dff087c10a8535224e0504004885c8a6b14d439c86b92e9614747d38bc68a6b1ce4ba5814112be1c74573876f1ae2071474d91f28a0b19b434f435b8bc2260210ac701132a1ba410a896906ea2d044bc85f913290856380899512f208542fc835a842b1c044ca837f042a25821adcc0f132908561ad8701132a0d5c1bd836912ea25b417a900b18c214d436c8213042a1414006832d065607b41fb82830abb09dc28a871e8a6b1b9c9a783508a0b1b6410982150196003428f871a86b725e438086e909ae26542fc8087011a1412169cd352ed5095e5358ac514bd03b640780cf9a36015602a80cf01da095c1ad918b05a50d6e12b80ed1512015453d8a650e0e069435c8a4709820aae3768d9484af033c02a8c7b137a095c52b80cf00aa2ad49e84257819e01540dc89f284670e9c06c909b23562adc2e193e920cd033e06789f306b618044de8233146a06ac5238055151215e412b87eb07221d8c81d88c1151d095e29a805501da0a841ad8601137a08cc51a80cf13e60dbc382804714ca02ec99e8a0b1c9a07c490b40cf8466015429a870506b61804023839d0aba46cc076885b02b20a8428e80bb0f6e033c0ad807112a908ce02a85350e0a0d6c37f853500aa0e8c38288f7151e1f0412b853506b603b402a83a30e0a23dc1558b610d7613441198ff084af14d41ad805507461c143008047137a2994622825904ae282c72681f101de276474689f293b307ac02a47ed8e0e457229ac35b01da29ec5238a890dda15e453284e30bae015438381a51ce61ae21adc9d914ca291c52b80eb0bae2f0c29a8a8f06b603b40ff87391ee21fb49c849d993e6291c302810b14ca27645388f7122420b624ecc05500e200140ff870501da3d2497e87b702b6255629182a71b25230629a8601137a282c1ae82e314ca1f0451a83ed1a6e03b40a28e85003d14d640788c122d214d4898491792aa2444568476789a216b470e43b790924c243b88c8484471f4c51540718c6600240388223151e1d9c1db8055220603b40a2904b0d7216dc70843b7844600245468a8f15060edc5cb47678012088c54185f10e021c0c5468d4b1512300c4ec422380e2002457c86571b4a2d7c9fc92931aa217c46b48b610e06379c48b40718012282c0388a7b0be2088c547865115f2195c54d80eb000a07a45468bcf13b117c6004801b1aa60152111c00900e229ec11185f1000a03b494e814503d2007a2f8c0091512203c5418a8d1a962b0a111c0091512203c541805513b22a346a58c0280e30024111887b00120154383876710b603b429d91e5028a01c2111c009044617c46d580550e0e37ac29a45f19b4a3d72111c0091b66088c328929d1a36015438383a3008e0622111c00913e636cc4de863314ae)) (q (ReplayFast.packedGroup 6 0x115c6258ca31c9a1c04ae996fd014255b20c6c59103360544b438ac3158a328c33f85c308ae111c6258575032e0634ac98606958b05440cd9687032e16446d88cc309a203d46958129016d2b0e0a88457088e066c62596870aea16e42de8ca3158619fc02483ab02692b0e2c881511896194c9058bee8aeb193c2ba81ed233234242de867f0d792066949915f103e20849608c890d722064267815295734a4c0a9862e956b002407594650ca24f2a54dc72f0e5a21e2548ca612b6619a40048a6c9513298448889b91e1200bc8454a839f222754a168a0694f707947cb4a1193ca162c4f349d99fee1c1c41849bd8cb238e45b38745104d26764308878933326b45249093146d265644288789323264452c8803215926464c8875303ee3bc495691b09323244c4e64917817a154a074d2c70939012e0258916805f00bc02580e8930b012c0178f028673012c19c44dd805e012c26e4769809600bc3b44463805e012c2314031805e012c018498180962a424bec02f1f650b26017804b059125e6025802f249925d6025802f1b5904fe017804b027d25c6017804b1e1525b60258d6692d300bc698406f805e01ba0c3c02f0096061a432c02f10c921a6017886890c300bc4304965805e012c5674885809600bc442486d809621b2440c04b11010146025805090fb012c43e48678096219a43cc04b10f1258678a8a2692bb267c01441f583ea01524aad56f06022f5a4a4c9d71412385c53c4945a33614e4605416386a2058c1a6494185b246e452f4939832a428a47bd5fb143923063198d1691771c8c2b093f0916f27ec5089449133d172e2e58b76855f056c065832a85170abc14548a787ee0bdc195489b8fb22a5c56f47e181d61f844e58c0314bd1f86075800b29be40a44e445cf8ff242ba019c7251d1100be49c8941005e00cc2f087e112ba00244a2858b0cd2173a3f0c9410bc200bc0198d5a8f270e7c447870118020cf44878d7d209607ac6f082f7024e53d42a1927b01ee216c98d87468f1f1344069478d95e609d4b7b476fadaa1f82360d4cd15150ae688a846905820ae233ad293103602da2e5cf11101629ba23dc27504da05340a1851900c9119e03e807f119622da1b9cec300a90a860148dcf097220ca046cae50aa501a603487050ed61b8410382a100cd01a603487050ed60e9c8b88ce9105e0c1478089490012340c36f84d72c763b44261923d162e1c941b9808d11750dce531893b229e282207bcd630d79023638280090ed601a418289491a063b4436f923d162e1c940758d3e811719a489084670b9902263348a3a80d31c143b5894919d200240348f3100d21c143b5917119d21b840f88009011228a452c89ff202600a474589e705ee1322044c0690ed645c46748089097227dc4fe86391bd102260349171011235ec513408980d218e46bd8a5f010f441c51c406b8bf628e2034c7050ed645c467486df09ae25240048069135226bc4d889bb0c7201ac69289a280d726943eb89b10b16135c8c585d70ba501a603489b10ffa26ea034c06914c624ec50480ef0bca3482034c7a90f3e1ff452c89b10bca174a033c76b009f1b8436f80091ec249ac91e871d009b018c4c7404b9302019c034804d00d6012c027808b1a26021cb3f8978810f434c04389991302019c034804d00d6012c027808b1a2648cc4c840878cea26541b98087130a55bc06e8651207602244b08ab90c020c04960881f01ee06b4ae580cc810f260404389610bca172a043c3730cea26544c8808712ca0e9c300847b133a023437487f488f719d44ca83730c02021c4b2885121e502360338069009a01ac025804f0116309c68940899302022404686c086e7022c33a899512fa00144c286350f1e25e2045c08712ca19d44ca808b11b2175c1b9408b88f6021c4b28675132a022c044835707460e444ba876f12d911ee04389650cea2654044808d133a11ec4cc885121f625844c086c18d82367a23dc97921a6267431c899108f61e344be878f81120234701478d8cea2654869808712ca0c144b089811af633a44b6447b811601ac0348067009e012c046804d0e921dac23d8aec8edf10c423c47638826171426984d12112390207ec0fd104d1bfe0a380648d8319a433990d28ceb42041b945cb8112023444d4537900220da1b9c981211a022404690d3113626021adc1eb0489077669781dd02b10c4617e92b2848b0bd42069418845f0bd418840879322019c034804d00d6012c02780871a261bbc4bc89810bc25a4a10ac38726f904664288aa8810f021c4ca876f023225a404389950f7a14da043c97913221bec08c835b043e022c043870128d608ba08cc215023226541b989788233091417a896d05ee25c41ad808b0112046437f8974823304641cb876f048a0bd44b682f712e20134035804f00d2012c033821515da172c4cc840d0cea108c21c899d2436214c60e4675823a022c046840d0cea209c3928793132119d6429899d221e264208cc24505ea25b417b8971009a01ac02780690096019c10a8aed023219d44cc86c1132a04743b1897510a6267445389908ec7091417b897105ea25b41ad808b01121bfe21284788d83037442b8851130a25d44ce87d1001d19d6026806b009e01a40258067042a2bb4045808d0cea264405e847b8e4e1e3a08cc47b12c2) (q (ReplayFast.packedGroup 6 0x2ea2025c0f101e6012a14bc2a513a9023e021808f052e275452182a58df62a1214bc297011e51a437480eb054a35f42688c2d011e18ec14b4c2d8cfe056231dcba928d10a96021808f148629dc37680431509023e07582a52352023c11b839d0fda3b5a27ec4fd0b99023e15282970a1218ec3e080eb011e27cc4f691a913c21f0400489e70c72268c88389de984f03ac8d489a303563f0c34e408f93be20bc42d89e5125e023c4ed463b81d646a43e086e90f3649042eb830713c227b44d186ed13d230744ed863b13c9307607583a3060e27948bc80552352011c92085d7199a08348108b2705ae1d9c6a78f25287e279a183d1a9008e3b6411b93ed16fd0a9614b87c10dd214241528959060e2f8460e8bcf979e272a60ec21b1ba601525f0c0eb073246540ac8749017a1b847028d8f00be471a5e7ca390df6297a5e3c9e51346276c31dcfc316050a960758bc70c020a5c3e0863b00aa25641838bcf138e0a944e94bcf801203ac300879b168a26265b686fb179d18ee5e38297008620bc07586010f821ba4183885b2e1618ec4e289a113823c844e5463b8dd225643e08307105e216cb8589890c752f5e51186fb145d18ee07586b90d7613440f28ff124ce18ec8f949898dd21f041838bd701d6180437487c1060e20bc42d970b0f0a134c2dd86b725ae262437d822897af20bc42d87f10d7a2d5418c87b6931303ac3cb89c7148227e451182cf0862262496b80db1c0a01ec72949899312288a5e3c6e90fea1fbc14b87c10f360c1c5ea839f0732216c0048bc7054a2f3e24b8a38854b002437d8579138a26844e681ab0bf60a925e3c00916db3d2c4db4307937e278437d89ec852f0a5c53c8a450dda2a1a14bc6e9060e070e075850900862a2c0e19241169e46a45438b6d10b5094e14b825296db002433e8a62838703ac8d489bb0bae298c54381c314121e8400491710cf91e86531879b1e81070e07591a90cfe056453180470bae0e44674820d2392070c2b38de70ece4d1c0f48aa124b6353c7928a8f287e29ba33fc2071ae50c1e4eb8a870df6291211bc1eb23160e746be85bb1d6d010e3dc8043148a08dc37b8a86846f010c3dc8307137608dc50487a114890c1e3dc8043046e28243ec946501d60364183835706d22db475b430780861ee46d78a44846f010c3dc8a450bf21f64a32867f01d60c1c519823701b2515c5e34237946617e411b4bc7985a275a183c7d928ca1ee417a80eb07023dec5bb830709a64cd40ac85c50c66182449d8c9c96ef3474a0d430781d61ee43ec946501b20bd4183822f0bfe08146e043078f721f64a3282f50c122ddc711830696ef1ee43ec946516ee03aa22fc45f202d2f0e102961e9747134c2688065012e05744ce4b7781b217fa5b6c1eb13ad2d56075815903ca1af25a0c0eb166f461c0ac4af9aec61afa567c0eb0a1212b24bcc0eb08262d7c20a8ace80871f6484b87bd0086142441689e486c70d8c35f482d81d612b64168af901d6104c256482d81d6104c4bc40438fb214240758043082620b44bccb4101d6104c40f8ace905b03ac71f8413182a134c84484ad959e20b2021c5090cfe19a43de84ad008627cc4bc87490e3641e24bcc7951be9010e3de88e5008627b2472c0eb0aa3214c5aa88270cb22d9a021c79b0f2a173426b87bd12f21ef43cd804313d112b628480eb0f3619fc33487950b9a135c7f185d101c612b42a887bd16be1d0c39c89eb13da2db45b3840713be277459b897911c92db63de89ed0e7227ac5af879b0cfe19a43ca85cd09ae2db462e89f296db1ef44f680eb0cb620a4429944112f325e4557c6f713c125e63ec93fb0fc6472457d48e591ca27a455789791c3e1f8c4ed81f106ae034c1a84b378e923f4c36f86e90e064fea57cd08909a61d0c59b4acf96be03ac71f80db159d2b9606b81788cff1ef4284867f15ca2be407585910ca218a433382a716822db426985470ab61a2a5b6c00913e603ac3288be70f2a5074960887e968303ac73b84d3166d2be6572867f0f7a14244f38af9166f03ac71f84130b8a036c35f81ed03ca019403b85471fc6156404a4af98cfe1ef44f38ae501d6104c75f4ae58cfe1ef40758ae513ce2bb62098e3f1d892b3e56786b70b892b963dc87d90a1203ac2c886510c5218bc5af814502ce1b5489284d10f8d19fe3dc867f14dd2b460ad8b368cff142433f80090f7240fc3ec80091a961e543cb88368cff1f640048d4b0f7251940758aed15a22b9433f8ba327760e047bd8af90c9e4a740f6941a95f303ac00f933903da36c40328f530a8d2b9607585910c524a740f6801e95a32b445724aed85ee0bd49dd4ae580121ee40a28a810fb2352cb28919095a300243dc903e80f702f403d4acfa592036c3b14ac58e92323caa6457585fa15d40064ac381de045a33fc2f71a7115d622b8184852329fc4f5835f1405063613682a280f701ec53f40bf8b222fbc05f80f515ce14f4136929c817f134400b8291031a054403e818505ee02fc2ba9686817f328c33f80be8aeb005c03e8591253a09e415385c5220a145c9608173258e1082148c15100fa16440398291253a5a1c15385750b8a2fbc28b852300ca09e40b991048aeb164463342918b22319c2c8807302a215d482982f719461c1c05fc0bf0d7e0a741484575801201540a884230336) (ReplayFast.packedGroup 6 0x394269820302ba028c46487b702223fc40f881cd052e1c9439c80bd00523d443cb828910a23a94438817b011e11b4189808f171623a450189ff0a161434164878a852f03ac269820300be04443cb925302320a2602a8f430835079e28480a3022203ac3ca87970d72328c35e87430e7238e405e82970b8a0cfc66388288147028c07586bd052e03ac14494650146328c71c86b916be02ce2e296e91e2d028e02180a314620a244f7946501d6134c26880e5140e02cc2de85b5040623249d68a1d07b219fc5ed8a8481cb18ec3e340b380860a2407584d328ca028c51889ef0f2a281c05987b502b215340f881cb038a39fc960934a8167010c0f38a43011e1edc05981cd03921b8435d8749150a1c9463e40b38086281c0518a31051203ac4648a1d084a27bc1ec87b709a65194101805f09a22444284879d0f2e02cc3178a6d07565d2c07243ab8086281c0518a31143a109414489ef07b203ac26994650406017c48885090f3a1e5c35b925301cb29fc072850b1645079e021828901d613440518a3113de519432d8e390b6216dc5af87b711921f1c35d8129143a281c0f480af084a0eac024813303cd05e60218a851f1a20a453f885320622a32051c0430512519407580a302f2134421387c682f305e40218289014651940758ca31c7218ec2e2417980860a24051946514c203ac542850902f21ae46518b5f0e861ce471c8779082229fc87488291a9e214c5368c5d151905e626885b50f8d028ea3280eb140e05e405184d309a216d42de8ff1040648849d640a3952203ac35c8b5f01ae028a0bcd46501d605e40ac84270d7a077c0e28d70884f29840758a8509a616c45b38f8d105229fc6ec8853151905e650394650f6e109c0bc81cd1fe1109e07584d12efa1ae42e2881d222505e63db80eb0166129c2e284d316ce129c213882b16be06d40bc44a781d62a14319865b16be23945218a8d085315e49ea44279522028a1d9ca91212e173214bc59316560562144c04301d61e541448a31052e1edc0ac8b550b6a07948ca84d325ae0d5c31d8d731dea287214bc0430a1203ac3cd8795052d0a26021850901d61e6c3ca8289052f1ed40ad8fe309a2298426b86bd06320c845c085d715221732144c0eb0f6e05645aa85b503ca134ca76425f81d61aec35c81e509a209760ac8ba8820317142698282814729843cd89b91e122c0a047c04302022a1452186fb13aa023c65f8a770dd219fa047c08f052e2e8c40f8b5f01d6196c02181010e721d140ac80a3143a097c88c8d2b09a21654b7485c48147010c08084ad13de2e8c04784a710a628c41ec82970e7229fc0048a6d0a161434075815916be2a140ae872512221ba405184250852109c50382c9130a09743db828901a6074c9b740a38086040425689ef1746023c253885314620f643ce87970766010c080808f052e1ce453f84a7001229b428580eb16be039412e80a2894f010c0808a8d0086023c14b873901d605640808a8514fe09862848795188a332a12fc0eb02b2059c254814681cb29fc32d84a70a1e2c6453640a3811e0a5c5af815d00860404488887d0e7229fc130825f076203ac0ac865b0e8a14243ce879b121221a46a785c514da02e406b8985027e028c07289b897470a5c0478b5f01d6196c0218101150a1ce453f87450e862444374903b257a29b450e850f0a162e8c2688a430dda1bec53b89d50cfe056448492bd143a03ac3ce879710521f1c1eb8b67140e4aac5184ba3811e03ac14b8b5f0cb6474c14b808f16be03ac32d86e90d7a010c0808a850b8a05640ef8ef913a90a5e021810101d6023c5d18e390dd21aec52181e9052d2e8e04786e901d62e8c41592c109a61ae25d1c08f0dd214245d197632e952e8e075808f0086040453f882b07ae1ba435d86b91486134c1018b67053205a49cb8a6d0a16143c0218101146203ac2688a1d1222023c3ce8797150a1bec4ea81df02b21f1c503842516470ecc484c25d04c22e8a256cacf011d0406047850901d612b4080475d999a4bbc05d4101921200a40478c9d020201543ae85090f2a04446714909811e1ba408080550a121e543cb81111e861df446ec0bd10651df607587390d72466c27ec4d1078305645f7411181d6164432880dd054e18bc3db83c11f1904060478c9d0eba4ec407591a90dd20024428886318821fc4497911306ae00a47528f5109fa2d7c438815d00fa05ec080877d185a1edcbbe8ff103e21e6c2eb8cc30f2a044459184b890e31a2c0069559109513f607588251c7216dc43841118f36175c66184fd022224244d2411187b210946378e9f08e604447e288dd13620b344c24cc3971e276a27ec5d70f361e545c589a513fa06ac35084fd13f11d769d880eb23521e6c4d48a2f144e258451185fb0dda28ac3ae805510a224bc7c4475d81d646a44d4879b0eba3e2264ec0eb011e1ba464e88570fde25646b8874109a616dc5b38828993b023c37487950f2e32744ac8535017a037466191e5198f21441b94aab805210ac8388aaa998703ac1d4863b1ae20d143db4bd797ae271264ec0eb1986327400c89c50df6288a661c0190dd222844e086fb13f13276075808f0dd2180443180550f2e10c44ac8535017a394a644c7b503b93116333866d198e29b231dc15904261532152c0d9073607ac75b40f389a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24bc7e8829b160a0a9c533866914b50a6e02180bd005e1e6c14d82a705b2297c8c28a40854f0a9c5118a3f0eae271a153c799054e222c52e42a784c2289c3ab89ca853727a42268a7485033854a19413b808621442848111005e2094319813b14ce28f40fcca752242296a09dc04310a2209414d802f008614240888851027e03ac6209113005218cc0fc8e39050220b43cb89e5144e50cc47e8a59084604ec30583e282771e6c3cb813a853700bc0218509022221440758c41222600a431981f91c720a0405e879b0f2e098451d88f50cd204ee09d860e84c3023c9b341f994d228fc5398a5d0cd205e62f084fa827f214c09ec0eb11ca2d7c32d8c388277142c287808f0f321e5409e813f027626143af81f8822f036471c8821022d02ce90d8853016503ce0ac85c481672c4c13740678f3243d2021c04300ce29b40178a77148659fc53040a380c6416a033c043005e29dc033808f00861e645218ad514c1007e0a2801e80cf002454687531509012e0a28f04805f010c28480eb00ce00bc051946528d21c0c0258a6d0b2219446d882a70c5e18a4353912517fe379c36a404b8086028c033802f150a1c0c4ea8a4328ca023c0798a7f0536012c0bc80b311ca0aa2059c0eb02b22d7c35880b282f3010c01780a301e62a34075804b02b229fc542826128c9012e02180a300ce00bc5428a430e06005c075946500961f1c503829b01e629fc4ea808f00e6287416382a9005e028ca328179124a2392163c043014600bc0258073143a005c07594650f8e281c0798a8d00f6373a025c0a3008629840df829b01e629fc286850f00ce00bc542870313aa290ca32808f0632425c2bc831b140e012c54688e510a64dca025ca8500f61e445ac82c700950c6e02180a300ce00bc5428a4328ca0c642bc80eb212e29843da81bf0c1203cc53f850d0a1e1c0c4ea808f1b960c6c546807b0f222d6416380e315120e2c1a8431b8f6a214c2278c330e1a45ac714431980ce028c02180f314fe2a1438189d51486023c154ca31059e1894a33429b805e028ca3280eb1c720a6c0ac85b127f10a6e0518043005e019c54280eb28ca1c0c154865b16be03cc4ea89ef05362a344728a310f8e2fbc50388b114390aa6021850901d61e6c3ca8fe309ae0ecc530429b8086142407587950f2e01ec622883281e7010c0518067005e2a1438189d5148627bca32850901d61ce43538b1709a62a340798f8d0c6610a2079cb67258228c47f48a1c805f019c38080f30c0e00ba079c02f008603ac3008a6114862b3c5458a8501e616445368f83224103ce01780eb0c02010c542829b01b203cc2e2429b8086290c54884cb14c10a26206829b1055073617a8be8805f1424416802e822f0e6c725403988b200e45dd402f8146019c02180eb0e062754542828913723c2415487b502b2079401781cd065a53b4197835714620eb41eb82cf1b96045c0718355084611ca08bc043146223e4521402f808603ac530859114da05640f287b500ce290c38189d5007e023c05c80db0b6a2d04392904f14fe143c2868319140e372c17c802f022e0d5c1bc8329069a28c41fb844b11a900be53f81bf150a2444071802f06a21d441c08ef286330d9c56142a98086028c0338a430e06275414489b9007e3c246b48a0714c20d9c0778e0101d62e042e085c3075a150426886b52c6d0a2602180a300ce2a143818a8b01d603640e180af072e0a244ea8a31140e03ac3da815903ca4a6c0e69197069228720e6c0eb09a6171c2a28b40815f03640578b84838703646b48385015f4cd40ac40a38e02019e0e180af01461424075825f05520c6c3db8d8f0d1a056c2688ca30d7a353c18c832123ca171494681cd00aa1dac03392bb0e450736284882f10b63d0c5f081cc863703ac2d68b54855303ac05181c3046e097c39280af011e14243cb87f517aa0e6414487b502b215345aa81c509a616d496b832f053a1d1c97f87490ed6015462a8e5313ee281466989c0851303ac3db815b06362afa0e1c0af01d60a2416485910f6e0024051879b05520cfc8d4820d0a76070c2eb87c1178d0cfe075874109a20a5c19f822c859329bc3e089e6855302bc3718fbd051214240758d7103861f044f385911b224a74a538ca285130a246b88509014602bc1448609011e03ac3a084d309a20a5c19f822d23e6085c16487b70d76072c03f90cf0b5a1fbc1b980bd0e8e192c14e8aff07a60aa43ca8797054201521b9c76d0e450cfe07583138c763872164c0eb0e8213442768fe70e920a5c0f486090f2a1e5c899822d281e1edc2d687ef05921dac1b942c98e4a3f9c3a481e723be215454a4297810201f491c4289815e028c07591a90a12070c3e08639134627942f28d7b184e276c60e89de83d3275c3e089be83cf2a1c3e089ec839b1e543cb883300a904be40e962d15c1021e04389ae825327dc50289a509722c1a057c0a30a1203ac3ca8797105a04440f384d101ca02bc2d68c2d10c61fbc0a0805510ae245a057c0eb03ce134407284d301461edc0e68601015e58b410140af81d646a402486010fde4edc2688e39103a04a40579267025e01fca5341cd81d6079c26880e50a1220b405181cd0cb638e42db8b5f0fde1fd435d885703d20ea20e6c0eb03ce134c0518203039a215c61c41cd8a1220b407581e709a2) (ReplayFast.packedGroup 6 0x1ce41d9870116c20a6c85e853522b219fc5f3881901490ecea32885d18810d263de834913b50eae5b38f8c86931ef43ec946513e61ce43cb834913ba4f2c55a8e3913ce45dc336874919ad0d2621c8dcf1b521d244f38651124e507218dc0810eee3c7a017cb2b0d75004e009802f143a0c6cac6833f9ad20d2218dc02f143a0c6c4dc833f01d500be304802f0f361e5c1d582ff85fe2a2a1d5c82f005e1e6c3cb83b280270c6c4dc860901d61e543cb815907d203ac50e8013067f51940e1958c802703ac71f8013185a0502009c0eb02b209ac7c68e3f13de20bc6208a1d0e062a144ea8fe9146210445b384950906124c84b86890026134c3538515267e0674071908a8637182441780eb02160c6c5458c41067e0eac3da815904d63e341f19273042618ec0b18e370e060eba1f1c0eb02b21e543cb83e8875720bc18d8a8b005e1e6c3cb83ab07670ecc319860c87671ce49e543ab86362a2c19f959906931ce407587950f2e1f1c26886b90d7e1c0c4af92e0867f1ce4075882d1c7e104c73b851917510c6e08580eb0f2a51a4784833f02b20c6c109864502c628741c091bc867f51a46b48a071b1e1fea18dca070f362c0c53042ff9f061832163c98f0e3e1b6447342a9874645e214fca750aee29ca138c9f91356404c511424393fa289c53183491395078ea338a5e836f403c01441af870e091442b81b7048606ba0b2c8571f4104461638271021317844d5406794121f044ed4043948a1f044f0402f80ce05940178109008e010c0888a090f82276c5bf89c113f228044d281e3140907a691989fc83c742dc4fe416582120444021802f0a1203ac0b28d1f05fe078c0dd919b2b6e1c6caf687212ec6072c35f84d30b6a16c403281e902c60e3420c826106aa25dc9a0810284c30aa43b8845e82c70bfc0b141e9870e4cd20f1c0eb0086059468f859105fe0424088802f0f2a1e5c0f181e9070e079499a832901b616bc2da87f30fb609845a8805504c6570a130c38705fe107442d8c8708b2072c6e48b7c83d3079c3e0943083c71e6c4dd8a79148a298c49d918483172914531893b19d90596075802f02b2044428481651fc635a46f384f10102159c7b08bd882cb03ac0ac8e1c811f0f5415b818480cf019c084802f0f36023c3e089e91346278484989e4811f0444522802f14f204244dd879b14c658e477640678086019c1998109005e011c5bf89c7139e26843cd90931395019e0848111005e1e743ca8067137629e41b381f718fe298a033c067043e0ccc017879917a21f040478109008600bc28480eb02ca26cc4f48a5b03761c84099804b1af6299a0b2c7c1011e087c1998043005e142407587990f2a1e5c0b2885500aa06ec38d87211bb61d2479b813304be20cc0988f4282cb03ac3cc8ddb175a0e640dd872102665d8c75b813b8b761afa047c043017a023c3cc90f5008602f4088802f011e29e45398b7914e9019e0888043005e023c09d80bd00ce29e453991f914e9019e047813b008602f4033413b80860444084802f011e14243cc81bb0e361c843a4813b21ea29e209dc46f043e0ccc07587c11c1204cc0148349027504ce17b82751b8104260888043005e023c28480eb0c0231ec18c81e902120e4c1d28133003205943e089df22a20b3c039818b03762fbca3a84d115f9062e4f58fd3284d059602180eb0c02023c0178111063231ec084839303d21e6453c8a0902ca02f487a4165808604241c98111141200bc53c80eb011e0c643008c7b03d214243cc81bb236a1c6a099c0eb0086044401783190f3604cc3e089e913c227947e19260826703ac2c8879b148a24ec53c926114c5042607580430c0200bc0888c7b0a1201240f18109063616cc9ce8d4502650426075808f005e010c08886010b2a042406681e3003231ec18c81e90a1205942da83ab017a0f8c5228a7904c2298a0b2ce1d00e645443e0952c8213023c0178043022203ac300859503c62ff400c87f318f6012418c81e90a124e7409985c10b8e062c27787b502b2164426986b10d6a042414f833f00ca059442d857f17760ecc1a6898f181602f41f18a45146636ec47d43e38f82228a1d9c45f1082210c2b5433f80be436214fc18b083205bc2108aff28c60d2c85541e381d6010c30087f3005e0444284833f03c64e7424a829e83c700bc021811101d61804284833f0b2a0c6406b80cd03c601942698bd9075706ec390919b2bda5b5a0f1c02f0086044407586010a120cfc2ca80cd245e015418c8bfd18f61e540f183ab0b7e38740398db10d6200a416495b712a227ac69689e8875703ac2da903917b10a7e075860118f601243f98bfd273a04cc2e085c7036606d424784990f6a056426986b10d6a04240328eff053d0cfe07586010fe631ec024831906361ed40ac85910b6616c4051939d026605c40d9848f067e04242a2834d1e7e1afa18dc0eb0c020c6c0ba85bd067e018c2a28d9906322bf219fc66300ca1024672804a863703ac5fe8601273a170c0b88db121490c66300839f015d0b1e2f282708553574c23442a79102230c39a413b8f2a5cfa088c043005e14243cb8111027601547a1959102223d0c02a87950f2e1ce460b871a853757b4390974b0efa260a09dc04310a203ac62080bd222600a409f8509022220b4017813b0e4a50cc21182811d4a)) (q (ReplayFast.packedGroup 6 0x15453588511a064efc01d810d00aa29ac23788510006279c03789cd059e29bc68180eb0df63534534839f01321c045338057013a53d435f88ad03a6079460680e10e3a043c59a89fe821f321c343827681c30ecc535409d88de00ec086805510a2000c4f3806f14d627345378d0301d6353453480990e02015c1d9871a813300ec086805514d6214400189e714de340c0758d4d14d2292c52c8ddf073e020c39e873b24d61dac6d184c3238d01be3838ca7073a07ac0dc81e1008e049c3c98cef0662056c07086bd053a133c0418746800700ec086805510a229bc00180a100de292c04c870700d206ec1a44099939a027401d810d00aa2144537800300de292c05085cb06122964679826523ea379c1698057013102761b6803b021a0154535885114de11bc00187ab00de292c1278d0307da1f043f387e9147615e42f686a3033e3a549ce406f8076043402a88510006172c0508309030e01bc08787e70139061e3838069034a1aec35c81df09f9043e4d8803b021a01545358851021e29ba04ec003014200ec086805510a2172c3d3879f14de0c2423791a9139a0db403786e90e021fa453381a504aa27fc87a81f70e92459c38e8423013a09d4427818f02b21a5204ed39d017247da037d42102b2164ca118275034a49ac1b9876b27e1000e52c806f13620aac4ff803b021a01544288a6f07da1f045358901102a225c77786471a06190c8d489cd147617840014075a9060562001c86d11260b8c1ac83ed0f8247dc03a88e3018e0754001809d08c501be15589ff0076043402a885114de0fb43e08a6b1202042c0d58a591df61f5c2f28877085a10bc40a88971dde191c0378867030e1a82155c2ab14b1043e08789cc85570d14525842909a20c4c2148a3b098229ac1558a6686271c0418944298076043402a885114de10a49bd8b6088530d1452583090076043402a885108de299c2258a3b14d61bb4214444b8e9202f434381a5120e5b62214ca6b0af21e2439286b928ce1c1c4e643b38e92519a1a2c03b021a0154428914114dd0ac63e89166821b0434417846f10b600ea12cc95f1bad095602b890683c307ac383839d04aa0964158890f22ae3264404410d868a299c38081e10e9202f47688739021907861a28a670e0220bc7a18a5908de0ecc0f083a718f60c142148bbd2392083420c856702464d1a214d1b113fd10663808e55177a472410682fd0ace0d4cb62924283c31c0423789b11e4207844ff43b3868a299c3808a590f9e20bc7a18535014220ca1a2ca6b0ea629644178f4302fe28ea01dc3b313620d1400e8055007628a47908a5887670ecc49a8a66876728ecbc189cd007628a400e8055068a10c437a899114d50d164ff892f0766299c38091e52e1635c4109834504ca1eda1d9c01d00aa27fc49789cd14d628ec01d8a290ea6519a1a1c0b117dd007601d8a29003a26c41d9884b084629ac52c841913fe43fc4e68343198a279a20cc01d13620ecc425842314d600ec514892f21fe273200ec01d017a29ac01d8a292f0641f21d9ca6b07662d3c333803b126a24f2204cd0310290ece5338a5914d60074534911b1475007601d8a29059a299c0dd801d125e273413081190e9229ac37782cf215228ea130c62304c10076166801d13fd0b3638083b31b6d007601d8a29074229bc533801d108e212c3b8887108ba00a48098c2113625e0c4e6401d8376299c52c803b14520e84537866702321d245358a3b0bc21bb4271857921520b3c16685730039046642485130e3500ee76c89cd083228ec2048a670dea046401d805714b2138c1db89ff03ee1b4c982871b0ac21a2a1dbce5d089e0eda01dc409083200ec1f189fe823310245338a3b0832107c534803b13fe357c5358e3114dd00ee5348a3b1db227342048a670dea106408c81f70faa279c10d803b1622387a213ca6914d602f437d8576845b1c0492d821b169e3b648b98b751a4e08b46508740876710f471041199476106476c89cd14ce1f5408c841f0cce29642f093a309c626c49178fd914950466534811914ce29bc51d8e3114d5046618484191db21f6408c83b2883742dc52c44198fb2106c20c8a66883728ec5368ed9139a1bd402a8a591e8647a4535441994da102676c870116e20c548f283a5136227fc4f38a591db635c21d9ca6714d6273453683a114d20ecc1f1c44f26010ece9e089fe82331c045a7917524b62dd43a08217045a046400b87b70e8616b426a42619e1a211c130884a874331044ec43498132296219fcbdf1a550a6e040807d0d1504f64298827105204f48ba8a9114c20a6c5af87450cb605c4529833f140e0d244228b3d2a0a0e84a01434980124c143458565270a35dca15433f889e2cf41c4950485372edc577884a827b214c414882705360cfc224844f11ee555c53f8a770d4a0024536880714c2162c09e87b2867f214c59e8a7f150a29dc3a586a5067e27bc1c08395140e169c4ea433f90a62cf40048a6d14fe201c09e8b5f0e8a196c0b88a530942161419f8389298d0cfe2428a768537214c5a641fb82ea1054195401398821ce400984131cee3e34269840d16c22172009c1fb18820a6c42b80130f7a0d244f989e70cda0cfc3da81591b9638dc1358f8c80272a34536866d002507ee39c86511ab22bd40fd829b283a0254269864c8537) (q (ReplayFast.packedGroup 6 0x1f451084f1042e4a62166c3992a560cb402986b722490b2e3808d8f026108e611281b104361ba401381f7160a1c9c05e878903c2242a112c1b1044a3d0c42a8fc30cce44a401483e50f82009c0fb8eb1160908960d882390746009c38391a9008e062494e8ea1017a002402a85910142199c16593dd044a5a1c26884d32ce601941508d1f10350b2e2c88027101e199c70686290c9e16dc6a142ab80e61c04a084239801206e61218055004e07dcb4a8b0b1609009e0d88667083e3d0c0138591028a007c0dc88992ec61edc0148e1d0a36056c7268bf70471009e33381b1083e3d0c0ff80050556009c38096a88557199c0d8841f1e86203c155815b0b3d0aae0028b69239e05143808f790d7106c60d880030cd20aaa164c7010ed64e345928fe71b463b4491e871b194a1c8c95c9247262a085a155cb0503aa0aac3a489610486519c51c42ab83620aac7a18b0503aa090c4b08667109e108c4b98fc305960f5c1ef8267059200a425c82f724d211741b087af001a093c3808da3217a2cbc9bf42cb83623d0c582896103aa090c4078f6b0556199c427842312e63f0c16790ff08e611dc4d783610d2e0c6425c80eb1492494498a9391205a13047f380832db50b260d88f43160a25840ea82430006203c1558667109e108c4b98fc30cd619bc38582cf105e0f5c1ef8267005212e417b8361059211e434b81ab135e0e7c18c832b149202e458042c98f2a1e747608e170ed10aae58281b1000618e40fb872712c2075412182cf03623d0c05e80030ffa0aac3cd80eb0f823f0c18c8817284e099c4c442ab9a9a07da0eac1b1000619a40ea425582d2269a0eac25503621c1c00187fd12c2203c7b582ab0376412c0ea42ab8362000c52f825505563a640fb42ab8e0e03ac3e08f3d1f861e0c76b427783761aea133c3d707be343c0148459177637cc5be4255901e0954130c23700dd09560d88f4300d2000c3fe8961101e131c1658fc281771c141c892e7041a12ac05d8047024633a44208352836306c4407847e84734e7c7e141d59a4a3f0a0d8c25503aa06c411c424f83c2296a121c1e11395075612a870b017a2584127802903aa01542158fbf23a906c60048003049e00a40ea81b112c2203c333884b176e117c25c8935169e08a42eb91d50f361f045c78cbd0cd2090a12ac66703ee09541308db71e85098612a81e1160a093c01481b112c2002402a842b07be1fc41ab855519ee26bc87d89ca84ab07dc12782551e860294002425583c22584127802903aa203c0048f6b18b502960a280a4849f06c44b08667049e07fc2c887ef04aa07dc110807319f24ea212ac24f001201540ff87ef0fe20d5c26c81e11f3e06ac12a84b92e160e444f289cb059e4c8212ac74d0ff21292127c6671e861204425884708ba21c43b881f704732c140f08a5b042b38c451c41f783c229720eac725036225843338b050e4e078452e81d50d761ae40fb8f43108e5d8c3b8915883ef00a405280eb0d222dea0f0c6730cd20154004800283ab199c52e81b91e86212c423845d0ee221c20dcc1d503fd06c633381b11e8601543398b0503721c943938a5d0e02001409881d58b222e243db41b9960a0154339870114b61d4c58286e90e0e04aa0d8c961036200a400480030c7219a43338b0518b61c9c52e82cd0e0e20bc37489cb1a2209841338c3e8363002400186690cce120452d884b108e188c22e874913fa21c43b88a5d0d4a1ba487a8707139504ae54a8c7d138d049e51783651409006e39c801b081a104c415401b824e233c97181b100362a3452389f3025629920d8ca851482297c4f6812b8f7a2f1200dd2e3003627bc4f089e913ca3f0c76a401b836204ac97181b914c23ed4087801b14d906e63de8ada8257233c9718a77147a37e468b87390c664f2c09541b1a5c6425a095cfbb25c61ce40878f8d0e120f5c208848309222d9c269905703a65d8c0ef82390a3205642e280b9019a314c1a989330615049e374810f919e4b8c39c974b0d72134c2688b671cae24347c6828d1c71043632c8e390ca24b049548d48820b0e3ca23835081c321545b7912912721f0a04cc75912c9015e3e78556807710fc4a940038076000c51488551e86215c02b8d03149629ac67e8a3a80af00ec0018a2910ae29bc42a80570e0204aa02bc03b000628a442b8855147629ac5378055276e26c42fd80570fd629640958099060e46546ec8a691c0a102c06d8d0f1df644cc26b8d5a813300ec0018a2910ae2154537812b00aa29647a18a6b0132041401480e10b31041601d80031452215402a87cf10ae495c4198eeb0e92323c4ff40e18076000c514885710aa29bc02b812b013230b43f593b7008e082c4f3868914b226c402a90210f6e2fbc4ff82e1020a13441ae86b9209e49ac19f84eb23fa003421181430362067204cc03b000628a442b82c910aa29bc02b812b00aa29643e78d7118ee1d042d6942080af00ec0018a2910ae215451d8a6f00aa49043fa89cd07320e342448491059227fc3e88c77084e508460c8158800728ec00189e700ae0c64023809901c20e743f68b7e81c329ac04c8a670006279c02b83191362106c4e6409d8b56085204cc10d00aa000c4f38057063226c42fd8047007629ac2bc846f0e02243c4e6803f0c6e210433080e316fa3bea02bc03b021a) (ReplayFast.packedGroup 6 0x7041a98025017611b41c9847305fa301c640447386a60704012847310aa002400187fd0c861efc2ce88111f361c94380925105ea11445be4473838222fc1a9446d872620fc8518faf0db24da205dc1c106a60e4c01286430f7e02ec3b5877508be320417a82fd2ac502ee0e0802508e6117c5db802508e6113c98a81c10c861efc05d846c88e7213c012446d80120b247af44698b3a18120e0c1c106a71674302835283830d4c0128469147210dc2368a2303820094234843708da288c42a93cf147e0aa41a2446d8012099c1f689e088d306e41a08018886f009400482270005088e1118a2686a700940048003044e00945a883d70372190c3df80c119fa0d4c1f68a2286a728e42ec8cbb0172343c4f040c185b234045174025804a06e40608353086e167402a93e3101e23b432187bf2b2220cc0dd874920f6205483a8d2507ae00a4834871d05fa1edc60c838d177e09b405884b715f910de02a83530b3a203c476869286a703040dc80250f7e16744078353086e1c046b8834706961fc43fa885b0c0a2efc00c802908ee01b221bc7010b3a0094407843710b6579a21bc0250b3a015406081b906a60e346b882130fea1efc302801908ee01b401482fd260e3204a2384eb20850d4e407839111b208343828ce110b611a41a98fbd086e03fc091820b001911a63828b2681831674407963b08d200941c382f503720154476846d08e611dc41b883308461d240608b7d240a3204109811b288e000c344851f09d615b42b5447780aa190c3e78fd488e70e1c981446d870e0064981446983720154407859d11da190c002800319a24f8c41987530875089667e8dfe804b1674012800300961efc0ff80290c86444402a859d004a000c02580bd101e07fc01482251d6a373c4fc8a032ab6039c4e0404b80960012012c0550cda1614407859d11da190c3df846928c220cc23680250b4202e4260805528c220cc3a48b0d1b0a35540dd86b90d7e1c74383895f0732229a236c5ed147a1d4c52044698b0a167432187bf17221c945b084c12c761682231c66d22a911364f290c513b5012e0ff8145009653d45b0444b8f8621541c6862306222efc2b48f28886f181425544318b3a4132217d14d00a906f60b681bc884f26944fc91851401106e0a683ce80f301e41568964876f148400642c58fba4fc2120c0bd180900c61db8241058a00c47a38a63207e28cc54787cf131a24121dbc00304820b145318a45026e2a1a162c0310482109c1628a0906cf216c7d742c580620904213903f14662a3c2188367058a275c79e88ed17e50d9e0188a63151e0c644768b9a858b090401882c514f20d8642d8934858b27c4171824114660d8410f8031151e10c419986c31291090601882c514c629141b38a090e0200c41208003150e0edc9db886a86cf1c0401882410006298c547838d0fea175c1b38b27041a0f96a1f835286cf00c454387010fea29141b38601076d0d9e5438a4513ae1bec38087f50bae36ec0188a8f14c626ec302803f06ce18ec1f2841b085b1304283441b8e022d842e2904f01b630421f2c7010b6e16e45b080531a1e3042120ca6300622a3c1f28591084e09041b38de710190d9e20d8a8683130e340c4929d158109061f28031048229e421393b7008e40fc2c88a8f14120d9c1d1820b133e287c214cee9017e34ac4648a9286cf28241208a7907ca109c9db89bb0b22298c0188a8f13ae0d9c2148d8f00524eec78944298062109c5318a450bc22a3c3e78d710f421d04a7b84d10c4109060188241150d109e018870105890f960ff803111da2a3c53183e527762e6a1f2c0050e020f944f8897f25262a1c0ff8a6300622a3c406841b9bb22a021f2c005006207fc014870101d62a3c53187cf000249047a4860507ca2c9c5de820d101a3a747928e0d214649b21f2c02914c600c4b078a8e876f3f8452a43b3a8ae23ba1a4c2b7086d062e0c58345876e107a0c5c44f10aa4c0204ec459290500c604e8031146621541d2818b23ca29e20c5c009000600c4519922f14aa161452285ed031500c6522803114f20024001893b14c6162c9304031876600c41a289d6806329146dd8a870012340c52a85ed0d32199c35181a9000612c42b886fb043e24541648a81017a00c204ec9bb150e0d144eb8a45069227c404e83e4869329144dd834513ae2a1c1a483e594f242dc53143498012000c1a483b3868a275c5228a870df636ec04e870114c635c42f0874109820ecc72289ba87671c041a2809d1ae21d042688297148a275c54386fb245e228451991f3059e2ca435d409d8e020d144eb8a450012086c5198a8707660c644dd809d1e650ece5438a450012000c681912114c50d268118a54868b298c0048003068a29146819121150d0d163838f3d0012298c154867d150d0cb600b84eb27090c4e55687e0859b0a6c427423980fa11740c24225800a1c0470681ff209613246be864b02b6133c3328c128373089411c8f4303fe00a40028701004e203c7068055160a07dc0d88667206212e41c681b9041a40ac5939748837306e411ccb05044a03ac01381f7001217d2112c225004e06c4407866704723d0c13182cb1b1e0b340ad84d1110e328c6608d4e859b363c1cc82cb0fea46541838ab7170e4ce416680770b7216ec6518cc11cf218b44bb8bff00fe)))) (q (q (ReplayFast.packedGroup 6 0x128600184a114d9129e51d8003094e29b2258c00314da1ee4256ca3b094f32c453544a38bf2308a250c6fd147512665518b96857f0bf415d82bf167e0f3412a8354892b000c2808a6c8927000c53686f71475123e0018a6d06e21ef428087de890b0c0cb51447f804a00c223bd2bb04f110b655187de84b70e5412d44298e421c74ae985631b71109e4e589bf0f9e4a12150c0bf0a7a34ac0a983d5217e09cc00641e99bd60a9497b413b9c7e04ec3b1412f93f2000450381e9134a281437b812f0002281c1508cb083d3175c0f442a18002281c3dc82a083d327e40008a0703d2270437e8c0f282650e455682a1827e28220f4c001140e27e415289db0f7a32c4502417d8c72345a097d2f51b4104a626b8d9a803b3a94140400180020072033c855045900fe3028e74800328144fc81290af200044d285fb0e02019c4e086fb007e35c42168740825328140948579000226942fd839900ce270437d803f0e02465444f926680cf28144fc8001134a00740338a09206a27dc0d589fd0bca12e45ee406793f200944fd801d046e276c2e78001134a27f425c8705008e30b40338a0b1c9a04bc1d1820b203a18cc31c800302fa10a4150417d8e923f9c0be8b5d1b2104be2bc89a50bca31c44fb4067803a0024034917113fe556c4fb86391aad0076500812f0252281425c89fd00ce2824ab78c930039019e31c923300ce000a094c001025104be00089a5140a27e425c901c80cf0024505401d93fa109c000c0670e02000423b89db025e27dc00e8a05245e282c03387e90c022d8c50481e9140111de18c8000825f019c383846f003a019c3f480010c02223c5028a01025e214423b412f88de282442d85cf00121f244ff40678002180403387f4803b00047d08fab003a28245028c41017a3a0200ec0010c022fd44ed8fa10fde04bc5008a0503d2173c4fb8a0b0be21f2400e447989c61a0a097c0010c022d3a000c9fb025e27e425c89fd127e280487d89fb004a2824502857913fa429c00180dd000249144ed412f93f600945048851141628144fc85790bda04bc9488dfd0d3104be4fd80251412215c4fb885103fe27d45058d6113f9019e1cf812f1412019c23f84790c660e944fb839f13b60fb42e7881488ff0e7c4ed83a513ee04bc50485cf13fe0fb40338b5a825f18043f7847f0ca204ba23fc60110c6282c50283a5074e0e7c3ec814100f63a0223cc6010fde0e94004885b025f18042c885c100120e7c06e812f0a7a03340398954800303ac00481ff1416393400089f488ef282c4fb89c10ea60b3c37790a913f111ce2698d0488d3176c619444d81d6204a21dc1eb16be4224490428986ae4bdc8ae823d847a185212dcccf03d6412c8ae928b0d7a1c942a187b502b6557c268919d096a12ccaef8047233e3f2c31782890dbe172c32587490ed610ec12d8c4d13f6394c52b443b9412287c56c8a8e84b703ac12d91a113fe2b6450a443786324f8c0028a4d14ce00943368a790a3a155c50b44318012299c5268635049e2faa0c0ca2b14ea00240c08a4d004a29e442883a1017a10c44d99783139e519c51e44318012299c31a8430830328ac53a8181136628f42fd85790356093c350418194560024533831913d210dc8d48a7510a231044ac80bd030110de91a8a78886329d48838a3c87e71eec2fb8c3a876f0edc38f42cd859a28d40048003068328ac513967f14450b365178a2b2466289a15cc2751832398c605429f957e2fba130c7cd0ff2570a0bed0bd2425046e17a82b90236084c90240bb8e02250a045c7cf1dca27947f489ca80df2b341e94025853e203c01280bb011605f40dc826107e600a42ce806f1b860b341a08a3c859b24fc86a8a22853f0b340be80250862086c37487bf0012000c3fe80bb0116098401485850e0e046405e8353234e0a7a1a9c9f9147a552c51f411990aa107c0dd8119214621140d98352859b009405d81b9059a0fca218c17d004a11a4abb43f38012000c2c28a5f140a006487389b684c302ec01280091ea205f401280e10372022c89581b90116190c1308a5b19f628f2130c1b90682022c13089590b3a58ec0be8025017606e400480030ffa161451c89f911ea271c47f82cf0a0614b41f9873319550fce2c2894f22ca21d443e42618b3a203c0be802501c201ba0bec261003205f4166c1b90c863f520bec261011606e4321817d087600620bec2cd04c202ec04593cd0372009400480032cfe006408580250012000c21888f50bb2161432187bf0b4a190c061817d07e6089a218c7fd08610b3604580250012000c4f4827facfe2782130c0bb037209842268261004a0024811800284c326bc04589b303724f920e0c7d70ba5022e0128701011616749e9800900061ff42c286430f7e339c32187bf1bd9022e00c8701004a070442a800900061ff4321880f011606e41308cfd144634944f0408b811609fc05d80250b3a0b347f38da323e603da13fc0250eee1dd405d80090c861efc2ce8d27073e46549338217294e15346ea8d8f04fd0d4e1d284a3093e0a54885408b804a070400c884110aa02ec00480030b0a190c2ce880f0e020d4cb1d86df09ae0984045802510aa289c4f283ed086d0d4e38080250382210437080250b3a02ec0048b3b26fd070655380bb804a07041a98393017611cc42191e488e7) (ReplayFast.packedGroup 6 0x24340c38445041e1db40dd420f80e6061c224859125c6495c05684a70b0204e459785091e86184a0c3c0ad079201cc2c883c71e5a2b34030890d032600e40f193f11176061c3ee40ad884600e40568003041e09d415c922727ea1d24a2c80551c9a200c41e42c993be2784a3389be8573083c9a68af704ea005c0568003057251643b888bb030f06ec0c382c8857300c401387fd0072015472683e8841f02b400184230072083c1328f4300aa3934615420f87823cb41e2820f015a000c01c80310ffa0ae4391874903c611741a1c0551c9a154a15cc3c1015a000c211851f056200e4726805500621ff401388368563117422d8d1884ff09fc4f2426590a208ea107c3c1088a3cb428f83c50e420dcc0dd41e39f9a44f2056c59100e602b4072c591088a0ed4290929d0c621364b7d40ad817e002401c87dd227a02b462580bf0d1502b62c8929d2cd62fba01cc0ad1bde00e2051c185134e017c0b48b1c807302b413281e301ca116422580ad05fa0434051820f00720ac415c8bbb113a05ac57f42b982ee1082158c0e508b20bf4902826316f9083e60c82751671078e072845908960bf40f1820f0562027460c95cd04ea3f340b493ab16fa1b2c15c42b1815a099617e8dc0841f02b417e8dc101ca078c22c82fd007209941aa820f1d221aa40b4889d15fd0996072845905fa098c643839302065c440cc931484c7072c12a8e9080730394225845905fa38a41098c87240a4ad464283930562188c01c81c70fd2399435d41e388b202b44288dd108aa16cc11d877521463214714930a81cb02b417e80e51b8104ce4e581e31471039609980310006015440180ad05fa005c3db826301ca0c3c13a8ad704ca3962187d59100a9039638080e482670c3c09943118a723c62187c38d177e0c4422180ad05fa37040e58e9107aa4eac1fd8afe834b465c5594133861e203c0568343034a04cc4834343901e0154187885b125e25641308a7514e6379451e426180aa000c3368260861f02b438082bf8c76379a133ceb31cca0f42099c0ad05fa06940998dc108520be2132c2bf0f0102b60ff80ad00620094204826504ce278a132c26506ce07fc2d3830f070e4e0c247922b0685099e01880031a06234a132c267015a10240ff85a7061e0bf43db84bb070e099225dc70108de34321b3c267015a102423784bb0e020d9a132c70104c912ee13380ad006207fc0128a49000600c40128a4d12ce0152204c1ff0afe169c0568031004a0c3c512838d062210240dd8c0c881307fc2bf85a7015a00c40128a25071a2efc204944705fa1edc25d8c61269e3f9a204c0ad00620094512838d177e07fc00187fd01d625dc9ad83d70811099e0568031004a07fc2258d03144a009400187fd01d6349440a826713c515fe0568031004a050652881ff004a293c2ef8002815b050405e80a103fe0bf40568cf30b5e07fc7cc80550afe21ba056c141017a02840ff8599015a01547a1886e8b3307fc2cc45af90a2116442484550472428a22ac8510c450afe22a82be8b4f35dc68f459f9bfe29420a0c51d061e07fc17e8cf3074205043db87390fd21c046068351016212f425b86a6861f167c36385a70b6616bc0ff805505fa3d0cb1d85b501c6000c187863519fa2d6451c45b58006200c1c88693069d16ce4288c9f015916be2d38a4d14a207fc0018055100651245e545a7872207fc001820d21b6321c211805512261664524459f806200940648a2503fe000c3fe80eb05fa102401283d707da1dec4f145998b3a0094018857f85fa147438087b71caa33cc132406f80de0f32287c5bf02c21712056c8510159142e33392bd0a1612843368003152207fc06e82630e221eda285c4ef10a228c2280c0291439128602a8a8c892b143c285899c8927100c844873f15a5123e17a8351243223ba19ec5c50ec6134c35b8e768007000c53684931452123c4f384a106ca0dec1be89ff139a26c428082f51a5e03ac24a800314da50e4374833c8a03124c514848f03d6279a250c00314da140425044b1870a0bd484488b5177112860018a6d0fbe12c453784931452000c536848f13ce1f8c4bc86e90942412c4e6456b847620742b5456d905615ae38e826d1c7115563de9200895b11249c64493800629b424989e70f7a12b219dc85322ea2edc19d450d8f7a32c2281c853137a13be42993748927140c24984ef0a19124e2b587f714d6124c4ff849500061554536456b8ada29a42b5840d092a000c5368f8d082615ce07594388adb13bc281856d13fe143652c840d05ea000c5368d8d0a1a292ca0089b08adb29642588a6f0ada2854775800314da2a8c538813f287115b62588a6f14b2248c4298a6b1bb229c22b5ca67000629b43758a6a8a1b000c53685fd09621f8c7678a6f06fe279c286824489fb0e04b4544a78a0613f4253410d8cb604322b1c16915fd155663289cc839f1dac3db942b039e3c6c5524239832a08e229dd45b1909144e227885323c606642344041808221944394327a32e134c35f81e5064e03ca286c1eb1399140e2588a6e89fb000c53680eb0f7a38fc4f342b185fa232c12ac25507a900861f682b105c60082277c49314d502a60ac806109a61714905878701520f3a26cc2c1033615a4006447b84e609b423d800d0a2a48ec37f44cb8dee306a222c445254d)) (q (ReplayFast.packedGroup 6 0x6e40b38b6d02561c9c4bd8a5c82572db431c80870b1605844c4812a82cf2f5c5118a2d0aee28ba0b0c9a11af6272a054c073046e02a20a0c02701420502054c0a9007245c47268055004e028481a8141806206e446e411f8d321a742bc811e8153050401880730e0a02a40d88c2d0cfe009c050803902c25a1402a416180e6009c1f58481119210f4867868b16c2065413340a980e61c1433f8c2d02821c140398305004e216c5f788c917322d846a182b10a8a399405441418072009c05080dd017a050442883428283444c039c073004a00c40a0885121d60504039802500622144090851d0072032a0a0c073004a00c40a088571f51050601c800100aa1f440ff8003015b009c0508b30811b009c05080bd00721294000407383fe000c01c800100e62894217808d006201cc28e803910a202b4065c93507524792056c039000202340188a490fae2144b1d81ff1f32000c87d8e831ad50236013814080e700e40008a490fae07fc0138a4f00e6038402a8a512892332a039c039019202ea013c0ad011a00c40128073004e0154065875314a1009e01c8001015a1b0c0468031004a01cc01380c903fe2eac08c899881970234018802500e600e405680010faa07fc00187fd289220ca056c08d006200940398027019207fc01c8001149a02b402a87d128921c04821902f0e02368c7688349247a1c8a056c76b0f85009e0468031004a01cc51281ff00061ff468180271a4a278a013c073011a00c40ff8d0300061ff40758c6300e60234018802503fe2eac0138039000229244a589ad073e494417b8dbf0656032c6c784b7097a02b4046803100e607fc32e800301d63a2439294750e3601943b880950a8d02b60468031004a01cc51281ff000600e42178000814f18d4512408d8e7201cc0ff8161011a21442188ffd162d02360b3807303fe000c01c800100aa309403981ff0006015440180391c9a058439c8ee7014e28945138a2b0bb23b24627808d09ae1d24056416180e607fc39c8ee7007205820b3c07303fe199c7a18ae310a2059c425416182c205ae42883a082c31b0c0b041678ee20ac20b0cf430006015440180010fa214fa056d49b0dbd029e03981ff0072005c13a80a715ee2b8460c934d02d6050c64f91f110a2078c16240a780e607fc13a8003128a209442880550cda01cc0ff800304ea2514412885100aa200c01c80010fa20fa2039c039014e1d240398591094e02b4971826500aa39344018552815b02b40398159183257340b4904f015a01cc0ac8031004e164425387fd2b9a04e42c0919b0a12184a039cbef02da02b479683cb02c21c8425a80731156161a039c16d1e5a0f2c0b08721096a14642848073030e0bdc09c850f000618cc331826500aa3d0c401861082c305b479683cb015a0584455904e82c33cb417b816d09a217142df816702c1067600483c882db029c0568bef1e5a0bdc0b6871507a2014c26885c50b7e05cc0b0416d815a2fbc796807302da06b415085c30b8a0a7c0ce823a8543133415c8064853f061c00180310ffa009c01c8f2d014e1d242db86630a320cfc2b384f10ed60b4a107c5c10b86133433141ad80e602b45f7818702da3cb417b920b0c0206b4107826d00ca133457e420f87a21c8459c84b50b7d061e0c38ae6835b08ec0d6819d904238e413683d082db02b40538bef00e600e40ce817302ea035c0b683d105422c3c139871909a202b40538bef1e5a0cfc2b384f1001a1dac107419d815a029c5f7819d096a1c6445585c4833b029c5f7819d162e1dc45f6419d807202b40538bef053e180458780730e42061c79695ed0d1212a42db8171067e06742b38d1885a7222402a42b99a5612d4a3a42218a8a37c2053c0a7044234ac17b80ad290609b415c8ac915f90ae60538221079634ac0569483030e09cc0ac8039078a346420484b3057237442b58ae10d1217141e3816d161e067215cc2211a56102425980a704e60f1468c83c107960bdc0569483030e056401c82b90b8a16fc30084f1161e06f416942b9844234ac20484b3014e09cc1e28d1907960bdc0569483030e09b40ac80390a8a0ae4032860102e213c458782d3833a1a2442480690fce0b4a204c0a70e2e08847f18d2a87933a2400143c78c0206b21e2c0a70e2e088469584d1078d0f060538221079634ac17b80ad2906061c139815900721f0c34483c10c022c3c1e285bb241605b40ce800d0a3e1c6c1e3c3c7067d0f1601c8221015a520c0ac80a704da061c69583c10c022c3c3e18689079609cc1e285c507921c6c28c851f00ca5d4c68c43c9815a520c0ac83c50b8a00e411080a704da061c69583c10c022c3c3e18689079609cc38b8545067e01940b8819d001a0f1e27581ba878b08842688d2a87834b8c1b3c4d1057316fc78c85450a721c6a110c0ad29063702107c6890339061e139826d017e088494e800d0ac242fc55c83cb23b9029e0569483014e061c6568d2a830f3cb40a983d4814f02b4a418187041e3cb405383d4841f083c0c380ad2906056417b8d2b0e4612d42df860124161e1c6ee420f815a22ac15c871d15c2198a0c3c20f030e0ae62a285390e3d061e056820f1156061a107c0ad2906056463385c4830f02b4a41815917de49dc26886630b8902b605683c71b8202b41e38f2d079201cc2c88acd00c2) (q (ReplayFast.packedGroup 6 0x3048d140878182021c12781ac810f00240018cc9023600c431c80c1026a021c0b04135823600c409b967f0bca26aa08dc0150182046c00e8027037a046e7348015017a0374060811b0c0a2ec208dc85100aa4f8c11941158c6a340200ac23b008e0054060811502362dfc41888510105046e018811b004a2e0a08ac2f5070e030400a823b223a132424793830f6e48ac05840c981d6009c09a8028802b005408a885101920e743f68027037b00a402a880501820aca064c015022a214411d80c11cd2020a00ac015047603240188009000606e40608027005206b40de8bb1000209c4b3f806e835b06b451541bd8bae18e409b8a2714723e7c8838a5e826f18e40dc967f023e2902064c0310372009c01487ff018201549ee847c802b005442d408380aa009c62a878501910056018823b0182009c0148009000600541ce838704e208a409b8dc2802b030400a81bd0fea0024013808303ca1ad4bb18159062216fa0dec0c10fce020c0f281ed0d72255c2d44015818200543f38276802b002411d80271d6e06f406d824119320ca43da815b161e00541b388cd1f99090606d8009004e50d418f841d1e5a464c1478c0b00ed08ee18c823b001205ac07580270052002409a411781b23eac232811702b2445a11dc0c11d0e08de00181b7a7ba01543368027036d08ce001866d004e48c210bc0011b9e0152060c2170182009c3ec8a27046608dc25088511d7a02f40994237804e0304513821714be08cc4e58237135e075c51c94671c5a02f211bca2714be009c3578028846708dc8c587930c09085e0608031004a28e452481b903ae26bc52f85fb1259079e0188639004e2d2a08dc031004a009c01495f30d1d0306013802903ce03ac08d80c1026b00c46818025292d03060f3811b0006078409a8a510c6a030209ac1e7026a4f4c08d800303c23aa431a811e826b1f6409a87cf094208564288934826b04d449a42118aae015209ac1e1004e00a4428805519ea0bd43db885100aa079c08d8003048240ac63a411b804e00241088215042e0bd41b080dd248a35a466c8f67023601243f381351099085e00480550f9e009c01481e119e90856004821100aa1f3c0f08027005233d45d38d68842301543e781e1004e00a41c38cf483cf079c00480550f9e164401381e1005235a467a41e7804e075c014800303ce07d411b87010a6a00c4114813704e107fe775805483eb075c5a241e783ae079c3eb8b450001079e0f381098bca04220f3cb4503ba000c2c580270052000407789a9136a25040f180310e0238fc20987b7067a056c190936e83c7202c1ef87270c72205a0eecd47000506ee02a88050856532a0d8ce4300a905060a0824f035b28f44d9976f14e9026e04d80308283009c0148141139627944d7818787b2400c52f41418012000c33487d3028211e4520416d801259fc00141418012000c01380292cfe271c4d589e102570f64801412180120d0400140e1804e136a064c02700520004175915b17f2411c70c40a98f8a079c96d408d9c9e0002037c03913960aa401c833300de272c004802703761c1c13b86b92ec645642b085ee80df00e452e80090666009c0148a5f00de289c00e80311ed6175200ec02710a20072037c2a9139500e601c806f0cce009c014841f0b1d01be01380290b1e00e400492e3245e26bc51c8f6b203a297a01cc21f066602f47364027807200c40dc808d00de009c050812a80730234054803900de4f3401380a101ba048441180bd00aa3d0c6b7408d815200e4046806f004e28b451582db145d02a6046806f004e535c05486c7019247c423f40a9811a01bc01c93cd015200c416680e102820152054c0a90c020234037802701ba000c0b083a310ae47c41378ee682c3289c4b08a2b135241b451140a980720004046806f279a009c0b0803101ba000c0b68a2712c2061c1d380a91351061e013808d02da01bc5158a2d12c21fcc42881f482db0e8c5b14161811a01bc92082cc8257038418740f9838e1f92070c06f004e21542249300815b077411940a98bca0382046c46f00de1f6404684a1030202a43ec808d0942009c89f8031015a297410a8a5e815b1f6404684a10012000c054913f006206e40378039015a46a42c593cd08f2125a056c7d9011a12840048003007200046bd82d92cfe271c3ec808d094202a489f8031004e367451f40a98fb20234250846f00de060405680250062147401c8009004e01bca1984231ea20a042a48851017a2eac001846f0142000487588b301520094018851d0072000412189cb137e23842ec82e3067102b6037846f0fb202342508181004e00e40008a4f14a202b442890eb0a9d02b60048027149e03ac00180a1058600c2054c6ef015a161405440ad81d60b24a3382e31c4e28fa054ca4d282a4caa039c02f1ae20a5c10b406f8e0201cc05680a900720aac0ac854d04221d0426985ad0fde1fd403792c7091234ca037c70100e602b405482ab0a9a1d042d687ef09a600e41a4859302b200bc3da80f9004e04ac428864b1cca01ba095c2bd2582216a07cc0ad015201cc2c882aa81c303bc6b540ad80720bdc01380a1000202b407080550fa202f47748ec2815b0bdc0568ee9000502b607c8039000201543e880ac81f302a401c807301f2147401880090006009c05e80390002) (ReplayFast.packedGroup 6 0x766b28054802b015c51380151352179401a800101de1f5c4b0802700521f644cf84a10012077200ac057144e00d40008027005207fc004801d0136015c00a89df004e00a40188b471851015e00e803500021f6404384a100ae01a408580a100620094524830500de296a034c057002a009c014803500021094a294057806a1f6404384a10012000c0f0858b00d204440348027005200d4000842500ae0d643eb8ba50fb2021c25080090006162c00a801d1c26013c05280c10f661b240568430818303ac3e08fab10a200c2052c03500021f5c0f0801d0b9a175c63d4069804e00a401a8001084a015c1ac87d7174a07c43ec808709420024001858b03c200743828069060a1b8c26b8fc90b9901a63ec8087094200740348705004e00a401a8001084a015c1ac87d7174a07c400480030b16317c7a889b503c600c443185d70382135c9ae40a1935e007404dc8512f05022e013895c810f00d400080270052267c417801d03aa3d0c09880310116012a027c02700521f644058805009d015e00a89ed13ca00d400e87d900ae128400480031c6a27842bc90a713c60c1405089e880af00d4000801513ca1f5c7e1802710fd00760138029003a015401a80012a72009c014801d00aa201400a80350002015c7e18bf280af007404d80570f8200c404580870005022e01380a4810f009c0148035003a0154726800e803b00d400a80270012000c7a8801d019621440188f1d0c722a7489089e5010e289a00ec01d002a009c014803500123d444f48a2b28de3f744e7401d802a009c01a800900061b0c00e803122a21f040f382cc803b1b0c00e4057811603ac02b809a811703ac04d808b0062214401a80150195015e00e803100ae0b3200ec009006a05ac00e409b806a000400a8027036200a2045c02500ae2892043c0270052202c1ec86391a45015e01a8001004e00a42128015004a29444f189731391013e00180090941010e021806c806b013c0438abb006a00641c9804f010e001400a80250062015c9ee8223086221443e987f101c21ba451c87250af224bc1d08e5080af013c04380270052015c515824f0862084202bc0250062013c0438005000618d401a801900ae28e42bc808b125e2144563408b804e00a45138025006203ac00a806d1396214416783a101c202f43204057804a00c40278087000a000c01380291756015c17280eb0fb207848d3900f094221441d08a3f0d4a451201ac04f004e00a40438005006a01549ee8f43201d00d60278087000a015c01a892f10a2032201ac08b004a00c44288027005200145d58015000618d40d083a12866108c7e78034811700540028003034228944d680c11391021e027808714a229240f08ea900ae022c04d89348117013c0438a4903c22894013802900aa3ec42ab4087809e03ac0128031010e006406e808b19d212ac1068705072610647de812301fe1d92045c055002a009c014808b00d9037601282150061021e0278605095618140128031041203ac00a8027005201540368c830f9e4e8202bc04f002a278c4f289ed00ae002400186352242278202bc0151f8627944ef80270052015c02a404f802a013c08b811f010e27944f68fc313c2028402a907b02fd028600a89e51f8600245089260810f047c01380290fb2021c5178a4114be2c840b684a0810f009c014804f022e021c7d580a100aa4f7442d83011f0e403a050c04f010e026c7d54087809e021c050892e810f013c08b8027010e06dc00180a5814a0372050c06b0012000c42880a10061047e0278117002a047c4f44117860a011c08b411f809e02b4023806b022e28ac1278c8a822f0e44382875c815b009c0148fab060a093c08b809b804e00a4004800310a2026a027c04f015a3f4408f81210012000c4288181006218e4013802916f600c400a87c104fd048602780ad1fa2047c01381bb0051047e00a8027005228ac513822312c20b340188851025502b602780ad023e04841118a2b03c200540138029025701b40bc8a22823f02b40f08015009e05040138029022f01549ee900e8183009c0958028815b0054013802913ca26bc51381871395013e00a8027009e015438088a11ae21d0426080ad13ca2aac51340ad80d6015405689a9144627145eb9027145d02b63e781e1004e2412027c701009d01ae084806b135d013e0048015114218ec06088510062013c05e80ad02ce0424927404f8012009c343876b039e013a060c0150c761fbc68f8767201102b60048003002a00c426380a1837218e408f4087810e015401881b9004e00a42ab82cc810f4f8c02a40158182021c0028003002a18d45268a37010758ec5d58a491f3233b200ac0c1010e00140418019002a30049e480250062214411b401581821c1c043800501d60054041839f0142009c01480ad146e37ec1a982f509fe28e4b1d81e124a2342c47740ad810e02b408b8083018210c421b8054822f021c0608005010600649e480ad0e0e000c00a80bd234e04ca056c0c1000a000c5158a25234e289a043c083073e16345fe860101b22adc024824708ca045c056833102b2056c9f4820e8107020c00a80a10182009c043805527ba0924098c1d51f0e0374018411b8012000a041c1350236021c42d80c1004e00c400a8083070e0bd4130970b1c6604c209ac087002a))))) (q (q (q (ReplayFast.packedGroup 6 0x452a9293001201645458633002a007c22285210c622a1c3338c9a803f0004004805915162b744f8906f1376511c00f8a62802b002402c852316d200740cc8445004e0042002c00900b200540188029000900c694e80e50c9e0632014c0b90c661ea43cb85a514a9001652a800900b200140128a62804f09ccaf68545054500960008a8b05ee0bf44f8801f82be2822002c001002a4a4c531800900b21ea4545811d016e2da400e8445079e4004002401d96d2051402d4019800229545458a6301722ed200ac0012526002402c8797151618bc28d85231a560934963919714660b444f84005a526199c30b85cd09ae397c19f80b680031f6400a80190002019c2504001800a0004013801d12b90016002801903ea007a00cc0050032000c2c880348033005400280270052006401892e302ca009401f80bd042d006600c8056806b006452d8015003e0014013802900122adc02a89b300d2273c6b4808c803b199c00c80150372093c04180428033007c0028027005201bc02580190f9a15bc01a80190f9a012c02740198096007400c821f0d86022401886f5002a00143ec84a110aa00e40008a5f068a38bc52e404b803a1b0c03780890062012c2f481b900e617c4859800280e700743618089006248cc00f81b909c6012c2f480728113001400f801510ae021e2068413105101be0378015003e4104018821b00aa48cc00e806f09c6005400f904100620e640dc87f50bae086c02a804b0d8601ceb31825712320002037c015003e410401881b904361b0c9ee8055009f013c96e404b810e01bc02a80730d86012a043c06f00aa0b640398031246626ba039c0050632007a037c01d002a007c0028009000655dcb3f8f9e8033006403780730012000c2c589ca80e701bc4e980190f46013c02a8043179101be00a801f00d2001200cc019000a007c00a89cb00d31c1c183404b802a0014027802700524b8c01f800108725b82021c01500de55bc7a1403f802a007c0d79040804b007c00a8f8b0435006600e81e124c1001600a8005003200fc01880250086215402a827d2c76292475d80030096256a021c031004a005400f8399003a47943628a48807f005400f83991b79001600a801f000a009401f8030800b007c00a87d9000a186c2504005803e00540138005006255bc82081af116d001641793d325d2001400a801f07324c0a00fc01500d2215c021801f1f5101a60348055003e03ac0218027005200c401289e314a258ec7d881b925d230248c08ccb133e30a47a48a4f000218cc0f9406980d2010c00a9171003e02ea034c01510aa010c1c691e4803f010c00a8701003a4edc03988570062215402a8087000218ec02380270052007c4f28a5f185218cc7b5880d158229745858426803f010c00a801d00e6215c018885500aa021c000838d111e175c013802900d21f3c94280a91bb215e44f5801f1d76000a043c1b9011501ce00a80430e020c54039822d1c99020e19d803080e7010c00a8701276e2d3c2eb91e506ae0c5400080271db235c40f88083010e000c3a084d100e61c9401487d90226128428182fb0061021e4f28fc314222dca041c01500861c0418a8ed91ae207c400091e506ae009c014800900aa393408940438086020c00a956f006206e40048055000a013c0138d55003f1644013801f028a226406f40838086002402a804f2b22010c00a956f00df06e40184043808601bc5268083003901be00a87d9010e12842818003006218e400e8027005201bcb3f8088810f005404392e327c6000c33684f2810f00c40018639004e00a403780872466022661489e4810f236c00e406f8006015e31c81f90039010e2ce859f003a15e4012803100ae005442b859d01d6000c2c28027055220c41f180011c2601bc0218087002a0e942ce80eb0b0a007402485ed0c6a34542d280b90d36067c904408780021674075804f1892431468a406f804a00c42ce801500ae0aa442b883107c64f3202bc0030c6a007402a866d0449007600a80270052007451b8025006255bc520800300ae0154972806f130e28f2037c027005201bc00e8a37004a00c402b8055002a03ac81a806d0f9e28e2037c015003a28dc012803120823f5c00a801d146e00940188a4100ae0154ab7800325ca009c3e68edc80af01bc4d58057003a28dc0128031002a55bc51c8089218901be00e8a37004a00c400a88571f52007451b802500620054ab780270052015c1998dfb01d6013c154811906a5015e00e8a37004a00c400a885708de00047e3844f16ae357c6e8856900ae11b42348c850536144c0d98e6b1f45015e00a801d146e009401880010c0a2d4a021c02700520bac00a8667083e0054027866703ee0cec713824e803b007451c40358cce19b41658002803b005400e838d006a4b8c42b804307c6483402a4043802a215c8f24035803a00d402b805500d21f3c021406980aa00541c684ab060a1c14670820d0bae011c6238189091a0f940014057802a1c0492d4043806a010c018801d004e00a49428b4513c1010e00a8027005248bc0eb8042806b015c00a801d006a21540c540358062290401a8a3c80af28f4018801514820aa401ad23300a900760f08015009e009c01480010fae00d4917801c806b00043eb8027005207840278109135603bc6ae80030012) (ReplayFast.packedGroup 6 0x43a48a8b08b20bf41aa81f11b721dd41258a78804b002c22c82fd001200a40e5802506a900a61e6856307a9009600082fd001211641318c8700160aec00685690c46040c1c5885e803f000442f400b88b20bf4004807f00fa002c0cc819101fe4c542ba801704c6321cb88801f09da4e2200fc001150e0d5c5458a63137617ac9a289d68017116417e835500164c54985819523c1002e00082fd08b20d540f88a8b023a2a043a4800b117a081471489d714f21bcc70f400b80020bf422c834f06aa01f403f801704725b4cb8886dd0db2472454389d700161ae475983cd003b124442f400b80022a2c37c800115161344a3b4005800a0b7c00493de800b00043d3879f000a000c92b85cb0ffa2a2c00587491f9a1dac22e8a7912521bac00e82fd0916000400280030ffa495c005876b151629e43d480e314c64a54522401d800200a400280030ffa495c005876b0b963f3422e80d1125229e454587971412007c00e82f71a520f340a1826d00ca133c35f81eb0b92275a00ec001000a000c3fe8a8b141227c41af925700161dac00e8a78803f000400280030ffa2824014925700161dac2e58a79151624a43758797003e00942c9876e804b000400280030ffa282492b800b0ed629e454589290dd600940008029000a000c3fe85cb0016495c3b58a79151624a437587490f4e465c2678519200e0942014c00500061ff492b800b0ed6172c7e6845d01a21dcc01495cd006200e401a8a08807334ac1aa834f043208fc11a86ba806b000400280030ffa298c2e5925700163f3422e80292b9a025c3b58a79151624a4375817b0e9224543d3879f0d9e1b3473d81fd12d900c600285cb24ae002c7e6845d0052573407d8037161d00a600285cb1a56495c0058fcd03220534000800524ae002c3b885cb00061ff43b58fcd08ba03448cd915914f22a2c49486eb0d7e07140f2835507cd009e695841a804b32a44f8401f80022a2c1b2835f14660fdc4f8401d92521bac00e40118e3a11ec38d400b80020014008801f0e36172c012802700061ff45318029096a34ac5198a8b24ae4c5450483650f6e0564005891e8053000400280030ffa00945198a8b24ae172c01393151412007c3cb86b90dd21f2a013c025000a172c00f871b24ae1584345845d00310096000800500061ff454585cb24ae007c38e80110e3611ec5b789f1004a28241af87970859009698a891b1eca2e5200fc0010022001400187fd1516172c92b904f0e760344494801f07f612b4333802505fa43a44c98ecb028e11ec3458565148a3f8c0134025800a495c00187fd01a2172c00883eb0049009e6818d16804b000454593850252298a00fc00500061ff4494801f00022a2c37b8a44803f000400280030ffa413c5458a3301aa00763cb94de8033000409240158002217c71040118002001400187fd0b96495c04e8a091516520c2248a3306ca2cbc00b827527e2157c22d92270f2e0344494877f1806275a002c00900b200140a880111a56054c13a80150e46396c9138af10a4211148df846a802b001400480590022054c69581510296009407a919b0c4e572c02e8065001a13947b44011800a009400b801e800b00040048005003a0042002c001001201646958019000a0f3c1e9934d04da4a4c126929d00522a5c013801480534a4c0cd81970c62562c05b4027801201646958005269a4a4c12687f900e100160008009000a00763fc8d1a800b000400c800900b234ac5458005146600741be837106ca26ec4f88a09005200c4949894c803b000400480051516006402c801d07fe465c200851b24ba1e3455c8a55004e2af2002c019001201641fc92c70a362cbc55c80270009007600c800900b234ac00e8b3f00524a4c01880b702e6392436583bb08ae0eda018c0010012016400c8029167e2a2ca2380371376003453183b50bd60052014cb2f2b9a14848df401d946627c41eb8019001201646958797029228240148031165e1484baf800900b25734242896b017e0072018c00900b234ac3cf9293034e02da014c1731c921b2c1dd871c8033002402c8d2b0032146c29087190e260f541e9944f088a465c00680bf08ae00760008afb00121b043fc85cf0942295c532849b146900660048059003218c4316929304ea1c84029934c8033002402c8d2b003a15a46a09293157218cc94e8c85016e00643fc80ec803b09b41e9829d0e41004600480590a46165c5b4862f003a009c008966a804f0004545929d2da900462b4826d28ea0a741e8910505820042012c00900b200940138152804b187c004805904ea05143904015803a002402c801502a6187c59740158002002402c801d1a561e5c545802500c205dc0ba8653178239c49a68675002a00343ee8a33288e315c4dd402580120164012827515950096000800900b2007469586330f521e5c545811d2526001451980250a4218c4531866718ae26ec0149055016d00a60668018804b00040028a33001201643cb8a8b001a2cfc2a5401d80120164013800114c6165c291800900b21ea4545811d16d2199c00e80bf0336295401283cf20022d2425f401d96d20074345402782a2052c2cb852301ea3394af680650a22003200fc00900b2054c0a2853c800b002402c8005003e00c400a401fa5260ed431784450a36148c6959690802b)) (q (ReplayFast.packedGroup 6 0x134392811b1ad238fc0d0963b013612c41c2884d069e4cc4a238451109e12f402186e91ea63c1c3198573017d026e02681cf05ea35a471f963b023603ac04d884f0cce45ac1a783570fbe01c402a80592296019a04dc1cf0e4a01346b482f5023638fc0d0809b0eee1dd400686d9069a0d541ab803700860c8c4158633113602fe03880b180b64484033409b9c7e0bd435c84b7187a02c44158317069d01360268725039e0bd40d3809b109621243ba90a31ad2321442695a71c520d3c03586d902b20d5c12f80be81371c94227845f08c21dd45db8565196e35a4342815928b6075c024809b068e0d2c27441a7834e113c00f41e182c602c41a841d780d60bd437386df041a1ba46e580eb028650e40ee41a7839e01340f082130e4a0bd408d8d6902b2078c41f801f03ae069c5b580b1190a45ac5cc80430ab63c1c1dc41e383c2084c6b4884f0eea1b646dc8dd5096e00dc5b5801e83c3002c39282f503c21edcad38159244a0be40f286bf11aa4b420f0c2f5069a0e149a481e113ae26ec03483f314a9078617a834d06ae4d243f081dd80fe1c9c038404d839e1c9458b876b009a246c22c8011171a075a026c76b0e3a2c5c17a811b1262075c3db84bd03ba117c13d819b009a569a0eec76b0e3a2c5c17a85612676145494f92471cee16a402f8c8c83af007c0668f6516d5073e0e789e083ab03ec3ef41cf93da015c2fc81c101f62f8a0e5c11d245106ee4f481c100ae03ec0dd875513c1070602b81b913da32c44f040f18c6a047435586ad0382351c45c80f110c907066cd8571095d06f617594ba8377406c02b40fd85c2384c1fe80fc837304fc05b40bf8fbe02fa0dbc213107506c656995a4828f1c0c0a34011a44e004209bce3f026d04d63ba813482630874098412590a604920d7c6090cbd06b63048afe82af18240ab41a78c1219720d0c6091aed067e30485288337182429241978c1214aa001c62f000506463148002831b18ac001415382a6000a0c5c64f000506263298002830f195c00141858c3e000a0a5c14b000505460a880028307189c00141818c3a000a0bfc651000505ee28b800282eb1954001416d8a42000a0b5c5230005059e28d800282cb4a4c00141618b22000a0afc7c1101e0014763414d901e00146924079900601e2017c017005d05263e78182828f1e0c0f44145889e11a20a1c5ff00d10506227870c81830304675413d8182265a09bc413067904d6040832c820b034c0824133a596119a098cc8f0efd008e011897c825751dc0344013802603aa094c2fd1195049e1c08a20824b10342f1405380a62cf2090c703164d047e0938070821b0c0c086411984d6056208bd6770109044ea6180668223523c02c4109a9661282081c49300090116022808a81f703ec1b887bd145e32c451140fb93c227947e18aa313be0df44d18f9301da03ec3cb810313e635b427d96aa82073e4c0768cd70e92323c83d40fb996227b207ac63100050006000909881df000414840ed80022bea072c001150503860008a9081bf000409e40dd800221ea06ac00111ed03460009770819b0004b7c40cb80024392064c00118290306000945e817f00049ed40bd8002520205dc00126c902de0009464815b0004a7e40a980024eca052c0012815028e00093ca81430004969409f800225ba04ec001115d026e0008602811f00041d6408d80020eba045c00113a902260008910810b000451840838002217203fc00114fd01ce0008a0680e30004542406f80022162034c0011515019e0008a4280bb0004303405b8002298202cc00114a5015e00089ee80ab00044dc404f80021c2201fc00114ed00e621a82ad110900c60d4869c8053162c04f860e804b000497b8a070da228c200ec0eb010900260008009000629842c58a91000a0bfa005c45905fa00941aa800b1d22264c5dd82b71d6603e43db86bf096e02d2005c2fd08b200941aa800b03960adc1e18184801700a400e872507ae002c00288128053000400e829d0e8e150c61a82fd08b20f54012834f00160024075946906460c942e286bd02b200e444e8028803b0094018801d00730bf422c834f06aa1b6401f891a803b000401282fd08b200c48e083d5069e0d54004889d00520864040801c8063000417e845907ae00941a78357001600c41c1838f28ca3c240008b970af500c617e845907aa00941aa8039006222746dc868b262900c617e8459004a0d3c71480310d7500e622c82fd001201fc040802904321dd48679314803b0074947403186460962012c45905fa0024012825507990096012845905fa002401c82bb0061012e000954914fd010e25b86be8073061413c805f134d009600082fd08b200241318c870016009498a8623008600d4a05803880870004998885f03222e4a01cc2fd001211641318c8706ae038c5cb80010012000c5308a911ad500d60009096804b000417e800908b2098c6438357000a0664081838b070a12647c182dc8017000422c82fd0012000c545811d0016009401481cb13860d52012c45905fa00d41aa808f004a4c5414d82fd08b200d41a78025123600e41e6803f8922006201cc00b05fa002413c805f02ae02d43db403588b20bf400480a3004a00c614d9314804b002c22c82fd004a00c401a8c6d030900d600489a700be05a471d89928063) (q (ReplayFast.packedGroup 6 0x4b0420284d30d7e23cc79f8017012a1dd4373855f0ab2151a04ac095032e0f82079d1130236196c0868659104205645f781351d7213449ec819f12be0f4436b8157032a213a03ec08b00e2046c3928059020201f427780df01ab2d9c2a086bf11e607240d087b680fb1ca43958089010a18d437d857928ce3b843a781a30d45018602884a102361c940ee807100c201a40ad807d0d7e0c7405fc067105618cc890805a80fb1304268806d81d601640808c6a80c30144250811b03ba01c403480bf0f6d014603f882f00e202f403e402d841a4a62014d2bd104e05d496040238e063b32004cd2d02fd000603f80610012015401184a1005201b4000806b010a06ac3ce8089005a10ac21985011d2e03cc034872f035625d434e402d810a06ac3d2879d0f56022401685011d2e03cc034872f102a0fc40ff8878805b1e741d88b7b01aa39a403440018012015403080850002022c01184a1011214cc016850108560de40d5828721fe1c3c23a83dd00a100b6036802d005101b608a805705c601cc03087a500021e74011806d0a0200a406280690c72086a08ac061004600a43d280010f3a01b42808057010a03140a6806881e71c94296852f0a661cb403492c1105614140bf402980120154030800100461e943ce80590052015c03684a1010a23ac03485010f621c94079402980461284030872503ba020c01480688003077401180610e4a01a400080c50a020354172805703d638fc20992df02764cdc844400180d2008c00487b10e4a000402b82e5022a1402099c1870265045602b805900aa03ce62c86330145000600493d300b201a401184a100c202143d287b10f3a1c9434281eb000203cc886850081e72f4c46f8633162900c6aef80f88047046c004805500c2021439280e10046045402c4023810a0154070806b00460b840188e9700ae0b8c03987b7007305649628017038a077c04681e08063140406a82e51cd2015a011c11b03562ecc034400980c2021403f80890e4a008c02c80390282046c07080f300d2002c39786390a02002417982f1092a00d401840f385c203cc0a4c11b08b21edc0ac92c5021a07140e3882b06aa0f5420380ff0359050601c802300b2018410e80c501e71404172805708e612c2062c083222500e6011805900e603541718057005b3a5c10e402383ce008a014c92303ea1402011c061010a1e943d882e10f3a1eac392805b01c200e403480c500ae03cc250811b0c6a16942d085cd0ba200a405c84c10a6200b40719187028201cc06a82ed066a0cdc20180230ce213dc27c808b19b601c20a0c385009a0eca079c039018a015c030882f00d203cc07080850f4a155c28040f38106248a062c0e100b60184042807f011245b406280710e561ca443c40c581c20184042805b22da0ba4173807f01122184062872b00e1031617482e701c21e943ce8089018a046c03e80510a661312028c051118a1cda062c7b10f5618d40f9407d81c2332c250403981c2016c03080850f3a1eac03f80890e5e1cb48db8a9b10da224c01c83ed21ad00e6321879d236e042c01c807305de031465d4039a1aa140440787a50f5601fc00584a11ba61d8401c4061841e03cc030807d043904060f3805880fb035428082e500ae0e2c02c840d291a091425880b903ca0abc02d963b00fa05940bd817503d101f63ce86351975018610782e10e4a040403982e300ae3e5c1fb839714f6130c1578061043a3a4c415807d041203e2080c07f01c2040408d84a10f4a0852080c20f05c204040a084a100f60842080c0f300b218d4107963b01c2016c199810b0f4a1ec43d5800b094200a482482ad192205244c040f3841e1ec43d5807f01121c940a9810101e6598402b82e705d20384114882b00d21cbc31c82168453083c0a980f307fa0872079c2e10a020354172838b00ae426c06c8283266a134c079410182a6083c17081610452140406a82e50716015c84d80d9020108a60b0820f2cc2015c1718de700e5054e10782e10e4a08a40bf818b045a598402b815305c601ca116c50101aa4a041728056845308a428082e50466015a114c633041e1ec43d5807f0112598402b82e305ce0ba403980e1045224dc034872f042d08a607086330f621eac2cd420f841e01cc1718057045208b4119c413043908b610780d500e60b8c02b872517a60872114c055041e01cc1118058844b376402d422380b60384862420f841e08760ee8068843705846f341538886062c0c492c721d201941e6828d04d23ae40a9421783e601a43ce87ab0c7d083e392820e842b332c038420f841e14041728057070210344158633082601649e9957a841f0ff44138853094201ec10883fd105624dc170820e84231e943d58d7e841f06043db413382ea019207cd405178203e203ec07d01f204ca104c15702e907fe400843512e220d20fcc827104a05d45b341f7a21a02120fac08505ca015c3d2882721122094007817483e7125430641f19736016a0f4c1912b3a000a0d4d0371c0e58840c641a38352068c4ca41e78bda019a0f1c93f00cd075e04d93fc834f50e404dceab18e5013639281cf009a026c22781a71546075c517868513a630bc52041d78136117c3ba8c8f039e01340d38d691c7e00d47558572834f01c408d8d69017f38fc033805901c2240a04dc1cf05ea) (ReplayFast.packedGroup 6 0x40c2be80fb077e327c9c9892a82172094414829d0322063458f9726821305fc0b08423105e0474084857d106e199c0c6819317fe01742e0410982fe058405184451152122402e85c1044206943c3818d0ac2000a077c16d032103b606d86850e0635f426984d100ca01dc103825281cb059c39040c387ee05247648445001a054469440278e9201c403d8753004e00fa05fc439183d02ee0b5871a80774fd405f4017933e1402004c1a1021200ec05d8071006604ec076800900b2005c05180c302c220ac5b380e500fe059c38d800312720642072d0310a01030e0d08109017600ec0198017014614045f8813a802f02ec03880670af20684084863300b600d482e40098342042405d8071001200ec033803301ca3d6c00b818702ea008c03240bf84da51d422281850545010605f8500802f00240d0803b0066039407680170076068408480bb00e2393409d80ed08de03bc03d817a802f1674051882b16ce103c0b3935924a500260d08e4d021200ec05d806700e200cc076803f034614041fe800901d60444051880f0176015c0448017021604ec072821f0c6606ac3a986ed0af20a140d685ed033a162473d80c3054e229426280410a0d06b63a991ae83571d4c376870b000231f2004c0bb007e00cc076801b10560024077419d8bda1d4c37685890b4a1eb467e86790339068e05d803f204a04ea0d0c03b017600cc07681a3007e3a4c0d041a3806603b442980e50e062aa46ba41a1823602ec280880b007600cc07685510222161442981b90276015c17187d509de037c5b38b1f0a822be471280ee807700ec05d81950235067e3b582b5162d067673d86cf0d9a07f426e415f83be081c242403b9c9a042405d800500e204ec02b801701da06740cf86790cee057c01d896482bf02ec02b8069000a01c4044815f0c92191c0d0415f8176015c03480b7000a01c404488110e621ccc0af8866804f3b24913871b02da05ac0b38445001a4b1c013419f80e2019c2bc8069000a02240af869f0c8e067c0d0c89710cd067e0388005013300ec220809910650676034815f00d201c4085846f033a19e433b89690eb610fc6da419d800a01c4085846f029b00ec22088330eb225a20a4c76d0291044e38d816700c902ee08980e502760d7c0e789f301761c0c83d40bb829a044c09d835f039e03b42739079021e02ea089c11302760d7c0e789f309ce04744f28c510f2e41ca0a6c111029a139a00bc13b1266005c02b41978af201c20cac06902bb019c03880e1006a15e46fb40bf9dd6016a019c033017e057409d803306be073c83c415d822600cc39284e70dee31f205fc73909ce02ee05b8cb1022500ce019813b00ae0d7402a815d0e4a03940768357032a01bc05f81b3036a003482782d500d202dc002881301760f5c222849c817f0654019806f00d200140388e4d021204ec02b815d01da0d5c0cb849f033a10e428083fb209e02fc077419d81c220da0cbc725088a235c28041958e7200cc0ca8423021203bc400807b0525065601981090e7203bc076813b00ae0d7402a8b5f036a01ec20880711c9a11bc1ab849f103a05ee40090311066142c280403381da05e403480ed037200cc08d415d8e4a04ec076815d039e0d7c0bc813b039e0d7c03480ed037206720bccb5f0822037a0aec15d00e2042439280e501da0d5c0bc904f0e72001405b806900de0384726817b179200fa0bdc7031b9a18cc31c864302da01646168115000654bc753417982ba01c4726810901de332c070815d8e4a04ec1af84e702261bdc2bc81530e7241e43c44153816e32c20a7cdd913c905366c58112827704ec502414982da1c6a0a0c14b15c904ee08980730a1a276a08ac14b000504361848375008903ce03f80c780e202fe0708cca812f016c1bb89ae812b472438194a70d71023e66a8054811b0e14261406d841a3c9200bc35d00a9000603380510942005c000807f007e1a9408d8807014a016c07081791c16016a030c11b007e016cb3f806680730cac19781eb011d005e03080510942046c03f872503ba01c4034801700fa01b435f8039039207bc14c80be80731c9435f807d02361edc01c81a111e607bc02f8299035e20aa01cc7b70e4a1ae437486bf00fa022c19986c30a0605640df93f91c7220ac04681490071023604282cf00ae02740e987290e5602242808417173a057443c8883040208aa036c11b011a1ad403680d30f6e025405081d103420c6c2d892c511aa20aa04ac7b70b02130408d81592c7603ac634805880db130408d8eb900d9023603e811b0d762aa404680d303921344267809503dd0236429811b0f6e025c0e28cb5036e1b840ec808d1082440204bc1ef02b2018c04ac05f035e080a03ec7031c36323c10691c90d721dd425981d908be034c01b8354802f014425081dd00d201c40308057000201fc3928073002e1c0c70d80230d7211dc554885301da01f404a87250e06386c04b80570d722aa442980850a020f6421286bb03a6008c394872b011203cc2ce8e3909a6080c0ae887d11220c2c83180c681e7135461e814e812b12dc707407d8e061ae435d81d3004601f44158e39187a150409a806527b222aa03ec3d72582134c075830c802f0184045807300a212840ee806900e2015c03f811b0e4a019c03e8503010a22c428080f31056)))) (q (q (ReplayFast.packedGroup 6 0x34e08780e5023a1ce4069895f0e3a1d246c3410f81ca0474004810f01f6044604d94de821f0394003973d021d008e00d80070dd22c6c31d91c90242008c03687c709661d14946937881cb006c08e80e501f71ef408840e58cda006c4018cd71b8e39f2043c0e5136e001c04380fb06b6274c1bf976719fe294208cc13719710396043800701f609140f280e502ca35a2072c087000e039407d948d2bbe24dc12281ed03ca0e041ad82f5023a200c08c866d10661d348c7889513a10466003840d0e723e3492981fb0a7206ba07dc0e527a603ac08c80fa826f001c49b814b16be028c0c08de68233021c08c80e527a6001c023802d020503d638d957d2ba615a448e80f4823303949e980eb023203ee07d87de8233021c39c809501ca04569e98103963615ca04acc8f0eda0252072ccff010e040c10d810301ca05fc02e81928207040c07d8114820719b440180e5010e04745628832805b0e24381820b0059039604380070e72006c67f80d312be040c072817f0755040e39c801b19fe021c069895f0e3a1d246c440d38e72001c82b8eb909a6034c5b387b702323e32043c0871eee04dc0814031800e1034491803105ee12241e795df029653145af8133014504de67f8136827b2a8c0d24137810e3ddc08a4087826e010c04381eb1636056c035857315da3ae200dc739000e008c00d41378012045603581a482272a84640406182fe0182081d3d315bd04060b580f48063001c20682f717ca00c4618403b8076018600383fd02025ab403081648077001c0c3817515c20194136803a8203001c1fe882b2d5a04540b5816d0e2e34ac2229134806704f425c962b087200ca07dceaf0089021e003840d2439010e3fb8006805f00240d24029810e001e003802f01f60402003c007005e00a402140fb805e2a64014c02f005203ec56f40d79c4a01fa055c0b919ba019a021c05900b6046c0218066805300a40338029000e046c017805900b6010e0cb90a6805300a40178a988057515c0f58043015500a6014802b005200bc0758a4d094628da014c02901ae03c404d8b2c81e30bd41c1932281af00bc01482f501d628943ef835706f64c8c4e44029805e00a406b85270461020e3b58b170d0a1c741a48ba121f100ae58d8b2c805300a4003811b0056161401780eb01ae2b4c0418a2d13ee283451381551455020e014802b005e03ac04140d781ae00aa014c007023600ac2c28029005e03ac36180d715a6040c4788a2d145e27dc5068961144e345c07881bc820700ac01780eb0fbe378c1ed831306f6044c34240d788060bdc54f97668053001c08d8635000e00bc08d8029014d020e1ed8a01094627e2015c02f005500a6075888d13f5001e06e808302a2040c9ee80071b0e00a2003c0d701061ce44128b4d02ee001c0178163082d040e0a8813700e2021406b8083224e1c0c081415181ae020c3a4815082c70a6465741518e7220945a681770e3a1c6c1478b1f00c904de06b8083005e03ac003912701f65c8a06bc0dd01ae0142081c08b28ce019a06bc11d0206035a089cb5f0e86105445a843b1381040e081811d01ba06c40898dd902a1044e5698b0502c6286a088cea313d5040e041802f01d62a8c49181d480534af4014818716bd035e06e90611612258441940c586ca282a049cfb5007d01f6570811280c3052c9a6402f833a0444062802f0e72067c030402f833a019c038800100fe00bc01f86ed192d00be088819d010a035c062800100e2040c033857900fa056401781b30dd233c4045407d80ce15e43db813700fa1c0c04941038222067404280d70002031403880670af206fc3a28e3900ce15e43db81370e06040c049c0a90125040e0698d6d036d024e280800900e65df40498ff081af0674033807101ae00fc376810281af067404280d700e2019c2bc8001026e1c0c6ba8c2d1191035e889819d000201c40338579010a2d7c40e80d7037f05640d98136818b03140418c40818b06742508085018a1404215807f100207c20cfc76b0e3a2c5c0cf8ba10e0643e44af83491d72034c6e5419d822206740e780fb035906de02e859483671c0c33f40d797de13442ca80d70b8906760ce8a23033a04444ef80fb0aa906b65518b9e833b044407d80dd0106444c0d6842b033906b64ee8a1b0996283a04fc1cf06ae00241b6809f190d06ae41987490ad906a610386e48343052c0d085c50b7e035e06b805c806b00d407d81a5973e1f8c55789ec832705840c985c083471d246bf41a1800640dc0c6419d806603720c9c16103d206a42df41858cd219b453241638aae41844194151a3a2284a09dc4a1085620140f8413795d2022a088c413026e3a5c06d8b5f1cee20ac269836282170564644820502c504263da82051885008e6ba802309a638e4a0e410380e201fc000803f192e019a019c11d1b5205840bf810300662d9c1fe857d106e2e6c333819102ce042a019c11d022220dc2be81091b5205fc4158161006604ecb56873f029604540b584e08277047441b87970a6e20e473e8cb114f904466d4811d0ce6042c0bf8f8c82172c148878a5c821336a40bf81611056063408e88370afa052c5af4033884636a4081810902fe20bc08e8667106e1e5c2be80a308865984019842c820705fc0b0882f023a020c414882507ae042c33388370f56) (q (ReplayFast.packedGroup 6 0x162013c06f12c9001e05e809700a20004250807100ae0224021807d004e016400380ad00b603840798dd300ea01cc037809880eb110c17e80010086190c02b87491cb60a2c04782fd07164c1c63080e90e764cb2003c0010086009c02c8643012e1284038805708de016c070963b014601cc111800701a21a72013c0010942010c02d8dd3000202fc03880670942016c6ec807f01c201f4056874900ea01cc07c80a900ba33ec02186330c72058401380f50e7a23449a640f987f64b1c579904f09a63bf203ac44300ea379a05fc0010942010c02d8dd30002025c07084a100b6028c03980bf0a021c0c616806700e21d2403d815f1da24b1c054805d19f603d603d80430c6618e42e08595004e4eb482740a98002128405f850100e233ec03d80430c6618e4013904f036a0502051c04321be323a04bc001094201b60388043007e014e3a98dd300b50006000806d00a6070404b813c80db01b4004813c80db03bc02981c1089e04f4086820d00da4dac998853b0145014e02989ed018e01f46e389e080a704f4029809786ee01f404b89b718a226aa029c13d001203bc086820d06ae2a8c02880c7023a01f4a1c86e91ae615346478121239204147de87491d3a2e8425986d70d16014c231819080df01bc054800710cd00060148001005d03be551807d077903a622180e881cf081426f40e5977a47241c78e3d1dc5037e31d8d1f0f6e1e3c80440d78de61bc44e340118022016206ac725002d034e2c5867b01a5001600291ba81a300140a64099800a0262000c00102a5033e00081948017000400540198002006200ac00100290336002844c818f000406740c1800249fa05dc00516c902e60028e2a816f00040a140b3800a0302054c005090d02960008e62814700040664095800213d2049c00119bd021e000812a80fb000405b406f800a225a034c0050d0101860028bfa80a30004037404580022822021c00100d100ee0008a32803f000400f4033800226ea018c00114a900be0008a868053000452240238002298a00dc0010839005e0028810802700044eb40118002001486b8068800f0fd4002c0050003000400380b30179001e0038001002602a2003c0bd0003000467f800700021034008802300e602cc25080170e723e3400d803b026614040f68d7902b641dc05d401b8046016400080b3094200a403840178046000405984a1002201cc03f80170a0240c40384017804601fc02c80011246010c25080170272006c01980308037200431a8c36802f0bdc003840d171a03e42448be48003001c0008503000200bc00880730942014439c80450cda006c00b4051805e1284000801100e6001c237807f00e201ec665817b0cda05fa00dc0611006028c0034001805e000408d800709de006c06f817901a9010e00383fd01bd000601780590942000403880290085000601780008023008c028807f002202cc06384a080a3008c0088007048a07b4a4680b9081a3e3467f8633026603ac02c85852c761692008c0110027001c277802301be2d9c2a08d5f10a6113c4248569003602546428e2911e5004600880230003128403f80010036022c03880e700cd004601184a1003601c402d8043002202b400980928023008c25088030e72001c49b81a30021010e011801b0076011407580ac8037006c05480bd0086029200dc0070046016c00d84a1023613bc0bc80b3027e037c2c5807d010e2d9c1fe85390a8214046ba8af91016035c01f401b80460144011801b00b201c440780e5007e1c0c03380d11eb600ea072c02301c2006c02c81e300b5006e011801b00a1034e02a806b160502ce0118007081a037a051c3fd035500a67ad80668047028c0038023005e0494206921b10a6046c01481af00be05c473783570fc100a60038023005e214c01440a3800e008c01781252436046c1ca80a3035e001c011802f243610345e640a3800e02cc5a14095800e214c227814510925c440279126805f008c0e78007037200bc086842c810f001c4298e13089203f2017c023005e01f60038d5f10a6113c42480432496001c4298389089e357c42485691e1a3f347bf8c85031e014c1a7849f13161c8429c8b668087001c1c48d5f041a144a017c009004606b40e74023804600bc0758cb2805f33fc01189f30f7a32ca011c02319fe00bc01ec09b003900ce003839709861d0c0ba80a2805f021c0118043005b0a940694023823a00bc011802d007a00cc03e80eb023101f653e8ac5100204745828832806700ec0198aea807b008c54c803d013615ca01ec023005a03ac017803319624832019c0070e7200ec04a81f9006604cc0c388212dfe0b5c0ed94f5187a059407a4033800e1ce40fc809500763e345b3840f0822120c0b3807d24a655f4ae990a3021203ba016c0091136008e04380070066008c582803c804700bc02280e50046026c01687bd029e27aa016c11d1a79008e017804502fe021c00380e50326175c0198023005a266ca20402d824200b4091806c806700bc022803301cb05fc0b080a303422d7a022c17f000e006c7c68b6709a6059c353402f805e01140758a9901362eba022c80301ca01145628d8081cb00bc39c8045012a034e54c8102808b002444d802f800e021c022866d148200f42fc802e808b047406980fb01ca04440228aa31fc9) (ReplayFast.packedGroup 6 0xdf496a4023adc6001c02f8009016d007e0af81650159007601b81650426024a00dc077009201741e6814b18f1005e0268080801701140b28275269a30640c18373088900260038049002e00bc0048b1b0df200740094009802e008c004800b014a1f8c2f380288017005c0058031002e00bc004803b0172004c64a80288017005c3928087002e00bc0048007013e006c05f800b00520614460401980921dac9138dc08017002c22c80951f9a006200bc0170f72002400f8aad0221007e01a80070092007601380a8802f002400f8007014600ac06580dd002e007437c8bcf145e11c4528401d81460072015c0350056001c02480a88147001c55181d70146379a065c4590c46246c04a90a2800303c400040c9a30e0002063cb370001030e0618000818b03b4000403980720002046c08d0001030612e8000817f0c9c00040b385120002057c4fd000102b66c7800081534c8c00040a796ee0002051cc890001027e0e68000813b3814000409982b6000204bc68500010256426800081271914000409181920002047d6610001020696b800080f746b40004077a32e0002032d1a50001017e667800080bb34a400040579afa0002027c3810001013606d800080970cac000404985ee0002022c3f7000100f60f28000805b07ac000402b870a0002013c39b000100961cb80008037000404681cd03160c9a00bc09913950026000800705ee0fdc33896610079001e000808f06ae001c004823d004a0bd40f59457247e02540b9801b052a039c01587b6801300240478007005a01140248aad013a1ee408d804b004e013400b404b805a023c003804f008b00040478007005a070c556402d80020a940168031806200bc6c58028805b000400382a5011e011408f802d0ae61bdc4fc8365144500b60168007011e17ccb3b836513f1011600080f1006b2c6cb71402d800e52440474007800e023c01680a90f7201ac0d3402d8002001c024811b011e00d40228b6b01c600b201ac035000e00f201ac001000e012408d808f06ae03640579335006a02cc0978369139619a40be89d2806b00040ac80d916d608bc02f8057288e134c03d8539097e1b6c10c808109e100b60e58022800f023c003802d01d600d4048809724f24f4c56d40358092001c0168035000207ac3748b1b15621aec07b8b332122150c09a828300ca3e9416b8453118d00d600e802d8002001c0478147054a02b2003c0010092023c1ab82f516d600b48e18001009200b4047835705ea001c7bd8d9700ba00d2016c00100920bd4003802c8093023c049804b0092026c027c09f0ae50126000808f0126012c556823d06ae03646c181cd0532030400d816f266a01240ac804e80970004049808f0096009403b80f1022901de000808f0126012c012835703d6515c91f80951d72036c02380771786006a025c0010126023c05f80a3005a029c0f5870301ee012c09840a78126029c05fc001011e0d5c17a9323005902e615280008167271c1b489f88127024c059803c801b1cec006405f80020bd45bb805f2359024e05980b9013601ac04940b9800202cc047835701b24cd40ac80b91ad2011205dc0810eda157205cc0b31546075a059c001011e0d5c02880b30172051c38186851afa07ac5998091010642442a184b300ca0a0c09882d72312127205cc00101e202ce047802d016602b605687b916363c3a059c001005a01440478357163601ac91f8021050601742b980358002042c2698221006900b601680008163251c000404580260da402240ad808a0dac01940a980260dfc01940a78002023c01282a51559029601d83650089028e0628a34813f4ac42ee811706f6272204ec03b06f6004a04cc9c508e22722027c04f0259025e4d9836b14010246000870304b5023e24c8029240e00ba036c161006d005e03680168107000438192af04b501f6041800080f700042e285c10d6a1344568400d80020e0417a800d0292044a01bcd6900010036000838105ea0524550812709fa258c4bb8213001a059401b8199020101b6053863d0c31015e0008397232a2862027c5c509a2511a025c749016500d600093390d7e07ac027402781ae28f437e89ce804300041c082f500be102cb50923f1cdd00261848001800201b4361803500ae02140108009013a022c013809f00f61282013c0350002015c010809d01160024036808506de01542808d6d006a000409d8084804300d401084a1023600040428057246a010a010c001006a0214021882f0042012c036807b0dd2037c02c8071017a009a010c035105e00040428057008601b4361807d00e6032c010404b80fa000401a8085008620bc03d804b017a02b4047805900e2009e02b805b011202ec03480b9004d023e17e806d0002086c06f87b71e5a372c0ac848504ea42e43598129011e1c8203dc06d006a016c41780bd0e062ef43a4807b0a02039404b805927a6160c0484097806a20bc05e806d0e062ef43a4807b0a020bf410691c91c7a0d5407180e500b6086c0358b5880f7000401a81f6809700d4021800100f6012a048c2fd191e08348e48e3d09ae0242047c0a5033501b603681bb01de010c0008085246a046a036c0c701de01b201ac001006901d6021815d0235014e02984a0800f113c8ed4001800201c4003811b008618e4058406fa342))) (q (ReplayFast.packedGroup 4 0xa40038009001e003402280490016030c392873b209e1cf400d814b00f6111c222934d020e05b405884eb1fc60062007c029001a011400e8de7009e0194221935b177e306405a815701fe25da006c00700ea001c006807300821282006c007001212842808051001a02141ef800f01d60042007c007094200240368639001e1e545bd400d800e00a401380670042029c006802b1eb60162015c0a700c6413c000809d09a60324063802b154202440578539058d00ae01480630175007e04780d280070afc0144001805200043b5870300ae3b440988da70966030426a40018052001c004802b09421c0c04b802d1da6413c000801f010201340374001800e00a400080970106021403984a1229a00a40038009012e020c042850107be00ac0668029012e413c041805700021c0c05c816109a201340c48099007205a40c680031eae515438981a9016100ae0148725012d00a600380750012009c0038053007d009e00380708047431c03940198b460162009c007011100260218007800e002401186e9003200bc37c806b0026017c01380b315bd0066011809b0f720064004800700d6017c0008de2804f001c0168019012e015c2a180810012011c06240199636008a00bc0490f6e056401e80190e76005c827402380125b8c01980230076) (q (ReplayFast.packedGroup 3 0xa4003800d0002046c00b80eb00b218f400180d500f9000e0148001001a116400780148003001c250800b010a016c0088023000e0024008800301d6016400087250009000600380270012004c001801100b6128433d80bd00160214034801907de0fc4000852d10ce01e2000c007004e019c001800d1bce0004045808d003601542d586be803712dc26a4019800e0024008822700b1000e0068049000637040508092802300a4003800d003a01cc250800b010a001c030805a80170024003800d0092011402d800f00e6002c33d801101d6016431e90c500aa0094055804a8023001c005800f00e6016c00f800c8017) (ReplayFast.packedGroup 0 0x8007019d000608d80070942001c01382250002001c03f40018012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477597 : (runProg 6 (evenMask 217) (s2477597,get4 s2477597 0) p2477597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h64 h100 h107 h112 h113 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477597 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3116 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z4071,Z924,Z924⟩,Z1513,Z2265⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4160,Z1057,Z1057⟩,Z1616,Z2399⟩,⟨⟨Z512,Z3921,Z512,Z512⟩,(R u121 Z1258 121),(R Z1821 u164 164),(R u114 Z2675 114)⟩,⟨⟨(R u7 Z700 7),(R Z3995 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1402,Z2064,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3200,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z4089,Z952,Z952⟩,Z1533,Z2313⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1110,Z1637,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z560,Z3943,Z560,Z560⟩,Z1303,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4015,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1418,(R Z2138 u170 170),(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z162,Z3246,Z162,Z162⟩,⟨Z987,(R (R Z4109 u100 100) u120 120),Z987,Z987⟩,Z1553,(R u48 Z2340 48)⟩,⟨⟨Z437,Z3794,Z437,Z437⟩,(R u71 Z1156 71),Z1693,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z602 u5 5),(R Z3959 u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u155 155),(R u70 Z1949 70),Z2788⟩,⟨⟨(R u1 Z795 1),Z4033,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R Z2166 u122 122),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,(R Z4129 u107 107),Z1022,Z1022⟩,Z1579,(R Z2378 u112 112)⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,Z1216,Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3979,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,(R u71 Z1999 71),Z2820⟩,⟨⟨Z876,(R Z4051 u100 100),Z876,Z876⟩,Z1486,(R u48 Z2228 48),(R Z3076 u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3123 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4075,Z929,Z929⟩,Z1518,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1079 u150 150),(R Z4164 u120 120),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1620,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R Z526 u107 107),Z3929,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1269,Z1852,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,(R u57 Z2074 57),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z965,Z4093,Z965,Z965⟩,Z1537,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),(R u1 Z1644 1),(R u57 Z2503 57)⟩,⟨⟨Z569,Z3947,Z569,Z569⟩,(R Z1317 u122 122),(R Z1902 u69 69),Z2756⟩,⟨⟨(R u48 Z755 48),Z4019,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1422,(R Z2143 u170 170),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3259 u123 123) u125 125),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z995,(R Z4113 u107 107),Z995,Z995⟩,Z1564,(R u48 Z2345 48)⟩,⟨⟨Z448,Z3825,Z448,Z448⟩,Z1172,(R Z1716 u50 50),Z2610⟩,⟨⟨Z613,Z3967,Z613,Z613⟩,Z1360,Z1958,Z2806⟩,⟨⟨(R u65 Z826 65),Z4037,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2179,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3321,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4135,Z1035,Z1035⟩,Z1584,(R u48 Z2383 48)⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R u57 Z1226 57),Z1769,Z2647⟩,⟨⟨(R u70 Z667 70),Z3983,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u71 Z2004 71),Z2832⟩,⟨⟨(R u114 Z884 114),Z4057,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1491,Z2232,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3179 u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4079,Z937,Z937⟩,Z1523,(R Z2300 u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),Z1626,(R u48 Z2436 48)⟩,⟨⟨Z534,Z3933,Z534,Z534⟩,(R Z1293 u154 154),Z1879,Z2710⟩,⟨⟨(R u71 Z723 71),(R Z4007 u120 120),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u148 148),Z4099,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1541,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3613,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1142 71),(R Z1661 u161 161),(R u114 Z2579 114)⟩,⟨⟨Z576,Z3951,Z576,Z576⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2767⟩,⟨⟨Z768,Z4023,Z768,Z768⟩,Z1428,Z2148,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,(R Z4119 u120 120),Z999,Z999⟩,Z1569,Z2361⟩,⟨⟨Z454,Z3872,Z454,Z454⟩,Z1190,(R u114 Z1727 114),(R Z2618 u179 179)⟩,⟨⟨Z622,(R Z3971 u120 120),Z622,Z622⟩,(R Z1372 u123 123),(R u7 Z1971 7),Z2810⟩,⟨⟨(R Z840 u113 113),Z4043,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1478 u125 125),(R Z2193 u171 171),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4139,Z1043,Z1043⟩,Z1588,(R u48 Z2387 48)⟩,⟨⟨Z490,Z3913,Z490,Z490⟩,(R u57 Z1234 57),(R (R Z1797 u100 100) u107 107),Z2655⟩,⟨⟨(R u70 Z674 70),Z3987,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u48 Z2019 48),Z2846⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1497,(R u48 Z2236 48),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3183 u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z4085,Z947,Z947⟩,Z1529,Z2306⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1633,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z3937,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1297,Z1884,Z2742⟩,⟨⟨(R u71 Z730 71),Z4011,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,(R u121 Z2109 121),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3235 u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,(R (R Z4103 u100 100) u107 107),Z981,Z981⟩,Z1547,(R u48 Z2332 48)⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,(R u71 Z1150 71),(R u65 Z1679 65),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z580,(R Z3955 u100 100),Z580,Z580⟩,(R Z1344 u155 155),(R u70 Z1940 70),(R u114 Z2784 114)⟩,⟨⟨(R Z789 u112 112),Z4029,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1455,Z2156,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3311 u112 112) u120 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,(R Z4123 u107 107),Z1003,Z1003⟩,Z1573,Z2372⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,(R Z1212 u120 120),Z1747,Z2627⟩,⟨⟨(R Z631 u69 69),Z3975,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1376,(R u71 Z1991 71),Z2814⟩,⟨⟨(R Z868 u50 50),Z4047,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1482,(R u48 Z2224 48),Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2392 48)⟩,⟨⟨Z500,Z3917,Z500,Z500⟩,(R u121 Z1251 121),Z1803,Z2665⟩,⟨⟨Z682,(R Z3991 u100 100),Z682,Z682⟩,Z1392,(R u48 Z2028 48),(R Z2853 u120 120)⟩,⟨⟨Z911,(R Z4065 u100 100),Z911,Z911⟩,Z1509,(R u48 Z2240 48),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3117 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z4072,Z925,Z925⟩,Z1514,(R (R (R Z2270 u100 100) u107 107) u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1617,Z2401⟩,⟨⟨(R Z522 u107 107),Z3922,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1260 121),(R Z1823 u164 164),(R u114 Z2677 114)⟩,⟨⟨(R u7 Z703 7),(R Z3996 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1403,(R u57 Z2067 57),Z2860⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3204,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,(R Z4090 u100 100),Z954,Z954⟩,Z1534,Z2315⟩,⟨⟨(R Z391 u137 137),Z3470,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1116 7),Z1638,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z562,Z3944,Z562,Z562⟩,Z1306,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u48 Z749 48),Z4016,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1419,(R Z2139 u170 170),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z163,Z3247,Z163,Z163⟩,⟨Z990,(R Z4110 u100 100),Z990,Z990⟩,Z1561,(R u48 Z2341 48)⟩,⟨⟨Z440,Z3816,Z440,Z440⟩,Z1158,Z1695,Z2594⟩,⟨⟨Z609,(R Z3960 u107 107),Z609,Z609⟩,Z1349,(R u70 Z1950 70),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z806 1),Z4034,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,(R Z2167 u122 122),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),(R Z4130 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,(R Z2379 u112 112)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R u57 Z1220 57),Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3980,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,(R u71 Z2000 71),Z2821⟩,⟨⟨(R u114 Z878 114),Z4052,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1487,(R u48 Z2229 48),(R (R Z3077 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3124 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4076,Z931,Z931⟩,Z1519,Z2291⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1621,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,(R Z1290 u154 154),Z1860,Z2700⟩,⟨⟨(R u71 Z717 71),Z4004,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1407,(R u57 Z2076 57),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u148 148),Z4096,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1538,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3517,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1129 7),(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨Z571,Z3948,Z571,Z571⟩,(R Z1318 u122 122),(R Z1904 u69 69),Z2757⟩,⟨⟨(R u48 Z758 48),(R Z4020 u100 100),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1423,Z2144,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3260 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z4114,Z996,Z996⟩,Z1565,Z2346⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1174,(R Z1718 u50 50),Z2613⟩,⟨⟨Z616,Z3968,Z616,Z616⟩,Z1365,(R u7 Z1965 7),Z2807⟩,⟨⟨(R u65 Z830 65),(R Z4038 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,Z2188,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3323,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,(R Z4136 u120 120),Z1037,Z1037⟩,Z1585,(R u48 Z2384 48)⟩,⟨⟨Z480,Z3910,Z480,Z480⟩,(R u57 Z1229 57),Z1784,Z2652⟩,⟨⟨(R u70 Z668 70),Z3984,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,Z2005,Z2843⟩,⟨⟨(R u114 Z886 114),Z4058,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1492,Z2233,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3180 u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,(R Z4080 u107 107),Z939,Z939⟩,Z1525,(R Z2302 u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),Z1628,(R u48 Z2437 48)⟩,⟨⟨Z535,Z3934,Z535,Z535⟩,(R Z1294 u154 154),Z1880,Z2729⟩,⟨⟨(R u71 Z726 71),(R Z4008 u120 120),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,(R u121 Z2098 121),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3232 u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z4100,Z978,Z978⟩,Z1543,Z2329⟩,⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u65 Z1670 65),(R u114 Z2580 114)⟩,⟨⟨Z577,Z3952,Z577,Z577⟩,Z1322,(R u6 Z1925 6),Z2768⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,(R Z1450 u157 157),Z2150,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3294,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,Z1570,Z2362⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,Z1191,(R u114 Z1736 114),(R Z2619 u179 179)⟩,⟨⟨Z625,(R Z3972 u120 120),Z625,Z625⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2811⟩,⟨⟨Z845,(R Z4044 u120 120),Z845,Z845⟩,(R Z1479 u125 125),(R Z2194 u171 171),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4153,Z1045,Z1045⟩,(R (R Z1609 u64 64) u160 160),(R u48 Z2388 48)⟩,⟨⟨Z493,Z3914,Z493,Z493⟩,(R u57 Z1235 57),Z1800,Z2656⟩,⟨⟨(R u70 Z676 70),Z3988,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u48 Z2022 48),Z2847⟩,⟨⟨Z902,Z4062,Z902,Z902⟩,Z1499,Z2237,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3184 u64 64) u190 190),Z35,Z35⟩,⟨Z949,(R Z4086 u120 120),Z949,Z949⟩,Z1530,Z2307⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1634,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3938,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1298,Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4012,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,(R Z2112 u107 107),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3236 u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z4104 u100 100),Z983,Z983⟩,Z1549,(R u48 Z2333 48)⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,(R u71 Z1152 71),(R u65 Z1681 65),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z590,(R Z3956 u100 100),Z590,Z590⟩,(R Z1345 u155 155),(R u70 Z1941 70),(R u114 Z2785 114)⟩,⟨⟨(R Z790 u112 112),Z4030,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1456,Z2158,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3314 u112 112) u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,(R Z4126 u107 107),Z1004,Z1004⟩,Z1575,Z2374⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,(R Z1213 u120 120),Z1748,Z2630⟩,⟨⟨(R Z632 u69 69),Z3976,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,(R u71 Z1993 71),Z2815⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,Z1483,Z2225,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z4157,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1613 u64 64) u160 160),Z2394⟩,⟨⟨Z501,Z3918,Z501,Z501⟩,(R u121 Z1252 121),Z1804,Z2666⟩,⟨⟨Z686,(R Z3992 u100 100),Z686,Z686⟩,Z1393,Z2034,(R Z2854 u120 120)⟩,⟨⟨Z913,Z4066,Z913,Z913⟩,Z1510,(R u48 Z2241 48),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3118 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,(R Z4073 u120 120),Z926,Z926⟩,Z1516,(R (R (R Z2271 u100 100) u107 107) u112 112)⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R u6 Z1073 6),(R Z4162 u120 120),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1618,Z2422⟩,⟨⟨(R Z524 u107 107),Z3927,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u121 Z1261 121),(R Z1824 u164 164),Z2682⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1404,(R u57 Z2070 57),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z4091,Z957,Z957⟩,Z1535,Z2317⟩,⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1639,(R u57 Z2499 57)⟩,⟨⟨Z566,Z3945,Z566,Z566⟩,Z1307,(R Z1900 u69 69),Z2753⟩,⟨⟨Z751,Z4017,Z751,Z751⟩,Z1420,(R Z2140 u170 170),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z164,Z3257,Z164,Z164⟩,⟨Z992,(R Z4111 u100 100),Z992,Z992⟩,Z1562,(R u48 Z2342 48)⟩,⟨⟨Z442,Z3817,Z442,Z442⟩,Z1163,Z1698,Z2604⟩,⟨⟨Z610,Z3961,Z610,Z610⟩,Z1350,(R u70 Z1951 70),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R Z2168 u122 122),(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3319,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,(R Z4131 u107 107),Z1032,Z1032⟩,Z1582,(R Z2381 u112 112)⟩,⟨⟨Z475,Z3907,Z475,Z475⟩,(R u57 Z1223 57),Z1760,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3981,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u71 Z2002 71),Z2824⟩,⟨⟨(R u114 Z880 114),(R Z4053 u107 107),(R u114 Z880 114),(R u114 Z880 114)⟩,Z1488,(R u48 Z2230 48),(R (R Z3078 u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3129,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4077,Z933,Z933⟩,Z1520,(R Z2297 u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1622,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z528,(R Z3931 u120 120),Z528,Z528⟩,(R Z1291 u154 154),Z1866,Z2703⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1408,(R u57 Z2078 57),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u148 148),Z4097,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1539,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3949,Z574,Z574⟩,(R Z1319 u122 122),Z1905,Z2761⟩,⟨⟨Z760,Z4021,Z760,Z760⟩,Z1426,Z2145,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3262 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z997,Z4117,Z997,Z997⟩,Z1566,Z2348⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,Z1178,Z1724,(R Z2615 u179 179)⟩,⟨⟨Z618,Z3969,Z618,Z618⟩,(R Z1370 u123 123),(R u7 Z1967 7),Z2808⟩,⟨⟨(R u65 Z832 65),Z4039,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1476 u125 125),(R Z2191 u171 171),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3327,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4137,Z1039,Z1039⟩,Z1586,(R u48 Z2385 48)⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R u57 Z1231 57),(R (R Z1794 u100 100) u107 107),Z2653⟩,⟨⟨(R u70 Z670 70),Z3985,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,Z2011,Z2844⟩,⟨⟨(R u114 Z889 114),(R Z4059 u120 120),(R u114 Z889 114),(R u114 Z889 114)⟩,Z1494,(R u48 Z2234 48),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3181 u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z4081,Z942,Z942⟩,Z1526,Z2303⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),Z1629,(R u48 Z2439 48)⟩,⟨⟨(R Z550 u140 140),Z3935,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1295 u154 154),Z1881,Z2730⟩,⟨⟨(R u71 Z727 71),Z4009,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,(R u121 Z2100 121),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3233 u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z4101,Z979,Z979⟩,Z1544,(R u48 Z2330 48)⟩,⟨⟨(R u65 Z412 65),Z3635,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1146 71),(R u65 Z1673 65),(R u114 Z2583 114)⟩,⟨⟨Z578,Z3953,Z578,Z578⟩,Z1325,(R Z1926 u166 166),(R Z2778 u50 50)⟩,⟨⟨Z777,Z4027,Z777,Z777⟩,(R Z1451 u157 157),Z2152,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3297,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,Z1571,Z2363⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,Z1194,(R Z1741 u100 100),(R Z2620 u179 179)⟩,⟨⟨(R Z627 u69 69),Z3973,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1374 u123 123),(R u7 Z1977 7),Z2812⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,(R Z1480 u125 125),(R Z2195 u171 171),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,(R Z4154 u120 120),Z1048,Z1048⟩,(R (R Z1610 u64 64) u160 160),(R u48 Z2389 48)⟩,⟨⟨Z495,(R Z3915 u100 100),Z495,Z495⟩,(R u121 Z1246 121),Z1801,Z2657⟩,⟨⟨(R u70 Z677 70),Z3989,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,Z2023,Z2849⟩,⟨⟨Z905,Z4063,Z905,Z905⟩,Z1500,Z2238,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3198,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z4087,Z950,Z950⟩,Z1531,Z2309⟩,⟨⟨(R u1 Z377 1),Z3443,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1103 70),Z1635,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z555,Z3940,Z555,Z555⟩,Z1300,Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z735,Z4013,Z735,Z735⟩,Z1416,Z2117,(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z141,(R Z3237 u191 191),Z141,Z141⟩,⟨Z984,(R Z4107 u100 100),Z984,Z984⟩,Z1550,Z2335⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,(R u71 Z1153 71),(R u65 Z1684 65),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,(R Z1346 u155 155),(R u70 Z1944 70),(R u114 Z2786 114)⟩,⟨⟨(R Z791 u112 112),Z4031,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1457,Z2161,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3315 u112 112) u120 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,(R Z4127 u107 107),Z1013,Z1013⟩,Z1576,(R Z2376 u112 112)⟩,⟨⟨Z468,Z3903,Z468,Z468⟩,(R Z1214 u120 120),Z1749,Z2639⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,Z1378,(R u71 Z1994 71),Z2817⟩,⟨⟨Z873,Z4049,Z873,Z873⟩,Z1484,Z2226,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),(R Z4158 u120 120),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1614,Z2396⟩,⟨⟨Z503,(R Z3919 u107 107),Z503,Z503⟩,(R u121 Z1255 121),Z1805,Z2667⟩,⟨⟨(R u7 Z691 7),Z3993,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,(R (R (R Z2062 u100 100) u112 112) u120 120),(R Z2855 u120 120)⟩,⟨⟨Z916,(R Z4067 u107 107),Z916,Z916⟩,Z1511,(R u48 Z2242 48),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3122 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4074,Z928,Z928⟩,Z1517,(R (R (R Z2274 u100 100) u107 107) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4163 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1619,Z2424⟩,⟨⟨(R Z525 u107 107),Z3928,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1263,(R Z1825 u164 164),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z706 7),Z3998,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,(R u57 Z2072 57),Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,(R Z4092 u107 107),Z958,Z958⟩,Z1536,Z2320⟩,⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1640,(R u57 Z2502 57)⟩,⟨⟨Z568,Z3946,Z568,Z568⟩,Z1312,(R Z1901 u69 69),Z2755⟩,⟨⟨(R u48 Z752 48),Z4018,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1421,(R Z2141 u170 170),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3258 u123 123) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z993,(R Z4112 u100 100),Z993,Z993⟩,Z1563,(R u48 Z2343 48)⟩,⟨⟨Z443,Z3823,Z443,Z443⟩,Z1170,Z1704,Z2606⟩,⟨⟨Z612,Z3962,Z612,Z612⟩,Z1353,Z1952,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z824 65),(R Z4036 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R Z2169 u122 122),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3320,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4134,Z1034,Z1034⟩,Z1583,Z2382⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R u57 Z1225 57),Z1763,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3982,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u71 Z2003 71),Z2830⟩,⟨⟨Z882,Z4054,Z882,Z882⟩,Z1490,Z2231,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4078 u100 100),Z935,Z935⟩,Z1522,(R Z2299 u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1623,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z532,(R Z3932 u120 120),Z532,Z532⟩,(R Z1292 u154 154),Z1869,Z2707⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u57 Z2080 57),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u148 148),(R Z4098 u120 120),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1540,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R u1 Z1656 1),(R Z2511 u50 50)⟩,⟨⟨Z575,Z3950,Z575,Z575⟩,(R Z1320 u122 122),(R u6 Z1921 6),Z2762⟩,⟨⟨Z766,(R Z4022 u107 107),Z766,Z766⟩,Z1427,Z2147,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3263 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4118,Z998,Z998⟩,Z1567,Z2360⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,Z1181,(R u114 Z1725 114),(R Z2616 u179 179)⟩,⟨⟨Z619,Z3970,Z619,Z619⟩,(R Z1371 u123 123),(R u7 Z1968 7),Z2809⟩,⟨⟨(R u65 Z835 65),Z4042,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),(R Z2192 u171 171),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4138,Z1041,Z1041⟩,Z1587,(R u48 Z2386 48)⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R u57 Z1232 57),(R (R Z1796 u100 100) u107 107),Z2654⟩,⟨⟨(R u70 Z673 70),Z3986,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u48 Z2016 48),Z2845⟩,⟨⟨Z892,Z4060,Z892,Z892⟩,Z1496,(R u48 Z2235 48),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3182 u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z4084,Z945,Z945⟩,Z1528,Z2304⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,(R u70 Z1099 70),Z1631,(R u48 Z2442 48)⟩,⟨⟨(R Z551 u140 140),Z3936,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1296,Z1883,Z2736⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,(R u121 Z2107 121),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3234 u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z4102 u100 100),Z980,Z980⟩,Z1545,(R u48 Z2331 48)⟩,⟨⟨Z417,Z3641,Z417,Z417⟩,(R u71 Z1148 71),(R u65 Z1675 65),(R u114 Z2586 114)⟩,⟨⟨Z579,Z3954,Z579,Z579⟩,Z1336,(R u70 Z1938 70),(R Z2779 u50 50)⟩,⟨⟨(R Z787 u112 112),(R Z4028 u120 120),(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1453 u157 157),Z2154,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3303,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4122,Z1002,Z1002⟩,Z1572,Z2365⟩,⟨⟨Z460,Z3900,Z460,Z460⟩,Z1200,Z1746,Z2626⟩,⟨⟨(R Z628 u69 69),Z3974,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1978 7),Z2813⟩,⟨⟨Z856,Z4046,Z856,Z856⟩,Z1481,Z2223,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3359,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1611 u64 64) u160 160),(R u48 Z2390 48)⟩,⟨⟨Z496,(R Z3916 u100 100),Z496,Z496⟩,(R u121 Z1249 121),Z1802,Z2664⟩,⟨⟨(R u70 Z679 70),Z3990,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u48 Z2025 48),Z2850⟩,⟨⟨Z907,Z4064,Z907,Z907⟩,Z1508,Z2239,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3199,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z4088,Z951,Z951⟩,Z1532,Z2311⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,Z1636,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z557,Z3942,Z557,Z557⟩,Z1301,Z1890,(R Z2750 u125 125)⟩,⟨⟨Z739,Z4014,Z739,Z739⟩,Z1417,Z2135,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z161,Z3245,Z161,Z161⟩,⟨Z986,(R Z4108 u100 100),Z986,Z986⟩,Z1552,Z2339⟩,⟨⟨Z433,Z3773,Z433,Z433⟩,(R u71 Z1155 71),(R Z1687 u113 113),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R Z1347 u155 155),(R u70 Z1947 70),Z2787⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1459,(R Z2164 u122 122),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3316 u112 112) u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,(R (R Z4128 u107 107) u120 120),Z1019,Z1019⟩,Z1578,(R Z2377 u112 112)⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,(R Z1215 u120 120),Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u71 Z1997 71),Z2819⟩,⟨⟨(R u114 Z875 114),Z4050,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1485,Z2227,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4159,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1615,Z2398⟩,⟨⟨Z506,(R Z3920 u107 107),Z506,Z506⟩,(R u121 Z1257 121),(R Z1820 u164 164),(R Z2673 u50 50)⟩,⟨⟨(R u7 Z695 7),Z3994,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R (R (R Z2063 u100 100) u112 112) u120 120),(R Z2856 u120 120)⟩,⟨⟨Z921,Z4068,Z921,Z921⟩,Z1512,Z2243,(R u57 Z3112 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477597 ok2477597)
