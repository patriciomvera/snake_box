import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419314385) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 1245208) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 1157563659344150720) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (lf 963883583378350274) (lf 9445746397716005126304)) (node (node (lf 6241361941) (lf 3162411) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 14832738507) (lf 66528037642313)) (node (node (lf 29139809902627) (lf 3277149) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 52232641470535) (lf 132507057873125))) (node (node (node (lf 13423149193) (lf 2072805) (lf 13423149193) (lf 13423149193)) (node (lf 58827831894059) (lf 117659019165736) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 6510338127)) (node (node (lf 48929945346069) (lf 3293449) (lf 48929945346069) (lf 48929945346069)) (node (lf 11216124835161333678124) (lf 138551887888456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 119311039013063) (lf 13134568226422340206660)) (node (node (lf 6375612447) (lf 3424567) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 6375989319) (lf 132506789388489)) (node (node (lf 125905692598437) (lf 3539301) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 53332287348809) (lf 9298226494919463764140))) (node (node (node (lf 1812111379) (lf 141303956185305) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 126455917625396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 1008928926440472734)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3408193) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 53331750412365) (lf 59930565173323)) (node (node (lf 10847144912193109418018) (lf 3441009) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9298010295745849426076) (lf 136903762043033) (lf 132507192090799))) (node (node (node (lf 99516071190675) (lf 25636487262) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 136351656640566) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3359011) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058197) (lf 136354743648356) (lf 12685058197) (lf 12685058197)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 864779649745649816) (lf 3457357) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638710399019) (lf 132505178579145) (lf 129758144315562)) (node (node (lf 1384489) (lf 3473789) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 12765570287405265141786) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 125354526933016) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 7181475939)) (node (node (lf 12684861595) (lf 3178801) (lf 12684861595) (lf 12684861595)) (lf 31339772813337) (lf 15906513101) (lf 108807751456828358694338600)) (node (node (lf 55528357437477) (lf 3408225) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 12617996333166656798742) (lf 130307900350669))) (node (node (node (lf 147339658756124) (lf 2039929) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736881380318609451) (lf 128654135607336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 84628054252200188107210760) (lf 3260685) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 1867876) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 13134568226422339960868)) (node (node (lf 4228112407) (lf 3178809) (lf 4228112407) (lf 4228112407)) (lf 66524816023577) (lf 14027448523) (lf 128108474212521)) (node (node (lf 1026919682362613922) (lf 3457383) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665309) (lf 48934106505241) (lf 7584211051))) (node (node (node (lf 5570224147) (lf 2072701) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 1459221259681833026) (lf 53332690051153)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 131956025983066) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 13208364209916567142438)) (node (node (lf 53330676293663) (lf 3178821) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 62127843418185) (lf 58830516477995)) (node (node (lf 100617059377319) (lf 3391859) (lf 100617059377319) (lf 100617059377319)) (lf 4362592315) (lf 136903761928345) (lf 131407411994799))) (node (node (node (lf 98966516727957) (lf 210014103650366) (lf 98966516727957) (lf 98966516727957)) (node (lf 15906349229) (lf 1523770) (lf 15906349229) (lf 15906349229)) (lf 12027736546106405347394) (lf 123710025113761)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 136354877866086) (lf 34638441930791) (lf 34638441930791)) (lf 1679437) (lf 66528037642343)) (node (node (lf 2617548835) (lf 3244369) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051482) (lf 1080978823360118984) (lf 68727060930667)) (node (node (lf 57728186064937) (lf 3383707) (lf 57728186064937) (lf 57728186064937)) (lf 105015911309471) (lf 122610245001371) (lf 141303419363565)))) (node (node (node (node (lf 1122313) (lf 9445818463007429755056) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 136349643374616) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744801) (lf 139103322218653)) (node (node (lf 819742003801809042) (lf 3350935) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040583343) (lf 1638472) (lf 16040583343) (lf 16040583343)) (lf 48933703852101) (lf 6913024067)) (node (node (lf 14832378013) (lf 3375413) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 8707854109071898132676) (lf 128108608659625)) (node (node (lf 10773348923201055662114) (lf 3514795) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311925) (lf 119311441649815) (lf 139104396091621))) (node (node (node (lf 13691617436) (lf 66527433523256) (lf 13691617436) (lf 13691617436)) (node (lf 129204227498147) (lf 100067638165556) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 123710025195735)) (node (node (lf 88520954929289) (lf 3211535) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 2031736) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3440955) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 13893198023) (lf 136904835670185)) (node (node (lf 30239321546787) (lf 3391851) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 66526963769369) (lf 7449960551))) (node (node (node (lf 10403111059) (lf 208915598639164) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 1490998) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 53332555800609)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 10625756950164884652056) (lf 3342661) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184553) (lf 12396716465226540220488) (lf 13355938164155175485482)) (node (node (lf 127005338427555) (lf 3252619) (lf 127005338427555) (lf 127005338427555)) (lf 4228341815) (lf 1794139) (lf 1080995317645164718))) (node (node (node (lf 47832447000599) (lf 141304224686273) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 141302345474257)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 138554169589866) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436448837) (lf 66527500754985)) (node (node (lf 6644097059) (lf 3408215) (lf 6644097059) (lf 6644097059)) (lf 105015911211163) (lf 5839151171) (lf 68726792478797)) (node (node (lf 89464347826474012186542088) (lf 3506559) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 864796144030826654) (lf 999920078253801626) (lf 132507192074449)))) (node (node (node (node (lf 145140367032329) (lf 203416228479026) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 963870386419851410) (lf 3547567) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485877828) (lf 106993846205060452603936802)) (node (node (lf 8117414157133615939732) (lf 3506485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 6376005711) (lf 136904835915977)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 118761685827734) (lf 139104396091565))) (node (node (node (lf 1695903) (lf 17249018041) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 1474612) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 101715094446217) (lf 3326223) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 125358687682646) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 12819095707) (lf 3277119) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 16040714439) (lf 9150634525732254580904)) (node (node (lf 56628540137507) (lf 3285391) (lf 56628540137507) (lf 56628540137507)) (lf 7084401006900703232156) (lf 136904298930391) (lf 7449927727))) (node (node (node (lf 29139004465171) (lf 16980484317) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 125356540198966) (lf 11611234469) (lf 11611234469)) (lf 125358017388738) (lf 12986944728738600452128)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 138553498501216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 3342663) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 123709085573321) (lf 130857723322570)) (node (node (lf 1035923583082487970) (lf 3375485) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4228309023) (lf 52232909905995) (lf 62129856946257))) (node (node (node (lf 10256777031044749778962) (lf 141303956119745) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 2214830101) (lf 3408169) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 7315628109) (lf 62129454227497)) (node (node (lf 11476967587) (lf 3178841) (lf 11476967587) (lf 11476967587)) (lf 103366643761306) (lf 12470404365078690807826) (lf 68727060930605)) (node (node (lf 92919941079177) (lf 100065759117336) (lf 92919941079177) (lf 92919941079177)) (lf 35738356228145) (lf 68725987057755) (lf 132507057856721))))) (node (node (node (node (node (lf 548883) (lf 141303419314353) (lf 548883) (lf 548883)) (node (lf 101716168335497) (lf 117657945423896) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421873) (lf 12839366271999406604316)) (node (node (lf 100615985504407) (lf 1157563658807279808) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278210) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 3195179) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 15906480331) (lf 66528037642281)) (node (node (lf 29140078338083) (lf 3318163) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 52232641470487) (lf 139104396091627))) (node (node (node (lf 368669) (lf 2072757) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 123156577386536) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 6510338079)) (node (node (lf 48930482233365) (lf 3178765) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124835161333661736) (lf 1753174) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 114912455614601) (lf 13134568226422340206628)) (node (node (lf 2080595991) (lf 3473719) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 7449731143) (lf 132506789388457)) (node (node (lf 125906229469349) (lf 3359079) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 66526963769431) (lf 9298240007367613317292))) (node (node (node (lf 3422724115) (lf 141303956185273) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 128654940913716) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530236715075) (lf 1004422578034032798)) (node (node (lf 7969822186296669536392) (lf 3162391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 50033081294923) (lf 13208364209916567371846)) (node (node (lf 8191210140627843104918) (lf 3440961) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 53331750412361) (lf 59930565173291)) (node (node (lf 96218610196643) (lf 3457393) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808193998979228) (lf 136904298930377) (lf 132507192058063))) (node (node (node (lf 99516339658901) (lf 25636487230) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906250925) (lf 138550679928886) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 123710025212065)) (node (node (lf 102815008776339) (lf 3391779) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148056213) (lf 138553766936676) (lf 12148056213) (lf 12148056213)) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 1008894837821505688) (lf 3490127) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638576115755) (lf 132506252353741) (lf 130857655943338)) (node (node (lf 26940786663461) (lf 3506557) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372719) (lf 122610379350219) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 126454038577176) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 14832345243) (lf 3211569) (lf 14832345243) (lf 14832345243)) (lf 66524279136309) (lf 14832738501) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 12617996332616565440534) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 8121024600) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 131952670539816) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 6376054863)) (node (node (lf 88520954929301) (lf 3293453) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 1884262) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 15906709733)) (node (node (lf 6375596055) (lf 3277113) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 14027448519) (lf 136905372803273)) (node (node (lf 1026919682631049378) (lf 3539303) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100906021037) (lf 66526426882073) (lf 7584211047))) (node (node (node (lf 5570256915) (lf 68726792364093) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 53332690051105)) (node (node (lf 50029725442067) (lf 3375385) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3195205) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 62128917192781) (lf 13355938164705535475786)) (node (node (lf 127005338443943) (lf 3424627) (lf 127005338443943) (lf 127005338443943)) (lf 4362592311) (lf 1008925627905540248) (lf 1080995317913796814))) (node (node (node (lf 1237015) (lf 210014103650366) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027736550504451858498) (lf 141302345490593)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 138553901154406) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 62129454243913)) (node (node (lf 2885984291) (lf 3227987) (lf 2885984291) (lf 2885984291)) (lf 11584825526706189451290) (lf 1080987069898670284) (lf 68726792478821)) (node (node (lf 89462576903014139050622984) (lf 3408255) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864796144299327662) (lf 122060556427466) (lf 132507192107217)))) (node (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 963857191877664914) (lf 3416479) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 6913024035)) (node (node (lf 12684861589) (lf 3391797) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 1695823) (lf 136905372803303)) (node (node (lf 95119098552483) (lf 3195235) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 122609976533143) (lf 132507057823949))) (node (node (node (lf 385055) (lf 66527433523256) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 102266661453876) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 3244303) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 2064508) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035209) (lf 15906676933)) (node (node (lf 12819112095) (lf 3522875) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 14966972619) (lf 9150666052579048063176)) (node (node (lf 56627600613411) (lf 3457387) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 66526426767385) (lf 7449960527))) (node (node (node (lf 84672462880915) (lf 1711436585126035516) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 117659958689846) (lf 7315234853) (lf 7315234853)) (lf 112163609419970) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3162395) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 128657893703776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 106113677910169) (lf 3162439) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 127005875298467) (lf 3449251) (lf 127005875298467) (lf 127005875298467)) (lf 4228341807) (lf 52233044189267) (lf 1076488969238724782))) (node (node (node (lf 47832446984211) (lf 141304224555201) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 123709890896033)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579116744491030) (lf 136355548954736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 6644129827) (lf 3424599) (lf 6644129827) (lf 6644129827)) (lf 104466222637226) (lf 5839151123) (lf 68726792478765)) (node (node (lf 89464347826477860678565896) (lf 3539327) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 860289795624386718) (lf 120960977551514) (lf 132507192074417)))) (node (node (node (node (lf 110512261243017) (lf 2072825) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 128656283091016) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 1302559) (lf 3522869) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 7449747535) (lf 136904835915945)) (node (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (lf 95507501207548606221221916) (lf 999917878962077846) (lf 9298240007368016167116))) (node (node (node (lf 1695919) (lf 16712016089) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3178773) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080961229026328744) (lf 126458199326806) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560262138234951729288) (lf 61029942616163)) (node (node (lf 14966579355) (lf 3309887) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 16040845519) (lf 9150666052579047833768)) (node (node (lf 56628540203047) (lf 3309935) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697964) (lf 123709622509721) (lf 110620845065368920025317422))) (node (node (node (lf 29139004497941) (lf 16980484285) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 125358017413317) (lf 12986944728738332016672)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 126459138850916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 123705863938201) (lf 3424585) (lf 123705863938201) (lf 123705863938201)) (lf 9150418326558640242840) (lf 132505178595529) (lf 130857723322538)) (node (node (lf 1035927981128999074) (lf 3391869) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 96111964126363120197550110) (lf 12765570287955625001034) (lf 62129856913489))) (node (node (node (lf 10256777044239291965458) (lf 141303419248833) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 4093911069) (lf 3424553) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 100344827939109294114947140) (lf 66527500738633)) (node (node (lf 11476983971) (lf 3227993) (lf 11476983971) (lf 11476983971)) (lf 104466155389082) (lf 1761367) (lf 68726792429645)) (node (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568176) (lf 68725718605901) (lf 132507057856689))))) (node (node (node (node (node (lf 548899) (lf 132506789224625) (lf 548899) (lf 548899)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (lf 1035945575865450695) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 14027432133) (lf 62129453998121)) (node (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 12617996333166656897094) (lf 132507057873101))) (node (node (node (lf 630813) (lf 1876149) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 6376087639)) (node (node (lf 48929945329673) (lf 3195149) (lf 48929945329673) (lf 48929945329673)) (node (lf 97318524526761) (lf 1785946) (lf 97318524526761) (lf 97318524526761)) (lf 119310502125705) (lf 13134550210374361710628)) (node (node (lf 4228112411) (lf 3506487) (lf 4228112411) (lf 4228112411)) (lf 35737953443865) (lf 7449862223) (lf 136904835899593)) (node (node (lf 810742502202319010) (lf 3408231) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472891) (lf 53332287348761) (lf 1957999))) (node (node (node (lf 5570207763) (lf 141303956054201) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 58829040083011) (lf 13208364209916567371814)) (node (node (lf 1318945) (lf 3522881) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 62128917192783) (lf 61030076801099)) (node (node (lf 100616656707747) (lf 3482023) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 123709622395033) (lf 132507192058031))) (node (node (node (lf 85772108734610) (lf 25636356158) (lf 85772108734610) (lf 85772108734610)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 141302345490649)) (node (node (lf 120407194820755) (lf 3522851) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 1008911880453079196) (lf 3178833) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638576115739) (lf 132506252353737) (lf 1941613)) (node (node (lf 31338833174565) (lf 3539325) (lf 31338833174565) (lf 31338833174565)) (lf 106115691372703) (lf 122610379350171) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 106115691323553) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 6778806307)) (node (node (lf 10805813397) (lf 3244337) (lf 10805813397) (lf 10805813397)) (lf 35737953558569) (lf 15906480325) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 3473761) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 122610110881991) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 8121024568) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 6376054815)) (node (node (lf 84122774184073) (lf 3326221) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 1917034) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 6375858207) (lf 3359035) (lf 6375858207) (lf 6375858207)) (lf 94298575369917379513745432) (lf 14966989007) (lf 136905372803241)) (node (node (lf 1026919682631073957) (lf 3178857) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021021) (lf 66526963769417) (lf 7584211023))) (node (node (node (lf 10134659219) (lf 208915598770268) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 105565330604086) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 53332690018385)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834789) (lf 138553095848026) (lf 33538661834789) (lf 33538661834789)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 53330676293657) (lf 3227973) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280857) (lf 62128917192777) (lf 13355938164705535475754)) (node (node (lf 127005875314855) (lf 3473779) (lf 127005875314855) (lf 127005875314855)) (lf 4362592303) (lf 1117012018962432152) (lf 1080995317913796782))) (node (node (node (lf 30238650343447) (lf 141304224751809) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 123709890961617)) (node (node (lf 981871590655615122) (lf 3162407) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947558) (lf 131957099724906) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755211) (lf 62129454243881)) (node (node (lf 6644080675) (lf 3277139) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 1080987069898670280) (lf 59930565189709)) (node (node (lf 89464347826477860678582308) (lf 3441023) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 864796144299327646) (lf 999920078253801626) (lf 132507192107185)))) (node (node (node (node (lf 145138219417609) (lf 811059) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 963870386017198226) (lf 3449251) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 48933166948361) (lf 7181459523)) (node (node (lf 14832345237) (lf 3424565) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 5436465227) (lf 132506789404873)) (node (node (lf 99517145063587) (lf 3309923) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 122060287959238) (lf 132507057823917))) (node (node (node (lf 148439304618014) (lf 17249018089) (lf 148439304618014) (lf 148439304618014)) (node (lf 102816082649251) (lf 105565196386356) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 123710025195679)) (node (node (lf 101715094462601) (lf 3260687) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 119861129461846) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3178813) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 16040714443) (lf 9150666052579048063144)) (node (node (lf 56628003282983) (lf 3309933) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 12691792317210438467608) (lf 7449960495))) (node (node (node (lf 1220629) (lf 17249050845) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 119858981978166) (lf 7315365933) (lf 7315365933)) (lf 1026932878649893058) (lf 12986944728738600517712)) (node (node (lf 10404368998033204142098) (lf 3195163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 131956428636256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (lf 4228341791) (lf 52233044189211) (lf 1974385))) (node (node (node (lf 47832447049751) (lf 141303956250849) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 131953878499386) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 141302345474209)) (node (node (lf 1946378261) (lf 3326247) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 66528037642341)) (node (node (lf 87650737709102135901454371) (lf 3473751) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 104466222637210) (lf 6107586627) (lf 68727060930661)) (node (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 122060489179290) (lf 141303419363537)))) (node (node (node (node (lf 11275534473) (lf 2040037) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034107016) (lf 109962437656616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3178761) (lf 18143619768341) (lf 18143619768341)) (node (lf 11215908654132681343016) (lf 131954818023496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 119310502125765) (lf 59930430972003)) (node (node (lf 2214846491) (lf 3359031) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 5302214727) (lf 128108608430249)) (node (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 122060220711062) (lf 9298240007368016167084))) (node (node (node (lf 13825851550) (lf 16712016057) (lf 13825851550) (lf 13825851550)) (node (lf 837765199746654370) (lf 123157382692916) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3195157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080969475564880044) (lf 128657222615126) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262142083443769480) (lf 61029942616103)) (node (node (lf 12819095703) (lf 3350935) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 8781650092566125297862) (lf 9150666052578913616040)) (node (node (lf 10846928735012546469922) (lf 3375473) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9298023808194401697948) (lf 136903762043081) (lf 132507192090855))) (node (node (node (lf 1243008891927830546) (lf 1153060608667254972) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 12986944727638820388896)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405299277976) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 1035927981531660455) (lf 3416479) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691405495) (lf 12765570287955625000986) (lf 62129856913457))) (node (node (node (lf 87421443301523) (lf 1157563659344281824) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 1572928) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 6241394717) (lf 3457321) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 14027432139) (lf 66527500738601)) (node (node (lf 93469629776035) (lf 3359067) (lf 93469629776035) (lf 93469629776035)) (lf 1548349) (lf 52232775721031) (lf 68726792429613)) (node (node (lf 101716705222823) (lf 105563317338136) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568160) (lf 68725718605853) (lf 141303419347153))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818464107210014928) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389105) (lf 139103322218715)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442498) (lf 6913040483)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 14832771277) (lf 66527500509225)) (node (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 12617996333166656897046) (lf 132507057873069))) (node (node (node (lf 630829) (lf 138555109966004) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 126455112319016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 6376087631)) (node (node (lf 84628054252200188107210772) (lf 3244301) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783085) (lf 1835104) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3522871) (lf 6375596059) (lf 6375596059)) (lf 66524816023593) (lf 100949364644900102929465414) (lf 136904835899561)) (node (node (lf 1026915284316102818) (lf 3424615) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 103916399665325) (lf 66526426882121) (lf 62129856929895))) (node (node (node (lf 1812127763) (lf 1153058409375531192) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 1459208065542299714) (lf 53332690051161)) (node (node (lf 7969822190145161560200) (lf 3227927) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 53331750395977) (lf 61030076801067)) (node (node (lf 127004935774371) (lf 3359091) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244535) (lf 136904298930329) (lf 131407411994831))) (node (node (node (lf 98966516703378) (lf 210014103650366) (lf 98966516703378) (lf 98966516703378)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 12027664488512367419458) (lf 141302345490641)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 1008911880453079192) (lf 3211601) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11584834534455804051498) (lf 1008921229322191048) (lf 62129722712165)) (node (node (lf 31339370061861) (lf 3359103) (lf 31339370061861) (lf 31339370061861)) (lf 105015911309487) (lf 121510733373595) (lf 13577312604388730732592)))) (node (node (node (node (lf 13020446866) (lf 9445818464106941382832) (lf 13020446866) (lf 13020446866)) (node (lf 101716705222793) (lf 131951596797976) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 3260675) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 138551351017536) (lf 16040452263) (lf 16040452263)) (lf 57729796874311) (lf 7181492323)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 15906611405) (lf 128108608659657)) (node (node (lf 10773132750418941878306) (lf 3490145) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738221977629) (lf 122610110881943) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 8120893496) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 119307280507029) (lf 3162383) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 1966192) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 15638241445)) (node (node (lf 10805829787) (lf 3391803) (lf 10805829787) (lf 10805829787)) (lf 94300641436780481776779288) (lf 16040730831) (lf 132506789159081)) (node (node (lf 1368103) (lf 3359083) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 53332287234073) (lf 7584210991))) (node (node (node (lf 10403094675) (lf 208915598770236) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 109963377180726) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 53332555800657)) (node (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 125359358771296) (lf 33538930286629) (lf 33538930286629)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 10625612834976808796184) (lf 3293509) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288604825) (lf 12396644407632502292552) (lf 13355929156955920744490)) (node (node (lf 100617059360931) (lf 3506547) (lf 100617059360931) (lf 100617059360931)) (lf 4362592287) (lf 1117015867454455960) (lf 1080995317913600174))) (node (node (node (lf 47830836387863) (lf 141304224686305) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 981886983952629915) (lf 3211559) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835947542) (lf 136355146301546) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497035) (lf 66527500755017)) (node (node (lf 3422871587) (lf 3359063) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 6107619411) (lf 59930565189677)) (node (node (lf 89464347790445215167578120) (lf 3473791) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 864796144299262110) (lf 122060556427418) (lf 141303419363561)))) (node (node (node (node (lf 145140366901257) (lf 679987) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 1826911)) (node (node (lf 963870386419859607) (lf 3482023) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 57730333745161) (lf 7181459491)) (node (node (lf 14832607389) (lf 3473717) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 5436465223) (lf 132506789404841)) (node (node (lf 125905424130211) (lf 3342691) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 122060287959190) (lf 139104396091597))) (node (node (node (lf 1433759) (lf 17249018073) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 109963242962996) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 123710025162959)) (node (node (lf 88520954912905) (lf 3293455) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 123159664394326) (lf 132504104607913) (lf 132504104607913)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 14966972615) (lf 8855486620552901755048)) (node (node (lf 56628540153895) (lf 3342701) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472861) (lf 123709622509769) (lf 7449927759))) (node (node (node (lf 29138736029715) (lf 17249050813) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 123157516910646) (lf 11879686315) (lf 11879686315)) (lf 125357748953282) (lf 12986944728738600517664)) (node (node (lf 87421711769747) (lf 3244315) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 136354475212896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (lf 7084382990303170461848) (lf 132505178595533) (lf 131407411765419)) (node (node (lf 819750800968704162) (lf 3219847) (lf 819750800968704162) (lf 819750800968704162)) (lf 4228309039) (lf 51133398278171) (lf 62129856946281))) (node (node (node (lf 10256632915856673923090) (lf 141303956250817) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 123709622460577)) (node (node (lf 6241361947) (lf 3375401) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 138555109113976) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 11208532131) (lf 3490135) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 6107586579) (lf 68727060930637)) (node (node (lf 101716168335525) (lf 98966247473176) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 1810525) (lf 141303419347177)))) (node (node (node (node (lf 13423018121) (lf 2039989) (lf 13423018121) (lf 13423018121)) (node (lf 1400875) (lf 1376296) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 6510338135)) (node (node (lf 13745439023113) (lf 3227913) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124826914795126824) (lf 136352864600136) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3408183) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 7449731147) (lf 136905372803301)) (node (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 1777753) (lf 8855504637150434525356))) (node (node (node (lf 1543675923) (lf 16711884985) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 125356405981236) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 1008928926708908190)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080969475564880040) (lf 131955757547606) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8560262142083443753096) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3375425) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 1712209) (lf 1925227)) (node (node (lf 10847144907794660253730) (lf 3408241) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401632412) (lf 119311441666201) (lf 132507192090831))) (node (node (node (lf 86321931657363) (lf 7449862207) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 123710025212113)) (node (node (lf 120407060603027) (lf 3277089) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058213) (lf 131956697071716) (lf 12685058213) (lf 12685058213)) (lf 129206509461699) (lf 1908841)) (node (node (lf 123708011454617) (lf 3195211) (lf 123708011454617) (lf 123708011454617)) (lf 1531963) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 1035927981531652258) (lf 3441021) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691405487) (lf 12765570287955624935450) (lf 13577312605488510992464))) (node (node (node (lf 100615582834835) (lf 1157563659344281792) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 4093878293) (lf 3522857) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 13758980293) (lf 57731139051561)) (node (node (lf 1351717) (lf 3391835) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 52232775720983) (lf 110016382146554406048989228)) (node (node (lf 97318121824393) (lf 109961363914776) (lf 97318121824393) (lf 97318121824393)) (lf 11806208974138999439392) (lf 68725987057741) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a65b989d899cf2794672cb9305a5338e3ef8ce193ce337e4f489bc99bb1f443ac4cdb981a214266cc84d19af30344304cd58cae2144669cbad131133463d38ccf8d1e1b0a652c45d1949221e2d88886999b062c5b84895934e2254665c9ed10c133260db86c4998f153432a4cc58796301c661c2ed198327b465fc9d3124132f64f68cbb93a6269a65cc0870676031265bc087018932d64bb8991124932ce0348052996325c44ee89c8995f0df44284cad83160b6a655c0710b0d32a614d87e0994f1e944054ca58f4a1b0a651c7a910c1328630f8654993f1b8c4184c9d83a61b7264dc1d30db5326627385ea992f139c2fa4c9593e625161fe889991322512649c4e70be52e262308b8899231ea4647c61f10c1323658c8c7699170b04644c3cb05d9321e0f187e096332c644ce4c858a9a1f9a641c6e31055320636f882a98ff1bf44154c7d888a1a8263dc07118f30f1c1774c778ed6213a63ac2ed18e72dfc4904c718f4a1b52637c6890ece1bd43504c6d8296016c053488993ae2222635c54d0f521f7a59ecb3d006931a603882f098cf0b041774c178f62305a44dc89b1346318a632c05b05a9318e3d886c498c30dfc1fe4c5f863a0b0c1bf82d29147228c0144c5d878a218a58fcb1f1149221e194882e910b221c4424c5b8b3e20aa62cc4610b092c6e1c8885093771a8458d899c8f7700d43dd88b7130626ea433c3c910cd25764ea895c877b10ec27f845887770ef401583ba97cf158c5f34c57867231560e6821a971f0edc5c74c538f8a074436b4c5186720be2627c15d0c2219fa60ec47f1839313628780310c221e82625c50b08a5311e23e8c470daa16743e287c31893023c01e4c47801a11f4622c6d50db61f140eb4c438a16116261fcc3f1886287437c8a9698871c1437b8a2498831f144074c3f95be2a7437f8a2a987b30ec54c86ff144d30ee37286e7143930e6098813d084d2d0e3068b42986f11e421f4c358a6a14a44074c33869e057c0624c318b8a1a0a617c4750da930b631b867a96c71f145b14c2b90220a144034c29832a309e0e18218984b11cc2cc4c23838a0bf2610c637183f11cc2cd4c1d8f861b5260dc4770b3130661e88bd8982f0f2c4314c1593321eac609c89b13ce21aa608c865181f2134606cb8713b1302e4b788f69813187c603c3cb10c930165c085849807274c4b9496f93d225ba600cb73133124e601a83db116a26e449c4bd188c21b0a5cec323105d146628c8bd0930b0d145ce48b9930a224601a889111712ffe1c3836897fb2fb44304bfb878a2f625fcc2c105ad2fde074837a97eb1e4c0184bf38de220b247fc89911fd2fc63db886091f7274c47d4bef90ca2fb65c3899897d72f944284be98f2e20425f3c79310212f263cb8bc897cb2c6448a4be38f561a1c3614be18d0e1b1a5efc6870f561b843624bdd87ba0bea5edc1cd0dad2f6630f886497af11dc36a4bd5851a00f25e9c91312812f4628d8860926b24d41ce491393ba244a5e7c5b70b2d2f363188596979727744cd4bc98f3200c25e3cb3311ed2f164c888d096ff2dfc4314bc38f621b2a5e0c91d13d224fa5dfc6bd1059234e4ea88d28a4b21942928862977b00d406a88b111ab275c46a4bbb874a0dd25dcc7ad10c12ede15b8428976b0d0417d48fd8702214244bc89711f92ece40c891113d2271a5d8c63b09c217d25d7c61710c12eb64ee89da9127224c4ed88509757073417e4ba9966624425d3c7ab13361b1444989a4974b186c4324ba38c2e165a5d0c33105f52e7e31e859c973b0adc2154b9b8f4a1b5a5ccc7a510c52e5e1a082fc972b138c2fa4b939132246a5c8c351056e086a5c7c3b500612e364cf891697171a3c5c4c7b10d852e1e4f489e6970b17e442848f193a223c25c1c367125b226c4964b8192e62dfe4e989ec96fb11dc36d495793a2255a5bdc68f10312de622e86da96ef226c4f3886296eb0b0c1c382d296e727a44d14b718d0e1a8a5b7c7770ef200a25b6c2c113ce27b444d8895122224fc49082d507fa02741774b6b8a722d5a5b4c23b0ec52d9e34487670e992d960e3871b0db52d8e3e1803c96c31ef43b14b5f8d121dac3a54b5d8d121dac594874b16b727644d7c9e9135d2d6629a8b57852200f25aac0e101d2039c5aa800f045e08d401884d300792d5607080e709ae1374018822b00792d4e344875096a3140c2f9407584560dda039c07500e62d325a7c923135327144d44b4d837206ec590cb21000d2d2e06c8374969303a42f7499f912e267a5a3c07105dd2d1629d85ea9687182c0184b418eb61d8c134850300612cfe0bf817c967b22c459dc0291117222c4524b398f4e1b12442c885000d2cde2718760966b001c014888513aa228a599c9e912392cc637a86a2965f22bc4ea89648f1f1e3c3c68030965b0f444314b2b8eea2ca61c8884e964f11dc2ca4b2588da2c8e26e843e964300d444489d711612c7e4458b1d916200d258dc84d163322544ef4b1788761d6258ac45d0d8d2c4e043859896231ba44164b0f839a1b6a586c6f510592c2e374882a961329043748a44960f0c745264b05949a0c9c50b4b0395561ba45574b0196022adc2d68a929603168c2d38a9495ff0c2c1888a3495fb2bf45708ae90dc22bca57ecafd15b61ba456f4afd8dc61bd45734afb95622be655185a3154d) (ReplayFast.packedGroup 6 0x1dd46974da580d62a8c24481e10e6216f4423881f10ee21b443c8a39155e2acc55387ab0eea34bc500830912a6218c43083d907ae185c31080350b2a22bc22e89d517c633a444e89a30c96191c00c89e9119602a24a9c7ab0d0e27b44f78da313a627144a4899d134e270c4ea86a117c61f7c4a9842f0a2e119a697c7ab0d0e021400d80811a5e218430b859508ba11cc2378be3007a003c0e1899a9a5f1eac34389ed13de274c4e2899d134e270c3508be30fbe110422e8d2e9b471eac34389ed13de274c4e2899d134e270c3508be30fbe13c421784469b4315940ae8d7c9b3f04bc08281629b2f11440184d8d82ae039c0a14d7f8036057c2e280c49ad72ac4551859f15f616ac500801b1865359e34387ab15622a8c2cf8afb0b4e16ac4398a9114022acc00d877513362f8c22e857d10c227b44f789d3138a26744e186a10fbe1104697c53f096d266e4d289a313ba27a44cd89bd0d461f840bf82950425163e19c82f9039a2aac6bf8ab11b2e163c36f8d2f103a211c55486e50dc22a4455785c30b920adc6c64d2f8b1e0ce417c81cd155635fc6cd8ab08b1f365c2c78aa306722f746bf8ab105f2359c0e68aab038a06bc0358d2f1ad620746cf8aaf0e5a0adc42384230166207c08783a102c606ac2e1801f0439367e6b5833917ba01ac17c81af039a2aac6bf8ab11ace163c5518d2f1b2e2aa46b689a513ba276c6cf88470166206c0498ab300a21dd41ba837d109d367e554833905f20804211837d074a2acc6cec775109d365e19c8bdd1afe2ac417c81cd155604c46b58d9b08520adc6cb4d9b90ee365e5578d7b8dc221026b5c58f15460ce45ee8d7f15620be46b381cd155606bc0358d2f0852109414a82b706fa2abc1d287ab1566207455487751af134be19c887710f235ac5578aa713da1eac30f89d312e6269c2c388130d89163e19c8bdd05f207246bf8ab1039a2aac0e281af011e023401e800f1a5e2a442c786e510832074554458f86722f7404382f9035e07345558d7f156207240e2808f007a02340078d2f003e11e46bd85b90b1e2a9c4208837103a207c55486871b2e1b144d389d313da218430d8aa509ba17ac21f8d998a16116a6cbc7a50f561ec45578aad056e202410e87870355363e6b687df19bf337c4d14841908208046c6c4290846043c0b14d7b8b2a185c6c6884710ee20746bd4d8d8e4e1cb46bdcaa9155e1eac44a8d6c9a5f11e439885bd1b1a211c2ca887710da20742998aaf156610fc55487ab0dc21dd42208d2e9acf0ce417c81cd155607140e481af0b3e363c5518d951402359c54885a1154e21e40af8847040210a26b3c3391b1e2a8c6ca8a010b3e1cc46bd8847155221dc3438d6b155e27b43d586e11acd36562cf85a50b522a9c54888791b271cc44234d8f8b3e0ce4043808f011a280401e800f08f2165431b852d154e16bc54887311b1a211c25a887710da20742208aaf15662aa43d587750dc234ba6bfc33905f207140e48bdd105235fc2cf8d8f15462bec2d385ab1522280403f801b1a86057c00780c7007a11b42ac84bd040210846c8c39f0746019a6c7c59f010e023c0468a01007a003c2d88479154e18dc2ca4d8d8d0e1a3c5548aad089a362e26f843e9b1314ec6c3c13f007936162b78aa49b072e745004d8190f615944074d7f86720be40e68aab038a07245ee882b0dbe2c0c37186ef15522a444128a39173a280403f801b1a86003c01e846d089a156c25c4d7d8f3a20426bdc33900fe006c6a1800f007a11b422684ba9af31f846bbc84f175a26fa6bac37b06e604245a04d7386060c2c51c839f08412fd601a8d3711391e763ca8bf48f371e6c017879c9ae30c741858a7d07ba29426b7c6a30d521a2c2234d6d8d0e1eac3624d6b90ee21e45578aa7191e2f643d583c5155635a60e682f89acf274c4d386c49acb07346284ca98df232a26b1c2c907a20da26b0cb2d10c6357e1e48a4c9abb074c18043ed88ea1b6a1f5c3ed006e0faa6adc6ef105535664ef898b0c02214407d86569aaf0f646aac62d10c9354e6718b2c9aa32dfc4d34d4f890214ac29c880a9a9b0fa45b54d4b8c1e1844018461d8c3a196c28b8584877300b401783b89a9305041f74d478a9a1e9c37587690fbd3516371882c9a870f9404182fa9a8329cc1c08a889a7f14242b34d3d861a0b241e382ec9393272440c4d3b85860b045254d2f9a5e1b1269ac18b1a6a333269cc6870d122b9269bc9d5115d34d65c682d29a6710ec2734d318d8634be60086a09963206465885849a5b0b0c1694d2b8ed62132683c7df1a0e26fa694c9d31339349e4bb899113e2218268ccd1913dd34961e58d1d85822c6c1828d1c99d31dd45f18ce91099348e24d89df1a43274c4ad4d1f8d1e1ec46644d1d93be346e65f82ee9a3326a43614c978016014464b4d1787a20bba68ac00b08fa02442ce4d13869e1082683c9dd1a0d34460488d0f80a20dd2686c45d0b29342e2308d098b0a1b0c4bac9a912e9331e2d08cc69a0f276c4264d05938a270a678ccf10b09340e1e488629a031d9c67e4cff8e42204267ec6890d4501ce177807305d922ce459803499f71e944064cf987a20b244328cc105dd263e4c8898e99ef1da44264cf5801603a464b4b5b96b61d32679c38710a133c64b7898699df05ec11f4ced8dbe20b2675c39119b5)) (q (ReplayFast.packedGroup 6 0x13c448784471306253a00cc01906a237765588db1860620b25a5c7a50f622ab43c0875b0466202c11c85610ab600c45a5803c91170a74014888b121536b64e8894c9b2b1e943d58d9197ae2aaa468c27104de0bb23aec23906e500662c78a510032209451c8dad14020c243ae881d11a135fe1be837292971eac647492593ae252a329cdcd0849025600d8d911afd0066554858f14a21d746d68a01124a006455885ab062e20c200cc2b7155e163c528875d012a122439888471036170c5598aa70eea0adc55782950032194c3d287ab0dae2aaa492c58f14a21d746d68a01012a108c1cf8a39061202a4468cab10b5620c2054c58f14a22804211839f14720c241608429028a0e841be80710e62365442389870b8600446cf80a906f6234448e8991042a24946ee4dad812a1d742bd8de9156236b46d84deb8ece2ab26d6c0951bd2006c3ae8dad1b2317140af80c71b2210926f4c7310b92211a6f1c7311bc5377e62d8ab09acf013c0838066923b05e40d548cb803602f204ac0950eba15ec48e88cb15512e6e0bd8372923b247404a858f14a21d742bd8d671736377a6e0cdc1001d37664158ab097370adc557841f052a12240f0886d10f22acc5538dd90eea2aac5fa8a0100322e6c329cc8f19c21f8200cc0710b4a0adc557829503c206bc40f8a3905820c24178891f124600644ee89c513b6270c42686530fcd2fd600d85c901892ea62fc884c930f0b0410e821b02fe06bc1698ba905e124766f480950eba15ec465c81d1bbd0066038861f123a249c4f48947130e232c4f9865b0152323c6ab854500321ebc5fa4de9812a1d742bd8de91bd60df41cf83a514722acc6f68dde9bdf01c45004ded8b1e29441608aa910ee378c5578a010eea01c4184884f13be274c48a892105a60bc40bf81af042937ae04a875d0af6377c6f488791bc6370a6f4c0950eba15ec3988ddf956236c66b5882a812b163c5288db1012936ee606884e812b025420d875d0af6163c6878dbb013102565548d670eba15ec04a875d1bbe2abc43d8dac9bbf2ac42c7875d0af637a43ea887d1bbe006c2e2815f018e10846c8c04d1b2137a61d28de78842343c0988098812b2aa4035858f14a221dc4368aaf15661dd46f18a01012a025c0048131103e108451c837d07420b04184884f0356277c10a8de593a606bc49082f09bc7006c10e821b103e378a6cacd95103e280400d821d0436378e0bb81ab04ca09641b94dd98f560fd4436887915662a9c3ba8c8f13da27ac4f78da313a627744e2894d133a269c4ed89c313a22dc46b6884f0fc224340dd82510539359e3ae871d0e621cbc5558aaf1bb20804558857b1ace20aa6f0c775156537663988ab10eba36b46ec8ddf940216ac4154dd98e622ac42c78a5102be36be6b9882c9b5b2ac42bd8c5b95f620aa3aec58f14a236c4551875d155611dc6d68953156236bc62d4dbd884610a41d1813502c536be5518dad12a62ac43ae8aab0e3a163c52884771b7a0aac6ec8dae9b7b11dc38e84230852375c1cf83a3074204c40488163001216dc0d58595042a18dc0e5803c9b5b2a8c3ae8aab08ee36b46ed8ab118b7316c2cc4dad9b5a106c1558aa30eba2aac38e84770b1e37646de4ddd835e0bc26ecc5bf0036021425e803d0a5a16526d6caa30eba2aac23b858f14a2375c5008dd91b5a376e2de85989bb32a8c3ae8aab1bae28042c78a511b5a362638e84770b7a1b6c36a8595039636226ebc71d08ee16fc00d821b097a072c2cc8595010a14b401e475d8b1e29446d8875c9bab20845594d978e5216fc00d81591b2e12fa6e9c8251b51374622886b69b1f16fc00d80c3018a015420f82d702fe08723aec58f14a22a8c6c78a010eba254c6d6cdad1561373e1be83a507460e8455980310ac2213c3b288109b9b367c1ba49538e6216f4423475d9b1e2aa43ae858f14a2254c6d78ab09b971ec44304b2f8aa22cbc01a4dc984760dca6e3c53b0079370e1ba8d9f084136ce237859892a72a8c24485bd10ee21b45578ab30f561dd42cb8953175d363e554875d154612242df801b018a054c6e18db31566364c6c78ab09b8716fc00d80c50b1e1ae420f841d1b861cbc10d821d02ee077c14383729b8716fc00d80c3018a043420e8dc3156235fc2c78a51155e21f4586830b1b8b208c51c4dc3903e019c6e0c04f06e91d762c78a511b621d726dfc17f05a536f668780911b7704dc1ba4db1904a28e440e8da7156136961be841b1b611d762c78a5115523694558875d1b5d36e63d587750fc2213c14a8db786fa108a3aec75d1552163c5288da515622a8c2448085003636cc5598d8f9b1e2abc15b872f0846087410d839f074236d60bb81aa9b67006c2df83a50846109415582b102b200f401884730aa612dc2258c430a1a21726c7c58f14a21dd46c78b0d154e0c2c0af8a39073e10923aec58f14a22aa46d28ab10eba36ba6d8c2d302fe0852688c131083a34426d7ca011b5b0c5c4164d2f954a0dcc1ba8b550bd5226e30b85948ebb2aa42c786870d722a8c2df801b010234bc55782b70e5e087410d817f035e05dc00781df08de0a1c14784bb097a11041de87fd0d4a1d744cc889b1559363e3d5895310c62184586882b05d219346c74d2f9552163c5288da5156234bc5598dab904636a651c8da7861620b2697caa30b7e) (q (ReplayFast.packedGroup 6 0x15c0534da98f0a1e1c0184b6f84660dca58fc7ad0f5e2dbc7018b1f1c0d107e0088ab10b1e29446d48e0f154e0044558841f00322a441cf842502be28042d9882a9c1f004455880191c1b35dc5484d379a6e00d25b7ce031c162dba6d7c25d047d333e2308cce883f0044558841f155e0064548887b1b5d382e3008e0987322142703c84f109a0e641cb85ff0051381613e827b05d9380e1ec8e018c46219220fc01115620064548841f1bff0d3c1a28a01147216cc5ce4b6f963e2dba686c05b07320b5220fc01115620064548841f1a1937f63548aa89b73040416a441f80222ac400c8a91083e36e26e9cd2300790ba64e089bd13a627a44d389e7105a218c18582e9147235b44128aa8883f0044558858f14a2107c3ba8dd3155133c62f58aa4883f107c3ea8011109221f46e08ab10b1e2944678829505561f844e089bd13a627a44d389e7105a20ac431886106160c5c174859f0c2e28e45008825155235b45558df78b2a165c23f8de5810a00f26e0c7a50f562aac36a86d708fe11f40e581c7007a003c31c815701c6022c0a1441f80222ac400c8a91083e36e655988731b5f2a9c6bbc5ad105534be4108aa89a4732141ba48ab8052260c455441f80222ac400c8a91083e3436551889d8b4e20aa2aac84f0fc2093414e441f802221243ea887d113a2ac42c78a511a1a0a5415582b1083e0844691871115521dd43f089bf137a27744f489db13ce2c34415884d10c20c2c18b859f0bee185c51c8a011866031c33e8063010a00c42aa803c9a47004455887d50b1e294400c8dd30e65343e08a867c9a1b004442487d510fa2ac42c78cf194a219e420e8dae913b163c3d287ab0f522aac5568711113a19e415582010dba11fc23e803d1aea0dd411d8c8581c6003a44ec39f104d19e6210866b0cf2057c68885968cdf1da442742d18b9e165a00ac5f91549004600c835105a2005440d8ab3113a004455782b7084610a41be83a3074200c415b898d15460d4440e8847155219bc4f589dd13b6213c63b8765155a20443e087bf0cee00f40a985ca8cdf26343d28861191e185c3128aa7154a19bc33b85eb0a0620424d1c677102126364048509101d256e4128a3880230d4400a881b156622742c78a5105a22a8c00c8a91103a211c554881f0eea28e4160801109362a9c2e38a01003e01c4184895b06fa35e414a898692b7108c1b9829505621f8448e89c11bca086224dc54d19c6323a008c58f14a222741a88015103e28e4160881b156620745548775108e167c1688aa300322a443d287af0f561eb43d48aab155a1b5436b8d7508ba06bc0e382330356004455385c71402007c038830911360874178862d052a247c491803513ba271445889db1386275c42787e7114a0e641cb8549005100462a6861f131a0df442789df13c2274c4e2895b1386126c6428011052a08724c6c423084a0a540a287e70cb6270c4e2898c933704d4214489d86a2005440d8ab305a22a8c00c8a910e4e1c6c3968aa915562abc2308be3134a268c4ee89e913b626f46dc401585a22a8c00c8a9110ee21b443c8aaf15662a9c2a68015191e27bc4e289c30fbe194e3ba8840802b0b445518879154e187c00c8a910b4221dc557858f14a20d440f087a50f5e1eac3d687a915562ab438d86d50dae11740d781cb038e207c51c889b1402194c00a489b858201c418482f1196a1622329c879154e21dc557854d0b4221b4559835106fa0e8420d881d155206ac3ba821d109e0044691401588ba21e4553861f10ee2abc2a685a1002a003c6e083751a1e03a441b80c1154a05142b78cf10cb5005604d845d08f610f401e87590236054c3b28035084222bc14a89d50fce22744e0801513a6256c24d42d186a20064697881d05a22abc39682b7108e108c21485b90b82207c1d08d9f05d7007c1bd891d04390b461a88d2f103a2aa440d8ab31bee006454887751bfa0b4442385b9154e194c2a6837d1aed0b4600c858f14a22a446fb8d2f06a2206c559881d155237f400f8a010eea1c6c40f8aab14721a1c1688aa70b72226c175837d109e277c467c9d3133a269c350848b17c50bae3438423084a0aac1008157007a266c31b8d0d17c50b462a685af06121a1c3ba87df138226fc4de89d313ba27a44ce88cf134e276c4f386a31ada213c426886310c20b4432582eb014d37f61a8881d15521704423871b10362aac559889b0eea1534553815f0852109414a837d1af135de6bb87de9a5f37dc00c8a9110ee21b443c8aaf15662a9c2a68d2e9bf7328c6068cf69a5f207455487750fbe26fc4de89dd13d2276c4f3884f109a21841be85f70bf2185c697489b90821dd43ef89c1137a274c4f489a713ce226a6fbc3510f4a37dc6fc8aaf0e5a0adc4048423101e0e8c1d08509006137e63d283510f561ea45558aad0e36211c40f86d50dae16e42e085911aea11f40e3865306de003c659c3a3196537de3d280191522163c52883f503c221dc4368879155e2acc55387af0f561eb42a68aab0e361b5436b847f08fa072c0e3803d001e046c04580e3103e00d4029881d06ea28e4457805515520df416089d50eea242442789df13c2274c4e2891513860b643f3818d053937d63438aa89be720b4558489b97c6117444d8860929f10bc4a748899112001a6f8cdcd084d253e3f087df053a) (ReplayFast.packedGroup 6 0x1b7c33b8ab116061b8c15b8aa9084e368444dc423069e37c233bc3511696108a255c58f14a22aac07184a300221b7c2558ab116061b8c438887b0fd22aa45598aa712b619dc1be839f07460e8451c80310582114435b817f05a6246c4a389e513e62144417864710c119de00884ab15622c0c43d858f14a22aac3718aa912b636bc07187f5056e163c528895b154e004436f8e1d0842370c00d8d9703420872255caab1b360042071c0110dbe163c52884ab01c62a4444d8aab0cee2ac438086fb155e2aa415b880912b6203c3ce83a3084e05746d78c1d1a7d19de54886df06a220744238aa90daa1bdc55782b71012203c21486770a5634fa44dc0110dbe1bac37786e5155e2ac455482b710120d443ce83a30845038e25580110dbe163c52889ad073e28e407182b70826261c44d8ab106162f5c5518daf012a381c500489b92a6211c6f48aa30b3e170c50086d70daa2a9c0d7845d1135038e4d6839f1472163c52883a1074600c425580110dbe2634557898701522ac437a830b15522f5c6d784510dae1b540e581c708ea11c401e800f02ae038c214837b03ee08fc3c486b69b5f2ac46cacafb105d02a61a88953015126b600886df135a0adc6e88986935b12ac00886df08460d445588dd108460c0c21386df15562c0c3718d8110122aa46df8aa68957004425582b70556106c5578d951b5e2a4438089ad1561384e5c38ca29b5f004436f8d950956106c6e84d9589562d2e15b8987955e00445558b030dc2389a255c0110b1e29446ca8ab109562a4438086fb155e2aa443d8aa70b5a36ba4adc30b12b512ae2c78a511b2a2ac425180110dbe12ac1cf83a50746105c20e83a1147235cc0188e131696261a70bc2d31c2b274c48a4b4b956221ec2b0880b0a1a20bc2cf8b4b15f5261e5588e1315660b041be86df155e21f437a855f155211444c38aad0ed2213c4ef89d913a627a448a89e705a620bc430817f0b3e185c35b850f0cf9261e228855f06fa2d0411c878906de1d6435b86d70daa14c40fc803d130e12fc03586650285384e36f8aab16061b8c2b08aa91bdb1e7440544ab8956004436f8dd18dae072c6e84ddb9562004470b8aae9b83189455244ab9b2a2ac40088b0310f62a9c70f858f14a2004455586e31552209451c830b08422a9c58186df1b7e202c2b084aa9b7f1e740ac8e1a936327744d844ab8842202c25581a11c2600c2255c21d09561ada6cac01110ee2abc70a8877155e21b4559835110f2004436f881d15521b845558de31b860df41cf8a391bda2a8c6c4cd8908ee376a251c0110dbe1e942518dbf056e0ac45578dc115622c0c38086f515222aa43d48aad1b2a0e8c01884510f121adc0fa86d69b2b0aac6ca4df9820a10926e0c7a500221b7c2c78a5106a237e455187ab1556207442386d70daa207c554859f035e117451c86f7152237a42e18a01154e226e30f889a9b7f128c3d280110dbe37041d183a1006226345578dbf152238a638086f71c4f21045584dbf8022128c3d286df1b820e8c1d08031131a2abc3eb839f14720e94559858f14a20b041be8e2715620c2c37a8aa908a21ea44278aad13be1e244e986b7122a36fa713c3511bf202a6551881d1bd202a26e0c4a30f4a004436f8423084e0d445588dc115221bbc38086fb15562abc554898d1012203c3ce815d0ace389629586d49b83004436f87a50946108c1a78dc11be236045574dc18022128c211835115620d3c50083030dbe37c46e08e239546381e2d5882e8e131e9436f8aab16061ec43718809155a1e0455444a380221b7c2c78a510e122abc15b887710f62ac455384a3074610741d08d730062381c5488e218b5a20ba703cab10f4a15844058da90a1a2ab441787b10b3e2bec5558b4b88ee12d2458ce0b0f6600d445889d7114a2d2c70344a380221c2455788771562128c37d8aa910f62a9c2d6858f14a236be4128a39061620ba5a5c7730ee200a2251ca910e122abc43d8aa710ee2ac415b87a500221b7c5a58aad0f622aac70f84a3101638845cd81cb1b5e0dca710c21b0036370a251c2b70945387e1818e1d869e386e5008e198b6220ba251cdd103961b64251821a9bcf08ac1494b4b8f4a004436f8b4b1bce2aaa709c1591b85379e1b982391ba12d2e3848aaf10ee2ac415b80110dbe1b8c5a58aa88e131e9400886df0e120aac20d87ab0f522aac55689ad15621c046ca8a909ba31b5c36a8b9b115d36561b9823b115e1b524d6c6df0dae1b545cd8e15115f11d42388dd28e1300443eb86df0b1e29446f3837d073e0e941d1841d074228e4559803105821ea4556884f13be274c48a87090e021bd46b982d315222aa40bf87891ba11c266f383a5156600443eb839f14720df442789d913d2279c3d687af0b1e294420b8ab110f22a9c7018035115e27544d68e130f562ac400886df03c22a443848d950d3637fe6f68aa29bcf1e9400886df0f562aac6ff8dc110f22a8c5588de7069e0d145008a390b562e726f3c0110f4a1eac5558dff10f22ac437a8aa90e022a4436f8dc10b1e10844128de702be28e46b58d829bff1f540088dff1562385e43e86f51a5d37fe00886df06a2108436b86d5039637fc70aca911c271bdc4204dff88ea00f40978374883f04ec1ba40198ade2a8a008c011156200645488dff083d38462b186809c1f)))) (q (q (ReplayFast.packedGroup 6 0x213416784f30fbd103e1688ab1155e1bd4008840b0406103c1ee8a510be2383233cc4e10f8e1d622f8c64515621bd4586882b062e2bec6eb8a0085a32074168455593be27b458f8862873711d4638879285a321e4553801110ee2abc4368ab304061c6c1ef83e1007a0f14554877505a22a4437b854d0736274c4b98417882e338c4314417955e1e943d48c71155a1174298847f0a6e2a8c3b187590b42187c1b882330f461614287856f0be22a921cdc9c113da1f7c5ec8c7108fe2a8a168c71b078a362423a8aa317b227ac4ee89db109a17dc2fc8aa50daa2d645a242cf8eea213442781030fc2093401488a9114a229c4dc89d713a224dc485894d073615546b782c1059e2342101c01108160f7452883df07c200f41e28aab04062ac41688aa9104a256c51c84ab0e46105c33bca910b1f1bbc416441790f62a9c1608ab10ab6105c4f689d3122a2484177882f00d62bec2d88d8f140112ae581882c85a300441018ab115560f7c1f0803d0dc60b4443d8aa71c1a128e5538ab10e5e156c641859f15f616c42398a01083b006c25e441790c62f6443287a50f622a8c30b861b155a11cc209caa509c214f2168caab0d0e080c55886e300220f7452883c5155e1eac1688a9108262a9c4398ab30eea218c17489ed119e1f7a209c6e31aed0b46555801104062ac41ee8a5109120b4455982eb8dc636aa168c011155e1eac3438ab10dc60f7452883df07c200f428983c510921dd443e886305d21f7c6d1864513da27ac4a689d313ba27444ce89db12d21a8442684f50a9d080e555801107ba29441e283f503c221dc4368879155e2acc55387ab10c627b44f589ef13a627744e2899d134e276c4e180951081038e1848b46812b1eac3708d6d0d0e1dd45b88be303761f7c350884f04a215344a740118022025454880e3056e38a455740e3812a2a44008858f14a20bac55886fb1552256c071834f140207e62d9882e81c7038c04a8a9103f22aac00882eb15621c04557858f14a21bec554895b16c6080c2148157026a04c40a982d11b5d0bae1018095152207e455580e300221b7c1a884230852207440f83a115521bdc5578b63025e054c1754203812a2a44008858f14a2080c554841315621c044ad8aaf10f638845534413812a2a44008884104071bec37b8ab110ee2aba0fcc0110dde1b947134095882e025420c82ab056e0e7c51c83a51566163c52882c107420e8c018837d0956038c25180110dbe07e4554881d08a22ac418582030a7211dc3e78daf0f12157c35b8d6b02fe3392101c4510db607fc0fa841c83f3025415b8aaf082e104c1cf8a3903f212ac25180110dbe163c52886f51562211c2e18793154d02a64e289b2812b105c1cf8a3907420e8c01881f90946004436f858f14a202a4558830b04062aa437a8aaf1b9e15844ec881113d2143428789e7012a20bc43084150b3e185c33f8e1f154d080e0fc84ab0152105c1d083a300620e7c51c80110dbe163c2288095069e28045288ab10616080c23b8e228407114436d81f70406107635b8509097102560fc80a90852107420b839f1472163c5288ab106160e841d1803103f212ac00886df012a055c2af8b7b08ee16dc25a441d83f210a425580a9082e0e7c51c858f14a22ac418583a31b5e11dc6eb81631b7a04c42ce441780221b7c07184ab03f2107420b8ab1056e2abc37a8d111551107607184ab03f2109c00886df082e10741818679115e19da33ccb63187204d45aa84770b3919de0fc889a883b038c25581f908460aac00886df082e2ac415b8aaf0dea2d2c554441786a210944238de90b8637320fcc4ab01c6004436f858f14a219dc1d283a3082e10741d0841b006219e45588d73135a2aa4228891b10fa1fd43f486b71b5e11dc36d81f90971246e33b83a3074200c400884a301c612ac1be841708360e9455986790b1e2944558841d1ae626b45548451073e28e416086df0abe35ac4a3891b1b4a1b4c25a8d7b8b3e20ba6b5c9e513e6214441788610bee167c30b867c935b2ac437a8aaf10f62a9c6d78dd71c3519e633b83a515660e7c51c841b082e0df425580110dbe362440e8dfe8cef19dc558867910f62a9c70f84ab01c62d8c15b842102a6370a33cc4ab0cee2ac40088aaf0dea2aa407186df135a22bc33c8d1185562d2e1588b4b06ea0dcc68887cf047e071c1f64d118eaa1f1c11d86b7007a113464248af869e163c5288ab100222abc37a8aa912b612ac07186df16f20dd41b988af0f9e00e42ac847507da080c25e85b716f7025c5aa48af8956038c3e3823b007a22bc09d81370b3a2d525bcc28b06e519e633b8ab10b1e29444ad842102be344433c8b55956235ac4174b4b832e07d445786da935b376c33bc87710da21e4559881d09462a9c2558d891546323c4f589dd13b62abc0718aa90eea19dc155884d0bee17e4552837506e62d540738dc70bd5261e00d80c68f270b042cf85bd0b922a8c500861f191e01c418489ed13a624844b982f10b1206bc5bc467786a2378c6e144ab8946004436f858f14a22aac255867706fa0e7c1d283a3074228e455980310f262ac458186e3056e15846be8aa88f270b0436f835112a62a8c6bd8aaf056e158440887930a06143c3c28aa9155a31dc4ef89d913a627a44e589e716f615bc5528baf0bd519de2558aab0022) (ReplayFast.packedGroup 6 0x28f451d85a3148d265e1c3877513062f944274995805a03aa4c9c75912f61e8a0d2c17903492646381882c9307062c5ba497f85860c640c582d292fb138c21f497b8eb209743b141a584b206924bbc2c9078e0c340db82ed12e72f041fd496d83122dc24b5c6e71a6924f61ee8bba805324f401448f5927a23d201ac983006922864c188a0915326e4454488f9372223a003c9b9000d22de4e888b6911b2744446496993a225ea474c9d111d1231e4e888c6917f274445f489f93a2227a34cc9d70d31257e4eb895e9207275c48148bd93ae22f2480c9d5120123b64ea88ec91872754461494f93a6253a4b1c9dd139105d64ee817492c327744bf492f93ba24ba4a6c9e9129922b64f488ac928f27a44be48b5928e22d2499c9471265149e4c8852692b726444bb44fb938a13ea40cc9cf1031253e4e58818929b271c40c48e5939a206234cc9930d31238e4cb869891c3265434c457992da15e245bc96b0af1149e4b1852689f7258427d417591c605d245ac8e502e922b64708174806b22dc01a48a9916a00d2014c8ad0051229e4538028911f22a40144007911e001a446c88d000d249e3708ce892430c245b6491d8b4e356a48dc6871a61245618d8c6c91a31a3c5e148cf86aa37a2452c35517e91e4e19d8d428e131b9c66645f190e6313a20bc25912390fb627f8d3285a3053418d83fc859f045c30a8203805e0f0a04ac01b0189004600883df07c200f41018095059e0adc5b187171c4a203a167caaf012a080c00883dd14a20f7c1f0803d078a0b3c1818351069e10241a28ab1140228e41608e19154e0b445bf8915105a15641cdc70115210b4655883030f4a229438e82050dba14ac23f85370b9a1a0a167caaf012a00441ee8a5107be0f8401e83c505a22ac41678aa7082e208c51c82c106160e6c1f688628aab11fc36e441795620254101801107ba29441ef83e1007a0f14559841710c627ac4f789dd138a276c4e1855515521c44412895b147220b416087010f2611d454845558dea1dd4586882b109a1f7c18b859f0bee14fc500815f0d09105e0088ab1012a0f7452883df07c200f420b809500222acc55883dd14a20f7c1f0803d078a0fd41af88250be22aa2251c6810cf6057c2e642cf85a22ac4557809500220f7452883df07c200f41e282cf1566128c4118a3905820c2c62e83ed93da274c49082ed105a06bc36f870107da2a42251c823082f28e4185839b99da2292167c6451562025400883dd14a20f7c1f0803d078a0fd41af839b059e2aa4388882512b628e46d782c108fe1e4a1cdc011012a0f7452883df07c200f41e283f506be0b3c554871112b62292167c6f5059e3832168caaf012a080c00883dd14a20f7c1f0803d078a207438d881b103e2aa44238ab314720b44160839b154e171c2dc8a0115460c2403882ef123e249c4ee894713b627cc426886310ca17dc63886170c4a14c4678439b95662aa455783c50aaa0e6c4e98a9112e61bdc2a6841685d333844314095812a2aac101801107ba29441ef83e1007a0f141748aa70aba128c55888d1119e0d3c2048345140228e4160870916fe245649082ef105e01c42cf8aa30c6e1a0a384c2b70e1220b2467c8d100220f7c1f0803d056e233c41686df0dc60bac3ce8aa891a300441ee8a511ae20c5c51c8a01073e057c4c248cf8746057421544a3856e0d4440e872d108e0bac40f85c70b86007c10e821b04ce36d2174c2e906060d441a78e1b15610ba6555801107ba29441748ab31042206c4118aa9156228e43718da685d3025415b8aab040600441ee8a5107be0f8401e82e91562128c554895b0e4620bc17585b10f3a28041d188af82b210aa251cab10c8a128c64185ad15210ba60088095056e080c1ef83e1007a0f1440e872d186a207c174886313d627744ed82eb0eca21342fb85f9154a17ac44dc53b0a5a203a175c8090a5e2042174c2b700220f7c1f0803d186a2aac1ee87a50f622024556878716d206ac0ef8214812b2aac557820311362ac404a8aa705d20c0c58842e996062aac0088aaf05d22acc5888d711b890ba600887ab07ba29441748b111ae20c5c4ad8a3914022aa41cf815f0eea10ac14a87e0812b2aac557889b15622c0c00883dd14a2025455988af05d62aa2457c01107ba29444ad84aa812b00443d583dd14a20f141fa81e110c60ba44f689eb13a627744ce89a713b62c4404a895b1551226e101801107ba29441e2835111362a444a98de90e622a8c500884700e2206c40f85c3156628e455382c10aaa0c2468d489b903a2aa416886870dc200443d583c510c627b44f789d3138a26744d389c30d422f8c207c48b0fbd0b4640d8de08407080c44d8aa884070044207887b04061c5c1688ab107be0f8401e83dd14a2256c60e8d9491370044207887b04061c5c1f08b6305a22ac41ef803d183a1b5457d847515221bec415440f80220b44558820307be0f8401e83dd14a20f142078711104a256c51c82c1114a226c3c948a598e2226e23a847f10db2a4455185a7105d1e4e36d81af18e9103e5578aa9081e2a9c1af83f500220f141ee8a5107be0f8401e820305a22ac45548873156617c61678a910dea2c3441583170b3e169c5008aa30c6e37da167c7750dea078424484750e3a31c443189ed13d627bc4e989dd138a267449089db1386)) (q (ReplayFast.packedGroup 6 0x23644648b3b04920dac06a807b1c1d011e4ef8cf30bfe0e1c4278e0b008d13ee67985ff070e213c70583d307aa0b0c59d88b1030e09243be824f06d6035402580010006253434c86bb0d8207b2023c3c907a217445288a7d1402011c71d8aa2892f29445008e4d154511264ef8496800b0e1c161800513be385416a89e3131e27645c383d307a20f542e88e53156220b42248703004a180407c85ad09f61964293c519165d13ee2d8859f0c2e29446d78dbd140111261c389df1c2a34b40c0898305860b546cb89e3131e27645c3892d13c20f4c1ea84490bfe191c0f58b3b114621841b58b1d12021ecc11344498b620f241e983d508922cec46e8b1d029e188428c8658889316c41e483d307aa0b0c1c3844910c211ac2a087b30cb23874636446b91522c744608e1d00ba0114020894f0e8e0daa224c5ad0b620f4c1ea82c3070e188432688a911222c7446089511c3a01743b88003008a0104224894f06d61d2427d400587a60f54161838719e6382c42785ff000a38546968d9705aa260c0c08b3b1156223c4aa88c11ca6191c3278ab10b6201740018045129e2c7441685a30b5a1bc423588e111621d04430852713e100160028e530b622ac224bc9ed126233cc2ff8e0b07a60f5416183871a5a365c0f58181167622ac1b58b1d120e188411388b110c10016002857b19e617fc1c3884f1c16174457d80478c3e24c41e483d307aa0b0c46d898b1676365c124891106d625bc06a80178ae6011c2c3400593da24c467985ff070e213c70583d307aa174416180051ca6191c43088b1002e0dac1248b3b11562c7448389b50f5a089c3bf81731766260a00bc86107920f4c1e883d505860e1c0f589171222225c4a68497030e1df4127857901aa0004001869d17e2238447188a111ea070400b469d806a22cc470889f0d82005a2bcc8d711b2227c47888a917e2005c0b881c0892f2cec455888f11de242c58e89b511b22fc43d680d505421dfc000818b0d3a07040f641eb8586365c16a888f0082236406a40059ca627b44988cf30bfe0e1c4278e0b07a60f54161864710c222c40f5836b049222ac4478907044e0004002857883d70f4c1e883d50096035446b88d9113e23c445b88a9111e00145f881871b2e093c0e08917112e005e0f681eb092e005a4c5c9ed131623747288b1c9ca720bc55848db93da262c46c88d31152236c3108e518a32053c32d4b839b2e09245c189109c9f306c60e8bd7010a1f1401e4e4d8b8236f2725c81d159d392639588469c8f18ac6028bf08a37195c4308655028a146c21284291a6e098446d83c101e2053a716c6211c59391652187a91489390e38a8bd69c831a3434588889c7f2b543d48ad280f7011c03d4e3d82f608f25d1c91f13d60bbc432806b174538ee1a985c11c731e4c043859705f618ec71bc3e3007938d64a689990d4538ce0438c1b8b7e306a718c47f007938be06485ee99c309cc13d81ec80f30bbc7028ce100f138b628c86549c572b7c3d48adc9c532a243d48a8a9c4f0d4c19e89f89c4b16f425f4e2384621d6a710c135084d387e16a80f506d113be3a684ef0ea1387646a8903044e0dac02080d489ef062c34387090f7213da70dc14f0cb138666518ade9c1b062c3544d4393e622644f5892f13da385416183c906fe350a5dec2771779381e29983ec9bd32f646f483689bc7378c51c4dff8f7a1b526f4c93313e5378e6f48de29bef186c5524df18642365e1618d969bd3287c697c321156620b437e8d2e9bc72acc6f0c81b1561376e2a685af0ca9375e2bb888c9ba30c9c4164dcf8642373637e882c89ef1a9458e84f71675370e1ea886498d71d9c6354dbf8e0e2a5a6dec0870b2d36d634a8dab8aea258a6d3c1b503662c826d2c5470ca9368e190882c9b430cec6cdc08705f5365e1c1818705a5363e576854d153536264ae88a29afb0c844174d73955a328c5574d71954e35b62d08a909ad722644f94d5f85360c641fd4d4385aa0da416883fd01e6010408e80d500ba22fc46b4d358a721202699c70d0da934c629585669a370f541e98b3c800f017400388c09a23034459a4ce993d62192672c8bf114d25de14d897699c7206c5594ce1918e22ca666c9cd12c627aa638c14f111e237a636c8dd029d313e3458c4e98c7287c62ec3211471313e3468b2097eb20bc5f1cbe3064e0c7450a4be394360c8451a4bc390ca0f2453e4bbb97760c541908a30977728541858a1692ff0dfc4bf4ab5956a2b143128ab6956b186c30f8ab496ff0b241764b7b8a5a14dc25e454b847635d22a2c54b0a8a2cf2253c4a7095a202a5b6cb6d142e0cac4fc4b6d862e0c544fa4b5994ba1dac52c4b5585160a3c0be4b4b83a21b725a2cda90eb12c7e01d85330ec625ec11e4b038e2a1b5204bc13f012d281e0a6865893d314dc24349dd8d1e318a4e8c9dd13a1279e1e483d11499277643289cd1abd276e4e68a5f194629724ebc13b01d5275669c89d38ed61a824e8ca65180e292a4e7c6890d41270e4e18aed0ed62b7a4e6c3d110c9272e29d87d1139300dc32049c78fde1fdc3ac49c5938a271c2d685b3140d271e54a85b113fd271656b8a110b5e2a7a192c6f90e062b82186c30d142e0c3c4fa430d864a0c344fc49c38ed21dd456e49b9959e16c450449b3811a0bea4d6c2bb04c6269e12b875a933b) (q (ReplayFast.packedGroup 6 0x9de4928b3b03d706246b7418799a6197203bc07719e50546230849880f723bc0a840239c2a0b52001c003154d00163ba8e4a8007287c5c1807b000a000c011887703d61d2453e8aa50632350c0c3886517b209dc30b849683d70c7c3a48a7d03d6350c43240238046131430f86170e922a9424b8307030e09da262c38710ca27ac5d6860280471d2401181eb10c90e0e5f28cf283d70c7c161864d0e921872011c31f058619341c389ed13d638545d6892f16ea365c679884f06d20d9c55781810bfe1da445581eb120e1a52001c3c914fa0f4443b80030c2e187c011849681f32f9416a402385860c7c326861b070e008c67989df13c2276470a80a9125a2dd416a8d970989008e161831f0c9a217c31085ff0c92230c557400387a215e47138bb313b22e1c43089df1806385407c802307060f4c1e883d5078a29445578a010f5a1eac4508891117a25646cd805d154615cc00185a10a8103e65d989e3131e27645c38861070e277c70a892d1a52313c43083c907a60f441ea83c514a22abc5008ca30f5a22844548903124a237c6cd8aa30a8a331c01280f90cb21f6c3ec881d1552062c6b74c4f8c0217fc68d87ad155d2ece1c38603909e194c5574579863e15e4161831f0c9a0f4c1c38cf3109e17fc2fc8aaf0ed21de468d88ab0f5a241c43089ed13d638544978b750c062eca22fc7b708be34645f84bbd975a2e8a461c8a11a36230c14c8779122e34143f144c580ae060426240f980460b0c07c80f305b22ece1b58181044d2e0e671807a965f022417d49b58b7a2c9a461c31f1186365c59d498b86fe357a224c3c910c90e0e16183830891260629884e691eb23d42f5407b80f62a9a4b6c321143d01ee03d8a1e92630f24168c37f05a113b606685dc88d3177427685e080070174001803f08d2162a267c4cf0bc123d609d85f28a8b151470d414f829e23be45488de91c7075436e48e1839e0be246dc2c311b523763878bd691b70e146dc48c989f22cea462cd7d1561230e161838518c922de4c88aae800b001451c48b18712213c124836691430f541e98b1c913f1df44b648978592345a3a3c06b0b2d1afe4ef89d9128e17742ed80d106ca147c627894e8d3b13f42b3451b870205341fe4005943e1a740028de3060e0c8418f851b154e1d2452a8acb140a225c00a87468a372a9c34e831f06320c841838303000a378c1e983d5078a0b0c1af88491562005467989df13b2278c6018b87131e2a9430d886114a229f4500851b0b3e211c17d806b010e2a8c2b78d6d0b16253c38c86bf1555225e30b8e4d15691a7650f8aa7000a1a746f147498bf2186c3a3ccf30d773034432469d8d3a2a942fc8cf30af315e44ef469d954a2ac42fc861b19e627645c3882f105a21842d68afb0dbe1bc43d28d9115211a6634386e70d49180e09281ea800b001455340178c06223c4c040059bc6001400b8a1e8d2b00cc113464f808201720c3c2c3070e193a091c5b11739005e2e882c3070e01ec0c38303060e0c6418f8a5114fa280471d8aa30c3e2f644f689eb1c2a300c5d6892f19e6382c42783690bfe192c451888f114e234c46080170b3e35b442088470eea1cac5574017802e017406a82d9024606042c48587086a22320c3c2c3070e061c52882770c9f382c4ef89d91c2a24b470f42778ba20b0c1c3827710ca27b44f58e15197e2eb449782ef19e60da409185ff03d509de2e882c30c3e09dc30e8aa3175a28042e08ba2830f1744161864f17b221940c3864d0c39193e2bc89ec8c9b382c5f28d0c8c3b188431182c3070e09dc4ef89d91c2a24b45c382d506d20d9c4318057177909de310862305860e1c679884f0bfe187459d88ab163a26d413b886313da27ac70a892f03d60da213bc2c3070e1ed413b87af06ce1dfc4988e15130518761618b828a2f339402e418794020b9c2e884971546185c71d88651a8629f203dcab1064220bc41685b10b5a2bec36f86f10e0628045488aab1c9e2aba002c005143d01de4f1898f0cad01262ff8da4808f16242c2804900ed00166f18047000a0c7c18183c907a20e1c5288a7d140238ec551807b0b3e35b442388410dbe1cac38c818b155e2aac3ba8b711632213a03dc61f079229f41e883d307aa0f14161838710920d7c28b89df13b2278c70a8c03170e263c430851b0bfe180403d818705b2150402e88bb118634dc03b85230b11150601f85730b0d01ee59d807b1639145e30f83c907a20f4c1ea838719e6382c42785ff0eca192c59d88c511ba262c58e814f180615044f8898f0cb6187428b857300ee16222a0c86111621502325c77d1081011e6f18047000911ae454846b1182000402e45a3856a204227dc7b115d111260c382d8808f0c845584005800a011c2bc85d11262277c4f6844919e6245c4888647112e13ea023c579008d13161e983d505860e1c310885f11662c744468b3b1c3a13143b886950e9515e670a8983108101ee3108e2d0a3217fc638865a808f174449889df13da112448b89111232225c5e2804719e617fc1c3884f1c16174403d84fb90c20e1c427876507920f4c1e883d50ba222c427d854194a229f4556833d0a8113ee1e983d511522c7446c84fa8a831e942898bf10f5a2aac55787130daa201c3ac884709fa12842b3407b87a60f441ea82c30c42187c32588a9163a) (ReplayFast.packedGroup 6 0x18942c34e7d8c4a219230cc56f0c32161a73dc4e10f7e1d624cbc71b132d39e62f581218a761d6208fc11f0242219273bc283057939d619d808717b939ce04385bb179939c614681d89cdf0a6c1c88d789cdb2eb44a04e6b8676057c2104e6983b20c02137c27904dd399e0b7816905a509be13783fa9ccb00fc59a424b871a0b4c12583fa9cc708e41bd4e6191d2064272fc2870eb539762dd85969cb70a441f84e5987220f2c160830513da27cc70a8cbf11320b4c17681e31cad33163128cc49caf0e441fd4e55847e0de2630c305078e3182729c8650a4a18ba728c9df1635393e2dc85969c9321dc7244e4b83ae1b5a71dc1d70db938de1ec82ef02562192713c77b1c1a13d44264e1f86e60a1c11f464d872e193270ec3d900da0bba49bc61b10ca17741e280c906e90e761ce888f126d24962e389249c37147c707c4310999382e07385f50eae0dea2a7c6f90a9d38061ea8e009bc707241f182fe9b2f0f5c70288629abf08e43ad4d2f8d161a344424cd188c23342680c7830eb133f638c848099bf1b1c0378da699a704e42fa4c6d929a2762632c13502c930b60c68cfc97bf1e2c3c48030974f00b401587a092eb25d43634b718e5612fa59cc9df109d27062b284bc937b10e424349658aca1a124acc37504b60dea370c6e10d0e1c240db8ba6924f0e4418c818b0c91242e37c86890f521a84448cca9179626fa2a7c68919a6340213bc54f04ee259a324cd291c2a1a8c30ec81505a5146609a816089e717bc2fa81170a0200c2278c39709171df4427440f8eea1a1c37087ab0916218c430812d185a103c361891b124e269465d84f517962eb44e08b71109e1f7c08182511146146469b440f8f56122c4318c2d10c21b843438775081e27044df8d29175a2dc4350884d109e13d408182510a9110be19b82f8881f1eac24588610a42103c4318c2d025a1b8434387750fbe34dc448896512b210bc350899f13c2213427986490a9d10be290842f09e2119c30f854e89171eac37086870eea27b44f589ef1a5232ec5d68d0516e21a845ef861d109a213c3f0825102d213d41378103167622ac48588eb053a2ca40c7440f8f561b843438775091621844f689ef1a52341420786a08917122c3d586e10d0e1dd44e089bf137a34a45d68b8716e21a84426884f10c609442228103185a152659d8b3889171eac37086870eea1f7c3f0854909161a844cc899f170e2784431884d109e30b459c8103049a2cea616c7ab0dc21dd413c827117be337c3f04b77826e024259cc521025a2c724cbc1cd0682086247dc057058e0b52462c3910636385469482db05a6016c02b8815058a1a8c352877b0efa110c59a48a18e52006c25d47d98d1e2ce20fcc8a103f1124e2e28a0083f307e46e78ab083f32aa40fc82990af20d7c24988490fb20eec43d83d1078a231401088fa924b057c06348fb87762944500833b02be10a4063826102260f02462c2990af20d7c42483bb10f615945288a010676057c214868504c2045c1e046b38c4e2fc20fcc35f092621243ec83bb03f2026c00e82990d6615e23ecc7d91143167c46247e38f7a1b5a3ecc3c914fa124c42482990af2209c43d83d1078a29443ec8c65003a07e4359c87b0aca1c8425f86b308a2201c40887a5056a00c40ae86850d0617dc30b8cd719e51f666368a508d7f157461646538b6616a456041f9863e2ac40fc8a908927338c24944cf8ac61a12249cd2f156111ae15a880c8533016450f424782d6091c11341c18dea28920b6c16d0321049e380889c80b3357c2bc87d903822abc02c812682e72ddc4ec4127870e0b0c322829913d6321c292884103161be43ba884f13be27646948e15125a1a8c16c836706d205cc345812700822c8214cc38705862eb44978cf3109e19743f183690eee07a607b801680b32abc0e0846b10be0e1c161884103161be43ba884f1af2277c4f089d9053234a470a8d05170e1a8c70682d903d2146427888a116760164720446b932e2aba0f7c31f140107061c38aaf038221944f58bad0ca507065578de313b22e1c43087ad0f56328c4cb831f07a60f441ea838710821dd44ef8d290df2062c351868b1026383470a82c305b227644a3892d13c2341458e81c1117a257c35f8d9709ea133a0e0cd290df2062c351868b0d1a383470a82c305b223ec58e88b3124a39044788059038211ac0138299088e1f9c24981ee9bc70e1c329c653109d265e4cb88409b731094140826105751f8e3148627070e0b0c679865d0baa17ec2fe8369167624cc58e89f3190d07a63ef81e90fc536be4ec89470bb5369649989e49b2f0344066805c9b23127c21c845491731be4680462f917218ba6bec43d0a6212026afcce31abd34060c58d009adb218465187ab15c9357e3ec8a1e9a8718e468cc637007931be6378d1797da328a669c99f11c9331e0c581f0990f0f4c638c7af10c531b65008c6582be0cec2124c4f82be16ec65c4bb38f52218a0f9c1f303e209bc15047d98fb22aba5c1c6070c6219fa3ecc7d9156123be3b386a091bf055c21348c38b7636f2454c32106322a323edc5b7164d1f6619089908ef3168423087498d86204c2c246958c020e2c428465d871219363bc884e8c3b2f7c3ba8c8716e1180e3b9884e8af3000c51c454587ca38da2a0c5bf1b79131621d84ff08a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c61743ad875a0eac01844c7898e2cf25adc68918ee1dac5ad4fd787ba0be23ddc8630a4a1eea7eac22f06e53f4e3df87c100793f463ac876105163f3e3df803c9f9b3f3451286f115b53f3637186fd144d3f2e57186fd145d3f267e48ae310362b827e4c821103a2bda7e3c37306ea08cc798c0e100613b9638a87c308ea1b6265bc33f196d3a7618e8b1099c31a24772493584ca06aa47dc31b11f51fa61e58a8a812f164c04b46c78cfe1a0c28385688a4709a413382e4883f1fa474e43f785fa1b6c79886d685e3042c7a2424d8282107a094c307036e1b9c343818b0d4a26644d08b73166623fc5c98f010d8e0bb41788ce103da0b4c16b8523025209341fb80ff1a6e24d27e2c28f03ad3f0e005800908b200bc0d54fc18b4231627dfc869197a3c0211ec7610eb20a2c11e4fbd851208f24a5c9a913de252a7ddc1b70de61b1a750c35110ee3a827dcc531087a13927dbc00d09be08fa7dac4db0062182406d85ee9f671c6c36b4b7d8e3a2df27d8c08d06013ebe0cb8b549e8b04dc7a247fd8cfe1ff433e4fad8e161b5a7d5c0e106f13ea61488fa7828200f2612c08718493e9631b8f369e5b1cbc7964fa380a6003a7d0c141027217ba476c87b1da1239e47688e69f3f057c3414f9d8e5e20427cdc2b508553e6642c846b1a95022e045800e9f2f04f402949bd937a3e56107801c9f27201c34ec5290d393e464f58b2c9f1f0f4416482f29f1b01f40074f8b907620d433d4f89867a3e127c3c40f14893e1609f814105f53e0e12b82b89f0319a40ae8da910193dfe0e48c509efb087c3a64f7b8b7a3bda7bccd03181a3bba7bbc1c704313dd604580e500a53dce2dc85949ee3075436b4f6f92c627ac4354cd799ae34aa7b6c1410dae1b5429b8bd49ed709941b94f6988c2246e3d8891a9ecf3bbc7b2cc0d08913d8e5d68eee9df71ec477d4f61970e251c43288610bb609f428f87ba9ebf0cf417c4f5d99fa1b5a7adc81f1471274e34489d29eb3138427184809eaf1cac2b285c31c9219ec1a98351003a3d565b884bd0872310a7a9c72b0b8612d27a8ca33059228c27a7c50109cd31e61828c7898db31b44264f4d94ea29bc50c8a710dc2292a7a5ca6f031628627a4c5f50bd6042c0754f47805618527a2c05101d5005600a8aa69e873d042fa85eb0216141c30a4f418a5213f42b54f3f877a17d42f5810b0a16185279ec0850b2d3cee0e482f882cf05940b3810d0036030a6bac2391ae93ce608983c29e6f11cc2ca4f35890e3cce25d84bd0a0a1162798c13d16d53cbe00d821c9e5b006c10d4f2b851e00f2776c08f0b2d1b863ba86e083f30b2c0fc405983c20162485c7671215000e1658002985b0c3c77649d58e7e27523e6c76f18591f2e3e5803b0f9907e60f081f885330b2c14c4ecd8d123b3258fc53b163d227e373889e99a31bac6684c7d8f8a31f26f1c3391bc538f61438e3c9def14c477b4eb182f23ac25bbc05116ed30be617803c9d3f014474f4f2994c6206c5304b7f87a22dfa793c6951a353c9630d85f90ca93c8e16982db058e0172790c087066a0bf278fc00b01d53c764908c069e3718845f84f19870e213a78bc3cb1d713c560bc81a69e2708ec3ad49278722249c59c4f11838a0be2787c00900cd09c61fe83ff04e20a7a786c731097d3c2e00684589e130b0417841698d1a05a4351448b8f72218c13c8f0087130e242454bc785e22f1c0f840e38582038a783ccdb10c53c160498c70937b2dc44de84bc9e070f3c4324f018d0e1b1277fc1ad02f93bf61a180929b9b0c9c6e64efb87961a1c37381b71aa21b12174c7a905d232a277cc5f9181e186c6034ef7887a120a77ac31116193bce02a806b017d3bc63b287589ddf0e044274eed87962d1a775c4e30bd52c3e3888b0e9dd313042f542058602081417d4ee781d20de2772c76b0d453b8e3bd884c93771dd44dd4ee19cda0ff276fc0e90be53b76183896a9db7258c48f8b469db32e6c0eb4ed7818e031402680989dab1d944054ed3897a26f425f4ed1856e2022767c3b70f1d3b363b3874a99bf292c68f8a7298e30bf473882fa92df08ec3b043a9874e0ea401847498dea20aa2c4c27118e116165b9896f0e9216142c487b7102615c42b98cde8e932dcc4b787489d970a441f980390f9d342e2d48d0a9d93143c08b80309baf15d46eb4ec7820a03b2762c71508ee16dc36a85950f8a350a30ecd291c2a18743524c7d8e2e150e0e586d681f71dec63e40498092195432b854301f62cf2761c871056e2042760c647105d3afe4318525023e09cc58e4ebd8aca21ec34249b788e2003a3bfc029136e1dfa75dc69f0c393ae6160830505d93ade08b810b06ed3ad631288609d6704240754eb184b208f2757c10d084d3ab6088816290a70e444294eab8aca1c5425c406f80de18b42c34ce1836a33843624ea98f721b12753c185058a0b5a752c08f05f53a8e1a08ea18e5a211a1c1c38316e9357e3e48d5e87271df41c9884e9d3f04dc0494e9d8fd61a0274dc71717b520ce37e88329d3318f42cb4e978ade189462c4e95810e36f42ce85bf09053a4e2fe88509d2318a44324e5f83b20a3c72f4e8f884a1084401887c9cff15bc73f4e8d8df620ca745c7b110c53a2614a880a9d0f110c34586a49d0b06bc10c4e838aba201a2a4c3cd0a913a061e78b3c9cff) (ReplayFast.packedGroup 6 0x24c869c107018d434669c886513da34a447789c3213523be5718af111de2bd2867c9c3109d42de574840f15e542c636f8333042605fc8588595216d265622b845b00162652866c4a90a0a116a864c50510190efe016802f077d424624f843908ad417669c86df21221cb48648ae315e22bd4432876720b9432e69486a0a193270c43289ed13d634a45d686a1109e431e5428391147d42460948865217227b469490908333066413550bf862220b284cc58d09013efe4e190bf15c52cfe7df800d21322cfc35890c7007a039c0a085ed07da136c11d84530eb61c3c39087d0a18f0a34862c23502f92cfe84c8fbf001a11041de8457093e17ac0a08fa9007a2d2c59f50c38c2e430669c90b910ca27b469486a1138642fe578876715e92cfe0a0803d046a2f5459f50bd9cca20b285dc36d0be52cfe1e2896f167e42b285cca2515b62b7452c8e8b197a347a485cae715ca242c54350b78dbe421485a882b0e5e2bec43f867aa16b421469c8aa90d4a20ac4cc8b8716e6219485a857d155a2e2c55550b59442373453f50998d5a4262859c29105121d6a84cc00d08b20ef40169098a0c341844cc50b19a7242ac55450af90f62032855c617215542b669c86170dbe2aa4855cbef0d49426684c90a9828204e42f65099801242626e7c0031432373c5374b019602429e2bc8a6f14e2103c53a4107820e03aa852c6df0e3e1c9c2bc8a6714d629c45398a6d14ea11844a58b8a960315e453c45a196022a7c56085a115ad428e1618bfea143270c78c8a191c1a29ba84fca411476290c6688a369f7f1ab47df509d955a3f84555509b8d422aa27dfcfbf00720ef4004800d08b200b484cc0eb0be5425e1de85f2a12b0f7440f8129212627b443250939a5232ec848908e971327b46948cbb211e42445508ac315e22e2457550919a724232847cadd15722b6c54b84611715423635289d51486062c51449d395de2b844e98af6a117102c203880ca1132f8c416508795e23a2c575508595de2b845748af71d162fb44ea5083977620b282fd05910c513ee69c905f105613ec577505995ba1ec456d4fbfa0b200347df907f8e561c7c22b4fbf8d5a416400684410dbe11641de8457005e1c543978fbea0bf218c4f68d290d4a417a7dfc96f078a17cc2f583710c2e18ec3198afb1f7e05f40d6882320fe42064158af69f7f0f140d790811f7e3f8456e4fbf9f7e1ec44158aeea10320ac574507f90ca27b4694882b15de2754570507d857222044065071954241c457a507b9a72270c48d8d6d13da34a465d86a115ba2ae456d8cd1152d246e4e18ae715da2b7c55f906d123504a65718aeb145e298c52482c1025141e6561861f15b141de83a840f20b7416c55c507595a2187c55d5067957e187c56a5059a0b22074833507388c22af2838cac315e22b64575894b19a141be5738fe115d941b657384611539419e82c800d0dbe11641de8457005e141424f87190e62419c832506b95ea2b0c5788ae315b21d9c3508bed192134e669c8add0d1e2b6a833c96f0be60dc4833881f0359419e01d861702fa06bc0ee83dd10363d6c833906995e23f845755067a0a22abc4f58d6ca0b31ab482c506592de1f2c29e50639582187c56b5061970e35b282fc82b15c141765f686a089371ea424d505988820ef482c505b8c3e2b3a82cc96f20af17ac82ac61720a531be57a8af715e231bc571505395522ab45578c6f156116965518a010b4a2a9a828c9c3175a413e5948a7ca09b1ab422c504b81c2044c1bc50498a1e1d62823c50b087d411601884db1689410e3ad87851b520ea47d55041827a04dc1bd503f826e014404c503d805a00bc1e04f9f90f63e7a81dc1a3068a0b92267c87b099d40e6282850b0d0940de155903587c610a2819c2b70e2e086a818c44b097240be27e843ea05b06547bb502b863a20b2618c565186140a636a86dd0e22075a813c19f05c9409638886d69a2303346884ff388ee3fca811c28d03ad40861de84b8912322e43b38890a03f04ec1bd824d04b608fa80ec3871e3236966d28368a037021c19d82fea0330aac109501781060bfa80ac47d001d404e1c883fca0233cac36d500f811e0f94180500d87ca0f8c718500b88fa1b72804c3dd06e9401e0e683390e2e0fdc6b25005850620327d4c53b1f51400e046859ca0031f243e3803c9fff203c403826305713ff647488a69efb3df41b94ffb866635a27fcc33317551346268853d0a0a10fa717c8fd06d217dc7174ff78436086412f82bc9feb1b5c0ea8c2e9fe71c7436c4ff18a5612027f7cfd90ab214f41de84b69f6b18d47da4fed8f823fae156880a9d870a0415d4ebf86a2108c21282b1022200c24a1c33b17b9239e38b8ec28d83200c3fb826a84df0ec41d78030849717bc2f580e109b600c20f1c39104de0fec169824b03c606fc473819085db0f2c360869105d923261c8894313be27b472b83fd16522c6c1278ebf01fa23227f4c3fb17a60b4a7f3c343068200725b7c3ab16dd399673289fd062227e2732c329062e293228cc6850a3219ea176c391060a0b0443189ed13d627cc70a8cbf175a226417682ef16362ca412582d51cce040427c8e649fcb2e344c14fe384b609027f0c7b1112a277269ac6d71a6a1b6a11bc23700793f7e0e981c50e753f76400867e9fb70e8c1d080309fb3)) (q (ReplayFast.packedGroup 6 0xa2414183e704d605fc69c90b90d4a44044cc4fcf8802142c22d871510aa446421d8439219a1cbc25683c508821b7c7e78f3f0bea1824073837106da00c459b85950fe605fc85a83dd1f3e43f2600cc011a3d43f669c908521fa27b487f47f38d8209ac80287f3224714f401e4fcfa23210e486684010a16116c25784ad088205044e190b31f9e2c5a4e1c1410dbe10144e1803ca10f34e460a905f13d6421a890c7230e5e115288fcabd0c3e2b4a4e9c14113a5447688e83f1027a05042cd511d87d242ec2ca511b9586292453180e31425446620091178d5a310a88ad0b304661d6c3b084e10fa144468888af6a22704f401e50f595de28b45748af321ea2982888caef145a2ba45798a8d148e39be3b487a71cdd21563568854a21f178c3ac853b0fa144365368c8f14d5442e47e8a7ca21318240185107828218ec5ea803d05221b72882ca4519ee290a881c7a9155d44065c390ff955a3a2c5554c6f807231ba87cc07113f543de5788aa115862bac6688af4881715e453444098812102c3414b1f94d20a6451c485590aa100488085e321ee0504621800d163e00f2855c387070228d2854caeb15ee2fcc517509794de23f45425005852240124cec99d212d31be01d83f2982b3efc87c49d3807204e41f685f493772b8457b89bb15e521562008441077a4334621800b2152274c2fa881b0282185c5a18855007a0fbc29d905318230ad4850485585220a0c82a88551019274e200850b08b612bc25690cd212217dc1e284410dbe44040a089d3007a1014319863b0e561c642088fbf20bd274e30b85f7078a1b7c4e1872b0e3234e487f8af511de3054575490b944e242c56d49c38c2e0f1436f89c315c62bc463786890e2a1cbc5758a2f1fc2274c0f290aa93870a0c148803b0282185c2fb83c513861904330880d1f7e30424e1c283051a0a4430b85f7078a1b7c31886dd0c2a0454088905f210a274c4e183030e5e2034063888107c62db2880c401077a310c00590a90be943fe7df83c520bf34e442689df13b234a45c386a120bd43e65e58bad109a23ba854c10b027203aa200c6ad08012cfe52f8a2b151639645224401a1f2100459f83bd21523b7c2f590ff1b8e1d6287fc291162e003a87cc6ad167e43e420050b795c242dc57b50fd9a521a9441690fb94b20c5c50450f9877a42a487b803d163e17aa87bc2910eb110063568400a1eb417465e8e8aa1af2d2486b85eaa1e700f42998edea1e3399c0f150ef95e2298c5758d1f145d43b6556866f155d43ae161901ca1d316742ca85c116ed337e5388cdf1431439e57d86330079439654885a71545438e2d38a9088a713fc21d845294472b545688ad314ae417451150e194d60a6451d50df997a2e2a86eca7f14f62a1c6688a8aa1b70b0c1bf836885eb02fc17a80c6a1b32a247458a86a1af10ec0074f4b9e9628ca869c9ed1a5232ec350908e9ed31dac7b450bb8c7600f284bc579105629da828c479001d33a63448a728ccb01440494401877a10046749051106a0ef42f586170882414c20083bd19d217ac8288665215221bc01e863b212b2bec36f8dd8a0a342ec42e4ce98cca10041de90a921222cfc1e284410dbe425c84a908b0c2e33a401e853b21a238ee38d8e3a99d3425c8458617077a42a41e284410dbe0f7401e863b0c663d6c208905119d143061de90b18be642b6074800ea12b1004332909706be0ef485490cd078a110436f872b0e5a1c4c22d803d005e17ac31d853b0c2e20d440690950571425e1de90a90dbe17ac202803ca1170ef42f5505d836e1f62332c40106be0ef48548b3f078a0a4414683df05120a0c1f385f30bd603a41b680e1001e1994411881b14722c1c6f9c6df1be52c1e5838a61060a2a32583caff160d1996866909108821b7c332844b006209ac0bf905d20aa1c6439890c2a0bb1c5485646658c2e0c3482986dd103e4172186c6170dbe203441a88810c62199433589d3061a1c5c8428f1f94fa0c44528430d8606008476b830d217a2a324e9cbef105a274a200c3bd2152433422084011e3e0fbc01e85eb0c2e14ec845881b20a5422e43890a10806217278fc3bd2152110436f9097132a00f42f5863b0c66101439587190e62104440f90a688232b8c578868920d5101631d86331bbd10068669091077a2cfc01d803705220a3414185f30bd6265425684af21163c7c1f190a1080a190440d8400880b21cc42e84050d09100636e87350822208c42e89350802084a208c40b0822434a850c87110193c7e845881b006e0ef459f85f3211617ac1f58995095a185c141829100764334848844120a6041c1e286df101a1c54397886f1a7219042cc82f51e8a00ac08481a705ca28e42bc8a6f1e9642aa1dcc85d10460ee40848f1f08b1422e01b83bd0be626542f58617078a110436f908b21420f8c85887190e624302858c6170882414a083c04f020d42861de85f30bd600dc4ca861705060a3414883c508821b7c85887190e6234e443289ed13d634a45d688ef21423d6a86ac81f1eb6429c0018a78a1630fac1de85f3132a12bc25690cd21220f1422086dd0e6a42c4413508b806e265425784ad05060a34148803b219a4244220880d0e2a1cac86a83e3215e422c208864121a7166402890d316ed435636f83c5210a0fac44086310cd620b418182fd00a2) (q (ReplayFast.packedGroup 6 0x6dc3d58b2d060e330a539c299148a290450a89f7146206dc3d5831307a2330c59649779b9e29cc14c90ab148a290450a8a3512ee28c2539ca1914e229d45198a651cde29ca66ed1371cf233728b8c843068614627a6cf4d146545be56d8a27150e25fc520505d9536417450e4d719ae22a8a027c6ad009d3d967b288fca2db20b48b5c327143d34f60db8d3ca2d321448558a33163629926fcd0ab1bf228ca8b3c083007942d631885ea9b9f43bc65e8dce8ca7201421445aba16a194c2d58a92a2cb16846ec5163970e21848b0caad22bf1ec45554e5590ca39543d8914ea2bb1da43f0515b86060b92886c9db221a29ca8acc82d22af0c7453e515594ea0a64522515394e60a64521515180a2003a8a7ca7107922a1a8a5c13f2295453652b861f14a5452e09b85eca21b328c53a4bfd97fa340c88650fda1fa218a73cc4e11cf14526153826aa28f08dc0be412189c204828a2c2610781450e5c389d0a2831384839c6330bd512665728a9b1b1e41cc24c513f86ce049406a513d957632ac505424f8fca093c3ef513b95622a8c2d58a00844f0dac1b48275044d37e61c88a6482a3293c52b8a530a9a0542084c1091bf144e65278c5914b50546527815114b53f065558aa3154e3f045484e699cd229a2757c1131d5d39a61c38a38831f3ff40c74b4b807a2d2c007404f9cd2013a026c04d001d39a662183bd1cd217aa88ccaa922322aca89bc75905161d8289ac2870db944ce185832313f144c653889cd14b544be57f882c9cd3310c22c83bd005a00bc734512d832605f2895c0e5001d44a63ba8f18809f310c0279056a24f2d545a5505788820ef482b5125905a421288ec40f15154466557840f1555441e3978456a20323d47e850ff94ca43f61e58a4aa153055c75e508b8af229dc50c8da3146541f61c3836a9ea308dc3ad404f9886013a734c5f313ae002411e404f809e39a41de88f490d723d426d80371e9617bc09f863500a621ac83e4f4b81b6039443580309cd33f4c1de8758980315e48448a7697fb29fc6478a82877f17ac1df85f290d7388c00744c59a763d4224fc61f1fc1105617c800f039e00f21dcc3470189013e17a84410dbe013c621908b0c2e115c25684a90e2a1cbc22c83bd005a17cc7a280c90276127c437868510ba0ee420c882306fa105485082fb0f4a28e45588bbb098a26944f58cdf10d621561e88a50898b2f2c489892f098a34b46b18a590316285a24fc04f1886422c22b84ad08b20ef42f9802d0e2a1cbc24f82f50dbe21545fe8afb10462ac45dd883097fb3d142cc485598860ef42f98459005a275c004813b1e8a1664320803b1cd10efe09d8106809f0bd422086df1e96185c02786350c62115c25684af09521c5439783bf10aa2b845778a2d15ee29845748c0113a921564168b0706063b5c0af89d110aa27b469490a915510efe2208617077e2b845778af715d227543d88bfc877f310c31a863307da11642f9802f005a275c7a28107007a00240d383bf10f60abc4068f2b1b620bfa1dfc3bf218720b418182e517c542d650185a713fd37f653b8ae115de2bdc530876b139a2fb44e7499d83aa0c02027cf4b05ea1b7c22b84ad095e127c25487150e5e26742208b07188611641de802d0be637f44eb8f45105a013c18180c2933b310c22c83bd0be600b401789d71e8a04ec00485990c8200ec29d81d920fa0bfc198899ca1532d644ea831514512c1e87e8dfc95ff2bfc5838a30a12f29e41e88a62a10f12b4254867a9b9f29e45758af114c61ec45964b5994b229745ac89ce933b26742bc8dcf14ed3d2e621908a898b29bc5398f4b0d121a9222ac4c508aa142c2f5508594ee2a341e490849cab29cc1e48a889bfb29dc53083d12109274e0c58a4890ab2bdc5178a63062a42a2204d09710a234ac6a042f58d5a0bd2200c4010f561ea4572440195ce1ec457642f590aa446420489d3087210ec00682f50802142c2fb84410dbe116c866872b0e621c643e58dfd0056206c30a9087078a0f9c72a5087807a3fbe319853c9cab3efc69c905f182a26948774dfd878a2d0c01880e1022e17d44dd90c285eb1ab417a4dc785120a0c13549c38ed22a2a4ddc3e71ca90bd642a911905ea102621d876121662c5c1b885f50282371a17ac4010a16116c25690cd05ea446421c843b10aa110436f89d30812181c4dd87cb1386377c6fe83df007a18ec29e4dfd96860eac1f882890b2a17941bc49c387ce00f482a853c9377425488385948813215488c89d30802142c22d84af095a433417a8439087617dc1e284410dbe3efc4e18f3f0c1200c484386df137617d41b6837100161c747f78595013237f42048827216a0b8c06190fd96da20b285ac2e504d6019420680c49bfb0f141f8828304d605fc6fe49bb95c22bbc34489ba9bfb3efc6fe8e2b0d52267c4f0884d15653fbe7df83c507ce0f7401e82bf1fde09ac3d2817f1bfb218c4f68d291bf93f3e7df8aa91e0b1a844cf8bcb13c226fc3f08af51a562bb2608ca59061628fa17ad119087621542008fcf16860bd43f9c2330ec10bd67e7885508022d0c1d5860d0c0e142c22d872f0e2a12bc25690cd223210e421d800d0882274c17a83df182200f4411853b035217d41b887f285eb0eac36f90b5223a0fc4006800b07d20594411806705ea0d7478250b5878a) (ReplayFast.packedGroup 6 0x323653083cb15191b0640187ef01c2185c17a84410dbe1b041be836f0d5a209c1d4844b1fbe00f45568293155206bc64690688d830bd41b9821f0d8234e422086df19962bdc5778ae915c227543b587b1133226bc3a64ccb86e61b0422086df1996112c39c8011110218c45568aa91d032acc5518a911ed22aaa665c6df006208ac01e863b21ce20aa4a5c22b20e209aa360c6df0d6211342278fdf006200f411586c091df0b7c21d838d0be6038447a843905ea252c38b88ef19960ea41d3839f0a0a22a43e2880d05021b7273cc82d160b2c1418883151435381e2d38a7e915300f415c88a899970dcc665875784fe1d5a665c00d047e332c01e494b85be10ec2f988f5071a1ab407082f511de252c225803107520dcc11582571a4322a401e494b85ea110436f87391fbe00f4156875712960dca665c8a912ef095c1b9494b86fa2acc5568c8d155123be3568826915314b429d880c90d72a246038a5c8eaf08ac14590c9006113a6844886115de2a7c5748ac113da1a3c65d8bd0871b23d473c913700790b7e16f89770bd50b7e1c6881b05bd0e3e5728a9b157a2b4c576840112962f4216fc38d05be34841be90630c2e110436f838f0d5a12a669c840110c227b44f58d29175a433c477445794823f8452142df9a420e3402782df05ea206c22b90d71faa3cc222bce0711ea185c22086df20fe415c5cd8373046a00f429b853b0c7618cc36e86ad16b234e4398906b15522abc830908c875b372c514438fa0fe0e361c6804f05ea0e3c454838d1cf2115c1d682f5009e13ec1c743ad85ea013c1c6838f09d23a0466582f5009e0e341c784e90d5a115c39c84a9075913a64b785e91ba10eb627484ff075a13a42f4837b046608e43ab80310746044c007886b21e53a0689084ff2161332e1c6804f05ea440427f8fc6915313a427f845589d217a46e8837b046608e40188113001e115487944fb99be17a41ba44e98be60dbc3b04455827e014a1c7c38d009e092c11985ef01ce17ac27082f506e62d24132800f0a962d5401e438da2e61ab48839177009e115470388f50c2e45cc22b90c50d5a0b7c17a84410dbe22a4826885d06e62e6c274887110de06947a690890a2618ec5238aef145a2a345708ae919962bec7f0818b036a0e3c1c68e8109f522a630b844106fa0e948448a4715de28b457088a915d1332e8448ccaa2ef1ab416f882688ab45cc22b804f218a1ab416f82f50dbe11542f58f310e5e1304117837307560e848448a4715de2bdc5468ae115d21ec45ae517388ae1ab402790c505be0bd4220905522e545d62008860a2e73cc4117837307560e8485b87350dbe44b40e2912ea2cb2bbc57b8c8d15c13f7e31d863322c93cc62f585ef09fe3cc266ec6df045e41cc1b981af1fbe0df41d0912f19ba29828b8ca5d07962a2266ecaef15e6337457b50c5809e435c82bce072161115e02782f508ae19e46af90570476430601e90b981ce0dea82bc6ad2182013a22bc6ad20ae1c5422b5091860e004c0388bc6a10f14dc29d86dca0af1ab482b50779e9a074401e5073845e05f2831c70d0e32115a665ca2d15c2291c5748aef20c622a60c588a90f621874665507183f60a4a4e9c9d3145d1fa63f48a5e894721ec251506d950e0f2c52d4edf872219ba6e8c23b06f532a652c8a85079642e216fd11705be12b4356845685bf207c16f47a79a723efc55486a1133e2f2c4f089bf219e28bc5758af515e22a3c3d38ca885bf1ab48488457009e0bd44bb8edf1ba21c54836800f12de41c436f8ddf0b2a18ec16f5071807200dc07387cf06f605ec36e506d8d5a115c6e8804f10460bd44bb8edf20e241b4007839f06e641c45cd817920e63d32836c71510fe421c319800f05bf00f40e882351e9a0b7c1b94d21809e25dc76f8d209ba31ab4027882308ae0bd44bb8edf08821b7c83b906d0e5e003c4b78ddf0bd623d431d803d046a0dcc1be839f218a2ab46e88c8d991a27526e8caf7145e374454750c595c228946e88a84a0f700f40e78f4ca0db41dc356804f12ee3b7c36f8735001e06546ef85eb11ea18ec83650778d5a1164017804f1046115c17a89771dbe110436f90770e5e348483d8d3902fe069c0bc837306fa0e7c55486a51332267c5c389e10bd6185c43090c50f6231dc57550c595de2a246e68a28a0f7013c4bb8edf1a4241c476f86df0bd6185c319800f1e9a06bc84e4efb9556287c53e8aad1df6294283bc04f12ee41c43569091219a3b7c39a800f12de06543e58fef20d941c607386350bd941b67a681c3007941763d48a5e9e9b431401e4e6f9532169c55d4d2192de003a66fc759226e1f4266ec66f13be32ec3ec8ae9217e2a1a4bbc6ad0779013e027881b12ed330e8a58092939300ec4e44b59a0e2246c83b907a9603103c5374a73a2e2288e0ea82f892ef1ab402784570e561cc438c8a231602288c02786ad08ae1c64398872b095a116401683bd219a310c17a897710f21a140af8b59098a330c5398f4c96b30cf45ac49779446013c35684570e321cc439584ad08b200b41de90cd18860bd466e86df12ee45c45acc2fb1e8a17ca511c81f009d12664ef89d91a5232ec5c38b59165a337a0a8cd211976288c24c8b8b13ba05448368abe82a332ec690815120ba06dc2308a209987131453c8aeb15ea28bc5248a63212e)))) (q (q (ReplayFast.packedGroup 6 0xc342fb82f5055220343d2838f06c218d430b8ab310c227ac5d6840910a20df472a43618252142c304836100610e3e16f8c010252198432f850b0c1200c4154880d0f8a0a2c18686630c2e17dc17a86df0d621134135838f160e2acc63489d9195d0e3e094850b0c1200c416f8c010552198432f880d05161ac41358723089a1f143d2830d0c62185c36f88a9074e13a21b0c5e505ea2562186c1290bc61b7c89b8c011986377a16fd11702530b7c21d830d103617ac3d3812905be10ec1c6830d05ea0d8420886ad071e1cc438c90d488230d8421d800b0d5a43341c784ad0be6275c08288350d090e3e01b899486c3185c22086df18023194661872708220544398871b1a7210048ba891b095229a41c790d113d60d844d88b671551054636f84410e4e1044006815109361c640ec842f214d126e40f849a998718ec31e803c8e4f0034393870d03b211340a8842f2149126e7df857921c2454c8aa8a67093629b2632c53b0f9d30063198b598c6a00f2539d0dd15111e9e6008a7305be10ec2f980e111ea04a430b838d061a0bd422086df16b21ab43d3871b18ca0d0479d4c65a1a21fa48368ab3081e2aa23d3c03b0c82319421c800b08821b7c661844b0e3200c43d3822b1afd330e22d8021005e20ec41e881f0b32019c1e180c706e6024414382f896b310ec47a84410dbe00f431d86ad19861cc45ac4cc38c2e10ec47a803d0a7618ec2f980e118ca00340058151107620f440f82fb05f2019c66181d9018e1c640104ca3915200340d4873708961b02600ca7305be10ec2f980e111ea04a430b838d061a0bd422086df194622a47df8c010e3634e45578d6d13da432c5544c019152110436f8835107a207c5c4837d1f7e2acc55490cf16323002651c61708821b7c01e853b0c76328c398872716b31c6c5ac4ca3801a110436f8151067a0be4356881f03b23efc208871908b600bc11f837306fa433c4ef89d91a522e1c6008e191559054621c800d1c76110436f917513da34a40a88fbf1a72426a0a8c6df088211346b8815115552b761cf8349171129ce16f843b11ea18cc01e838d05ea0c3431885f301c204a430b84410dbe328c53987310e4e1c6c7df8d3921a645d2539c43b11ea18cc01e85f301c2185c22086df0d5a433441d881f15ba45d4539880095bb3efc4f689eb1a522eb46008ae315ba2b7a600cc01139e290a56ecadd147e3b7c5424ca38c2e110436f88791152328c38d8351055636dc2544ca391523efc43c861708821b7c41e8f5b15522e241be8c011332267c5c389e1219e2bc46518af49803273c7068a2897130dcc13f842291531ac422786c19fb61b040184757855e109a094c2df087604a4186872b0e3e002c22d802d13ae17ca094c30d10360c3438f872b08b600bc16f843b11ea17cc0708b8905ea04a4454863b007a20d440f87571d6522a63968641007620d4454412997120c34389872b0e3e0b7c21d838d11ea1cb400690cd1a720d7c30b82f508821b7c43b881f180218ec01e82af107a20343d28f2b05f204a443089ed1a5242345544c0186be185c320803b03b230047af81289803424c4f68861180241625c4c30d10360b7c1868b89087618d4395871f132b26542f94c019d022ab25c4c2df0c6a18cc01e830d10ea10ec2f980e10eae0bd489b87130e3e18c4396872b0c2e110436f8c010cd2116c0178b89103e3ace1e18372971334e443a82af103e20343d28b8910c1300643a871f219a20ec342486b90c21ec4435430d85be10ec18685ea877f3f7433e430d85be10ec005830d077e17cc47a838d1d6621743568823088223d42f9899520aa1b7c438886f0e5e3002747c31514a137f64158db1952216b45534c69970e215a583c87b1fbe18d401e82af1bba10a257fca5118d228021dfc2df08760e3430b84410d5a414c17a82df061a10ec1c686ad0be6002c4eb8105005623d475983bf001a110436f8a7715fe1c5439781a72186421257fc2df061a10ec2f9800b13ae1ab4016845a94ef185c36f8e551d1e29dc38a872f21160cc41a38b0694ef3a3c18186df15fe1c5c6d88a7715ee2bbc5708a2d1bfa1dac19889cf1fca291a72ac87b0c66109c5f6c2af00792bfe36f8739056e10841818339105a37f242bce5510c10c3616f843b0d5a0e3430b8441061a414a202c28705161b72186c2df15fe00bc21d830d0d5a43341c688f50872003417a84050e2e2fb479887c50dba0a0442b880c9e630e9442b88a89c3f28e46f9c18b143d2fb642e87ef1c3e1b7257fc2df08761ab41c686170882116c8298715080b0b7c21d830d0d5a208c47a82f50dbe2fb4225873915fe0e94202803d156244bc0e48df295ff0b7c5f6802f08760e341868823001a0bd442e8373047e0a1c55886df15fe37ce6d882f895ff21c457f8df297db0b7c21d85f301c20c343568823071a185c22086df00620eac42e887108b61cbc8448aef15d22b845168a470f62062c4308bed0d31332e140826a991b0df4135430d85be10ec1c6861708820c34477c6ad20a522061d086c0900321944358ca30fd11b061159148861b0b7c21d838d11ea17cc17a84410dbe23bc40087ef10061b0438587150e2e332c1b78f31073e2204319803d052607541868e7919193cc6385882699971b0438a870b0fde10e400682f506e6116c0179135047d) (ReplayFast.packedGroup 6 0x165487b8cf7155d0db6073836d06e2371c13582b107e229cc73989fc8937185c8ba89ed13de32ec682849b15d22a7c5798af715de33446a38ac10c622b5a24dc61722ea27b465d8dfd155e18c484f801122b108161028ab085eb17bc2f580e109ae00c2102c6af040a115c39486df115a03840738031093619940be81c305e91996070803101ce1b7c11a82f5807a134c17a449b8d820384018800f09ae0bd62f588431bf9081622b87290d5a013c36f81a119ba256407480e709360df41b783a104c208140078ab3035e44bc0e4803d09ba17ac21f85f708f20bd442842058f961b7c149912f040a0be401e800f067e137461b80928937256407380e90dbe0dcc11582571296246c102873b007a003c0d784dd0bd610fc2fb836102521994735849b05eb277c65d82f5132b39bc415494b95d62a8401e800f123a137461b8ac29237004489747d98bee3ba239dc22b12b2039c074820505f200f4007833f09ba024c094843e8d8303a45a4895906ea17d442181170a02185222bc6df0d5a1b0430b917513d626c45d6873b0802115c5748af315ee2bbc347866f0ed20df47be4457a2ea27b465d882d21060c0c17c81af20de115c1908a270fb228a2360c6df0d5a1cec360890b81ce22b64ac890a8e7722b439d91108d831abc35686c1156123be1d08b9b20e51cee1e283dd21e91b0639d804f0dbe22b4360890b01c200c4477891b20f6420a48dc55309a61444832884308e6316a477c8ad11de242e279837491df03a4070800f0062135c2f5843f108611bc6ef46c18dbe1cec027802f005623bc360908889631a04258867e91df22b44ac80e911de08bc1b983a1211123be01e8b25001d22b684483dd210522a609e811500a521fe421824a8ebb42cc3ae48438c0a44223f0c5bb1f3d1e9e85987578f8235d2356c8250d591c9e1ef87568d5b1c8c36f84af1561180e1cb8602895f287c62e882c895b0c344304499872e214221dc7b91a6d0a8669b8909054110263d88d0887f3060416281b311590ee626e803c86c300bc7a3430d8f622ab217fc59f1bb10bd64ee8aac85bf2bac5178af7151e0a961938bf282a309941e141298bea03a4117822b001e11e403a40eb95d22e2c577404f8252142c1528151009d01d601e80e70be9013e094804f0c0e01d428586df0d5a364422d84ad05bd013e152807502521ab417a804f0a16364421d85f502163d1400580eb173e04bc36f90cd08b63cfc25684af0e2a1c743418dd910fe2c7c1dc913a85eb1ab4094850b054a01d42fb84410dbe0ef422d87151e7e2acc30480310fe62ab47df884d13be34a44e78aa8854b0bd440d82a485eb1ab4094850b00ea0a94303845b095a364436f82df8b2a377a152c2df0252142c356845b054a1cc41868459001a002c25690cd077a01d42fb82f508821b7c79f85f50c123d140758039006e04bc66f81d90d06210c43c82ff1b9e100424c840885bf04a428586ad08b60a94398830d08b243341de8d9100ea17dc17a84410dbe3cfc2fa860901ce00c43f987cb0a7a00f411582df10f22b7465142df8f963efc69c8c150802242c4d289bf0d8a06bc14982951e0a1f8456f42a58252142c356845900ea3cfc30483bd0bea002c22d84af095a43346c88441054a3d140758595007204bc34182df138e337a16fc6df05be1cd46ec887f186644ea16fc6df0e5e21ec3589084854b04a428586ad00ea3cfc3048031077a17d48668d910bee0bd422086df01ce1fcc69c82df216e1cd47df87cb1566213482f853d0802277c01e882d1f9e34a4152894b07f21a847ed8a8485bf1c9c094850b0d5a01d479f845b095a433436f82df1f3e44ec6ec42df8252142c356845b0e5e0ef422c80751e7e182401887f30bea039c00684ad219a364417a84410dbe1e9c1d4837304b20b7c1b087ef0d060584454833505f122a677d8ca88f4f2acc8449165151a0e4452347278252142c356807508b612b46c885948e4b187c55142df85be0762358d16d14f91536553854d152113a6339842689372144426910509360e444e144a9943e06dc528449b94862c6c54443618bea039c1b0849b1bce00f224dc55d1fdd0d8640282a922450a9e3438bd082a31c3438c845a80eb0a9c09485e50a160bd41b081510c6218ec31e849b0e4a1cc438c803d00ea206c86a4075895201d45a144a98c2a045c1ba449b8252142c356845a885f287c5558a51036e4272208cfdb06ed0e3e50f8aad155229f44488a3882a30a9c40d8361054e04a430b850b05ea1ab41c789c908b2116c30a800d0e621c6401589cb221e08fc75b81508757109c4218420871f1ab41b082a70252178c30b850b0bee110436f8c0108b644dc38c8d3922ea30544f54361854e04a4285830d8e3e1cac22d42a7861a0a9c22086ad20a90b7e1438cca80eb0eac03a42a782520a9c3038b430bca142c17a86ad08b61cbc4ac882308150a9e1868617088223bc094850b054e185408b8111022a00ac18682df001a179417a84410dbe0d8431e86ad08b61c5439781a706ea29dc845915b22490d8684a82a7861a185c220838f20a61b7c09485f7071e2acc28586090062198c33082df1802185c17a844d15620d842088711163e45b453e82a704de109a208c6df14d21cec4168f65054a0c0c2148a7c871f04a428586090062198c32f86611802)) (q (ReplayFast.packedGroup 6 0x3a1d3c37f063a0fea075c2050dbe17441d383af07b62b840758af687b71b7c0f2872f074e0ebc10285d1095a1aac1ed9059112a423a1edc3db13291aae3558aa087b71d4448e83db15791d4654d83db8f6221841ed90de895b2aa45598aab095a27ac4158db1155a18c43d887d889df2f2c5d680fb09dd1a565198449146918866f190ba875f2ac41028827040a2aa455581e50e5e1b7c1d78dfc89df0e2479343af8c420e9c10281e50e5e1b7c277845b0ea21a1c015878705661a544f68cbb1056273c2cf8b670c6227143f78a5115d242fc3f883af14f91a5643283c50d2a2f0c534469585661a523a8c9cf0c622c1a356c2b7068a21ec137842289df158c2774695868a0ebc43d84228c43079439786df0c4237f436f8631139d18860f286211235188e3e68b1909e10e9e1d38ab08c431e1c3a8443b8c42188c34a8f27114610ec43144359cce06f21d3c205155210d4102861703ca1cbc36f83a70fee1fec3fc8ab31056167c6d8867b108609741348b530c2e20ac4e7859f1b622d9c33d88e51ce617dc52886ad217e0dcc4f583c521b10e9e10284350c2e079439786df074e2c1e41589cf1b622d9c5838e73194b294485f8a7c92371cbc36f882b139e167c6d8891b216a3bdc2ca43a785660e9c5598b539bfa209c159802f0c2e20ac4e7859f14d22d9c6de8a51217e0f445a989eb21b221ec13788e496a72ab48af87d8874f209c30b83a7033e09ac41589cf0b3e165477b81288d5b2eb46958aac886b10d46d487870ff21fdc0f2872f0dbe185c6fe88430d0204142f744358d5a013c30b81e50e5e1b7c415859f1b622d9c48d83bf086a056c0184b4389e2228a510c87b13091fbe271843f194a2d12356c6ad0dbe07943978dfc8d5b1ab43f747f1832608c413547ef8c2e3bac36f8a21001e20ac711859f0fde1fc433d4a218bde4504072803d1fa608b6116875a8d5b08142fb86ad104d23961a7815f08551ab6472861703ca1cbc36f8a2113b22e1c41589cf0b3e29a45b386ad14a22cb43d28e2315d2138c4bd4ae9801e02042cb4a2183ca2394559819f056632bc135822d1cf600f4510887b02ae2612510d10b14d1239630b81e50e5e1b7c472878710fe37f24eec4db12dd272e08a803091cb1b7c0f2872f11ca37f24b3c6c11f2e00f24afc4e31cf61e9c03a4955822a0b9249dc0e10be9239630b820503ca209c3a8887e886b158c21a4751874e0acc119819f04d505264b3814881d72ba457787b107b6218465e80ea8e7303a43608bb106f618f432cc2390079191e70a88c88aa31edc23286c283cb07945584149963a15440a486588727227c58c8392833308c40cc436d89c60db22ffce751465124e7ed8fc683cb08145548a1f1b9a079436f8a7d19da0c0c18a832b14a22804415859f1c722bea0f2c20503ca1ce42b284ef19da0c0c1938321065629f451c8a01092621ec137815f1d7a10ac15a88428a3b2dbc5a144ef8f0a013c21a44cd866211cc2378545139506d60da87b91e0112be27c86a0886b1e1426d86050a2110ce2ff8ee286c7096478a41e5955a2aac25782050e721b7c2e887b119ba07941b1886113da32ec5c583db104628ba1edc86113d626c45d689ed1a52335c67089d518ee2d7c27a8251020614746c48e0e86c7208c30b87b1145e20ac2cf87d9134a2e2c22e857d0b2a28820f2cd4510460d8c3d888611fc227b40f28d290b010d8e18a83270f6234e424485d107b626944f58b8b10563a2c4ee8999133e26bc1b143db8ba22f2c5d6882b1566275444f8d2b18ee13d43238103002d0d8e290857d06c609d45a984ef0866119c266895f12a90d8e290812d006a22cc49d895707b610d423388e508660d8c3a849dd93ba07942c0cce1156510d62908581086a119a66fc33105f133761028aa899a321ec0af8c3099970e9442e4ca9825e04140b04ca38aca16dc33d44af8dbe12ba27bc7b709ed31a670f8ce098bb0f741b94c37831633823ecc9b1175a34ac3ec8b5e982b0234607c46f001d2d9e50085b315212c962a282fa960f21ec2cf891b0cfe19ec0ae8aeb8ac600c256ec327065227d2546ca691a0629f253bc6350bdd29ce05489ee93af187c53f4205840a2ac24e5c9b30829271e03f800e840b209410246ad8c622712102c2050d5a1b7c58f8729138e272c4e7d0e51055272e36f882b138a18c46d849c58b3e16546de85971dee27142f585f50c123d124e3c82d138728e41858a5092970e1c161836691530c8419589f68d572b0c2d39080840b1aac10247d19fb640223b4c3a104ba0dca39dc87d08551abe5c388008bc717a427dc43f001d126e8798b48840b2084102445587d20f9c01e4205840a1ab424d812108aa42cc7d344558242337c27185e309b6115427d449b8d5a0814027849b0e761abc22b800e8e7703a43608b490bea445485984db09c200c4454803c8937138c21f87590a72337a22bc96f047605f4270875b051e1f42200cc0f10c50816412820486db11bc21f420588ae1ca435684010dbe126c10283c510c627b44f58cbb175a26c41b68ae915e62bdc577868f0ed233dc3ec874a86db20b4415836d0e75246e4218db08e77167c51c8db1063a210c2f785eb01c23bdc018859509fa44ec539866582be19f21b6c82b0b3e20b40d08a39155a36c418e832306da17bc2fa85f71dee) (q (ReplayFast.packedGroup 6 0x29f45288a010a362f0421d4337866e2aca323c8750aca23f4423434990ea170c4238647069126f643c85c706a6211a21dc2c9061e31ea19bd11908760cdc5a648fd8c8e1a0c33d811102620582449ccbf1191191e43a8565186219ec05d8f54869321d42b286830cf604444218161007200dc4de8811101e1e1c3e9433790ea2aac5548337067a3d5c1a4835106a613145488c3b0b0a377c5514337955229a41818a7d17c20cdc2cb806b103e3d6c16183c90c8e23241a08cbf18f2294219bca6915520cdc5518a6917c229f41c0830310ea191452889e70592355c47e85650cf617dc4494d57955229a41a683550c8d224e5008b471126247a5f0caa90c8a170c2dc85c711fa0cde19b83410c8d23f62e888fc969b29a421d80a710ea211c2dc8de90b8e170c00f86450ba2207c4d18aab1552207c2cf805b98762a44551846100b5268e15b821b043a05dc49a81ab0856099c4d145518d0e247c4918cbf12c626a44f685710ae615445f08d57169937a621d80a710ea211c2e385b90b86207c7ad88411556007c53e8a0115222a8c18d84610dca191c1e488c9197623145f0817f1d093766182830913f923f65558aa914fa28044f38a5115222a8c343838105920c3c3728b47123e2f2c5d6892f01f623f40f4c8b103d20da221dcaab087622525ffc5c900363cfc7a184be9267253c464443b88762a9a011c023119110ee21d8aaa89df0c145d1443b9566207c2778dd914d22aa453e8a3905860f242f780c917fe407449789330ef61df44f589e508761122277c81f1cd62a9c6ec8de909de2aaa6f4c0a710ee211c2de85ef0bd6256c77b859d011e3d14016802b02120f8c01e84e10a6a14a43d0880689df029c43b88471bb2207c7ad85ef0bd6032455184ef0b92367c5598a6905860e1c20582b708520f146f444ef95662a4455486e5081613bc15b84db09c2159c4088753101d37665538e5510ee17dc711881f106e20e46ec859705e2140430a8115022229a42bc89871c7139be44b8a169c47395443b85f71c45395672a881f1cde029c42385f7154e29a420583551c7139be40f85f71cde17045538e3914d139be2fb8aa71c47388c5344e55903e029c72a8e6b86a2102a72ace19056e383a71ccab3140229f451c91691cda24c2711cab3154629f430f8f649c33383470c86149c1b143c7064e19822e04442154e0d8a0e20425e2cd6701792c0654b8a758de62892053c0eb1036029a3b3c57914e10ba63b382e892ff0a6c7f440a7814e2aaa4b9c9731d71029e075881d014e22524adc5ef0bd63bdc87449198a1e1e8a3bcccbb18062a9c551861f0ef11c7e5808a74814f2aac55980eb0e3e029c55448199c46160a053c0eb1c32029c7068a690e5a191e50f8a3914fa25fc18c83c90c8d194e4ad8818814f29a4075872b1bbe207c54880a7098a160c551872d0dbe161650f8a51095228e470f90911401160e43a872b0e5a00841a9815f0b8e03143418ed7027a194a053c6450ba2388c551872d0dbe1184710805b8d0e287c51c8e1f14020b0c1c3831f12d634b41c1864b0ef6244448c80170b0a25345e2805b01fa160c0534e23867a1cac396802102be171c06280c7077e01fc30480669c4316a45004e1b82ee003a6eccdd90b2d3866075872d1c1f207c2054e0d903e03aa6f3c81f0af113be69c8aa7154629a45488aa9061a187c647845f13d613bc5e8495d94d22ab45288aa9143e28e43b5895c90ab21545344ddf8b722f346ecc5951dee0bc26e7c7d913d52f4669c8d5117a136961838a4685e317ac17885f4878f0b241c08eef078e36926dbc53509cd13d6569814d141901ce5558aa300e62942257c4f5095d364629c853509f536264218fb50bd5325e0288c970bea14042f74d6d89c225ea6b0c133027a03126a3c345032a0b92684c4db209132f61588420992b143c2f54aff825e00f24eac5010be9260e55584a915fd17962f2895882072f2c5d689b10205257616483871db91d3e6d48e7a8e9b0c844c141039a56275463b876b19c213d41be810304a20dcc451821f12ba1d3470d874e854f2aac55182a7152132065428eef14dd316e5348aa9155a1dac7778a7c970705743404ae9869e10a24e2d0ab109d0e36271838c932b02040074869992a3a2a075c0eb156116c650085b1154d03ae0758cbd0dbe28e4416873386462802310ca3d0b6227da258c2331dcd08164f6886881d72ac4075859f190103ae10280eb0e6a1ccc4ca89c509621b7c62d820501d61cd439989c5003632f436f882d0c42270a258c34f0036181c439815f0b8a12c45c186330c6a3b5c81b803c938b2ac465e80eb0dbe2ba44e28cbd14723a7453e4cf79ac243f45324ae98dbe2ba266ec5c50696018c0ad8986997b208c4ca4caf8246283a310cdbd010e32e409a862096a70c8c4164b19807a2c1e0e1901895d32a2c8158a44912b225455449c5948240ac54349959556081455480eb1129246e302855f0cf52256557840f15651fe655f840f15851fde022805c8fe31e144ee47ef828238823a8cfab01c21aae14483748b4f0abc3e08f80895b3f6c1ef842680cb002403241e5868a067c10940eb95620794075872f0dbe20ac6d8863121c903ae36f81e50e5e03ac256882b105a167c2d38b671546208c6de89c2895b07943978a9087b70ce41d7cf111366) (ReplayFast.packedGroup 6 0x13d454446eb8dd62b9c513870515313d3e1e582c118e93cee5bb8e0b8bea3d3c2f749838b2e3cdc64b89829b1f207488c49538682254a27acad309ea363c32d438f871e2aba701c3e71e7522465188a5d149a297c4488a1698cf0c146334d5983421ada376c3cb0dd9322e2ca8597087a1d765bb85f488af115c3ae8c2384ca06b24eec267035926a62ca8ef70bd5260e2cb8f371d8e02424b2c373124709a41e1489f84d22d422a8c0871845127e286845a88bf117c72644639c9a0d0c22fcd9b0c7611521eccbd505f901ce0398aa281f303e44284073955601cc645881d105225941ec8011154e2aa45568a1f09521b9c24f43d980e6322c7ab881d105225941ee833d05f206bc1ec8011154e2aa45568c3d093d0f661ee833d05f60be47778e9f115a0dec4ac89c919dd01ce40e8c8b1eae206c414896513ba2aac7ad83d900e62a9a1ecc81b10ee0adc39683511336386449d824b0bde1e1c07387a7007901ce5548ab3143e294434386e7060e187c16080731dde16944c1891f124632fc5e589a913da356444f8cc91c0613da039ca5105822a9c30f83070dce1a1c6b88a9108c6118422f85511f7601cc4d289a919760f645e589ef1ab2227c27b8c8e93bb322c414896507ba0cf417c8493005a00bc3c289dd208a397c7e9872d1336382a7afcaab002228e45548aaf1566287c3708a509eaf20747a9c81b22312ffe7718bfe9917207c64547f194fa2aa45578aad05d2287a1d4c23b1ea6410c3df803d01ce0de43f883a89eab018403e80529ea71f0411c904296a31e8c48c8b509e8f256411f4f31a07e030a675c0e106f507a6160830503d224ca645c81d19d5214e50f831914a212a46454187830e214a675c81b19d53cbe5208a3f1f0e2922675cceb22313c9e27180749e2b0d8448c4e7b849a256479c80529b9f219443083c50f4a152a499c2c107960c144994ceb9546206c7ad8dcf19d614cc30b882912ca3c543a78e7b01c21d942f982cf06ea0f1455986bb8d76413a78acab315562aa45538a7d061a2ab41c88c8f181a31da6e7caa3103633ac41489651276373c5594f058bee2ab42f587b109822d7249dc4e112761d3a675c81b1052259478286411392093409d813f02820b3c1bd89590be60f0c016811300a633aa782c81b10522594763803d1d922acc5518dcf95562a9c554830d155a373c6474bd195462aac53e8aa914a20c3454883cb0dca2f42764c7a70f0e36a412582cf0ea105960b2810f0ea13b1e01b80e70bde17d428082cf06c218541bc811512ce33ae67584e7001a08fa675c4e30476003a604caa3154e29f45598a5119d630223fcc7f91571364e2e38ed69a7f4474542496592ca2ac2666c2c91999322610e82190502077a4b2cf5b00b62ac2176c3511b2507a61768c8880b72aac534881b00b504862e1896480b73b2409086330c6a185c165805b03d131ce4ae872b18e531ee40e8ab898e7170c2b28ea118570074769495d90f226f40af83530b8e3bbc39680211dae031c062807f007a019c15783e31d5d016e01e8ab300b6207444a405b8ba2210415788790d36257402d89bd02be0d4c2e3872d085200841f18ed680b71a6c322801f00b61cb44d1405b95222a8c710805a93470d444d18ea092bb0abc43c872b0b8636044238ea10f820cf44ae41e98c8a17440f44bb590ea1cac2b28c2a83d30b0c53e8ab306fe3d941e48f67089213e44f58bad125e07a2090c1210ef31de4555499b90ee0d4415b889b0c8205044cd47798d0e21022b8c80f1a7e2022090caab1d9215c45518c7b0c2e0b2c5348aaf0f5621844f689eb0ef22eb4548881b02422c7c3208ee31769048655983871e3243b43b28120976b050409f82cb163e2ed46394c7b94d20b2c7638c7a9ddf0d4c2e48e489d8f0d4c43b8579056e1cb444d864102823b1a63dc2cb10ee2a8c63d8579056e1cb444d8f890c813ba674f82fa9dc7172400d873116f6190409f8135114915ce18d89f88ae33b246718a690586185c2e88a7d15462a9c7b284491ece0f242fb84f90c0227b44f5894f175a24bc2b990a31162032445185f311a614cc06a811b0c81118e2b8846319613b7615881a11ca910762e2856508393b2619b8ab097d315845f44ec782a610a227bc6e709ed3ade32280029c8f050475b45858dca16124d1c87b1345259e074896692e70c144b9446588ca391a2c1c58313792e261ef8b889d6f00dc80f4eb390f63e62335c8771ead122e371848a80b30b2c02c45a78cd6169a0dac6e70369079615881e487f31a4c1fc4eb1858641f2612c5bf18493a762b28f529d0b07547184be187ea2f822d5c8290b553a0629b90989ce700ec7db412f825e3b1a735c2691d9139561a78f2e9c73187c6e54e238082089a19bc81b066d37be2cb8f7b0b3937a689e8a5a88772a8c53e8a010876294260ac5bd0b2e30542ca4ddf90220bac2b346f39bde2a8a19bc81d066d1bb60a688688dd71bb437986eb14551bb654e86ed1439355e795821a8ef31eac375877898e72aac51c8a51155e215450087ab18e6038a660cb2d14ad31ee5538a3914a221545008c191982038a63cc5c718f10d362e3834d108d31e61aa884697c3376418789f6978344dc7588760969b2a9c5518a7d147228041e489311ad62f6247ec1110285146e4f38a5114fa28041878aa71546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1a362c11f07f91aae160830501f1151e27980e70d82374400744f3806e00e4793442f81ce0fa44ac884314ed061e53e8ab31a3a28e2081c0391d8d01ce03981870206207c21785bd1eae3a84205442f903e01cc08183370c7a18ec0c38f57081621dc1a88ea1056e1cb42e08571003e355a1b6c30918e90a4e016802b0f45076e14787628207061c03985471306206c08185bd03b618ec31e881f103a3d7c43b8eef0e56007414988cd007a08d41ef82af06e63f6c1d08c1513190a4e31e863b001603a401e8f330c46164c65941db80e6040c2de881b06da151c0c38f3b1dde363a081c36d1036260c2a3818700e6008408186170c7618f42178877103e207455986c503b61aac0058cc307be0abc27982930ae220ec41e8b8908523f6c1d1836f02c6135c03380c30be6164c82344f38f4a0a2c27983728d57120c355800e8d8b2acc01e83df046a0dcc1be916108ad1aae43b80e9007a188c1ef82af07460dec1458571107620f42cc84290102058a279c37d08af1aac430442f8dd610ba081c81b1306151c0c3807312b60d8440f881d035a115c004810307c20f7c0ee817d06e217d46f78ef7012217042ca410388ae00341b6881d1a72151c40d8ab3030e3d5c43b807312b6174445680e121d2185422e84830a7214ac28788070dbe2aac4208aad020626945c54457903601cc2a3895b06c20db40c3845707c20f7c01e823f09e6003c1dc84790d7513ce07484f31dcd115e1b6881d1a72151c40d8ab3030e3d5c43b807312b60d842e886c112de22b400780e121d2185422e84790a1e141c01e82af1c1a203436f87a51556210455686c30753040c4d2436d9036151c0c38073075216f41b68eef12be165c79b8c8b16ee2c54456800907c202421b6c0730752206c4c1818708ae18ec31e86c5103e207401e83df047235d42498f2b005e136c0d687611e9a14341b6800e88af16f42ca859708e611bc58a823b2082207c40e803d07be115c6ba8769182b06b45aa4b15801e013439c83df12cd0ea640d89830a8e061c039881d1eae0ea44afc63b0c7a00f41ef87568d8b18f431d87390b230f7c01e43a980e6256c1b086c50b22003411d83a9127606b4241817d21d2077427986228b2316443c2895f001d1646039859112b52c0649a8372930700440c3496f807200dc0738075047e140420846c58e7203a41f083df176200f22c8c6150aaf03842fa854989c6003a2a3c18707ba206c039833d17ba023c17c8d9b103a151c31d803d05020a1c1bd8d9f085221dc88c45478a8e061c1ee881b103a0cf40398d9b17ba023c4b78ab305f2152469c88ad1b3e06bc88c887708521094157837d1fb600f43ec84d30aae277c65d8aab1306164429e87a50d8a30ec5804983908e165436f8b1492df16f460a8f3711c200f22a4c493005e136c125850f12de397a2a3c073030e0cf45ee808f07ba26cc7bd8e031e2200f400784dd08f217d42f580e110361854283850b0a1e14f44be87cb10ee0adc3968810830f01cc0c383370c2e206c2a3881d1eb618f47ab85491097212c48acc5b1565212e8a189d88a932acc2a489eb13a115265d6892f209e1d9453489e71296087c7e9875a8a8f207c0c3854708150f66043834307b1151e40d881d1eb601cc0c383370c7a18ec30b8341007a072417c8547156636cc62d4547878a00f455985472165118e156845f8392086a1ecc3d91b35061e7ab8073030e206c7ad884b08be1524231445f9096206c40f807308be16f40c38f5719ae118a425c81b103a207c7ad8f5708be01cc2de8187122a260c30b8ab31b661f64827839110962a246958a849b67458c4ec4983903a207c40d85bd182a3cdc763845520f6105c7b581ac922b21ac6618cd68d5730343ec46238d560de222fc1871eae01cc40d8f5b103e117c31184639df6210222fc1871eae01cc231845f14fa207440d8ab31eb60e4454887d913be229640f8f5b1082280461e8e1f1189117e40f881b00e6117c661886b87ce1d5a0e1c811100e0a1415c418780e63d5c0c3881f1b66206c48a81c30c2e18ec31e886b0b7a207c1aa801b007a0ab40b28f2d114a031c14380812096019a0e1c81b0b7a207c4c18f370b2a165c1aa8ec708de020401e800f055a070c796486b955629f4528886b07963da26d9c0731eae061c2de881f10363d6c48a854919af3b2479b8f7c922b16f41a08f7b1f0e380c79b8c48919b003c0488db2830f207c0c347d9909e1bb6556876b15511aee87485f4830f061c40e8f57103601cc35d86ed0b823d6c53e8aa9155a2944559839118ee0f2c160830517791bb65558aa714fa2ab45008a51156628e418783910dd91aee40d80731eb6188e22f85498c2e18ec31e8a7d14a22acc01e83cb0f4e151e3b286ba88bf3b247c04187955601cc7c3806b1eae0d04701881b103e3dec7c08f5b08be20745538a7d15522ab41868a0115222acc7b2814d0ed61f6418d86e507223c140c388cd134a21a43118cd70a8e24542a48b8a9f0f3dec1a08b970b3a37bc17d81c50bea0fa45ea80e920a13e0649d8f7d9d8e00f27bdc3411c06330a22fc34108bd3da65008ab314720e444904f6782fe085a79dc5950b2e322c2398f3a9ecb2a442d78a008ebb16542cb8ef70eb915ae25e84bb0a0a15aa69eca8514b234f4512430f94fa28041878a5089eb) (ReplayFast.packedGroup 6 0x206c360824b05ea00e423f85950b3a1704048833d05f2207441d81d31e7e364436a42f580b613ec40f881d05ea22b4073803d20ee08d41b983a10ead0bd602d881b04961b0440e87510d82016c2c28f150bd63bac3a9854a8497016c27d881b0d82092c1b082f5007200ec40e87370f121e9c0e7871b0576134c1d58ead06a61f0641a84228f4f206c2698b9a8f13016c0078f3f0ebb11ec59142f58496016c27d881b0d820bd440e875d001a1e2438c848109a60d5c1b9828b0f9d1e2602d881b06c220741d487cf16aa0a2c1b9839f0ead1d7617a805b09f6206c360824b06c220747df85f7001e25bc01e881f0eba1c646b88ab3109a278c4c78aa3154e2abc2a68ca08ebb160c2388aad15662aa469589df1a5206ac1dc8c3f18d10ee61a881cb0556085217ac24b00b613ec40d82f51e2a161217ac81b0b0a1e24249424b89f6016c5a4824b0772003c17a85ea89a72acc1be87d913b22e1c5518aa7155e324455642f5807614d410784d30a62327438d8fdb1db21b72125c4fb1692016c2f585ef01ce092c01e82f5001e139c40f9077005e20743abc01103590bd64c182f507420dca125c4fb16923bac12583a11b92003a3a8d0150b2a20ec2c145e582a241da14dca4315122bb48b88a29053625ca27dc4fb0076207402d881b103e179439b8361059e0dcc11f817b039e1c6c1a445e589f6207c40d86c1103a016c2f283b90bd6003c2988b6506911cde33c851d1e290ee601d8039077217aa2f2cb490f8e3bac2a5c54b001d13ee40d881f1d8e207402d84fb1e2a0b3c2f28373007a0a1c1458fb3069113ee40d881f1d8e22b407086c1103a016c27d85eb007a260c1b9815120ee003c21e85730691191e6048a388bcb016c2c2c5471abe00f22c1c6db0daa0a3c3e745738e36072c36d44fb8d82016c2a38eeb001e12162a5842f8f9200f220ac7cf1c750ea636b81d102f643021abc6dd169605ec85c4349871e0cde8818aac861b1b6c79586d4854f12045b2800e841f14d429886d4839f1b5c29c86da830f2944379818682532f842b9405b80e620a47ad812900b618c419b4129903a207c40d8073039e18c42dc8f730b2e0a9c107887902523cdc335891b007a0f7c18641298c62165c15389a91dee18144218fdb02520dcc1ee83df0eba00f40af852b0d05083e03981cf0c6216e42cb881d041e3d5c3958646854f039c09e88ac841f073c03986310b72207440f8f5b103626a42fb820f0eba446466b8ab31a3a21444ef8cbf1b25083e03981cf0c623dcc77b85f501ce16e44d486090bee3d6c40d8e4d02c23d5c43a86830aba0d245598a7d1522229472841cf903a207c40d8073039e083c15386330c6a0d5c639911886af207440f881b2232268c4ae8584854f073c039881d10360a9c3359118861b3f6c45686c1061a0dcc07380e10f961e6c6dd42a7839e083c40e881f00e60a9c0108f570b061612186ce5b09250a9e00881ce841f01cc43c83dd067a2f7417c82a718020cf41ee807310f23624107815f0b8a246c7ed8424854f0a1c140837b0852057c74f420f867a0f740398879103a207c4568d891ace26f40af85c710321cdc06341cf903a207c40d80731eae21d40e786330c6a0a9c18685c30e5615944238ed3162a083c1ab80bb02421794421420f8e562c543e0820e861b0a9c03981cf0c2e3d5c40e881b18022acc5e887570f4e0f143b28da91aea0df43a842a780e6073c3198f5710ea0a9c2e1872b0aca211c7f38ed2854f01cc0e786330c6a0d247ab85d1180221ac1f3881b103a29d469c8ab315562104556830d07520a9a1a4cec90079073e7ab881d00e624ec1a48bd100e63d5c40e8349039e2e5c40d893b14ea157443a8a770bee2acc7ad8a7d0722355a1a4c72b0691073e40d881d00e610bc01e83e70d8222b47ab8875090a10546c48ca91d3e20fc341867f0602158c2f381cf08b613ea20ac485103a206c49d8073085e00f41f386c11eae21d42e38343108e105417c8f2b1a7e433421f84c110363d6c5598aab14fa2104556830d16b92e5e039842f1eae21d440e872d1d92335c1a4803d0aba3ba40748ca91d3e1a045cb86051086071422d82b31b22203a774c5ef0bea210c1598c349b133ba4456493b9eae206c039887f0f0e1e9c49d4cd790ea1cb463c493b927600f407385471b1217bc1e282330f0e17dc55983790eb60df466b4ec98682380a72dc02f0c0a092a615c8790b860bb44de8c2a9b77105c01888ef1102003c6dd803c8ed31da4509420f8e56083c01e880f10220a2c4b2cba712c92c5672d8b1507e11f06395820f007a1f044074def95c62bd45478a2f05d22bc26ddc55908da0ee47f74db38c6a151a675cceb02a129d661e8a75152d16165288a3905822a8c5558a910b0a2aa22c1c5830c6a256a4d1c8750e5a268c63c801e94eb29d456d4d93955629f44298a389aeb36ec4324d5790a2277c65d908f15560c341534d3f90ea29dc421822b05522034735837294ef29dc2e3867a9a3b0e4453e4cd78f4a3c1a659c2b904ae09841b94c8b84ce06aa61dc84305e9305601b803b05163cac1bd8373042e03840a84b158506203a53bc681195217ba4c1cb49046a08ac17a800e92bf26b421147378e6e0844214495b86a6057c6c948cd84662f7c3b047f98ff22aea3b4ca0b141e103c50446eb9a7e)) (q (ReplayFast.packedGroup 6 0x206c20686c0844b040c40d805b00ea207c0ea851306be073c10785eb0bea210c074800f08f610fc36a87a5044a20741c742258daa1e9412285f708823d6c40e82251a3a2aca112cfbf039a2acc42889df13b234a45c38aad15521a245ad86a7030a3c1c4008275025a08944818b1c83ab13843e38d6d030f210c2f540758206016c0ea8713085e01d40068c53007a039c705407580b6040c0ea842f10ea1c4c125800f09f630ec30280751fb60ad4115803d07c230e46c640758206016c0ea842f0496003c61d83ab045601d421e818684571c4c01b822b0e6e0dca0c3c3ab00b607543898103085e092c27d85f7082a206c40f86d5061a1b6c3e280e706ea0f141f481d719ae061a1d5c05b03aa1c4c081842f049613ec2fb800f1876206c43a837d04c239ac40487a50f8a00f407388ad078a0eaa217c7bd10fe100e11987870eb50d5e0068009006e0f843e78356853710bc722829b1c550dde0bb81790dae155c1b9429b85361ea42a58eb9151507560ea800d0206100c02d881f103a382c073803d20ee08d41bb871b106a20f40d6826506e62e24206c3c50fe10dde0068e0b01ce00f40e8823520ee207440f881b0b061cdc1d4828506e60ddc1328879137a06b41a8821b108e129400f4377801a080c27385eb0bea182407385e483ab040c40d840300b60754386879b0e36207c12581a9001e10542068c3b005e22041d0803d01ce1f441bb4415a02a3dca206c40d03a90dde125800f0e361c3440f81a910361e6c2fa85ef087a210c20a822b1b8e0dda206c40d00b6207c38c871b0042040c41a883b107a1b1c27984b11ace3cc465444b1915a188c25844f389e6151c4564407880e298a206c05b0e32040c40d881f040615a41be84030e1a1c6c4148835107620f47c586c70bee210c12d840d09e60dec2a3ca2301ce00f2279c3e7096304cc01e41d58806040c40d805b0b06207c125800f09f610f423885f70c0a210c03a80370e6e075440e879b096221e44408fdb1d7e06a2258c1031036210c115860906e6016c36b87a5103e05441c78485850a305410a8355003d0756115881f10520a040ea81cb103a1e6c0d4826b11020df4206c38f081a21444ec8b870fe2113e42f8800881b3ca4203ca8f079637ba201c10300b6101c20187191036103443f883510761b1c099803d20ee099c6af442f885e113c51f442f885e113e43189eb167e2eb46ce442f950a29643678a24881b151c2424403880e08ec081881b00b620a443f881f00563d6c20683c50e6e0fa41f080e70bde0de42fb837d168209943d2817d038e100a206c5470b0a099c83b440780b6101c38c870d0206206c72d887f0ad21034258842f089d12c65a484b1007a39ac6af444f801e138c4c9440d90fe00ac40f881b006e13cc6d9800f12ce04cc03488350b8e1a0a203c1031036016c72d887f080e1cdc3608585001e1e2c271803d0f92264a203c103103621fc015823309e636cc0078fa1078a12c42fb837d16821e941d544039e0e3f2457a8f29145e2a3c4e982c1060a25fa1d5cf071565092e07485911691040e02d81030e26092c2278009001a314c1d580390f8630740e78c2f0daa071c0e9817b1fe200841f88099103e21dc407840d080e100c4238379178a172a392c6d31015080e01682028d9f3964431444f80b6040c38983ab0f86083c36a85f508f642b21d5c1031036092c02d87130e950dc627087a68207092c3ab83dd1036113c08183c51e861d4440e8fbf0e4a0dc42608aa9155e2ab434487a907550dc602d871b103a0dc436886cf0a791c9602d820f0bd617d42fb872508fe43a2392cfbf156621344ec8b8710c621943928e3e8eaf206c2278103007600e4125805b07e2074c3ab81cf0e361c341b847a78f8e2da21b8c81f0bd617d41b083711dfd1d5e29a85311939113e081803b0496016c3ab83dd089e14d410787898a6238ea227c10300b6206c2f585f506c203840748031001e1e24227847b087d1d4602d881d0ea11d5e02d824b0206206c40f803b00720fc440e87510f1203a45a48361059e26ea3a8c67909c23c542f5459193aa33d2081c24b0692206c02d87510e1a1c6c0818757001a016c40f859120ee06b4017836119311d5e02d87510e1a1c6c081881b00b6207c2c8803d20ee27746af47518496206c02d874b8e6e0f842c8c81f1d8d040e125810306930f842c8410380b6040c386874b0e36207c1a4474b80b61c3440d824b0e9603a41b8800f1dd63c5459b474b80b61c3440d824b0bea17bc28084e31e2a1854859811512ce003a081c81b0496016c39b881f02051cde1868bd516d61b5a2abc2910f9d152e82e889085370a6c52e43ab8e9629cc43142f5851a1b72125c05b04961c4c1d58c1d05e90eae125881b0d82016c38983ab007200ec3e181cf041e30bc36a847b0a56003c0e3817b17360dec070854b10ee3f6c64a88068a971c4c6598d4f103e248a1d5c05b0e260bd617a854b10ee206c360805b0e260eac00784fb06c225bc186803d08e20abc3e2857085eb016c38982f50a97314c485803c85eb206c360805b0e260eac00784fb05ea10f403a85f50f8a038436b86150502143c283880a89f717ac2f780e7061a10f400743ab8d8216142ab8da885eb206c1b0805b0e261b6c36a87c51e5608fc073881f059e0dda125c05b09f6) (q (ReplayFast.packedGroup 6 0x101e5778ae10ed62bda202c6fb0dfa28721d4c47109690e3e17884e71c1600b47a2437783961b621b8c43d0da90dbe597800e86c30e44355435794d643e452542f5a2de29c2174c165041e17d2167c7c90a850afe240830c853707341a0823587ee35a20d4c20f087a0c32081c71b039a0d047d986db16d635a203ac7c90ec5013e03a81a90c6a016c0278713020618f44cd814101ce00dc7c482350f7a3744725423580b6013c0d4807501ce050438981651036185c11783a9049a1e9440e837d08ae2aca117c037057d06a602d8075009e1c4c0b281a90407314c01e41a98206016c027871310ee01d40b2830d0352190423e8737081a08bc00741a982ca2d643e282af1882263433484ac809f207403a804f0206050407381a91036185c126849312b20df426d8b5111ea1d642fb87a51566075666d8860835301d4027814101ce18f401b810300b60afc01b80390f9e00341ab8cfd075103a612b823e809f013c40d807500b603a4386840703520dc401e41a980b601d4081804f103603a43868407007a206c38684070e36421c299853b0cf235b40eb8763135a2d441ee833d06de1f02074c165103a101c01e404f9036016c0ea870d0e36040c03a8617103e013c41a8f5b107a03a401d90870c6618ec0e984d31db22aa41e28bef155e287c45c8aac81d300f483b8c231711013e02d81d50e1a1e6c027871b020601d430b81a91566080c00780e9046a18ec01e862306fa1f644ec8b871ae508d632089c909a6421c80481d68407002c3ae803d0406405432041a980b6075438d870d103e06a43cd8719020601d43188633007a0f7c4408235001e12042028bf6846b210c081805b00ea18cc01e81d50e1a1e6c0278203087a17cc07080310a2219a4081805b00ea18cc01e83df10f207543868fbf0dbe20f45578b8908522acc1be8295066e35e2101c3df080a10fc2f484d70821075602d807502ca1cdc01e822506e601d430b837d103a2abc55990cf13b2384c556410380ea016c0818713103605940ea800d18a600f431a80e7028209346e8881f059e080c64941d580b601d4081871302ca206c40f81d50f7a100c82280e1046a18d424242358e6e0a6c01e41d580b601d408181d5006e0d820eac713103e059440d873703aa003c01e822f844a2fda0eac71302ca1cdc005803d071e1f14112824b10ea20744b2880882cb14dc29d86d48207206c08180750c2e016c40f8165103a075438d883d046a039c0a08f851ba208ba11ac05b00ea040c40f8165103a075438d8f5b0c2e00f483b8235080e308c1b98455096107560ea803701ce05046e887cf0751075639b803d20ee08d42038ceb06ed059602d881f020601d40ea870d05d20594203803d01ce113c00784e311ea3c543ac804f0d9a25f20b2c2e900b6075438680750f36013c723805b0e321c6c010881f020601d4320803d05ea163480a859301d2014c41e81650c46044c062806885eb0bd402d42e980b60754386810300ea0ba45ac84079abe1f2411c87630bd2227c31142e980ea18d402d81d50e1a1c6c40f81030c2e00f424d86d1045e20f41f382f8845f101c11790cf218e12c45228a43146228d450a83cb05d112c6203822f1f7e413a24dc1d500b61c343cd804f05eb040c03a840505ea2fdc2f1837a85eb155c17a438f8c82405418641d583aa040c03a805b071e126c320830d0e6e1ce480a449b871e075440f807501ce12160a0844f001e138c47a82cf06e9113e09f81411cf510be42688510eea431a206c6411c620c321c7c1d5020601d402d8583071e00dc4e482250e6e2fdc80a438f820601d401e836181ce050415fcf4706f5075602d810300ea18d439b8b59053620740ea429b8f9208e43b18bf70a91075602d810300ea18d439b8631007a08945fb81d50536288c77e899c853701d430b822f080e35fc867424b850a0a0436b422f8d5e2762112c28705161b5a0eac07500b618d4081803d0e6e0c3440f81cb1f660a2c5fb800f08e20a2c58084848207206c02d80750a7614dc36a871b1a66421c01d8039103e040c1b881d307e20892081c05b103e01d429b853b1a661b542998633007600e4081867913263c54286849b0eba003a081c633007600e43cd804f0eba003c24d8361059e08fc77340758206016c03a81d50e2621d43e1855d041e203c4038263030d08960d78b9b06fa3efc203884f13be32fc14d884f13b22e1c227838e83ab01d4081842f057e016c125810300ea075440d8225103a3efc2fb860510863f6c117840d06e510be081824b00b601d440d81d5044a20747df81cf041e05dc2f585f7108623bc206c3c515660cdc200424b80ea040c217824b057f17ac2948f8a849701d401d805b085e1c6c15f81031036089440e881f03aa17dc421822f049605f4611840d06e5092e3cd81af03a605dc646824a885f016c0818075044a207440f81d5007600e440d81cf041e06bc0e381d30bd60fc42fb8b9b06fa092a1d5c47f1ee5092e7df838f080e21344ef89d9197e2e1c227829a844b016c081807503aa00ec40d822504961c343cd804f0eba003c07486c10bea0f7429a87888497016c10785eb0bea1814074800f08f610fc36a852f0456207422d422b937a21e42e184bd05da0072112c05b00ea040c0ea881b044a1c343cd804f0eba003c02d870d0e36) (ReplayFast.packedGroup 6 0xc402982b72066395404c803d02a602f4030819f08e2386a04cc561093a1f0c286880a80a7079423680310036129c38e834f11ea02cc03087cd007a1274285807d0132171423a88250d9e059402985eb002203ba059c1e508da00c4253834f00361c7481680b3136e129c1a7801b0e3a40b400780990036129c38e85c5104a1b3c2f2446d894e1c7423644bb95521b8c55544a7813217242cf88251562117e5548c831555079603e834f00c6056446541a3869e006c3ae821a833f0d3c00d85490062006c2b084b90167112c007409980fa0d3c00d80c3186602cc04a806102a6068c04c81e5094e067c22f809900fa02540a9801b069e1c7447a803c88bf117c76984bb0ad614142a48030833f01f400d834f018601840d1809502a602640f284a71866067c22fc73108bd067e03e809500360d3c06180610166208c0d1809902a60794253800f08e200f46f18ed3191220940cf80310ac24462253cc0f0b3502660d1807d183e0262236c19f0562395204cc2cb1eb601f400d834f01860184619845f08da209404c446d869e006c15b855b0436395425e817708da003a22fc7290e5e02620d1c8230036068c5bd87290e5e1c7488c43bd802a2aca0d1c07d012a054c00d834f01860184619864103ca303c00d807d012a054c61981a283cb065458c41df80c2003a0d1c5990c8102ce1a7806302b2261a057c1e50061026657d807f95522ac43a48aae80fb01fc03e87290e5e24ea03fc07d015e006c03f8039010a209404c800d1e690266057834f00fe054c4c3807d0106006c1718c8880ff01f4057834f003602644858825016600f4239846d11de002403f882303be086c15b9118816702bc485807d069e006c1558e55043606540e488a50102303a04cc07d015e0d3c00d806100c602ac0d1804d016612ec236846f007a0264155845e834700340ca8825184e00f447784731e6502ce026844b04de00c4158892280fb02bc1a7801b0e3a23d403e803d08ea242c25e80610a5e2f6c5eb809880fb1c741a7801b205a02bc03e813d02a6003c4c3847100c612f425d850504de32f401840af869e006c0d1871d205a02bc01c86190e7609ba057c01b069e068c38e88f5015e02cc2df85c50b9200f423a83bd04de257425382e492bb09bc38e88f5007a11d44128c570132002c4118459085612e42ad887c877b068c38e801b077a127247ac1cb0556086a39dc07d001e11c48184619815e068c38e834f003640b405982e5123600f403e813d001e108423884a783ea1b6a24ec4750aa612e21dec0af0346209438e834f003640b405985bf0b8a1724225849d0a1a142c00787cd00fe014441183bd05ca246c01e81cf0daa07d43e1873a877b0ef438e859f06fa0e7c30c821b03960fcc214887d16c6129a30cc06b056e17cc30c8ae315ea1d2457b46198766277c60188f512ba1d245658ac10c322b5a4aecac915aa186455f48f5958e2b3c30c8ab88767005442841a3869e02bc41288f503460b941d99118834723d40d1893b9046446247ac0b3069e006c15b872f1e5a39540bb892304de06540d1893b001e208c225911900361cbc2b088f5097124ee0d1834f003601fc41191190e5e158447a8195034612e4286882322320adc405821b051e077a491c91b0436108417b81de923700ec01b82ab04362f54210490b869e006c4c384bd09760564282890384de409c01848f5869e006c47a808108e611bc042800f185200f247ac34f003623d410d8e5502ee22943c9807f039200f423688ee914b077c01d8037114923d615b8823104a4462477c00f013222b60ca81c504312296243800b01311f3603e8153119512be6b481cd07ed0b365e58ce1030a1f345d686891a5631dc25782cd0732258c4538dd7002d227e297853b0d0522466f2859691030c6c1e588931859163631d858d0b05047631d84770b0503ce3c389a7101101ee08e80f300f521fe3b88773114d21ae50d832b13f920668558a328fe3054c57447d19ace03023e5c43d09011f065598aaf1552153454886f71a0d1e563ca880a88af2eb44978c5b08ad1e9e38586d48f17279c168478982f6075a168caa714fa28e41688a008ebb39540bb81de8eaf096411f4751839a40922c2c0830b0917a6380870314390c960e381ce8383070457985e915bd070619281c114591d2e2568af309632b7c37d8a9c895b12c42568a9e8e1b1c345364739870238ba386cad914ae2b4c5418acf0ed60f1a258c6f509611b465558b0b155d1b3e7a09020859f1c6c16746cd884610a47ed826f04d2043c1e046c195a21bbc54a45478a8e2a6437d8ada8a3729a428d8ab28d5f072c7d943778e3a0dda2a6c54d155d152e2a58a990e022b9a355c7ff04fe1d6a353cfcd105914c629885f48cd30cfc00d84628c4734f453745e98dfa28aa298c531087a382a04ac34f01291796238843e8bc71dd487545919dd617ac2f784db01b636a47a54585866a0bea2a5c6e90dde2a722a4c2b3033e087229fc53f194d115e22b8a488a8f1b8c3778a968a870acc10e8267101513ee2129145085113ce0728e0a89a7399441744b18e022a5a256c6f715c1126e158842103ee09aa249cfbf175a26c424990cf1a822d7c640449395ea2bc47668ae2890b2eb44978457165243ac532445794f2436c547444f8eba00f2206c1531a25)))) (q (q (ReplayFast.packedGroup 6 0x1bdc6354371955e153452883371aa506a60d48371033d28d623e86d4835314d43e78db7006e06a20eec28d03b9099e18c8b2b0722099c4ef46eb8dd62a3a3c5cbe11bb228d2264cc650f9e00e468a437f94fa28e4534837f0f162f4c69644c78992131a4bac46112ea316259bc60f171d2cce01c80370fa5188e08583748113022400742f5898a385431182f485030a3c1408808965f16f438c8477136a2c8e29d82fe9633057c43d842a8837202c20d880692ef10844bb8ec305f12c0e14c8a18876b352c1da8f9a96030abc81a4af782be171434247cd8f9a1b52576c87310b92ba630f8a3a95c721545d942bb884a10ac14182ba95bf14dc6c34235839a1c5c11a4ad9867e405a564c00d1a692b1e6d7884c957f218c60689c4957b304c4ec4a9f8eb614d43b045558f8e1552540c3e71cc525ce01c803b07dd08361068aa687e30de41b9813907e1238e3d58eb48fe337dc5534755931e376a3a9c61b19b119961d283728937359c24d45b1954e2a942a68f248b571ee41e988628b5321ec5c145a18d2236aa0c9c19312e644b20e8c1d116aa1b5a291c47d093f165431b82ff8b3222942ca42378b562b0450885a9153d080612e80b7227608042cf85990b2a04fc31b8237007a024410588e30dbe1c543e485571bba288a12ec5b1156108de55880b7046e1c7489d859f040216640468b6d19d9075e01e81d7210d08de2cf82010fe244ea108c70f041705941864201a27611dc05bcb67156101fe2818fb9150101d630d8a9480c3208c55e8bdf00a60d1403a80610402082c007881f038e06540be825d0eaa1b5c3d189190a120bfc23f8237016e167c03f40b7810a054c2cb80c50282084405b42ff890214dc563859f0cca1682171c13f1dad08362a686548417080423e8823157a2f7c029881f156243942564207802238f2100c07500c2014c4118abd17be127c10087c70dba071c6c5800e84030d1410586d50dba1b7c38d81cb040e080401e82ff1ac1082e03a805310462af45ef849f0ea61d5403082e3087e003c0e3817c83f70f841b94075868a0b94105815300ea40040fd40758416054c0af834510462af4481850317be148c029807508fe35c440f8ac680eb351c1a2803d00ea0aac167887d0845082e1a28823157a240c28182e517be148c48c8053093e1d9456482ab041a07d410586d7039e02f406387a5007a452c2cf8ac7124a2afa564c3451a8e108456c8adf00ea1f1c3b180111f7907ee36a81fb0db901d6564807500792b7e09c8f5495b30d142108d4700a6003c40f843f08f62b243b18b6b027a03042cf8ac695933ef414483e100792b1e2568ab0957f0ef43e04abd805a00ac1d8806320761e8a256c4ad105502de21080b7042508060e58201081a00f254bca97157a108c15581f50dae073c3e74abd826631bc39b4a97885610940fa8ecb0dad2a2618b8a0e937326e454445cf8b3a165c23b85ce95171d24544d0fb105d274e2b789d289631c5c15b8214895b12b42584a818ea61b523c2c7bd0f0a202c53cc4fd0eb129de3c28563100d29ce0af85c5012929560e687170fc5292e1a985c1108d28be340867f0aca1732514cd430b39286e4398b8f08491d3e5d884e10c7617ac08587c70cf225ec3a7878f123127f623a8b0293cf2aa437a8aae93bb095c15d49d5866a366a4b7c5c5003625ba4e9c625180a39f24cec1550cf9145e68f8b4f133903fe0c280011d4e0b4c07f851682cf006c6de8087196e04d40b349c98ea21cc40e68b0f16d604f417e49c18df635da409c5f910262eb44b08741909a1d042ed427d90c209f443249bb8e261c6c14c49b7869e2eda204c625081126c675a8a52935b21e44234623997e253c34386229353006c78649a78eea2ea21cecdeb1551095616b82d301fe09541ce499d862a06dc5bf452197e21edc29086c89307205416282c7111a369c75488b292ff2e842bc431d863a23220a5c14b04e125ce12b821692df159439784bc92cf0adc3978d8092cb218c6b58e5692bb39fc3128d269277185c4e649238e5a2e4247ac5c311e9242e1e583050582008a47ac72b138123be2b284b69197045c3094081810a0204101800e914b164c09f830c8feb16f423b87190fe316540b2830d027e16623e6cfc50db51d7660d8e43010a2d8a39dc81706460b52398cb0f08fa073438881cf0ea23ec40078d5d1f5e31220b0ced300722dec33d868302220582176c8790b860bb2324c64916711c96772803c83b72af43b581da8d9f10e462246199b0a2a8a2f2c9e721fd15ae52a83cb150114161258c40894f18e4727449b92b23ce41ba446d94ae186c52a43c7839a2df2133c18b0df21dd4324409f858226644d08b3311fe2e4c78481f1013e0b5a132cdbd05fa0bec31c863717a9008e1c8802283cb1c6c14d41db94a629ac1e38a7e833f083c27340ef9c7a076a059cbdb161e0f945b5409988e2113425c407d80360d3c47a8053056e40cc72a803d02a601f4015826704b209940d0849b0856358409e80bd00ce3f0c04c86d30942150a04cc4b90fea2c0a03ec01b00a60adc1a790331caa071c03e815318ae23d401881ab0132386c238844d097202cc3f8842b027a044c05e40b38fea40a204cc34f00be1f3203ec02d005e15840d584510f3a1c9425c4053869e006c03e81e5094e1c7447a902d08da) (ReplayFast.packedGroup 6 0x5ca0c3c5c1162611fc6de814107b105ce80a85931ab905960a087368253207402d817301521d3c167803c823b2d8c36c4107991606ac0178dde81cb1e2c4fc8a3106362932054c05b0122039405487a50d5e041a054c05b03ca02a4027881b02c9041e38d8103185e1b5c36a81c708e2003c0c386351dc5039602d871b023a1abc5ed804f00b61c6c04880a9035200f408380e5103e206c60e82e9019204a2083c71b06aa171c63c8633041e0ba42f582f1020e19d406041a981220d5402d871b007206a42e38cd702aa18d440f85830a6204dc3e841a980b602440b9811d01521c6c027881b103e06a430b884a835300e436a8481087a04a406485ed0bee191a094c5e50e1a115c4f58aa913a22f640ed9078823b02a4048805b009e206c3d2811d16c604a40b241738b82021474c416599ee27ac5d6891482530d540418baa823b016c0f280a90122016c38d804f01ca31e42f2881b1f7e3d6c67b89eb0926121426080c90bea19842f940e5809e0392054c09100b61c6c027881b137a02a42e08f5b1d4207947df81031566047430b85950b2e059423e838e823b44344f58a69175a3c62081cb2f17ad02a602d871b012226f440d80a917fe206c04880a900b61c6c4de805b009e0794072caaf06e229a2054c05b0e3626f41aa8877056e38644cd85eb0bde31f461a8aff007a04e44db409180b61c6c40d881f012202a41a88877056e31f4072810305da266c70c85ef0bd6367c61a8429027200f2081cea11346172a072c05b18fa079415b887706a23a8438d85b90b7a307470c801f007a15c4491863d0da643a42f740a98122016c0818129015226d47f9863d16c502a602d810303ca024438d80e5055a02a4072801f023a082404882ad009e0acc120812902f9039600f8129103e016c08181e501221c6c10d821701ca003419282030c7a013c41f838f0b2d039602d81ab191600bc0b985b90c622f34072841482e70c0c02785e5098a206c5598c5b1bbe29445d68845174504a602d810303ca024438d81c7039602a208ec05b02060794048871b055a047410c81c70153016c027881b0252307480a803d173e1b5466182f10f4a13045548ab318b627840548b5f15590476027805b03ca179440d81f51f661e94559817318b5040e40f805b0e36013c40d8103003e04741a081cd132e3154564825f035504762628a7d15662a8c5008a3911022942081c81b103e024402d871b009e040c2e188750aca211c0f2811d0f4a2d8c67b8635156627ac33d8bad0bee45a208ec6d703fa203a081cb4d14d1024640f804f103602447df8ab314fa29a419b83c9157d03961d58c9681230244004881f00b61c6c027835101ca040c14d811d035208741dc801f007a18f44da41a986a2002440f805b0e3624d40d5802b00d23dd439b81630841040e1a8871b10f20bb400f81e50206087208ec09100b61c6c31d847f136a0eac801816481cb0aac07288790122207c02d871b009e206c0f281290239059640d8fbf00b611fc10786d521d21e942f685f70f8104a6094803d1c6205940d441298c7a061a072c2ab06a2024402d871b009e206c42381e501ca07dc2e5839d06fa04a479f8f43030e00f423a81cf03fe12e20fbc58d030e00f471881a9841e1aea0c3c00b007213ca094c1650c82050409a842481cb0d4438d884700160bb42dc80e502ca3a042c140e58562210c176800b0e36061c2f7820f01ca0afa081c935152d0246027805b02060dfc7d981af103e131440d809115e2284c57a8a63212e29243d4836c8123013c048800d00b60dfc7d981cb04860a9c14d8c0102061c6c36a8439089e06a440d879b1f7e207c0fb812904d621e40ab818719a610a2135c5e5157e29a2094c81f10363efc3cd805b0e3602440d482a705360034081837f1f66013c36a84710396300412181f7003e3914135821d052a061c2f28e29165204a47368e56830f0ac40c3426b9c8a131438d817f126a09ac7148879152d09ae59483910252339a0fbc04f10360d440fb81fd0776179413588430bda03245348abf21d639121bfc05b01220a9c14d8103009e207c40d8fbf0e361e941bf85730396092c238801f04360d442f28cf713da27ac65f8bad14fa446c8678b2910310dfe02d871b0352013c60087cf00723d22081c05b0e36040c5ed8039006e1f3a153c00d0e36405451a85730db60734264429b9036016c40f804f15660794734839c823b0e747348ab28123016c40d8fbf103e1c6c027800f064a071c5b286d70f9e0a142ab8037023a024414d8477012635741ce837d0a360d442108d9f1c150a6e02d871b064a071c36b87cf050a207c027801f0436085c14d830306a205fc1bf409180b6003c0e3871b054e16e45be8bcd003e02441a0821a854f016c38d800f038e1b5c3d28325009e0a9c04982ed1aba179443189ed13d632fc5d684d6823b016c38d800f064a071c36b87cf006e155c3d2881b1f7e207c0278617023a18c4153809305da357440085e513da2af465f84d7a2362714534411d8c2e016c38d8325038e1b5c3e780370aae0a14320811d114a007c6ae821b06a213d20d4c4d703510e767df839d221a27ac5d690cf15650e7683c884f13b22e1c551861f1c7e3304536437195220e7455486f706e113d65578aa9100227bc4f88d05131e2a9c7b28a9109ea)) (q (ReplayFast.packedGroup 6 0x24bc489838710920b0c165835f077a175c2f183691d420f1470f8a1f01de07bc696421f925e2eb41618b2907922c6c3b2894b2146087c1ec88410d361bb44008aab00b61a1c34f8aa487b32eb458d892f0792428c07b8b2909f2252c16188b112260e1c1ec80411156229c45188eb120e22fc4698aaf16561754696831b00b917560b58191163603dc1e482cb06be07848aa8edf1316091c49f80330f5e2e1c06a85d510cd0f6616a82d9063205ac55788ab16560f6234fc5d712c51a2e38b8ed082db1a7c0b643f984460fe22b5c2af10f6057c58c84291cd6401228cc02f0056184a261cf211ce2366a259c825034d124e034800b138e0bea228c70b01d510e638b80ea87b323ac0c843cd839a08521b8ca2322ce0bea1a6c68b01a2344472084c316390a6e430829b10c506d60da87b9079a354217ac9eb175a2a9c5598aa5134e2aa214dc29b0ad509362af8451097d08166e08aa283871f3c3ad41ad94d20e1c07c41218e32170c05a85651dde2074115801d092611c425f8c43215103be4de835302be10a4212903d04c200c408b81130d0a24942598020817711541b940b98b8612fc25e843907b102d639588750aca02e405a802f0a1a070a05ac0b90a32170c3958875108e159405a81210cf602ec0aa815b16f623d401e8439176a1e7422c40b58172170c3958875108e14641a1834d0aca206c40e8c4306e210e402d88f5119602d405d85990d06081401d889f1ffd02e628c85c30e5621d4423856510363a745b880bb0d0a1a0c29b881d05ea02e42828fff007a1ef431a861300562e9c0e140b98e5621d42b285c3108e14645b880bb0d0a0bd440e8e9d0d0614dc05a80b906860d3440d805b1f72232c309802b0216070c0d68ba7040a11bc31c8fa3007a2c546e880ef228d081630b86190c8600dc1268fff0f4a081217ac02f0a1e070a102c5e505ea081228cc56510ea1cac2e1801d11ea12fc21c851907b3207422c406f87b22e040374845813a404a40cccb5168d1d562fc884d0c361d544f1479184ce3d6a192c0871b3631c411d8455064a3ea429987628b63278c4c785b08bc716e400a881f0b821e44048c01500e617dc04885e28b231c6c16787bd183a330c2c8803c81231c6c40e8c7d183a0244661803d0f7a16422f1c5f7002a013c534807303ca29441e88aaf10320b3c66185ef103a3d6c06485e31551206600a881d015120063de875a8f531ea476647d38e3a315214bc319052e0f343da89648fa301740008e228f9f08947c1880a893317e424c4799983616fc23b88dd0e1e02142ca853b20211e462bc86408f1b0b041e58bbd16511e2e2fe88a68ea70df41c3837314d11d3e14891128e8b15bc76d470d82ae00f2367ca3f148a285437c8f2f1eb6291c4169083211215e445486c5810e313c60d80208397072c53446bb8e8a31b20b0c72b0aca170c40888471f2a058220ec01b115a15942e2841d097e10e40ef89c701851abe31c8eec8d570f3c362468f9dc2214228cc02d0ac6142c28c46758b7e006c3348cb902a636f45bd803c8cc321ec15b85651f39191e2fe8e088c83013c5344395872a218c78389f301fa25122f6c55b00790bde17b86dc8bd71f0c4fe459b822a18522c9c80905d61f4a2c6c81f009e02a4205458390f62d8c7418b63007a0abc40444b1832a12c22abc33f0aad082e2cc8595010a082a2b9cc7d0079020623e847f0101155e0438baa8a63171475e45218dda2aca1cec461073914762a289d48a3721ec13784250846057428bc2b50061101e4f689eb19762eb4877882d080e2132076c0ed026e0022076d151026e03b227ac47f0b290fde1fb82f883fb16ec0fe44f386160b0471b44d78f7a13263f180f31c790c761e5831c897318a4781440990b61022256c15f10f626da0fec33b03f9127e5eb847716462c9a1d4c4770751124e2b2887b0a0a2d8c6174485839a359419c83f689070cf44d64093827a024a22bc62b1771113e43a88468863057c19d8428882b3c8446181c91a85102615b85650e5e259c40887830f221e645e48c4d0b52057429d87ef16ae109a1ecc3cf1aa90eee1a181730b82021c6cd805b0b3236f429b81410c7d02ce38880b31ac9059e19f85bf02cd0ee652c86f514bd0ea62db849e86271a1c4ba41db860a076a04fc313013d01c62bd8070873b1a3c204438d905212b21bfc82903f10dc600686ce850b1bc428b422f850a1aaa06ecc85045d035e3de8b44801f0374007408d81ae003a033c08d001d017e02f800e8017002c03340ed801603b2004c00901d9024e0048092864b11cc2df859a857f051433e42ad962220b43788a2a854f248443142a19eca2a9a038cde92272161c62c807113fd0a6e3128a53079629fa14ccf5b148d09ae84b911a81bf037c00742658b2e16742db8482848711341d4424182be171433e4217807a1f1c617412f8b6e3082028c3dd0cca24f41d28b890846109408489dd04ae00c45ee8f1100a2003c11f812f0f1a14741c641118a1e1094211811104c600c2104c64520cd07f6043826483db17e43a941b78dce06dc47c891f134a27ac0f68e37036a148415041f7836e0c1c3738cc683eb033c59e41db91263ae20e7c5dd0bb603d42188b3483970a647ad41ab8582062c71a41a997d60b4a0c3c8c90722385a0b9c3430b8236f458981871366) (q (ReplayFast.packedGroup 6 0x3ae452c422184422b345478a6315860b041828cc483eb07d4718424790363d6c40e87a50f7a1f1c557803d03ea089e10f89eb175a089a120c0ef1565089e559822194fa2cac554421f8536013c67b41f5903617040428847094e220a0c8c41719161d6a0b6c55d113619ea091c2b7024505ae204866082470d3c796400f801e00c2084c15f067217143948a730036261c76e8083049a00c40898115123600f42ac8b7b0481041e2fb850f19f63c1a080c72317cd03de08480ec81e31e0440040eb8b120a7206ac1570ce63f4c85740cd868e2c62025c2b1006100ce1a88877056e1cb4491881f043a05dc0834007800e13245d683870066214448982cb1d6e2f8c00181f508a1001e2648bad070e00cc428891303c2001c8ab88da800f2eb478c838710a213e40038253125e0b0c447816d11b2012a019c275019a0164003892f175a0e1c78c885104a613e406a80eb129605ac01981e103161dfc0038bad1e320e1c42884f904a60b2c10f83d90af100ce5d68f19070e214427c800704a6229c161816d044200cc4b140eb800e2eb478c838710a213e41298059019a0354447892b118203bc04d83f512260b0c1e881f902da0cbc16a87f712c50356077827515e624bc489838710920b0c165835f01e2180407b88db15ae0da4181887b02be0f1427d40cd80b20fd4003817f01de24bc4898bad070e0b0c42884d7019a18042fe80f711b607d41b48303143e0f1415b830b09e22b1421c8d9b1caa040455b8a950d822272066cbad1e320e1c42884f9000e094c49782c3111e2364066800303c205b4025c96301d600cc000816b06ce0dac1ea80d48067001c5d68f1904a60e1c42884f91156241c45388e9111e236449782c3032231dc113804b01aa00cc0928246819b19140fa837e80b309d407780cd15e6283c02c80eb0799033606684c90006078420f80eb140a048c562441f8992174450083cd975a3c641c3885109f2001c129891305860c8c6868123002d040619c83cc819b132420f80cd0c8a244c5d6838710920d7c42881f50202114646d837e820321ec16583032266040450f437f800e2eb41c388511e3213e4129864501d6005a0fac007175a3c64129838710a213e413a892f12261d341bf83212146236c3bf81f50ba9107e36f84c91b4603bc22889f501d610e450240eb800e2eb478c8253070e214427c82210f15033643d855d083e175c07785130072001c13a8bad070e3c64428876509f2094c0758acb0bfa346c0668aef0efe3f4c0c5880d056e28b22ebc00704ea03bc5d683871e32214427c825301d61144502821f0bfa1dfc453818b0441114636f8b5281d71d9422880eb0cf21bb220fc55d10f62eb41c384c91e3221443b285f7100e14ec33d859f1b050b6605e80c10b8a0082124c15f008a2c620fac5d7002d040615b8545085207d40ab8661007a007c23140458aba0bac407889b1cd6107a003c91305860e1c16c8d2d04ea24bc5d68f1910a213e408080070d360114124888f0efe2304264832312c61d0c327836a8bab2eb478c80ef125e0b0c4b181f90e86252a185c321143e0c2c337424992260b0c1c382d9125e2eb478c824906d601044588125078a214408084d71a5a2124264832118be0c2c1918a1f00ba22ec46980d50ba22e142ea866f94ae293425691328bab280453e83bd056e13c643d8430899303bc558404592260b0c1c382d9175a21440808f191a5a03bc497804509920924458836b024a175c06a88d7117e13c2264c045020213e444788c109e1001e48982c3070e0b645d68851020234b40778007008a1324278c05d06462ac2264cbad070e214478c84f9125e0b0c45d88c111a6223c12488b106d60f542eb80d4800f244c161838705b22eb442881011e3213e469680ef12c6001c191805715c234bc5a140078586258c5d68f190dda1cfc489838705b2214408084f909ae34b413a80ef125e0b2c2648ae10efe0c846088249143e29541b58adb00821a4c348800689932eb41c3885102023c6427c892f058613c426444d784ea2aba1ecc645002d09d60778ab107b22eb43ea8f190eea19341c3866f10a224bc26b80590baa03dc758827502d6398448245d5975a3c643ba838710a213e4326866f125e0b0c44788ab02da2364475890712c6064413a804b02d644fa26bcbad070e214478c84f90c9a19bc4978913058634b416c83230202132644788ab1182241c3e843d9975a0e1c07787d510a23c6427c864d0cde24bc48982c30bfa2ac444788ab114e23044838059044234b416c83230fa108865d6838710a217f478c84f9125e0b0c1ec8220848f091c4a54275870e0b0c1b48eb104ea091a110c16d12c5087e5d683871e3221442fe887f09f224bc1c382c3043e0f644b1421f8d2e1dcc10f41f5884640f436640cd925e252c8518221019a07d210fc92f1b6a1d0c10f43d98bae375c0b58eb0843f34441b5416d84a63ff40b640ef843e03bc02d8bad070e0d7c78c876510821a6c89487d9155e1ef443b871309921d6a0f7ca0103de0c7c50f421f843e29f2077c21f14fa2eb407783d883df37cc5ba40ef975a07bc552887905860d7c40e8aa9225203bc557871312c61a2455687bd1bfe135c3b18a771f710f6642483bd19e507be4208aab043e0b0c207868712c629f455280ef975a2abc67988770c32) (ReplayFast.packedGroup 6 0x8f412d81ff044e09042df8053068e021431f8b7b0a5a02b425a82e504b220940d34259868e0b94113802b04be0964076842106f231ba11ec25b047a07fa0d3cf0b034d02ae05582e484d710944018420844f07fc2df81f500a609ac1138595048f11dc123427583be2654060426b83fe1d74129425b83fe11dc129c1f500a6091e41286a6816302c42cc40ab8156166211ec5bf0b29089e0ff8cc30c2e208c414887d14a207d41a3823d044e16fc2cc8a6900d633e211ec1ff03ea11dc2554227873e2e22110c27f13b907fe0ff81f5043b20a46ca420d93d62eb441688511f9507fe0fa805303fe21ec10b41ff83ea014c10b8347043a208c110855f044e07fc1068af70a02143c2e2815f20721a0c0178241083612d444f8adf0c86030412387bd13d2003411e424785ba3f8c59984710da605f40ef424183ea33b2113c347041a208c110855f02be17143418af70a1e07d41cf842507c200f429d8ced100d08862e2826f043a057c0fa8053068e085c2b28ebd03fe184c4128063044d08761108cd10439089e17280c106c640fc1bc4221868e18cc31a803d041a08760fa8053042f20b450f8703155d08362e2815f0aca15ac75e41f59d1e07d2103c42b04c60aea0ffc5c502be21ec75e8f9f084a06b463781410c8507d60298a1e835b15947cf856b1a8506460af853082cb0ce44e4414388ee16dc25e413b8f2603965b18ff481c71c7423b85bf041502ee31b88c2812f0cfc2a8409195d228f2046c23b0466321406c84d9006101a601b803901760fc202cc72f1da100b6167871b103a206c7ad881f03ca023404880e305da085c0728059106e05943d286d50dae11c40e38191005a01a404b8193005e04ec03f814283273ee44c94097809e44ac7d1809705e217bc26d8614805b02340718059106e207440d8f5b103e079404880e502ca1e94016802b0f4604ea0c8c1531f1a02520b2c2ed0322013c0b28ee31e7e3d0c4d4419185da064202cc81b011a038c17681e50122207c7ad871b119e016436a87a500220596534810d13da27ac65f80ef04d5016638d808d06a2211c07188cf10360bb407281e501223d6c40e84a502ca1e940c8804f14d22acc086805913d5064655a8aaf05ea21820b2c08d1036039438d8351103e207436b81c703220874158813b0f46140c0a1c2070ec504ee38d86d7011a081c3ad40e581c602341a8871b0f7a392443b8dff056e128440740e3811a207c40e871b01c61ef443b8dff056e268c2b8852b101d038e38d808d01ca26f40f2809110363d6c0948a691566016448f8a011546294442a80e28253004404640e5812207947ad881b103a1c6c07287a50daa04a430b905b20f2217c55a90670eea013c53490eb01922e54174848082530794046813b14a22734094413b811a206c7ad89eb048204a60088a6881cb206c7ad80e5009e29a4086824113d50436596914d10c103966b88ab5077a21844f8898f0419024604683511036207c167871b0206024452589bd0b8221dc557820b025211f423f83bd007a02140a98597018a03040b2810d0f4a1b5c0e381ff00be10345a0825b00220f02048c71b0206023440f881b103a0b3c00f80e508fa11fc01e8033027618f40a1819301221e9436b81c7225617d42f78fa309b6166a048c81b15662abc048810c8327207440f808d0e36040c00f803301ca11fc167803d03ca04ec31e8143155e11f45bb808b0bde071c2fb8fb30f4a04320a1c157028500ce4d18032827704ec0ab8639028716e443c86c68277206c5578a0115662a9c5528a9110821dd43aa410d9036207455988410eea1f02072c71b0206023440d81e51eb60b3c5b28dff0db61b540d787a50f8e00f417f85b901ca2abc0088a691a7604341c3909714c60db4509410d8276043403589d90b3a2e1c5d7413b877a29a408689df13c632fc4c78f8f13f2293c52b846d1bb5043669d8a010766425c1b68a6281cb2e7c31e8b77172a022a046c81b103e2074167871b011a37fc36a8aaf0f8e00f4072810305fe16e42e0813b021a18f479f897c81cb1c6c04686d50f4a1b6c0d781e51bfe2abc10f89eb175a094a046c81b03ca207c7ad881d0e3607d404681430fc606bc0c9804f156618645288a7d058203941c88f17123e2eb44898963109e3aec5544143955e050c3d286d7035e064c02782750441064e5348ab301de247c21d4143844e2aba046c1f5059e1c6c23e847f020600f400f808d021a18e42dc84a7011604c40e386c710723fda086c1e51036207c557871b0206007c0728f5b103a0b3c09d804f021a34ec5598df9038e064c04881a9057a3d9a09dc2a1077a2acc2d8842e821b022c072804f225634ec5598df91f46024402a80f8811b0b3c01e81e510361c6c3de87e3038e022c253808d009e18f42c8912b07d6342447e8614811b206c04584a70f7a040c40f80e51eb60ef4559813b0b2e20dc086808d168a36a47c9410d8ae20a547d18069005a04342b38143100e0f143b2904f13ca226472b8a7c8277207c7ad881b1eda04ec7d18055093634ec0d641f583ca0b3c38d8355048e1b5c0d781f519ae206c5598a7d1eb60a6c48f8f1714a10a6e7ad8bad01de2c6c534804f002907d67ad8aaf03ea094c13ac9df197e294478b8a7c84a7206c7ad881d0442013c53485e5156603bc894891f150a))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c45741858662158c2ae85450a35060e2b28eb31d7905be15b88e4829310843ff842480bb0eb45134001841222f446a8b1b13c6263c4ec894713be385443283cf04fa0e440208001058a034c16a82d30bbe01740c1814880832c6c4ec894710ca0f3c13e8391041222cc46a8dd70bba010407c82c701a505360f08391103a21040538aa71556280420780150fe2053418d8b1b03aa1a3c66a89d913c627943dc87b7079e16bc5c3898f113200d450383ff121e149c013829e828f051c1e7886882970e444ef89ed1636213c0a585fd04a501be40e806e82c3294425480fb8796076a037c0fb1556016c5528a7d0722212455491190d0e058466b8a0100de294449983cb0ba63c72037ccd71402078443a868705ce3a8c2cf85c30b722a445518619040a1b94037846508c20c4c6858cb104f605bc0de416190924464554805b154a03ec2fd85fd155629f41c882cb143e387c05a8c3d063206d41c98a91111e228c460814b13da38544628f22829712e43598d3681f72aac02d8aa514fa0e4416588491636277c4ec8bad1a52300c65d8b8709721acc07d876510821a6c88c887502c22a44372814b030a3a8c50f8e1f063206a47438982830b2c6c4f2889913be32fc52888531a4a0d841e5830519ae2114500416190ea29f42e1820d02c20be41438a5081f72c6c07d88408297167c2dc8e97154503ee4ef8cbf1a522eb4555805b10921a6c20787092232287c43a8cd70e5a280407d8a910b86211c1a08a5103d20a1c30c40fb8722277c70a88fb063634a4384868713ca226437286a1118a03ec221818d030a2214484814b114505f61a8871b108d002e2e3805b00420d4c49289bd02be0314144813f02fa002c68c42ef841e1f2a15dc7bd0e260cf43f180730eb636a40ae8787009e210c079883f0c621ff201fc03f05dd0a2606383bf0d06146408a8aea83bb055404180c482fb21d42e389bd02be0d4c062817d03ba358409f8429100a3e7a0eec35302be21d415d895a82fb171c0af8353018a249443a80390aba256c7cf86850a6614dc6cc8115087e3c3c4e34113807a157431b87e08017057c04382af163210a4611811303ba0a240be800b132908ae31b83aa81e71ef43f18dff01e638f47ac8b60814f029c02d40b98e56159410682ed0cd608ac00e86370c7202e4712432f85da21e42e18483024a1c64076421f83ca00b419b821e84571cac2b282270cd608ac29b8c2a817302e401e850d17690be62e1872b10ea211c4a9833d01690a1e16083cb09dd03b619e83dd01ee0bec17c83a301da374454081d8824b0cf41ee80f705f60be41d083a301da0dec1438cee821b2e1c4a3886510c209f42ed85dd024a147c49c40d1928e3d6c161881d103e15e4700894d03ca043469c8aa50e7e186c2ed85dd1ec209f421b80d11e361a4c5904041808203d4069430b93d603bc7ad4309935e25342ec87a8844f0bb409040a98152016a104c4b904fa2c72086c1e500b502a640e80a7805a02a2048c53705fa05045ea4073850e1e22002cab5000a089c4248883009e29a4039914d014e1cb402d881f012203bc48f89eb1e2e04340d787a50fc6409405440a7809e383a039c04f14d2379c0f28072800b2ad43208209223e001430b8ab5044e0d7c1e48309229a029c16487a517fa27ac5d6892f0e710c2655a881f0af2295402d40a7844e0014104911f156a029c8a6881f01220c1402d835f0fc603cc0d78e3d16fe200448f87651ec5082655a873f103a1632002c2090e7e0cdc1848a69000a3de411342098412447c184802d0395082602d8ab4800b08240028ad4841308243ba861f18f5029e0538309809e2ad2053c61714d22ad4053871b1bcd0bfe38c8c2e820b02fc0828fa2843711d42ad84bc8433086412f821a85eb1cbc20e42f183160b0418382d312d6244c3be81b685d31c4c3de880881ef0cf45ee83dd01ee402202bc31f102a1a3402b42e18f5a2c720dec8b311e206f2167c1551f1a02fa15ecb8f15d90aee580803c826304c417d429d80ce31c214dc3e711c105260a68a070cae13ac28a85af1676052213fcc1d16c63dc401e426b990626e212dcfcd10550966899882e84a71dcc3b888a283772eec5168da514c101262d78309058227b44f589f1197e2eb44c78e1d0932214402483d71c0a06ec63a42479bea2aaa103c87906a6057c472820684830c144648cbf03d1015e0c58bcb175a244c71382d7114e015c446423d9fb6108a113c9d71505083666b8eef016907fe2028dbf144907d65d68ab3035b1bb4426409385fa024c17c419d8e5e12d20bbca5114d21fc44e640ab84a607fc0fa80ab19da0ea2058c15f0b7e06b475e40ab81560e7c0ff8823044e16fc52881f500a60d1c41282e104820df41de86a708ee165431f8a691e6e083449d40ab83fe07d40298247068e05dc17280b1005e07fc4118227077a16fc0fa8053105202ac2ca85990c2e0214056819d04ea209479986df047a12dc28684ff04b21c5413583c51f521d64203886484b321f415d423d8aa6158401e91270e690676225902f096d05de058802f00a612cc0ff822703ea014c0ce8177047a1a9c2df84770b32421c042863e8483054c04280c0847b06740ff85bf03ea014c59386a68163089c0ff85bf0482096c11e825902a618fc0588b7a84b3096c0ff85bf0b32) (ReplayFast.packedGroup 6 0x2a940008a51103e28e418288410d121dac4998ef90c322a9c2dc878c8083000402487f51522004450f804110ee1c4c5258a010026294440f8a39060e0b0440d8ab30faa0fd40148aad009e2a9440e88410dda1a2437f8e1f035630dc4d0809f11fe2e4c0d882d31bae0e5c02bc90d03e501060008a5100921fd45488011143e00a4556804f154a2abc3828ce3103e207451c8aa9058222e4020868906122662024c029155a013c552800114a218645518049103e28e416080571036089c7778ab3154e2ad42d28a010de632ac065881312e1015e0008a510022207c51c82c1009e186450f8029155a2abc2a788408093207c548800114a2013c30c8011143e00a45568a39103a2aa434486ff03561bb46714029903a00a46718049002201b409480498052338c554804f0002287c0248aab00de2abc02b88790f2229f202bcaa900922aac02b87c70f9201cc40f803d0052338c50f8001009e01bc55786f90eea294451c8e1f060e099c3248a7d06fa07ea039c02919c6012455580570f921f1c01e8aa9143e0004027806f155e1be43ba8a510442207c51c8e1f060e099c3248a7d06fa0d2446f40578002013c0148049155601bc40d8057047608cc11c807301ee1b5c0c9836900fe1d6448c883b1f161a1409a81d680ff135426c803d021a022c25340578052338c5548a1f0002013c0248aab00de2abc37c877514a2206c3ad87630526140c03f8fb916821e8c38c86dd048a098c54881af1eb60c1c133818b14fa192410383991402004c04f81f11d0e1a8c02b88f880df1ef443a871314ee1b5409286d6809300a467186b9009201b60378f5a809300a4671881b112a21d4554840f143e1b9c00084a90d7229441fa881f017228e40058e1f15220b0418382f114020e641cb8013013e07dc5e388f700da2dcc27b8f008053013c552873f000229441af881b15660ef4553810f07ea004450f810309522074554881f0d0e28e470f82c1060e1b843f882f107320e5c0db8bcb175a244c2d089630d3210cc2bb88a300522404442895102ea03fc2238229009209f2081c81d020504960398fb90ec5040e027881b15662aac3f88aa7154a2aa409281031e26373c3b280b5816a27aa081c00114a2013c552881b15662a9c555810f155204941de881f14720b040088a1f060e387c0d4837d02061d4c11c80730dae20d441e871312bd04963d287bd03da1dd45574103821e00440278aa500020f141ef834907c2408c3e382ff0aaa1b745518d710205043e40d8ab314fa013c1de800114a21fc460389eb175a2c6c7ad410d9eba121a081c45d13a503de71d86d481db14ec297867c819715bc3298586816b2eb45d440419a2e30da000c04f154a043c40d881f103a3d6c50f88411c3e01040008a7d067a0f747eb8bdd144606bc0e9806b016a2a8c065832f10f2008454880f70dfe0e8c24989251402388418f80131cfe302c0f840cb809e206c559800114fa20747ad810f143e210440f8e1f00820cf45ee83dd14463f5c0d781d3016a081430c8aa505ce0d7c1de8aa7021a27644d38851155e0df443b80f6816b2acc55281730fea023c0338a01152200f418f80130dfe08ac0f883bd154e23e45d681f51752400426f8ef08003010440f810f10362acc4208e1f143e013c7ad881d06be099c557871301962804000810304fe2a4404786ff118a129c4ef83bd16350006559804f143e099c557831907220fd435c835f0c3208140008875016a2a4437f88c50c9223243b286ed078a357c65982e881972acc55787130d7205cc1a18619040a00042e3844e80032a941de8aa7163600044ec8b8709723d82020c81f021e206c55988411c3e287c0278aa51eb62aac37380cb14fa01bc1c883bd1636249c4ef89d90ef61df470a894700820c640d4861d195a0eec40b82c7058a2ad40e7404190362acc0658a7d009e2a947ad806f077a2c6c4ec8947170e043c50f8841103e387c500831f0fe20102065c81b103a043c027911910ee03b409240019bf62c6c1c8831913b207545c389470f6600042ee85db0082082406584cb03022222087c81b068207a411a804f156600440f483ad0fe22a9c1de8a7d154a0d0440f8f5b07222c6c0a681d513be27641dd87a522c2300c5c389470c323f042018865126e17241e283c3021e126c4c343ad903e28e40f281b483d320740f291188087218c0f48f06807f010c01f43ab88e600f206ecd5d01b90ea63ac869d10150e8640486671015076e1c881db058243c21c9c33b06e10dfe3f587ed10f61e5c5e48b8f0c2205742138fa90d010de643d8e110579040615b810086db1594390880686d7003c3ac408d90f63acc42e85a91791003e11c8233011a00f426a8e73001d0da62848a78809721cc5c78a1b0846057402543678ef62cea1b0cc250a390d562d68d5a8627350c46141bf856e2c620b4c169037d02f61a7805f01790be65b18fac832f065c3888f7685b71ef440540f58dde333a020cb1b17ca0e440d4838305b6205c16285dd0bb6075407a851f00810b5652d882504d504ce56e886a815f15742b1887b0d5a09bc4c2813302ba2f54057427b8b6e09ea14fc0f10f7a1f3a144c15f066a0e7c1ee842510f625da13dc4770e2a326c29180670b31083618883cb03d23b0460341e993e62264417865107f906d60378ce2831b)) (q (ReplayFast.packedGroup 6 0x1c8c2c9880905222de214fc2b30f290a1e14f828686170b141bd40e987ba0dcc7eb8b8908462e6c0744287850e00c2034c59f1b7a01fa014c037005201a2184c87119950c1e18287c51ee10c16135823b00790bfe18f806e85f717a4515870715390bde17b859c85f312bc50a42f5864629a40038a1285e32f5417c42ef8e2a0fda176c1d307ed0a8e0e7803c851b3c8414689d481d7056c124867c819f03ac1514041819e010210fc70b043d002e789800a85d300ac46642df8ba2190a16ac5d10c2500262e8800885a7174427242d18be62a92166c5ef15490b1e8958aa4858b42b455240df81be2a9215dc4dd15490a7e3068aa48527179c55240db81b62a92070c0e11549039e0738aa4850f182c552426b8c7a2a92133c6351549098e3198aa484bb18c455242498c122a92122c6071549090e3028aa484831384552423b8c762a9211bc4e3154908ae26d8aa48453003423e87cc820f141c08342278796090210fc781053d086e2b7839c843321ec124413b8e2a04ea08bc1170c4500b6016807e83f70cd4261406983f601a2104c33505e9081e3978674840b21cc1da407d8e3a01f2100c3e31efd07e62a2839283ef1c5410d41f58e3a12120f8c33116490446735811083df1c3c121416b90e605aa0f4c7291db907961a2890281331c3c04c41d78e5e19a20e7c5b71f49003e11d800e814f0ee405341cb93ce01220e0c621053106ee4e18048836f2c2414c41b5889a22820c0c01b0b8a07740c041a996c63a6a0c0c1cd003606020bac01b0e3a05d20c9c7a50eb1061e8ab8a3883031c740ba84630e4905f65858a4482f317d4552417787d20bea0bac1cd0fa6086473b8d6882e7230c6a181c9010e0cfc17e41679b620e32002c99500090536135882f05aa0c5c505406d80da2732000c001037504d600081c0825300042e74125800228ba090c0010e95043e0008236821b000410040b7800202da081c00104b903fe00082de81ef000425140f3800244ea077c00103f10346000835c817300041ac40a980020d6a053c00114c1027e000887c813b0004413408b80022b0203fc00115f501ce00085cc80df0004508405b80021cf202bc00115f9013e6f183e312fd01260008ab080672704527402d800209740b38db0802b0bbc36a40138e5e006c2e28ed280170dac3ad400580be3e8a000c81f000229a400a8ce31472001c4f58013000a21e40058b1f137620740be80a7005a12142dc820513b50056009800b00de12240008a6910363d6c5598007137e2abc2a688410eea1bdc3ef8337005a2c7a009c00b000a000453487d5103621dc3898ab31472001c1c389eb00922a940098aa7002a013c5c281771496276430c80d08027207440d8ab3000a002c38989bd140201bc0198a1f002628e418f800114d2001c47c8aa91c3e07bc37f81f1122e06bc4cf87e30b022ab2019c06f091200140058713137a007c40e8032809302a440d8ab3000a002c3898049137a00045348a3910ee01bc2448a1f00ae03cc55688411c3e07bc37f8b8d19c1015e024800b0e26001443b806f091200042dc822b0c622f34423852305760e3a024c81d014e0122027c81b1566002c00288771472013c40e8aa90e26211c0008a69070e0b0c0378489003e280401985cb0bc6387c50f831f0351013e0028001009e29a2005c05b103a206c0008a6914722acc00389eb0016191402b806f0912001488c800302ee00cc1dd801e80af000453482c3155601bc2448619154635c455a8c5912e21de44b1400b80e62a9c5558ce3109216e4002887900de122403f8aaf103a3a840058a7500ad01fe67188490faa363a02bca01000229a46718a39000e23e41c382c3000a2a9403783f5155e207475082471552287c0f78e1f00260c7c48881f112d625340d9864b1bae015a039caa710363d6c5558aa5154618942b7800114d2338c003897100de122400284611d2e167c2c5806b1c42057c1a980c5103a00844d1889480df2a4440e8005000229a403780730116016c30c807f05da206c1de8f5b1566446400383870faa27ac553885101a2276203fc81f000229a404e807f0af10276045872b1ea5022e40f800510362acc38c807f154e01bc551800114d228e42bc8007039a27ac5fd8c5080ff00142e1848280e701bc002800114a201cc40d8ab300fe0bb409081ca80ff2a8c0008a69154e0c2c60c407394a23d4c037805b0c3200140008a6901722ad41238ccc80df00140008a690b7a01bc750881f017215e2037c7f51ea5013e1a8800280831a341a640058082206c559800114d2207c0278a3914fa001c1e4894113d60b44498844917b2185c00284970b820a1a036c00713d5013e0208aa68093000420540419eb601046718a7d000229a40da80ef13d60124557804f1402171c40e81e51552294410f8775060a1e32027cce3000229a40778941123e0e041e4831b07fa013c0f28a50809f0c6c44b809d12150126671800114d203bc4a0891f008229f41d68cd714a20c3c5008897121602746304041800229a46718a7d0792287c40f8a3905860c644208e1f030d00a60bc8756800300a440e881b15661bb40208001009234e4528804f22c22a945568aab143e2aa40f686e71992269440f82cd147101260208011009201b467140498022043a020cce3008229f40148aad009e) (q (ReplayFast.packedGroup 6 0x21c419c820104323f4c01e855d214108660ab83e5085104a610c814f0e2e0da415b8871086e038c23b8be9171e04a45b1880f06ee17b2094cc390fde04a221bc219029e1c5c1b482b7086206ec0248db1105d08660a7821906d20adc38b816b086206ec02480b715523a34548421986d20b8c1a7821888670d24213437986d2055c12282cd06f2036c5e444318672155c00f8c54885f0da443887bd0f061a2a0cbc5b7032d053e6f0802f904200ba012ce2d0caa195c2938025029d03f607e814e85d31514162429385260904174402f955e208c01743718a8a0dc21f5c36907ba19921d5c55706d500be55483eb085e00bc1b484310af21d2403f8db102a7021c21981531bc60eaa218c02f085e0fac37a843114d110ce2df8b1288630da473a836a87d72aa401781030e910ece1918a0c825f28041918a38814f20ac545882f1512029a025c23702f100be410842f07d60da40178823025e012c0fe80b7039e10ca097c3690b3e0804028815f03fa43941d98859087101462cf80f3032e02da017c42f06d221cc017804b00a2057c19d8c4f010e00840978545086236e480d41978d5e0a8a028c42f005e0144411843b0955014608683ea80970fac1b4887301e60cec4118051163d00be1f5859f032e10f4017843d06d20ce443984370cf6183c0258f370a8910f61b482011a8510de1b483390ab2157c21b443b9152287a21cc369067221cc33f86850abe14b421bc545009510ce58f80d986d221cc1a48b6f0cca352c06c41b586d2167c87280f300360ecc1a781b4885f2abc41181bb161a2aa21acc36910e609141ac825d07de19ec27e830a832f167c1b490e5032e03ca04ac34f01290fae41083ea81b3036432c441f95c62ab21f5c3eb00ae20aa0cbc19707650fae20f8823105e0c0c5578749147e25b41f5838c883f208c1bac1bb105d03661b483a507c221741ba80d90f1d10763128a928823206465542d389fe0b4a123c24712c5102650f8bf315550f7e279862e86d320841b4804883131a243b7818886d329f455483df06d237345538409143e221c4e0831114022a44528833f0821106e5698dcb15a110265548aab0dc620b485f832714a21024641418983121a8a188c311110e27046e6882f14022a4450f80e300fd10460e682ee881f0c0c1f54409805a287a1b4c369009109ce8a78a7114821eec4318273074d101e6a28aaa86d320841b441d783ae0c4a10dd0e5155a2aa45558aa315221b8c10d436990460da45548aab030e35121b4c36907bd10165548dcd143d0da64118a7d030e0da21ffce9b039a1e945b1830115b201ac079895c86d30da45548dcd105e287c1ff90e486d320bc416859f0dbe127c60e80b703fe31f41b444038c4a2a8a1ffc7150aca21bc2cf80f307fe006c4b78b63097e11c4403879708b10ffe38a85650b3e03cc00d896f02aa12fc2388c430d090fde52786fb14b10f7e41083de87e328640b989fa87df09742ca43eb8e3a12ba115c22b0a210f9e1948a0087c71a2459843df904601245578aa90dea0f0a1ecd0e507190f5e133803c879f28740b98a4e879b0ca450f817314010d6612e83588787061c416412d825a18ba1e0cacf0df62a521c9ca3b0c4a1a52141ca370b6627da0bac33f02e9084e15d8392827b06540e28f1105fa084c09e828307dd024e0e9809286cb205c1b285dc824f049c533421584260854397801e877f08ac3b043bd846e1d621ddcdff0f0a34c416d42198e2e0adc25688ed04322d8c3a786391cb90dee1bd84ac875b001c7c8415382a60eb21d9c87307662cdc57b855f171d0a4e11987f306920a4c20843b98b760da21cbc24105d20e5a1dbcd5f1e261d64120823704560d2401e8fdb1a450b863d782e0876b2d8c36a41a38f8e068a04ac15f0b8a02521d9c87311ca21741588d4a87331d64201822b00610da66a188908017039c7e9800a80fb01f402c425190c214fc32a418f8d421aa43468251031d0b8e15b8bc910e20e62134c63709e906d60af88730f1e3b3c0c688590be20aac6a182e2832f057c3cd887304d21e7c2848368812b006c4c38095032e013423881b48417020410543ad810a16fc04a4269856209a4472439d80361ca42ac85c5130e2dec6874399876e06321cbc35b04820e4e1318cf081db19f42b4852901da1d7a1c7c5bb0a450e061158cf086f721ec5c783b7074a2f2459b856318de40147d3837885c70314171867e86e717dc678436b95f220aa147caf91615068e120875880fb048c39782b7051e068c3e1807c86d321cc6a5868485a3038416841b7905606dc5ce83691415022e045832314050da61918b0b141d0d661228cf0858b288c1ac42b9858a0b3209bc1370601097e01d80390f861c2c7ec87a70ea2202c23d82b904be312c35b402f918602da015c02f00560b521aec47d087d09fe385827e86b7090c124803086b33a9401e435382ae2d8a1a8c87b10ba352c331865f1d660ad429d8545084d0d362ae853b100d040643d810085170abc145880c85d7090c124851710f60bac408834909d10d16073826705990d0e2ae82630d01095e12b82a907e10d06393803c867b159467f432f8b3e3cf405b431b84de158c3f0430b887a2602183c7cd061a023c0f8419f82f20b34280819e844b00f41018225061508a61148307188d02f60ac80bc8633) (ReplayFast.packedGroup 6 0x1d641cc83bd047209041d18dd2822f28e4534818b155620b4417802b1b62045c52842158056293a105cb99101100ae003891f075a1af45bf4009801200aa102c00905a907ce00482f483b7002429041d980121b3a0e4c0090ed1070e00486ea836b002436641b380121fe20d8c00922310546004815081ff002407f41ab80122e9a04fc009013d06a60048a6283170024559418980122a820c1c009158505ee00487a082db1df41b340238046028c809416b90f63f4c40388090aba2fb20b1c20b01ad04ae00a82d080f32e1c1e58c0710c61494095857f00f1053e7038a7a82870f2c0ed41378eca0eec37641318e2e1d9437687bd11d904a63de85650e2a070a08ec5650e2a201a08bc103040e01fa074c87b02be2c0418940e1856e259c43d8339043208540e48f2b1a863cda005c0e11b52002a06cc25d0b6e1594651867d059a21ec65440d784ba165a06ac33f03ea0602065c6fb15210276004809c814b08dc1ae408d84ba1f6a02cc3a30865014643d82b7067208640d4402f81ce0d144ac835a80132084411814f00b2287c6f080a5155200bc1b48de10012035c3c1887300b2014459b8d4b056a035421584272166023463783f301520ee43f78cd121ca20ca046c3691a960ad459b88730f06035421380cb06a20f943368fd3011901466f080510b3e20ca06bc3690f060362065c36910e60d44341855d0a8901463c1836910e6217415e8563099e19ec0ab85a708323482017c04900b2287c01780a500a22aa2052c05912da3712028c009106609141b4859f06b203cc0c890e4805f016450f8aa900a20b9c0dd8369001221cc017815f014a0d7c1d287271472032c00c8aad0582062c37e836907ea212434481ab129a1db4488825481970da40af88730b760ee46a1855d113e0232052c051155a0b9c262800906d200bc0af809b0dfa06ec3ea805907ea1a2451c818b14d20a1455588330b3e02940108a910196035c47c891f16fe225c0d8806b1bae02fc486805517f2245c4cf81890d4a12540f940d783161a245e5891303121a9469682d7088a0e1467287f68197258c4a6891f1222225c77982d6814b0da40af88730322159438a81831a960dfc2d1402f85ce06ec1b4800910e601640548aad014a0e945c4802f0aca20cc2cf80f3039e350c01e808d164e2cca052c2e7098a016400e81bb00121a24534885514020a143a2802f15562a8c2b287150285014602c8a1f1552014402c8c6300120da40af88731066167c528833b160208140c8867f1a864392048c33b0161014602c8a1f155a280400480511552016421d801d0faa00241b483f50dfa00bc419859f01e63b1451c8a691c3e2aac16180910aee15d4065899913420fe447f8b931bae37c416b890d014a07ca065c2c309121a2435286a308821db4477844708ba25245c588851356088c0d988b4812329a41618aab0d12091c4a689a513322e2c352845d088223ba028ca5115520fac1b483a500b210ec439802f0aca20cc0288727051605745e4402f80b210ec05b88328013208c004400f820602ac6d84009809220840048131005e00240dd800f020636c43ae807d880e2aa2038c1030eba36c2007c3750013208c4108369029e21c402c8de10196003c03e83a507ba24f41f58e7500e2367c20b843b0e4e109c15a823f1736403c7a68009022e0c243fd8c1d0811003e065814f00b20da43c1807d074a0f7449e83eb0612372400782390216340406b8fd303b2403a034c59f020601a45898087067602446d040cb86d2053c43880cb023a0e941ee893d07d603a419d8e9f1b3e0c04393842702f60ad411f411d9bc22be402c857914de28cc50c896d1065032e1b4814f00b21e0c03e83a507ba24f41f583091b92003c0858d0101ae3f4c72f813680fb0164205407186d221c41d283dd127a03a407080e706762f240b18309084e0ad4143405990420da40088059029e086c1b4816b05c6208c0dd807d021e37840388ab91d1a2a4a038c16d0c4a15bc0da814f06d2086c0b5807d00b20b8c0878de1056e21c426280710e2e04a465880cb08ba06bc36c811d0f4a0dfc0ab8f6f11ce0f142b18b8f084d04a626281bb025233a4537412986ae1a2452c812914110d5e52e81291419032e26281bb0ade043c065896306f60d5a038cd390ca601c20b6c14f00b2086c171836902d6378415b887100fa208c12281bb00e60ddc38b8c7d02da00f4133837885c70da443882e286f7247c5bf83f710610dde8728376836b01641b4814f104606ec2178de100fa086c0b581b506ef151c41840d981b20c242ae87bf1d65086e6f0807d00b2208c098c1bb043901666f08369029e01f402c837b026205ac10d836910e20adc19c821902d601f41228201007a157413180f68263053c6f0813106ed0dee803836886ef0da48038aaa826301f457c8c83155101660a7836906720adc43880591fa60f94098842880b30ddc3c18369056e21c440680590d3a3402171c15f06f605ba094c3d10821032e31280ca80fb208c4108369029e21c421e82e300fa10dc094843f009101f60a9807c887f151c6fe443d886e040c094845f009110e62a3882a886f053c21b836902be0b8c1a785bb040a133c15e443786d204a40a7816b1bc202dc5548aab025e327a074c369074a03a21d9c3b314850dde1b48783056e)))) (q (q (ReplayFast.packedGroup 6 0x85200ac18b147200ac021809d0e42159400a85f70016191402e882f14d2008c017405d8e4221ec03f816319a2185c16f8aad069a14ec3b28967109a27645c38dcb10ca01740778a708057062c02180150bee002c51c857b013a12243228a69105e001c1c189eb105a05fc015806b10ae18a401186271556001c4f585ab0123024445940238136008a048c9690b6901ae39085650f023f4c1b6880b039e08bc01e402b955616dc378802b00d629440708a1e80d70244058834f142d005600a806b10d903ae0a784490dde1072073ca7114d62474533406b802a095400a806b011b2aac2c7818880d7005402cc04314d220bc05b8029955620b437786f100560f3a00aca390052005402181630136027439085650c8a3754017c09d044629a46fc8a7d128201ec1e48e570f023f4c7444029802a010c0c88162802b28e404e8043002a00a404e8a691baa20bc011c00712820b0c53e8a010792008a014c09d1baa010c04e801514d237e400389eb105a00a430b8bc2805300542db85650cfa05146de8007128217941fe8a870056293200ac5b70aca21ec75e867b02ba350c3ce82af0679002e024809d0016010c02c806b00520054017810f105d00be0738267007202740178565068a090c124835b0f3a05e4046801d02520264273408d8e160acc0d082db07da1ada00ac0290e162d8c046801504920d6c3ce819f041600f200ac08d16c604ac035870b04c60052046cb63005e1c2c2b2808d06b61e5415482b3196617ac178408d8aca03ac00e8099011903ae2b98ee504c6084c0e382b8805300bc035870b02e6099c07380eb068a05e41248d7d08a61e7435b81511bfe00a2075c15501ce099c01c870b0aca17140f780eb0cfa1e74121835b12b20fa40cd82db09ce05e20b9c70b16c605cc0cf803d025609241ad879d04170aa44048671101504ae5b1870b007a01ac00a812b0e161e7412583a0833f00bc035870b0aba098c00a824906b61e743ca825f0337098412b4015802a33c20b9c5650b8a07bc046c5eb011900be0b983e1005d05ce43d870b16c605cc0ae819a82e721ec3858b6302e6066e3ce88071012158c28b417390f609241d183430681036643d81011fb605ba035c70b04ba30740358229011a039c1a2819f04921ef43c08398811b1c2c178822480d71c2c60e825d011a31f401e80e7068a05e4124835b08a61e746ac4059947202746ea80590086002c035809d1bf203640b1c0f3105d0366436809b0e1619142b285c500f61e040d1812905b631f4159803d06b6099c4ce407b94d2001c4a089eb14fa2ab41e483a707fa340c3da8525052a01ec3d28ed521d501660218059001501ae0c58059013a088c0b9886c80b30274385882f011a167c0b180b68017012451c8043013a01640058aab14fa2a8c41782a50b3e03cc50f90e30aca1c84009896f0036098c29c824d01d60a7c018400b9556062c021800b00b201ac04e8a7d22c22ab41c8867704ba15942db820b079629442a086af07de035c06c81cf08de0d6c033819b20f5082e1058f0680172aac021809d00d60164005839714fa2a8c41782a501e6438c50f80138aca004a005c781072e002c12e82cd02f209241ad8237073208cc7e9904104c90166555809d008601ac10d8059022d086e3c083970692086c7e9834504860a4c1ad405982021c8c02c8fdb04921e74175406b80d601220d2c87b0e460adc10c807e80d701ac436806b008602742b28721034a062c51c8df9013a29a4003894113d620bc2cf80f314fa0f242248d0307f6185c3d2829501d637b20d2c18b013a05cc1118a3882e721ec2b289eb105e03cc66881910c2e09241ad88610f3a1e94235406b9472010c035818b034a37e4204857b0c8a29a400389eb105a20bc05b81730bca091c1459130834b069451c420b90d217dc15f41a580d637e4021857b0c8a0694139882d050a001c143894113d62b945138a87229e0a5c1054273834a01ac6fc80430af619144168a69000e27ac42b82730517001c4f5891f058617941238a5b0a4a365c1ef42738b6e09740eb80d907de165c121824906163d140bc41a580d637e43ea873f105a06941428007128227ac1438a870d5609ca143c6f1143d0a165328a71054a28620d2c06b105a027439f8df9008615ec32287d514d2001c48f894113d606942f2824714b62a1c2798272848f001c4f58941005616ac526820b8d56394a0d2c5650e421e047f6819680d728e40c5809d00860694123887b04ba0a14010882d105e1b7c2cf80b714d236f40af82c3000e0e1c33f891f13d617dc124835b01f20ad402a80bf00d639bc077879d04150a16021809d050a1e74124815d1af61ff2142c2b7013a1c8c021887b1da2164c14884ad016e20ba0d2c87b04ba328c0d282490f390956520858f146d091e04e80430f02069412e8ced00fe083e197882e834b21ec12e8ca3067a0ad41ad416b8de21bbc50e4059856e040443d8fdb06321e740ae834300b101fe3c0816a808701240218071905e01c403f40f18e161ef40788781076e1d640d2820f0d6e2c5c169424580fe36c43cc81028087010c024423f94fa0a9450f40438086102208bcbf3143d010e0248aa7022e20bc53e802d1472062c555839114a20f2c07d8bbf008508e60c58223800e29a208bc011022d086e0058dd10eb6) (q (ReplayFast.packedGroup 6 0x264451340378002000c156402f8002000c1568ae6802b002c0018579002a25b45208a45146639d41474015802a39d410e402b80062aba00ac0030016455458887668017002c00181bb0955002e001800b15f21b42005c1530006152c6fe40038092002c0c38003002a002c0dd8051143e00ac45482ff053100ae00581bb002a000c015809c8007002c00181870091000e017800b002a06ec8038a1f05320c7c0378303013a1c2c0018a6903f2250c17687c3138e11ec3d34003805e002c00a81bb200e000c14c402f801600540dd900712da28f421d83030af228cc0fc8fd712861f0c0e989c708f604ec3d38a37138228fa00ac049147200bc00a800b064625b40c380371416002c191896d030e00dc501887b056e06ec181809d034a04041d987b1008607cc4d289eb01ea3a2c4ff83c5036a1982021c3dd047900de43d82b7001606ec256816f02be15140228723013900be0248a39005e04bc005402f801600540c381bb006e010c4b6832307ea0b9c008802e808702743c08037001606ec0c3896d0e460adc02183a8806f002c4b681bb030e027400a803700220054555805d13d62a9c5518e39155900de0c5896d002200da021c7931fa500de3c0896d0246071439182b71caa006c0f48af91c7a29a4003898913d600dc553861b0bf2094201bc3bf178200c411b89c7017900be01b8af910562a9c017800712e226244f58e0100862aec54c907515ca323c13e87b31166231c023848f194203f432d40438dde2a4c71c8a9a806f060c555891d031100560248015001606ec181818701d210ec01b8a41013a010c1418d5b146d013e1c58e92808715942db8661004a038435a819c806f002c00a818703760c0c0748732802b01240058015025d009623784730a8a0f6a00aca39001606ec0c38e75010e005404d809d060625b41038037154e062c6d8800b030e0fd43ea8aab0bf2010c00389eb06aa16ac03a800713d6262403b811f0049010e1aa8a66806f025c15b8723010e0c142ce8d9b0a8a14e423c852b10161e7406f8004802b061c0dd8de3009e25b451940138bf22a9a005c049006e016400a80130d72002c04e869b031600a600c8a39154629f452880290582189407d89330796385460381711ad6078a01bc015006e01ac02c800b002a004c021809d01b203c4024818b105e057c43d859f21ca29445568ebd19a217dc30b801914722a8c160806d13d63ad43d2811d0eca1aec563406d975a25843a0896280d7016400a800b0316100c5288a3900da29a202cc0150026002c021809d00b201ac0418aa30122034400e808d0e160bb42b280e501320fa41b740918e162f6c5878d4d07fd020e03580590026005404e870b008601ec041808d809243945fa40838e1601ec2b285c5043e07bc072808307d2037203dcbdb161e0cfc6a68d6880d7005401b801500d621b4024406b813601640098043013a159406a821f00be005404e80130e16002c02186450726062c6fc807b0091017e4f5805d847228e202cc043013a004c0158015006f058c024402b80a221ec0af833b160200ac01c81f880571c2c5b1803d0dae1e9c2ae81d308f6201c4e3879d00be0b62011c9b11d6a2cb45354015813a010c00980150056008c31c87db016e0162015c09d0e1630745b1803d04fe0c3410188dd18fa092c01080b9005600da02cc82f009100de51c80b704b20122015c70b146a16ec04080c30b2e017c3ce83a0802b01240218013013a005402a8639041d008e01b870b183a0ee200ac87b0e1630745b1803d04fe0c3439b820311ba28d436b8505055e31f4140856300421e740da8eaf015216ec04081048027012400a886d002a008c0058043013a28e40c58aab14fa08fc00c822714a2058c39085650b8a004c4b7801b067e14e412685430062056c1ce4015955619dc555818b1472010c04e802b004600540058a7d00b20174068806b00ff023c0bb405d8c72017202cc5b70e42159402c86af105a0e445008a5101f60f2c35e82a680b316dc31c8155010a006c33e800900b101760428bce80b309344e580be80572aac33b8a39008616dc04e87210aca008c00a800b00562aac02c80d1003a12f4239846f007a017407f806b82c229f202ec29b053901660c5806b14fa2804556839100b229441e58921182d01662db8a7d105e0e44500806b155a051c0f0835f0faa0b9c0cb826d0296385465d88fb00b227ac4f98bad12c222643238b1b1652180c2fd8253098e22ac4698d37121e034c31382710bc2028c39d40598d66372c459861711e2165422e843511a100ae55580430016008c11f809b091215ec32281d71556062c4178a7d14a216d411380fb12f215dc2ba81b9110900a653e831d14a1008e00a8aab0022045a00ac049031628e45348029002a046c0058043013a1a6c41780070b3e27ac416802300561abc0758aaa8057001c4a085e500562a1c52d88c91c2a050a015c02b1059008e00389eb105e19142448023155601643128bc280b3001c4f5882f0b561acc0484029805228e202ac15710f6159402c4029802a010c534818b105e015405b802921c901562cf83870586055c43d85652152016434185f701e6185c09f80f900da0154528833b0181016631c85b70d0500560248015011a005412a801510da005402c402f94e21bbc533402b8dde) (ReplayFast.packedGroup 6 0x9bc3568a2118de0a44386405580120154000882501e6117a02ac001104a002402980178a8e273a004c001004a21ec01f8303002e00245b680ab0b76057c0108015818a021408982af085610a41be826f078a041c2674009802e009401f830303fa0054014807b000207f400e85b700aa1334477807d0012142c1378205034e255203ec0010b6e015426681fd003a23bc43d8ca30d7e350c2a288e10a36112c14e4015805207f400a807b816e096a00bc025007e0c0c00b806500f32944034c3171401019600085bb02be12b40df806502820fcc13785630ad6133a032c001063606fa00bc001004a07f401f8303056e21ec10c8201054602dc41280171055013657c825a804b0004012882515f2117a012c001004a01a4412804d029a0002026c00100d2209401280ab08710096000802500d2209412d4025800201a4412803f14d210e4000820100f2209415b83030e5e00940098aa7009a1bb48b081ec809b01943b280b5009901e60008c4903e101962ad87bf1015013600087651b522ea41d889e3131e2e9430d83c50cae05140a440258002054c012872f091220941008303060a1674047803d0a26156c03c804d0f4a14d403289d906e606b2032c57b170e2dcc0328ad1159e106c245812d10c5019669c800116e62e1c2bd8e0110c60f141e983af19be22cc21681af12ae119c3658aaa809b000403c82b7101614f40d5850305760794032804c80f31efc209406980d2003c000407780020ccc0e68ff90aae402c00f813d00cd00fe014803e80eb000419882fd174216741f28e8480df403417b403f807e20b4035c0cb155101460d1806b04ba0ee42dd815f059a0e043e4805101d901ae000809f0ada08ac1378031031a056403182ab0232036c01e4031800209bc01881e5056206640ef4051877a0144018822d04620b1c01e4051877a036c7a880de80970004198804b03460dc201fc001104a00fc0e5882c8097000419881a30a8a07c466f8a23058a3a7c0e9803d011204fc02540478476150201fc051007e0116014806a807f011c01f871500ea0114037801b800215942e288250696006c2a484bf0a1a05ea022c00100ea011c01f8da919ba011203ac047007e01b4037c045007d01b600085650e2a17141a5801b12de40b40fb847100da077c167406d96c63fac01e406b880a29f202fc001039a0ccc1774051800200fc02880ab0089017638a8b630b0636040d582af056a00c401e850d0939016643d815704ce049202bc00112ce0d4c5104051808e00fc09d827b02c5011e038803e808b0434417404380021c5419882ed1bfe17ac0728471011207c2020c0010e2a0cc41768477078e000460e8306807f0004412807c806f00040af83470b760312015c16b15321c1c5134029904a000200bc0571f9a151c10080550545005600085b70d5e13341f74003859600060248a390316010c01b8001030e00ac0208003128227ac52883cb10c61f7472b40038082000c0158043006e00040c3809d0d36005435c8bad16362ca432687770fae00a41c88a51079608341ca80168007000c01f839b008100fe00a8043006e00040c3809d0e1e237423b87a50db606bc7a78a508007010c01b83910002061c04e869b002a1ae400187e914be2324160890b01f6385465f8e6703c6319c01f882f127e028403c40438006010c000818700821b7c0228217013a005403d8162808700ac04e801500821c0c3808043143e1d445878d4d0e610116020809d002a00ac38180450ea21e94000805d13d62a32022c0031605010e00a8003163e0f1c548404180020f0a01bc00114f900560248001030e0052000c049000228e2003c0070bfa13b2013c02703d5001e59d85fb08d20d9463680410bb5000600381bb000225b4059809c805f0f547484007800e000c10b4007800e00bc0b14007805e000404e8007012a21b2017c003000e000401b81bb008625b421d8e75005e076451940438002059404e40378056000404e8007006e0e6c41640378fb611dc31c8210805f0594362400b97522a9a003c003005e291400381bb0606002c57c800110561b7c38182f8805f001c0dd800112da002c57c882b0dbe1212005c00b0af200bc0dd896d0bfe10ea017c02f020620ba017c001013a002c001882d0f320bea005c0030002001c18181bb0aae0f1c4e482a10719001e000809d048a20ba000c0011baa0272000caab14720054017800b002a0c8c190896d00561ba40dd82e700020fd43d5809d006e001c4d289bf13d620ac43088e30d6618a40458a6b021216ac5498d37121201142468042808b093c06787e4800f25b400381f30212039a01bc7ab0dd20b9c1f88007134a27ac41588610b561acc2cf86170c52165422e804280170054005802f802225b2005c015064200ac37481bb05ce000400187ab005e002c55180450c5a18ac415857d008e26944f586c90d86218c13c8036808f25b40dd800703e6042409340458f56017c430400b8f561ba438f81b3000e26944f5882b10c216ac00584570afa010e36486c3006f05c40de402f92da06ec000800304ba230c0db859f07de009405b4015802a00aa005c62d1b8500060008003001629040e0817c8017000c000800b0646283c50581031615002e005801596222aaa005c001000632bc56a400180160054000802f006e))) (q (ReplayFast.packedGroup 6 0x2e0078019001612ea00cc0010412004200ac015139d003e0078db100710056000834b0dbe12bc2a3400f801e00540028a7d15522a9c25d831114a100560078011800a3292007c005005a017c22f400580022094000800900060044144800f143e001445b40118002003c0048003013e00440558166802300041a3839f07ba108c1108c5c801f00040018009001e00440ff8dfd05120012008c001000600240558e7502760a24026400f8012003c01081ff10620004001839f1b6243940af887b006e1c9c0428112801f000400480ab02761a9a004c011000700fc001801700022094000803f00060054187800900323fec7fc89730e9e006c03b800e803700fc0018015061e0024207801983860ca40e44015807e000c78f80030012006c2ab8175001f0004004882507b1000e0008825000500167478a1e8007001401f80030019001e086882a80070004004800301560f640008009000a000c055805b004200fc1818015001e057c2dd838f006e031c13a808504d2000401e87370496074416e84208007062c0048005026a20ac0018015007e0c0c1b88513001e07f4173800502be026c004813507ea43945578a690912007c4ef89e113b234a46828b87128e321c011802f1a6e2c744948949065a00646438aa915461dd40138625000e39f2011d0e50ab22abc2cf803b010619f41ad8023026a287c5548775155a0cdc8ae81e707c5008e3e3824112f5007e00a803f06060dc400781fd21ca15642448a6900122abc2cf85130076057c3228005026a197400f804f004627b44f78d291a0a287c5548775109a17ec45382771b5a1f9c0f38d6e8047013c643802f163a2aa40b68022803f020c33e85f7035a21343b2804a801f001401f800d001e0024002801d826a0daa007c00902ce00041b080aa800b00fc00f80790002014c014801d0316000441280010012014c090882b000200240298121001e16ec00d81e107ea00fc1818a69155e00ac4f689eb13de34a45d68d05006209741f780d7000a0cbc23e847f219e00f44ca837d032a2c1c0568d468063000c32e8a9115521dd4426884f071617ec0c784910fbe1f9c3d7888a800b0974002402b80122abc00f841f0002006c00785bb00122abc00f8a69190e014c09086b903c221545288aa910ca218c29282c90eea185c002802f05c200d4479802313be34a465f81690e8e0bca011c389109a013c2fd8b3a800b0004029800504860e0200fc001003e006c004810d03ea20941c6401f80022094007805303fa007600483d8801f00044128009001e059a002c00104de116c03080a500a200c408a810b1a8e0012007c001003a0024055800f014d0076000801b001220940fa8121003a0a84415401d8002002400d882503ea04841d5401b8002209400ac0090361002e000871719ba01b46d4801a801300740158001104a0004005801d007e00245b680ab00cd0026000800b003a002401f83030e2e0adc00a887b008200cc011801f015e203c4088b6300f6143c0ab8073099d008e00080290262015c330896706fa09bc28787a516c6213c01180588083000443d82b70e2e014c25681bf04de158c4c68e0d16c6050407b4015801600a400a8af9007301ac4154023981a008a00ac001003a02ac01f801d00f1002e000801d007e0c0c0058b6d0156008401c804110f6057c2dd8014808300044128001007e00740058b6d015607fc007882a8073287c18a81a8801700fc00e800b00f100ce03481a880170004004801d007e0c0c032800f0e2e002c04280810769002e01f83030066002c0c540338002071c258400b800200a415b80530e2e04dc01c8573001611f451a859d0f4a09ac0f68aa68017000402981df1f46032409c82c7081a002c1be89d9125a29a44158d63078200cc52c40398e2e307200ec03f003a0c0c0048235002d00760008825001200fc1818041008a401c0378093021a007402a80010086017401c83e503e2146c044844b08e23aaa037c009007e0c0c0208045200e04ec033c1ff139d011600082e90f8611fc31b8c9d00ea01bc03384d10a350106000882500120104803803f008a02348038af918fe287a022c0090082401c57c813b00a90106004803f06060ba401c827f00120114045810d00aa0104004408b808a04ec031cdb100ab07fc41540458e2e0f1c15b8430801b287c1958a0080130024006802b9e3e00fa006c009001a0112012ca27064e2a1a00bd16b14f90036004802b0002009400682090052005a012c009004a0032015c03f07ce29f2012c03f03c20f3453e400d807e0024012800d06d6287c19386f1150d0036000803f026607ec14689d5001a25cc6a48e94804b0004004802d1056209425d40098316000401f800900aa024402a808f00aa0024015808b0012009402a81910bee00a40af887b1862185c01f83030032018c4268ac714d2277c4ec84c1170e251c43283c506ca1094088894f012a34e2031c5f710f60c0c0af876503b6018c2808095084a0f947e8409586fa064c0ea4063800209bc28d82050a8a018c54f836305c9022e0008055001200fc045809196da02ac015c02b139d022e01f805506060094045808f801200a4079825a811b28941958a08811700040c2887b02be2c04041868104860d6c13782b50199020e13183d680fb03cc415407b8002) (q (ReplayFast.packedGroup 4 0x72c00140018052000c035800900020014086805f09a5001601484bb0007000c00080068007000c000800d0811000e000807d0012000485e882b0006006c701807f0002040c15180b680030004002800b002e085a000c00b0052072c008801f001e00a400e8001000a060400a40018052002c0028aaf000229f45288ef51551000600e8003002600046cd807f01762f5200ec02900162aa455786f506d62aa40058aaf0dea001400e8e791552002c55786f5003e038c6fe401d8052007c010802300160072011c00b1c660bec6fe4021803e0014005802902ea059a00fc029001606c2000cf210001006e199800080270cd4000400f86960002005c02903160014005801303fe39e4009800f001607fc010801b1056000419a859f21ca07747908087051a3a14514401b800a3f3435840138016004c0028b05105a006650f86fd1551004e001800b000a005c35380190001003e0058063000a002c0078013160a006c417875d15f1006e002801a80270004001801300331c5400c401380263f344158001066a00140018af91b360c941e286ed155a100435387b10049003e002800b001e2c14038801b960a1a9a007c0010006003c36f8fcd003303941f48584801f20ac000833500062be46cd804708a9002e007800b00d600440008415139d) (ReplayFast.packedGroup 0 0x12401480010032000a000c0290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2902,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R (R Z4021 u42 42) u106 106),Z984,Z984⟩,Z1614,Z2345⟩,⟨⟨Z504,(R Z3313 u127 127),Z504,Z504⟩,⟨(R u71 Z1142 71),Z4093,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u67 67),Z2485⟩,⟨⟨(R u6 Z651 6),Z3517,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1940 70),Z2664⟩,⟨⟨Z847,Z3746,Z847,Z847⟩,Z1485,Z2181,Z2780⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u122 (R u121 Z2977 121) 122),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4038,Z1019,Z1019⟩,Z1634,(R u63 Z2390 63)⟩,⟨⟨Z531,Z3357,Z531,Z531⟩,⟨(R Z1187 u8 8),Z4111,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1830,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3575,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,(R u7 Z1976 7),Z2685⟩,⟨⟨Z884,Z3783,Z884,Z884⟩,Z1509,Z2228,Z2804⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3095,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4057,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R Z2433 u127 127)⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨(R u57 Z1220 57),Z4129,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,Z2607⟩,⟨⟨(R u71 Z732 71),Z3615,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2013,Z2706⟩,⟨⟨(R Z924 u3 3),Z3828,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1532,Z2259,Z2836⟩⟩,⟨⟨⟨Z450,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z450,Z450⟩,⟨(R u70 Z1097 70),Z4074,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2464⟩,⟨⟨Z616,Z3477,Z616,Z616⟩,⟨(R u122 Z1314 122),Z4150,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1892,Z2648⟩,⟨⟨(R Z786 u72 72),Z3675,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1430,Z2049,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z951,Z3877,Z951,Z951⟩,Z1563,(R Z2302 u61 61),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z4025,Z988,Z988⟩,Z1619,Z2359⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4097,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z667 70),Z3545,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1378,(R u70 Z1947 70),Z2671⟩,⟨⟨Z858,Z3759,Z858,Z858⟩,Z1490,(R Z2195 u59 59),Z2785⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3052,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1028 u5 5),Z4043,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,(R u63 Z2398 63)⟩,⟨⟨Z552,Z3376,Z552,Z552⟩,⟨Z1193,(R (R Z4116 u42 42) u106 106),Z1193,Z1193⟩,Z1837,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3581,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1394,(R u71 Z1988 71),Z2689⟩,⟨⟨(R Z895 u66 66),Z3789,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1513,Z2232,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3158,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1717 u2 2) u42 42),Z2437⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R u57 Z1229 57),Z4136,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,(R Z2619 u59 59)⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,Z1414,Z2023,Z2719⟩,⟨⟨Z929,Z3835,Z929,Z929⟩,(R u63 Z1538 63),Z2269,Z2845⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u70 Z1103 70),(R (R Z4079 u42 42) u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1769 u3 3),Z2470⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1327,Z4155,Z1327,Z1327⟩,Z1905,Z2652⟩,⟨⟨(R u1 Z795 1),Z3691,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1451 u61 61),(R Z2060 u72 72),Z2755⟩,⟨⟨Z969,Z3881,Z969,Z969⟩,Z1572,Z2317,Z2887⟩⟩⟩,⟨⟨⟨⟨Z141,Z2911,Z141,Z141⟩,⟨Z996,Z4029,Z996,Z996⟩,Z1623,Z2371⟩,⟨⟨(R Z521 u67 67),Z3328,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1156 71),(R (R Z4102 u42 42) u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1810,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3563,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,Z1952,Z2677⟩,⟨⟨(R Z868 u2 2),Z3763,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1494,Z2205,Z2790⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3076 u58 58) u59 59) u188 188),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1037,Z4048,Z1037,Z1037⟩,(R u1 Z1647 1),Z2409⟩,⟨⟨Z558,Z3384,Z558,Z558⟩,⟨Z1200,(R (R Z4120 u42 42) u106 106),Z1200,Z1200⟩,Z1842,Z2583⟩,⟨⟨(R u71 Z717 71),Z3593,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R u71 Z1997 71),Z2693⟩,⟨⟨Z900,Z3803,Z900,Z900⟩,Z1519,Z2242,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),(R (R Z4066 u42 42) u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2448⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨Z1286,Z4141,Z1286,Z1286⟩,Z1879,Z2630⟩,⟨⟨(R Z761 u8 8),Z3641,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1419,(R Z2034 u8 8),(R Z2726 u61 61)⟩,⟨⟨Z937,Z3854,Z937,Z937⟩,(R u63 Z1547 63),Z2276,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z484,Z3305,Z484,Z484⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2475⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R Z1346 u59 59),Z4160,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1918 6),Z2656⟩,⟨⟨(R u1 Z808 1),Z3718,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1468,(R u57 Z2078 57),Z2761⟩,⟨⟨Z975,Z3885,Z975,Z975⟩,(R Z1585 u127 127),(R Z2326 u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1627,Z2383⟩,⟨⟨(R Z526 u67 67),Z3339,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1176,Z4107,Z1176,Z1176⟩,Z1820,Z2511⟩,⟨⟨Z682,Z3569,Z682,Z682⟩,Z1386,(R u7 Z1967 7),Z2681⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,Z1500,(R (R Z2220 u105 105) u123 123),Z2794⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u122 Z3091 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,(R (R Z4052 u42 42) u106 106),Z1045,Z1045⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨Z567,Z3390,Z567,Z567⟩,⟨(R Z1210 u72 72),Z4125,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1848,Z2594⟩,⟨⟨(R u71 Z726 71),Z3610,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,(R u71 Z2003 71),Z2697⟩,⟨⟨Z913,Z3823,Z913,Z913⟩,Z1528,Z2255,(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z427,(R u122 Z3201 122),Z427,Z427⟩,⟨(R u70 Z1089 70),Z4070,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1744 u66 66) u106 106),(R Z2459 u64 64)⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4145,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,(R Z2643 u113 113)⟩,⟨⟨Z777,Z3651,Z777,Z777⟩,Z1423,Z2042,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z947 u67 67),Z3873,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u63 Z1553 63),Z2287,Z2862⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3309,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2480⟩,⟨⟨(R u6 Z644 6),Z3509,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1925 6),Z2660⟩,⟨⟨(R u65 Z824 65),Z3725,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1479 u89 89) u125 125),(R Z2086 u42 42),Z2768⟩,⟨⟨Z980,Z4017,Z980,Z980⟩,Z1592,Z2332,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2903,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z4022,Z985,Z985⟩,Z1615,(R Z2351 u42 42)⟩,⟨⟨Z506,(R Z3314 u127 127),Z506,Z506⟩,⟨(R u71 Z1144 71),Z4094,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u67 67),Z2486⟩,⟨⟨(R u6 Z653 6),Z3519,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u70 Z1941 70),Z2665⟩,⟨⟨Z850,Z3756,Z850,Z850⟩,Z1486,Z2183,Z2781⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4040,Z1022,Z1022⟩,Z1635,(R u63 Z2392 63)⟩,⟨⟨Z540,Z3372,Z540,Z540⟩,⟨(R Z1189 u8 8),(R (R Z4113 u42 42) u106 106),(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1832,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3577,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R u7 Z1977 7),Z2686⟩,⟨⟨Z886,Z3784,Z886,Z886⟩,Z1510,Z2229,Z2805⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3096,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4058,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1696,(R Z2434 u127 127)⟩,⟨⟨Z577,Z3422,Z577,Z577⟩,⟨(R u57 Z1223 57),Z4130,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1854,(R Z2615 u59 59)⟩,⟨⟨Z735,Z3616,Z735,Z735⟩,Z1411,Z2016,Z2707⟩,⟨⟨Z925,Z3829,Z925,Z925⟩,Z1533,Z2266,Z2838⟩⟩,⟨⟨⟨Z459,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z459,Z459⟩,⟨(R u70 Z1099 70),Z4075,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2465⟩,⟨⟨Z618,Z3479,Z618,Z618⟩,⟨(R u122 Z1315 122),Z4151,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1895,Z2649⟩,⟨⟨(R Z787 u72 72),Z3686,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1439,Z2051,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z952,Z3878,Z952,Z952⟩,Z1565,Z2304,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4026,Z989,Z989⟩,Z1620,Z2363⟩,⟨⟨Z513,Z3320,Z513,Z513⟩,⟨(R u71 Z1152 71),Z4098,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3546,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1379,(R u70 Z1949 70),Z2674⟩,⟨⟨Z860,Z3760,Z860,Z860⟩,Z1491,(R Z2196 u59 59),Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4044,Z1032,Z1032⟩,Z1639,(R u63 Z2399 63)⟩,⟨⟨Z554,Z3378,Z554,Z554⟩,⟨Z1194,(R (R Z4117 u42 42) u106 106),Z1194,Z1194⟩,Z1838,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z704 7),Z3585,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R u71 Z1991 71),Z2690⟩,⟨⟨(R Z896 u66 66),Z3792,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1516,Z2233,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3178,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,Z2439⟩,⟨⟨Z587,Z3432,Z587,Z587⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,Z1869,(R Z2620 u59 59)⟩,⟨⟨Z751,Z3633,Z751,Z751⟩,Z1415,Z2025,(R Z2721 u61 61)⟩,⟨⟨Z931,Z3837,Z931,Z931⟩,(R u63 Z1541 63),(R Z2271 u106 106),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z474,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z474,Z474⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,(R Z1770 u3 3),Z2471⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z4156,Z1339,Z1339⟩,(R u6 Z1909 6),Z2653⟩,⟨⟨(R u1 Z798 1),Z3701,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1453 u61 61),(R Z2061 u72 72),Z2758⟩,⟨⟨Z972,Z3882,Z972,Z972⟩,(R Z1582 u127 127),(R (R Z2323 u105 105) u125 125),Z2888⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z998,Z4030,Z998,Z998⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨(R Z522 u67 67),Z3331,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1158,Z4103,Z1158,Z1158⟩,Z1812,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3564,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,Z1958,Z2678⟩,⟨⟨Z872,Z3767,Z872,Z872⟩,Z1496,Z2214,Z2791⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4049,Z1039,Z1039⟩,(R u1 Z1653 1),Z2410⟩,⟨⟨Z560,Z3385,Z560,Z560⟩,⟨Z1202,(R (R Z4121 u42 42) u106 106),Z1202,Z1202⟩,Z1844,(R u122 Z2584 122)⟩,⟨⟨(R u71 Z720 71),Z3596,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,(R u71 Z1999 71),Z2694⟩,⟨⟨Z902,Z3806,Z902,Z902⟩,Z1520,Z2243,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3184 u58 58) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z4067,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1741 u66 66) u106 106),Z2450⟩,⟨⟨(R Z601 u5 5),Z3441,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4142,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,Z2639⟩,⟨⟨Z771,Z3642,Z771,Z771⟩,Z1420,Z2038,Z2729⟩,⟨⟨Z939,Z3861,Z939,Z939⟩,(R u63 Z1549 63),Z2277,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z490,Z3306,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2476⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1348 u59 59),Z4162,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨(R u1 Z811 1),Z3719,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2762⟩,⟨⟨Z977,Z3886,Z977,Z977⟩,(R Z1586 u127 127),(R (R Z2327 u105 105) u125 125),Z2892⟩⟩⟩,⟨⟨⟨⟨Z187,(R u122 (R u121 Z2973 121) 122),Z187,Z187⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1628,(R u63 Z2385 63)⟩,⟨⟨Z527,Z3341,Z527,Z527⟩,⟨Z1181,Z4108,Z1181,Z1181⟩,Z1824,Z2541⟩,⟨⟨Z686,Z3570,Z686,Z686⟩,Z1387,(R u7 Z1968 7),Z2682⟩,⟨⟨Z878,Z3776,Z878,Z878⟩,Z1502,(R Z2221 u123 123),Z2800⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u122 Z3092 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4053,Z1048,Z1048⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z570,Z3412,Z570,Z570⟩,⟨(R Z1212 u72 72),Z4126,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1849,Z2595⟩,⟨⟨(R u71 Z727 71),Z3611,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R u71 Z2004 71),Z2698⟩,⟨⟨Z916,Z3824,Z916,Z916⟩,Z1529,Z2256,Z2829⟩⟩,⟨⟨⟨Z433,(R u122 Z3202 122),Z433,Z433⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1745 u66 66) u106 106),(R Z2460 u64 64)⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4147,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z778,Z3654,Z778,Z778⟩,Z1425,Z2043,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z948 u67 67),Z3874,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1555,(R Z2297 u61 61),Z2865⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3310,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2482⟩,⟨⟨(R u6 Z647 6),Z3510,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),Z1926,Z2661⟩,⟨⟨(R u65 Z830 65),Z3727,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z2770⟩,⟨⟨Z981,Z4018,Z981,Z981⟩,(R Z1609 u64 64),Z2337,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2904,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,Z4023,Z986,Z986⟩,Z1616,Z2357⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4095,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1797 u67 67),Z2487⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R u70 Z1944 70),Z2666⟩,⟨⟨Z854,Z3757,Z854,Z854⟩,Z1487,(R Z2191 u59 59),Z2782⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R u63 Z2394 63)⟩,⟨⟨Z542,Z3373,Z542,Z542⟩,⟨Z1190,(R (R Z4114 u42 42) u106 106),Z1190,Z1190⟩,Z1834,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3578,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1392,(R u7 Z1978 7),Z2687⟩,⟨⟨(R Z892 u66 66),Z3786,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1511,Z2230,Z2806⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3097,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4059,Z1057,Z1057⟩,Z1705,Z2435⟩,⟨⟨Z578,Z3424,Z578,Z578⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1858,(R Z2616 u59 59)⟩,⟨⟨Z739,Z3619,Z739,Z739⟩,Z1412,Z2019,Z2712⟩,⟨⟨Z926,Z3830,Z926,Z926⟩,Z1534,Z2267,Z2839⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2467⟩,⟨⟨Z619,Z3486,Z619,Z619⟩,⟨(R Z1316 u89 89),Z4153,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨(R Z789 u72 72),Z3689,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1440,Z2054,Z2753⟩,⟨⟨Z953,Z3879,Z953,Z953⟩,Z1566,Z2306,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4027,Z990,Z990⟩,Z1621,Z2365⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨(R u71 Z1153 71),Z4099,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3547,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1380,(R u70 Z1950 70),Z2675⟩,⟨⟨Z863,Z3761,Z863,Z863⟩,Z1492,Z2201,Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,Z1640,(R u63 Z2401 63)⟩,⟨⟨Z555,Z3380,Z555,Z555⟩,⟨Z1196,(R (R Z4118 u42 42) u106 106),Z1196,Z1196⟩,Z1839,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z706 7),Z3589,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1396,(R u71 Z1993 71),Z2691⟩,⟨⟨(R Z897 u66 66),Z3793,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1517,Z2240,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4064,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,Z2440⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨Z1274,Z4138,Z1274,Z1274⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨Z758,Z3635,Z758,Z758⟩,Z1417,Z2028,(R Z2722 u61 61)⟩,⟨⟨Z933,Z3839,Z933,Z933⟩,(R u63 Z1543 63),(R Z2273 u106 106),(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z480,Z3303,Z480,Z480⟩,⟨Z1110,Z4082,Z1110,Z1110⟩,Z1773,Z2472⟩,⟨⟨(R Z628 u69 69),Z3498,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1344 u59 59),Z4158,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1914 6),Z2654⟩,⟨⟨(R u1 Z802 1),Z3703,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R Z2062 u72 72),Z2759⟩,⟨⟨Z973,Z3883,Z973,Z973⟩,(R Z1583 u127 127),(R Z2324 u105 105),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z999,Z4032,Z999,Z999⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨(R Z524 u67 67),Z3333,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,Z1814,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3566,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u7 Z1962 7),Z2679⟩,⟨⟨Z873,Z3773,Z873,Z873⟩,Z1497,(R (R Z2217 u105 105) u123 123),Z2792⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u122 Z3089 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1041,Z4050,Z1041,Z1041⟩,(R u1 Z1655 1),Z2412⟩,⟨⟨Z561,Z3386,Z561,Z561⟩,⟨Z1204,Z4123,Z1204,Z1204⟩,Z1846,Z2586⟩,⟨⟨(R u71 Z721 71),Z3598,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R u71 Z2000 71),Z2695⟩,⟨⟨Z905,Z3816,Z905,Z905⟩,Z1522,(R Z2245 u42 42),(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z421,(R u122 Z3196 122),Z421,Z421⟩,⟨(R u6 Z1077 6),Z4068,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u66 66),(R Z2456 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3443,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4143,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z772,Z3644,Z772,Z772⟩,Z1421,Z2039,Z2730⟩,⟨⟨Z942,Z3866,Z942,Z942⟩,(R u63 Z1550 63),Z2280,Z2859⟩⟩,⟨⟨⟨Z493,Z3307,Z493,Z493⟩,⟨(R u7 Z1124 7),Z4086,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2477⟩,⟨⟨(R u6 Z638 6),Z3506,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,(R u6 Z1923 6),Z2658⟩,⟨⟨Z814,Z3721,Z814,Z814⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),Z2764⟩,⟨⟨Z978,Z4015,Z978,Z978⟩,Z1587,(R (R Z2328 u105 105) u125 125),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u122 (R u121 Z2974 121) 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4036,Z1003,Z1003⟩,Z1629,Z2387⟩,⟨⟨Z528,Z3351,Z528,Z528⟩,⟨(R Z1184 u8 8),Z4109,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1827,Z2542⟩,⟨⟨(R u7 Z688 7),Z3572,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,(R u7 Z1971 7),Z2683⟩,⟨⟨Z880,Z3778,Z880,Z880⟩,Z1505,(R (R Z2222 u105 105) u123 123),Z2801⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u122 Z3093 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1051 u69 69),Z4055,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z574,Z3413,Z574,Z574⟩,⟨(R Z1213 u72 72),Z4127,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1850,Z2601⟩,⟨⟨(R u71 Z729 71),Z3613,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,Z2005,Z2699⟩,⟨⟨(R Z919 u3 3),Z3826,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1530,Z2257,Z2833⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R Z3208 u125 125),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R Z2461 u64 64)⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,Z1427,Z2045,(R Z2749 u113 113)⟩,⟨⟨(R Z949 u67 67),Z3875,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1561,(R Z2299 u61 61),Z2866⟩⟩,⟨⟨⟨Z501,(R Z3311 u127 127),Z501,Z501⟩,⟨(R u7 Z1130 7),(R (R Z4091 u42 42) u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2483⟩,⟨⟨(R u6 Z648 6),Z3512,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1935 70),Z2662⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3733,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1481,Z2175,Z2771⟩,⟨⟨Z982,Z4019,Z982,Z982⟩,(R Z1610 u64 64),Z2339,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2906,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z987,Z4024,Z987,Z987⟩,Z1618,Z2358⟩,⟨⟨Z510,Z3318,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4096,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1798 u67 67),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R u70 Z1946 70),Z2667⟩,⟨⟨Z856,Z3758,Z856,Z856⟩,Z1488,(R Z2193 u59 59),Z2783⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R Z2998 u106 106) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4042,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R u63 Z2396 63)⟩,⟨⟨Z550,Z3375,Z550,Z550⟩,⟨Z1191,(R (R Z4115 u42 42) u106 106),Z1191,Z1191⟩,Z1836,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3579,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1393,Z1979,Z2688⟩,⟨⟨(R Z894 u66 66),Z3787,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1512,Z2231,Z2807⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3103 u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1715 u2 2) u42 42),Z2436⟩,⟨⟨Z579,Z3425,Z579,Z579⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,(R Z2618 u59 59)⟩,⟨⟨Z745,Z3620,Z745,Z745⟩,Z1413,Z2022,Z2713⟩,⟨⟨Z928,Z3833,Z928,Z928⟩,Z1535,Z2268,Z2844⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1768 u3 3),Z2469⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,(R Z1901 u69 69),Z2651⟩,⟨⟨(R Z790 u72 72),Z3690,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1450 u61 61),(R Z2059 u72 72),Z2754⟩,⟨⟨Z962,Z3880,Z962,Z962⟩,Z1571,Z2311,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2910,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z994,Z4028,Z994,Z994⟩,Z1622,Z2369⟩,⟨⟨Z519,Z3323,Z519,Z519⟩,⟨(R u71 Z1155 71),Z4100,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1805,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u70 Z1951 70),Z2676⟩,⟨⟨(R Z866 u2 2),Z3762,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1493,Z2203,Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z557,Z3382,Z557,Z557⟩,⟨Z1198,(R (R Z4119 u42 42) u106 106),Z1198,Z1198⟩,Z1841,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z714 71),Z3591,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1400,(R u71 Z1994 71),Z2692⟩,⟨⟨Z898,Z3801,Z898,Z898⟩,Z1518,Z2241,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4065,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2446⟩,⟨⟨Z596,Z3434,Z596,Z596⟩,⟨Z1280,Z4140,Z1280,Z1280⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨(R Z760 u8 8),Z3639,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1418,(R Z2033 u8 8),(R Z2725 u61 61)⟩,⟨⟨Z935,Z3840,Z935,Z935⟩,(R u63 Z1544 63),(R Z2275 u106 106),(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z481,Z3304,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2474⟩,⟨⟨(R Z630 u69 69),Z3500,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1345 u59 59),Z4159,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1915 6),Z2655⟩,⟨⟨(R u1 Z806 1),Z3716,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,(R u57 Z2076 57),Z2760⟩,⟨⟨Z974,Z3884,Z974,Z974⟩,(R Z1584 u127 127),(R (R Z2325 u105 105) u125 125),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2928 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1626,Z2382⟩,⟨⟨(R Z525 u67 67),Z3335,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,Z1819,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3568,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u7 Z1965 7),Z2680⟩,⟨⟨Z875,Z3774,Z875,Z875⟩,Z1499,(R (R Z2219 u105 105) u123 123),Z2793⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u122 Z3090 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4051,Z1043,Z1043⟩,(R u1 Z1659 1),Z2413⟩,⟨⟨Z564,Z3388,Z564,Z564⟩,⟨Z1207,Z4124,Z1207,Z1207⟩,Z1847,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R u71 Z2002 71),Z2696⟩,⟨⟨Z907,Z3817,Z907,Z907⟩,Z1523,Z2254,(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z424,(R u122 Z3197 122),Z424,Z424⟩,⟨(R u70 Z1086 70),Z4069,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1743 u66 66) u106 106),(R Z2458 u64 64)⟩,⟨⟨Z607,Z3445,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4144,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,Z1422,Z2040,Z2742⟩,⟨⟨(R Z945 u67 67),Z3868,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u63 Z1552 63),Z2283,Z2860⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3308,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2479⟩,⟨⟨(R u6 Z642 6),Z3508,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4165,Z1365,Z1365⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨(R u65 Z821 65),Z3722,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2767⟩,⟨⟨Z979,Z4016,Z979,Z979⟩,Z1589,Z2329,Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u122 (R u121 Z2976 121) 122),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1004,(R (R Z4037 u42 42) u106 106),Z1004,Z1004⟩,Z1633,(R u63 Z2388 63)⟩,⟨⟨Z529,Z3353,Z529,Z529⟩,⟨(R Z1186 u8 8),Z4110,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1828,Z2548⟩,⟨⟨(R u7 Z694 7),Z3574,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u7 Z1974 7),Z2684⟩,⟨⟨Z882,Z3780,Z882,Z882⟩,Z1508,Z2223,Z2802⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u122 Z3094 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4056,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R Z2432 u127 127)⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨(R Z1214 u72 72),Z4128,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1851,Z2606⟩,⟨⟨(R u71 Z730 71),Z3614,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,Z2011,Z2700⟩,⟨⟨(R Z921 u3 3),Z3827,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1531,Z2258,Z2835⟩⟩,⟨⟨⟨Z448,(R u63 Z3231 63),Z448,Z448⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2463⟩,⟨⟨Z613,Z3472,Z613,Z613⟩,⟨(R u122 Z1313 122),Z4149,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1890,Z2647⟩,⟨⟨Z784,Z3663,Z784,Z784⟩,Z1428,Z2048,(R Z2750 u125 125)⟩,⟨⟨(R Z950 u67 67),Z3876,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1562,(R Z2300 u61 61),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z503,(R Z3312 u127 127),Z503,Z503⟩,⟨(R u71 Z1139 71),Z4092,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2484⟩,⟨⟨(R u6 Z650 6),Z3515,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),(R u70 Z1938 70),Z2663⟩,⟨⟨Z845,Z3735,Z845,Z845⟩,Z1482,Z2177,Z2776⟩,⟨⟨Z983,Z4020,Z983,Z983⟩,(R Z1613 u64 64),Z2343,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
