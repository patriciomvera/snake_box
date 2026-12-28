import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2300350 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 14027448519) (lf 68726792478765)) (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 4228325399) (lf 9002984002601856041108) (lf 1153054011731837104)) (node (node (lf 10330428900450345582600) (lf 16912449553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 17248542905) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 40136939708425) (lf 141302345490653) (lf 3178789))) (node (node (node (lf 303109) (lf 3178861) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 10109185061857406386195) (lf 16912523388) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1414164371881811994) (lf 999917878962077846) (lf 25233924200)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (lf 1153024871049330848) (lf 1826911) (lf 9482770506747171700960)) (node (lf 1335331) (lf 972888033719779464) (lf 9445746397715736690848) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3539315) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243495) (lf 6107603027) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 15033171975) (lf 86321931657363) (lf 86321931657363)) (lf 68723570860061) (lf 119311307448473) (lf 141304224719085)) (node (node (lf 4093878293) (lf 138551887888456) (lf 4093878293) (lf 4093878293)) (lf 42336097181763) (lf 69825364418591) (lf 3178761)) (node (lf 1417381) (lf 129207314800843) (lf 15973531814) (lf 3309887))) (node (node (node (lf 253969) (lf 3506557) (lf 253969) (lf 253969)) (lf 1369121227842879504) (lf 14698569875) (lf 1974385)) (node (node (lf 118207768879251) (lf 13422362641) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705583) (lf 122610379350227) (lf 210015244632126)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (lf 47834057990211) (lf 140202699612319) (lf 3178773)) (node (lf 101166882275492) (lf 14027432133) (lf 13355938164705535475754) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 14966972619) (lf 13429788193594314162220)) (node (node (lf 270353) (lf 14362386518) (lf 270353) (lf 270353)) (lf 170428463366166) (lf 52232641470487) (lf 1153054011597390000)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685090993) (lf 123709890928845) (lf 17249067249)) (node (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (lf 12101532530700077023300) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 123709085573321) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 102815008776339) (lf 128655343566906) (lf 102815008776339) (lf 102815008776339)) (lf 6644342851) (lf 53332690034719) (lf 3219847)) (node (lf 2886000675) (lf 58829979623499) (lf 1594332548849745954) (lf 3408183))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 11879702695) (lf 5839151171) (lf 16175194319)) (node (node (lf 702645114753925252) (lf 16107044871) (lf 702645114753925252) (lf 702645114753925252)) (lf 12685107373) (lf 136904298930329) (lf 141304224653501)) (node (node (lf 14832345243) (lf 123159530176596) (lf 14832345243) (lf 14832345243)) (lf 11953832472922519257092) (lf 123710025195727) (lf 3244301)) (node (lf 11745419427) (lf 1053962173398221003) (lf 66528037642313) (lf 3195205))) (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 16174686383) (lf 1531270608053633044) (lf 13577312605488510992464)) (node (node (lf 963853893275631750) (lf 14362001425) (lf 963853893275631750) (lf 963853893275631750)) (lf 11732696719070832476190) (lf 122610245066907) (lf 141304358887647)) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (lf 13490512067) (lf 8265145767599913156766) (lf 3277079)) (node (lf 101166882259080) (lf 15906480325) (lf 131407546245323) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 16040845519) (lf 16980484331)) (node (node (lf 1319057) (lf 15033475168) (lf 1319057) (lf 1319057)) (lf 8120639513) (lf 1540278906820018198) (lf 1999058)) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (lf 17248526497) (lf 139103322218653) (lf 17249050873)) (node (lf 123705863954589) (lf 12101532530700077006856) (lf 123709890961569) (lf 3195179))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 15906218149) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (lf 855787295844155546) (lf 123709622509721) (lf 1153058410180837560)) (node (node (lf 837756402579759250) (lf 139650460008506) (lf 837756402579759250) (lf 837756402579759250)) (lf 13356277955) (lf 69825498701903) (lf 3293443)) (node (lf 11476967587) (lf 113813212455107) (lf 16376496292) (lf 3359035))) (node (node (node (lf 9887797121271134814212) (lf 3539321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 14430150867) (lf 17114718443)) (node (node (lf 1677910035) (lf 16912449543) (lf 1677910035) (lf 1677910035)) (lf 139100906021021) (lf 9150562459341049888920) (lf 1153060609204256988)) (node (node (lf 12684861589) (lf 138552693194836) (lf 12684861589) (lf 12684861589)) (lf 14295802051) (lf 140202833862871) (lf 3162383)) (node (lf 11879637157) (lf 5436448837) (lf 61030211084387) (lf 3227975))) (node (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (lf 1974449) (lf 121510330785989) (lf 13577312604388730732592)) (node (node (lf 18143619768341) (lf 15033171985) (lf 18143619768341) (lf 18143619768341)) (lf 17114325167) (lf 999920078253801626) (lf 140754603065534)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 118211393151171) (lf 9371950412022486253726) (lf 3522841)) (node (lf 58827831877675) (lf 6376005711) (lf 130857723322538) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3342691) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 62128917192783) (lf 139104127639725)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 16711622809) (lf 122609976533143) (lf 2072821)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153025970829459632) (lf 8265136760400524181660) (lf 141303956250849)) (node (lf 10805813401) (lf 119310502125705) (lf 9445746397716005191888) (lf 3211569))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (lf 4094124077) (lf 123709622493385) (lf 25502392428)) (node (node (lf 1946378261) (lf 123158724870216) (lf 1946378261) (lf 1946378261)) (lf 14161600707) (lf 52232909938719) (lf 3449251)) (node (lf 3020202019) (lf 129206375243971) (lf 134156257886372) (lf 3522875))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 14698602707) (lf 140203773485231)) (node (node (lf 5838659603) (lf 10200743953) (lf 5838659603) (lf 5838659603)) (lf 1564735) (lf 1558297154224275530) (lf 1139544861982818492)) (node (node (lf 1302559) (lf 128657222615126) (lf 1302559) (lf 1302559)) (lf 7822338331541218279556) (lf 122610245099727) (lf 3293455)) (node (lf 11879637129) (lf 14027432139) (lf 59930565173291) (lf 3162443))) (node (node (node (lf 1433735) (lf 10200743941) (lf 1433735) (lf 1433735)) (lf 169328817668116) (lf 121510330671253) (lf 141303419363537)) (node (node (lf 31338296188937) (lf 16107044881) (lf 31338296188937) (lf 31338296188937)) (lf 1144019321196232862) (lf 123709890977997) (lf 141304359002361)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 7896134315035445444742) (lf 1585320401457250336) (lf 3277083)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 68727060930667) (lf 3539287))))) (node (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 14966989007) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 14227767301) (lf 927837191354318982) (lf 927837191354318982)) (lf 170428463513638) (lf 9003002017000365523092) (lf 1085498367919390896)) (node (node (lf 84122774184073) (lf 16912621692) (lf 84122774184073) (lf 84122774184073)) (lf 12819243169) (lf 121510733455517) (lf 141304358969569)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 57729796874311) (lf 123710025212065) (lf 3195173))) (node (node (node (lf 565253) (lf 3309933) (lf 565253) (lf 565253)) (lf 11879686315) (lf 101553310987325458780586000) (lf 139104396091565)) (node (node (lf 10134659219) (lf 17046683653) (lf 10134659219) (lf 10134659219)) (lf 1414163272302936090) (lf 999917328870719638) (lf 206716307046456)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 4765294659) (lf 53332690034775) (lf 3162371)) (node (lf 2617548835) (lf 972891882211819656) (lf 9445746396616225063072) (lf 3506485))) (node (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (lf 7449468967) (lf 5704933443) (lf 132507192090831)) (node (node (lf 117108257235091) (lf 15033491552) (lf 117108257235091) (lf 117108257235091)) (lf 8389107757) (lf 136903762026649) (lf 141304224719069)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 46734143692867) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 1368103) (lf 129207314768067) (lf 1622182) (lf 3350935))) (node (node (node (lf 385041) (lf 3539325) (lf 385041) (lf 385041)) (lf 1369155862660481040) (lf 1744981) (lf 62129856946281)) (node (node (lf 118208171548823) (lf 13422960712) (lf 118208171548823) (lf 118208171548823)) (lf 69823216705567) (lf 122610379350219) (lf 210015244501054)) (node (node (lf 4228112411) (lf 123159932829786) (lf 4228112411) (lf 4228112411)) (lf 12027628456416746422278) (lf 140202699579599) (lf 3227925)) (node (lf 96768164659336) (lf 14832771277) (lf 13355938164705535279146) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 16040714443) (lf 16175177963)) (node (node (lf 401425) (lf 14630469637) (lf 401425) (lf 401425)) (lf 1515577) (lf 52232641372183) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685090977) (lf 139103322218709) (lf 17249067233)) (node (node (lf 10625473221738958618640) (lf 139654889193596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12101424440460528091144) (lf 141302345490593) (lf 3227943))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 132505178595529) (lf 1957999)) (node (node (lf 14161207443) (lf 10200743943) (lf 14161207443) (lf 14161207443)) (lf 855787295844155546) (lf 119311441764505) (lf 141303956283609)) (node (node (lf 120407194820755) (lf 131953878499386) (lf 120407194820755) (lf 120407194820755)) (lf 5033746499) (lf 53332690001999) (lf 3227907)) (node (lf 6644097059) (lf 58829979607107) (lf 16443613349) (lf 3424567))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 12819243183) (lf 5839151123) (lf 16175194287)) (node (node (lf 954846693886673028) (lf 16107233392) (lf 954846693886673028) (lf 954846693886673028)) (lf 12685107357) (lf 136903761928345) (lf 141304224522429)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (lf 11953868503918561476612) (lf 140202833862875) (lf 3260685)) (node (lf 1368227) (lf 1679437) (lf 197919610052680) (lf 3227973))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 16174686383) (lf 1531270608053633044) (lf 13577312605488510992432)) (node (node (lf 963857191877664902) (lf 14362484822) (lf 963857191877664902) (lf 963857191877664902)) (lf 12819325103) (lf 120410684874907) (lf 141304358756543)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 118211393167559) (lf 9371954918371161194654) (lf 3375385)) (node (lf 1400875) (lf 15906611405) (lf 131407546245291) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 1712209) (lf 15906726093)) (node (node (lf 1450129) (lf 15704342533) (lf 1450129) (lf 1450129)) (lf 8120639513) (lf 1540282755446259734) (lf 16980582645)) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (lf 17248493745) (lf 139103053717709) (lf 141304224686305)) (node (lf 10805829785) (lf 114912455614661) (lf 123709890896033) (lf 3309867))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 15906349229) (lf 132506252353741) (lf 69826572574799)) (node (node (lf 1677893651) (lf 13422878792) (lf 1677893651) (lf 1677893651)) (lf 103366643761306) (lf 136903762043081) (lf 136905573990584)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 13624713411) (lf 69825498701855) (lf 3326211)) (node (lf 11476983971) (lf 120410416455883) (lf 15839297700) (lf 3391803))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 14698586323) (lf 16040943823)) (node (node (lf 2080579607) (lf 16912539772) (lf 2080579607) (lf 2080579607)) (lf 16980091053) (lf 9150593986187843141784) (lf 1153060609204256956)) (node (node (lf 14832345237) (lf 139652204838996) (lf 14832345237) (lf 14832345237)) (lf 13758963909) (lf 123710025162911) (lf 3211535)) (node (lf 12416508069) (lf 7315529805) (lf 61030211084363) (lf 3408201))) (node (node (node (lf 1433745) (lf 57349) (lf 1433745) (lf 1433745)) (lf 4094107669) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 18143619768329) (lf 15033573472) (lf 18143619768329) (lf 18143619768329)) (lf 17114325151) (lf 990912328639266970) (lf 140754602934462)) (node (node (lf 14966595743) (lf 136354475212896) (lf 14966595743) (lf 14966595743)) (lf 13893165251) (lf 1843297) (lf 3162395)) (node (lf 58827831894059) (lf 7449747535) (lf 129758144315562) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3178857) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 53331750395977) (lf 16980517101)) (node (node (lf 1812127763) (lf 16643981317) (lf 1812127763) (lf 1812127763)) (lf 16711622809) (lf 999917878962176198) (lf 16980549845)) (node (node (lf 10404369013426501156891) (lf 138548666662936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1153025970829459616) (lf 9298167940976811278492) (lf 17249018097)) (node (lf 15100813469) (lf 119311039013061) (lf 8302034753247350751392) (lf 3309873))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 8855446076609906966672) (lf 13503521126143666798638)) (node (node (lf 5704458261) (lf 14362402902) (lf 5704458261) (lf 5704458261)) (lf 4094124061) (lf 136904298930389) (lf 208915598770236)) (node (node (lf 4093878299) (lf 128656283091016) (lf 4093878299) (lf 4093878299)) (lf 14161633475) (lf 69825364451407) (lf 3514795)) (node (lf 1315075282931302404) (lf 129207314784459) (lf 16040648871) (lf 3178813))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 14430134467) (lf 17114718415)) (node (node (lf 5838725143) (lf 10201735192) (lf 5838725143) (lf 5838725143)) (lf 4228341807) (lf 1558297154224275482) (lf 2089087)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (lf 1630279) (lf 140202699612375) (lf 3326223)) (node (lf 12416508041) (lf 13758980293) (lf 61030076801099) (lf 3195211))) (node (node (node (lf 1695879) (lf 10201636888) (lf 1695879) (lf 1695879)) (lf 169328549068820) (lf 9003002018649834406084) (lf 132507191877809)) (node (node (lf 10330428900450345598996) (lf 16107315312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819341489) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 1585320401457250336) (lf 3178785)) (node (lf 102816082665643) (lf 7449731143) (lf 62129722712141) (lf 3359067))))) (node (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 16040730831) (lf 68727060930605)) (node (node (lf 1187857) (lf 14228168788) (lf 1187857) (lf 1187857)) (lf 170428463513622) (lf 9003002018649834291348) (lf 9445818464107209818288)) (node (node (lf 6789122479188201341064) (lf 17046683665) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17248542897) (lf 139103053766861) (lf 17249067257)) (node (node (lf 53328528793629) (lf 139654083887216) (lf 53328528793629) (lf 53328528793629)) (lf 57729259986953) (lf 123710025179345) (lf 3227941))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 114912858317001) (lf 16980484301)) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (lf 1414164371814563866) (lf 123709622509781) (lf 25233924152)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 5033730115) (lf 53332690034767) (lf 3187075)) (node (lf 2885984291) (lf 972891882211803272) (lf 7181459523) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 5704933395) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 15704342535) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 136904298930377) (lf 141304224719037)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 46734412128323) (lf 105785658223678075989245982) (lf 3178765)) (node (lf 3154436131) (lf 981897982156300482) (lf 15973531814) (lf 3547567))) (node (node (node (lf 647185) (lf 3359103) (lf 647185) (lf 647185)) (lf 11879702701) (lf 186922681647172) (lf 62129856946257)) (node (node (lf 118208171532435) (lf 14227767313) (lf 118208171532435) (lf 118208171532435)) (lf 8523341871) (lf 121510733373595) (lf 1720444884026638398)) (node (node (lf 6375596059) (lf 128657491050586) (lf 6375596059) (lf 6375596059)) (lf 12027664488512300269574) (lf 140202699579551) (lf 3211543)) (node (lf 101166211170440) (lf 15906513101) (lf 13355929156955920744490) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14966972615) (lf 132507057873101)) (node (node (lf 663569) (lf 14630821978) (lf 663569) (lf 663569)) (lf 466969) (lf 1540282755446358086) (lf 24831082578)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17248526521) (lf 123709890928797) (lf 141304224751857)) (node (lf 10625756950164884652048) (lf 12101532526851584983048) (lf 123709890961617) (lf 3309863))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 15906250925) (lf 132506252353743) (lf 69826572574827)) (node (node (lf 14161240211) (lf 10201653272) (lf 14161240211) (lf 14161240211)) (lf 104466222637226) (lf 123709622509769) (lf 140754200461528)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (lf 6644359235) (lf 69825498701911) (lf 3252619)) (node (lf 6644129827) (lf 12175256455500821782594) (lf 15906414757) (lf 3506487))) (node (node (node (lf 368669) (lf 3473785) (lf 368669) (lf 368669)) (lf 16040468655) (lf 6107586627) (lf 140203907735759)) (node (node (lf 954848892909928580) (lf 16643981319) (lf 954848892909928580) (lf 954848892909928580)) (lf 16980091067) (lf 9150593986187843240136) (lf 139104664527069)) (node (node (lf 12684894365) (lf 131955623329876) (lf 12684894365) (lf 12684894365)) (lf 13490495683) (lf 123710025195679) (lf 3293453)) (node (lf 1433767) (lf 5167996997) (lf 197920146923592) (lf 3342661))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 1450157) (lf 186922681532436) (lf 13577312605488510795824)) (node (node (lf 963857191810515078) (lf 14630469649) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325087) (lf 999920078253867210) (lf 140203773386943)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 13893181639) (lf 9371954918371161129118) (lf 3424537)) (node (lf 25841543503907) (lf 1695823) (lf 130307900137643) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 53331750412361) (lf 15906726061)) (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 1515673) (lf 119311441748167) (lf 2040053)) (node (node (lf 50031738707987) (lf 128653061865496) (lf 50031738707987) (lf 50031738707987)) (lf 17248428193) (lf 139103053717661) (lf 17249050865)) (node (lf 123705863954585) (lf 119310502125765) (lf 123709622460577) (lf 3457325))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 5704425491) (lf 14227767303) (lf 5704425491) (lf 5704425491)) (lf 104466155389082) (lf 119311441666201) (lf 140754200232120)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 14161584323) (lf 52232909938767) (lf 3350935)) (node (lf 93469629776035) (lf 129206509478091) (lf 16376168612) (lf 3440955))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 14295916739) (lf 16040943791)) (node (node (lf 47830836387863) (lf 17046683655) (lf 47830836387863) (lf 47830836387863)) (lf 16980091037) (lf 9150593986187708924056) (lf 1153060609204125884)) (node (node (lf 14832607389) (lf 119861129461846) (lf 14832607389) (lf 14832607389)) (lf 14295834821) (lf 140202833862863) (lf 3244303)) (node (lf 11208532105) (lf 7315497029) (lf 61030211084331) (lf 3424585))) (node (node (node (lf 1695889) (lf 1187845) (lf 1695889) (lf 1695889)) (lf 3825508373) (lf 134705007239381) (lf 132507192107217)) (node (node (lf 31338296188951) (lf 15704342545) (lf 31338296188951) (lf 31338296188951)) (lf 140200551866543) (lf 999919527894007962) (lf 1153061708313116862)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 14430036163) (lf 193520556818512) (lf 3195163)) (node (lf 58827831861283) (lf 6375989323) (lf 130857655943338) (lf 3424599)))) (node (node (node (node (lf 73733) (lf 3391851) (lf 73733) (lf 73733)) (lf 7315234853) (lf 62127843418185) (lf 16175177933)) (node (node (lf 5570224147) (lf 16644087928) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 999917878962176150) (lf 2007253)) (node (node (lf 87421711769747) (lf 139648178307096) (lf 87421711769747) (lf 87421711769747)) (lf 1153025970829394080) (lf 9298154428528259072156) (lf 17249018081)) (node (lf 15100813465) (lf 972891882211819716) (lf 9445746397716005191840) (lf 3375413))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1728595) (lf 13503584177088541343790)) (node (node (lf 5704491029) (lf 14630469639) (lf 5704491029) (lf 5704491029)) (lf 8389107771) (lf 123709622493337) (lf 25502392380)) (node (node (lf 2214830101) (lf 131954818023496) (lf 2214830101) (lf 2214830101)) (lf 945866985711370435) (lf 69825364451359) (lf 3547567)) (node (lf 1351843) (lf 120410416439491) (lf 1949894) (lf 3211583))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 14430134419) (lf 17114718383)) (node (node (lf 84023517438318590189256710) (lf 12482723857) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228341791) (lf 1558297154224209946) (lf 69826438225983)) (node (node (lf 4228128799) (lf 136353804124246) (lf 4228128799) (lf 4228128799)) (lf 47833655337027) (lf 122610245099679) (lf 3490067)) (node (lf 12416589989) (lf 14832738507) (lf 61030076801067) (lf 3342667))) (node (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 169328817504276) (lf 8117540287063797563540) (lf 141303419347153)) (node (node (lf 10330428896601853558792) (lf 16643981329) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17248542909) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 44535120453701) (lf 193520556703776) (lf 3211553)) (node (lf 129204361732267) (lf 7449862223) (lf 62129722712109) (lf 3391835))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 13893198023) (lf 13429734148749316948012)) (node (node (lf 139273) (lf 14362001413) (lf 139273) (lf 139273)) (lf 170428060712982) (lf 1761367) (lf 1153054011731607728)) (node (node (lf 7969714099905612644488) (lf 17046839422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17248542881) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 57729259970569) (lf 141302345490649) (lf 3309861))) (node (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 123709085573325) (lf 16980484269)) (node (node (lf 14161191059) (lf 1187847) (lf 14161191059) (lf 14161191059)) (lf 103916399583387) (lf 119311441764553) (lf 206716307046456)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 5570601027) (lf 69825498701915) (lf 3195139)) (node (lf 6644080675) (lf 1663051) (lf 7181459491) (lf 3359031))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 11879702699) (lf 6107619411) (lf 17114734831)) (node (node (lf 117108525703317) (lf 15704580202) (lf 117108525703317) (lf 117108525703317)) (lf 11658900734477227884572) (lf 123709622395033) (lf 141304224653533)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (lf 46734412161093) (lf 123710025195735) (lf 3195149)) (node (lf 1324083581831888902) (lf 1053955576194228418) (lf 15973531814) (lf 3178821))) (node (node (node (lf 253959) (lf 3383707) (lf 253959) (lf 253959)) (lf 1450159) (lf 186922681647124) (lf 62129722695761)) (node (node (lf 711652314142883974) (lf 14228267092) (lf 711652314142883974) (lf 711652314142883974)) (lf 8523341855) (lf 122610245066955) (lf 1720444884026638398)) (node (node (lf 4228112407) (lf 131956025983066) (lf 4228112407) (lf 4228112407)) (lf 118210990497987) (lf 9371954918371161194702) (lf 3227927)) (node (lf 101166882275464) (lf 14832738501) (lf 13355938164155175485482) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 16040714439) (lf 132507057873069)) (node (node (lf 1187977) (lf 15033171973) (lf 1187977) (lf 1187977)) (lf 991289) (lf 1540282755446358038) (lf 2007251)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 17248526513) (lf 139103322218701) (lf 141304224751841)) (node (lf 10805829789) (lf 12101532530700077023240) (lf 141302345474265) (lf 3162411))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (lf 12684992677) (lf 123709085556937) (lf 62129856929871)) (node (node (lf 945840594210685075) (lf 12482723847) (lf 945840594210685075) (lf 945840594210685075)) (lf 104466222637210) (lf 136904298930391) (lf 140754200461496)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 6644392003) (lf 53332690001951) (lf 3260675)) (node (lf 11208532131) (lf 12175328513094859710530) (lf 16376496324) (lf 3522871))) (node (node (node (lf 630813) (lf 3506553) (lf 630813) (lf 630813)) (lf 11745452199) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 8265118743802991411352) (lf 139104127525053)) (node (node (lf 14832378013) (lf 136353669906516) (lf 14832378013) (lf 14832378013)) (lf 13758931139) (lf 123710025162959) (lf 3326221)) (node (lf 11745419427) (lf 7315497035) (lf 1925227) (lf 3162439))) (node (node (node (lf 9961593105864873607174) (lf 3506559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686381) (lf 121510599237843) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 14630920282) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 999920078253867162) (lf 140754603065566)) (node (node (lf 10805829783) (lf 128657893703776) (lf 10805829783) (lf 10805829783)) (lf 14430052551) (lf 9371954918370892693662) (lf 3490073)) (node (lf 32438747504683) (lf 5436465223) (lf 130857723322570) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 62127843434569) (lf 139104127639757)) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (lf 2039993) (lf 122610110881991) (lf 16712114389)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295642878112) (lf 9298167940976811344076) (lf 17249050849)) (node (lf 15100813471) (lf 114912455614601) (lf 141302345441441) (lf 3178801))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 8265082710607389065360) (lf 69826438324303)) (node (node (lf 1946361877) (lf 14228185172) (lf 1946361877) (lf 1946361877)) (lf 1548349) (lf 136903762043033) (lf 2072701)) (node (node (lf 2214830107) (lf 119860189937736) (lf 2214830107) (lf 2214830107)) (lf 13624729795) (lf 69825364451415) (lf 3416479)) (node (lf 1351717) (lf 120410282221763) (lf 134156257886372) (lf 3506491))) (node (node (node (lf 1679505) (lf 3375485) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 14295916691) (lf 140203773485263)) (node (node (lf 5838675991) (lf 17046757502) (lf 5838675991) (lf 5838675991)) (lf 1135011022429847708) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 8117414157133615939732) (lf 123159664394326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14295867589) (lf 140202833862815) (lf 3260687)) (node (lf 12416589991) (lf 12249124497688531386436) (lf 59930565173323) (lf 3457353))) (node (node (node (lf 1302663) (lf 1187973) (lf 1302663) (lf 1302663)) (lf 169328817668132) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 18143619751945) (lf 15704662122) (lf 18143619751945) (lf 18143619751945)) (lf 140200551866527) (lf 123709890978005) (lf 140203706269886)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 14430101703) (lf 193520556818464) (lf 3244315)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 1941613) (lf 3490135)))) (node (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (lf 7315365933) (lf 62128917192781) (lf 16175177901)) (node (node (lf 5570256915) (lf 16912449541) (lf 5570256915) (lf 5570256915)) (lf 1414164371881812010) (lf 972895731106496662) (lf 2039929)) (node (node (lf 102815008792731) (lf 109963645616186) (lf 102815008792731) (lf 102815008792731)) (lf 1153025970560958624) (lf 9298167940976408625308) (lf 17248952545)) (node (lf 8264866511433774596240) (lf 936859236700815496) (lf 9445746397716005126304) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154468903) (lf 5839167571) (lf 16175194347)) (node (node (lf 83418980732527781374738436) (lf 14630838362) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570860077) (lf 136903762026697) (lf 208915598770236)) (node (node (lf 4093911069) (lf 136352864600136) (lf 4093911069) (lf 4093911069)) (lf 1613893) (lf 69825364418639) (lf 3383707)) (node (lf 11611185315) (lf 129206509461699) (lf 1949862) (lf 3277119))) (node (node (node (lf 918828892453732484) (lf 3473789) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688749) (lf 14698569923) (lf 9372026984762365821102)) (node (node (lf 87421443301523) (lf 12483436602) (lf 87421443301523) (lf 87421443301523)) (lf 8523341883) (lf 1558295504352788506) (lf 210015244632158)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 47834058006599) (lf 140202699612367) (lf 3522835)) (node (lf 828759099600830600) (lf 15906480331) (lf 13355938164705535475786) (lf 3457357))) (node (node (node (lf 1695903) (lf 13422362629) (lf 1695903) (lf 1695903)) (lf 1387141674337337364) (lf 9003002018649834406036) (lf 1153054011731837136)) (node (node (lf 10330428900450345598984) (lf 16644186232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819308721) (lf 121510733455565) (lf 17249067261)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 57729259987013) (lf 123710025212121) (lf 3277089)) (node (lf 102815948431523) (lf 14027448523) (lf 68726792478797) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p2300350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286c3108a4c960f1a6c36a86d30a2a29da582c6bd10ae1cfc432899c960709ec13e828b16030adc1904a9788662a5a50dc2d514352bfe1f283e10b5d2bf60e785c295f71164228851c95f3192c57bc1cf0b7d2bce5798af58a1e18943684af38fc21b44369851114352b2e1bb8aca95e30f9c1ac4aef896613144ab4aed8c961a1a575c091012a23ac47984af0b412ba657486250c4e2baa311cae90c461884575c9b100be0b5436a4ae98da21b4c16989b095cf2584254895295cb05bc0bd831c9363141c4d84ae388160ffc3434ae18c9a10ac3434adf898e168256bc36d0b79276e32589da93df2b5c14789ee95bb09c43444adb8e6e2b6642386a095af28bc4f74ad5839a079c12685be95a7095c0f34ad1866216d2567ca6d0d412b3641b87d6959719242de4ac98bee16ba563c4530d212b160e185c69587148c2bb4ac18c8e16fa55fc1c305052af616f8a8e952728344234a51838616fa4f7c89b152627bc5284abb8e7e1fc42464ab58d722aae3c588569527226c4f780f510f22aac443829901ea21e4010801f0d6a284c2618a92955703d443c84b7156a1ad24f7c89b157627bc55a80f510f21c1438d88a3112e14b45558ab69577226c4438ab501ea21e455cc4b7156f1a543594ab581ea0a6443c4ab393ea1232558c84b0fe92abe43387f09557130c265888310fe29642108aab0fd52ab625b86b294eb184436c40f581ea226c1498021003e09ec3cf8737108e03d453a4a7d87e229f2401c85310052a8615682091013263c348475b90121cd603787350eb503d606b80f4953b0af41504a83884215ea53cc4470a46136a4f7c71d111d1cee22c8a7881eb221c067873b01ea27bc528c69505161aba4f7c9ef095e12a4259888f110621fc011801f0e36225c2108a8308d927be011801f0e3a1c1444788a313de220c23687e90e6e20342bb85210a4e2a824f7c28b0d2e1aca39dc8870e7612a444189ef0fa7008c00f846c8e771f4c010801f04f61e8c39d87ed14a21ab24f7c7ed0e761e8c4fe47d3910e033c011801f003a1c74382871b111e228c44b89ef095212cc441887f084211b43f487370fa620341c5857506b614842938a9d094527be011801f003a27bc43f8421155a220c23687e90e6e1f4c406838b0aea0d6c29084a0955b1084011801d08a2279424f852106b60e2c3ea8aab8e72203c2ba49ef8046008400f89ef1106284c2364aa98a4215ea553c12f05692a9630e805e9547182c3414aa1953a127254fc9930d792a7622c888a95370d542d74a998c421a2254bc61d0d1129de3108a769327264c3d04a9593261faa549ca5911052a4634b84bf0d652a3e29686e2951b158c545c65b0ddd2a261b785bc950f1b7c542c78b1015095612a808295071fac2be8a818e72203a53fc5310af629f61f986de94f7216c3cf4a798a8e12722e2c62b0b8929de311805e94eb1a9444d4a73909e29c640a876e94df0dbc24f4a6d8e7221223b9c8530ee529ae37183fd0dc129a62ad84ee94cf158c041477590aa1dd2532c6930e221aba531c48d07f61b7a530c6330dbd297e138831e94bb0d6c52dc62b0b792966011801f087e11a252bc559078213d252ac4a90d59294e14b86ae94a3008c00f869708da220a527c6470de1293628986d094971af4524c847148f216c42c4a45895e290e38e86ac94831a5c25486b2947f1a5c25482970d6528f64d1879c94771c143574a398a4e1b8a51bc521093928d622884a50aa21272517c021003e09ec517879e946715742514a318fd228be39b8a2d908e1a92515c28314531e9c513c73f108a1a92512c62b0b7d28862298a2094470f0c27a4a2189ee13ba39ec73d0f49287e13881e6943b186c3444a1b85a6017a50cca0b0d49285e39d87ec942b1a543574a1384f628463f68a0f902a1e8a506c85b0fd1282e422878b90ce2192396c06f0eaa1cb43c581c6941321244258832940f156c2514a058fae20dc4264a0390861e2a3d8c73f0f61280603783ed010527fe37f86d093fb008400f827a93df0dbc4f749fb86aa0e924fcc6110da527de25f86ac93eb1fd4425886a93e71c6c35747d190861f424f8c35b0b8527be22884a7093d27b632386869397272c3cf47198e321ab24f5c36f0b8527a615e827693cf180c302805093cb1144254849c93c716d42d883e90c3e017a4f0c5b50b620fa41ac49d9881e27624efc65d081e020a4eec2090be9276e324808293b3096404149d78e021bba4eac127025e04b44ea801b03fe080c02f83b301052756093812d076e0ef402f81fb0105274e37f86ee936f19744db49d18dfe1bca4e7c2f705ea020a4e6c6990d21272e42d8846939302ec48949999332001a4e3c11f055d271617786f693870bdc2b286f6938302c413d49bf825e13ba4dec2ed055d26ee06b82849373123c23389b5936a1fc24dbc5610abe020a4dac73f0fcd26ce230845f003526c6282805e935f17c42fa823307be017a4d6c6590cae020a4d5c75313530144394c7290e8d269e0e6825a8e471c8c00349a5800e014439188530e89268e43387a68c3318643a847e18c4e017a30cc8530fc1185e30c861700bd26861e0855f09d9267e34d86d8933b0b7c370499b86de126a4ccc06f0e4e21543a949978e5226563a9806e93271ce442e4991866617ba4c7c45b08ba006a4c6c1cb0b85) (ReplayFast.packedGroup 6 0x111c04980911786212c4358b9297871fac3fa884908ca12341bf86a096030a2c237858f1602240a5e0c28f08de23bc223858f09c21a94423884d108a216c41b88670fd220d43f8848d1782142c4738465067e2f0c26388e30df60df434c86ef0c56191c47d8ac90cd12f0e4738b7596ea236a5e0c8ef088e211443387f108de014c02b851d097a2d9c46d4bbf852a0412237c05300ae11bc28c4bb18b922ec43674bbd8e1a287604a809314392eee223852316cd2ee642588491669204e04980910e2a23ec2e486cf101e204c4258815109221bc35486e305160b6418b4bb78c361a12237c46f08ea1a425d8ca810d511bee2e486fb11f52ea62be8ba7902a204a5d2c45113352d362fc86b8968f005c0978b4c8e7f0a2c18b4737819e0a12358c3510b5d138e2238b6689c32e9c27188ff0e0a2ec447d8ba912062e9447584e10a422edc16c82ef11be2ed434b885710b21cfc39b87a7101a2d1c35884bf0976238c36788f2968f0a2c14c8b4705092ede5d384e311fe1c140498091052e0c7a271c4e3174e2ea44818b37108e1cdc42c8bb511be0bbc04980910b022ecc18e44e3974e2ea44818b37108e1cdc42c8bb511be0bbc5d28bb111f6024c048807500e215a427186b90d7a17dc2fc82b711ee0c7437485ee976b0af435e4bb3856e1af25d8cba70e122eac5d34baf955e202a5d6c5f70d112eae04a809313d92ea65d284e100ea01c4280850b0ad12e9e5d284e100ea01c42b784f70ae12e962708ba388a22e825cbc09501262e5a5d0c69d0d212e7e34b8a54973b2194433882e97370adc18b4b9995561af25cbc6890d0e17dc3158b958d722aac36f4b018126024458088570e7e21945c9c6e317230b6418f4b018126024458086bc971f15dc5c6c6bd1717291c406457f8d361a42270c05700a613842bf85510ab614625c4c0950126186c4dcc7150d1115fe02b80530afe14642708459139a26e25c3c8450e7e21945c2ca5b0dbd2e0e2e486cf15021a825b0c0bb04f51b3e21085748aff26e42bf85810d9e2d8447f4b8190d6289e42587aa8d9f241c1478b37108a1cfc43284e10a8e23bc2c089b911ce14840498091144e1b3c18e82d90dc52dfe4718095011e0dbc1d14b7d817628c65188466962f02ec58b86a6944f11042908a2716f71fec41c886509b21a3436f83a70bb618ac2f788f69373138402b80530a3e151c28e44e180ea01c427089b90add138602b805309c2147c2a5851c89c31a64270869096f31fdc40a87ac96e71fcc42d883a96e312344da8464937315fc47388eb16e223fc4dc8b7311b62dde59a8b75908e1cdc3f48b1c96e70244047829502152a06540884896e323ac473808f137202445b8810b11b610fc2908b5e96e323ac473852116de0a6c46d4b6f887e2d7e05d8b5f169d2db637c8b609373033c47388eb0a42024404789b9016202ec46d8b63852a04325b0c6930d5926e621f89b889c323ac03888a900ae014c27085190afe2d8c5b04b6b955e21125b0c091011e2dac46d8b61020d2dae4738b1d0fce1cfc3f8852111ce2da621f8b6781ae123a5b2c3a311c52d8e05580ec96c3014c43b80a701992d7e3f38b5d81ae1cfc3f8848e96b7035c05d848f16aa09e25acc54b0b3d2d5e21f846496ab2abc3ce4b538c5a1b7a5a8c46102612d3e21f8466969b0f1c27a4b4b8a5a1b7a5a4c43f08ce2a5435f4b4781ae236a5a2c4210ce12d0e2108668968311243914b3f8f4e219c3b54b3b89220e0407e472790aa1c9a4d5c9ab00dd2ce62f385e1079e0eb237dc09501261bec4f647258d321c92585c74500a11c9647b8903161623cc43a80930122021459c8845108e1cfc39b886510b21ae435e85f70bf217fc30082b7058a0af447d805111be1d1439287511676241c38482ef06392cee04a809316762cf631586829677229c04286e10dbe05ac29882e500dd2ce634a88ff166f0a3c3524b2f8966132c4758b2391b62c7621f8b329617240c58586ab11fe2c7447584b11646236a596c70b120d2c8e14986a5165a23da58ecb23165e2c2c35588ff163a238c2e48b2a932f265c3a34b1d887e118c58586ab11fe131c46d8b1d166b0a4c3524b1d963a239a599c0bb08cd2cc60db85b2965f2c2c35588ff0d4223dc4818b2d964a17e4595c71f11f52c964238b1b8e6e2c3642c86b896172c2c34a88fe96172c3404a80910b3e14845858b1b11d615442568907164a238a58dcb0b0d3a239c58680950122167c290808f087e2c6c4838b2511c6131c46d829301761a9442288470e7e1cdc3f887e9091a11a4594c35b164f0cfc1cf4b25812a024c04785c911f61a1c344862b0b561b7c0f488650516289a58dcb0b0d3a239c04a80931636236c26388e30b9227b447d4b238d3a239a391c7250e452c8616c8b11856e0c72585c8f7120602540498b0b16212c36481805700a611d4473851f0b1e1a5447f8b0d11c612b426388eb11b610fc58d4b1f8d422c7605d8b17962e213a58dc8f7120602540498b0b16331ae405d8861162f285c2334b0d812a024c0478b0d0b9223ec34485f70b5607a458ac6b905162c4e42e87398e7221243524b0d961a2c4634a88ff161f1ae456dcadb10b12c3647b809501262c2e2fb85f90d1223ea52bc45914ad2c26037863b0eb2201c41547d990a61f62583c45309dd293634d8715160e)) (q (ReplayFast.packedGroup 6 0x2b1c28f47ed812a024c31f8aa28fd712fc4fd451b89c2025404887eb11c6131428d47eb88ea138439280f90fda241c27d890309ee239c21f8487115201d41bd8b190c561c7404a80930122168426488db16661f9c3f588671096219442e86e116421af25b2c6b9152a1192597c84b0fd52c662de837908be2ace34a86908fdb1c0c5e347258e4a23dc3f68b190e362aca58cc4e1012a024402980570b421ab434b851e956723dc39287ed08ea03e455988e709ee1c14479890311f617e4483852d156a2d4a559c8f70e4a1fb402b805308c61c7428f49b3835e26ca3f6c47501f2025404784fb0a021a4c47988e70d5a10fc37c870d120e23ec316852d0dbe21ac432884b10ce1fd4405848d0d9e0d6c5b2472595661c6c02980570fda2acc2c7851f08e61c9402a86290b5d2ace3f6872500aa015c3578ab30c52014c43b80571632147c26285af0b620d6419881d30b852c6623985ae9567240c23a80f9012a024c5bf86870c8e241c55988f309ee132447388db087e2c62559c475120614b45cb47ed977a11d407c850111ce10fc27d88f311ee01cc03a88fb0fda1be4483865f0a5a18b42de86df06b62aca4f6c9b30d211fb6270847501f213ec28088e70e4a1abc145848700e601d414c88db099e02ec59787ed102a1e8c5d685b5072a16f432f86f305b227b25d6c1b704f511d623a88ff175a1a4c07c8bd711d51db6425876c975b2eb423a88ff11d6014c02b84a9095e147a5d6c0f908ea23fc4758459175a2f7634b8690975b138423a88ff012a024402980570a36147a361c84b0fa911d647586c308e92e962538ba488eb0a3c23a4b7f812a024c5d6447596fe240c23a88fb012a024c352884710b621645d686b896ff11d447d805300ae2f745bf4bdf967a26725eec0f908b22e825edc2d90e6d2dfe38f851e8d9b1f143d746c391d611d447d80f908b2025404986910d861b343444b318e121bba23ac0f916622dfc23a8bd697b302ec2364bd788b21a42598c0f908b227345bf80f909c2014c02b89030a3e12b42588b3097ab2e4c47b4b3191c6172446d88e708b201c443b88a900ae0a44350884710b621643cf86b90bee2f441ac80bb166209ea5e8c01706ea039c2514bcf837a06d25bfcbcf12062dfc07c84e117a21a8422c849b06ea211c422885b10ce21643d3828f169a23dc067887711521af415b8bb511be0a1416c82ad179a0824070801a97a70a5418b4bd181f21164270849c979f03e422c89cc979b01c44548bcb81ce2f2605482ae978f19443774b7f8b922dfa5dbc6a11417282c36f4b7b820e236a237c1cb0b7d03e607c805300ae14745d1846e961b2174387c84b10922cda28dc71d0b4111be270809508de0244029805701f2146c2d0870f1659204e38e88fe8e1f23ac270809508de0244029805701f2146c2d0851d120623bc38f871d11f623fc38786a1108e204c42d85f716191c3e2e489fb11c503e607c87170e1d204e29b8447108a219c5bd470f8e1e238c237805300ae27ec28c470f81f21bfc38780f90d9623bc409871711e5204e48388ff0a4e204a07cc70f11fe03e423788ef09c20254048805300ae16844798519176e23ec4fd88e30dde241c2938b8293f7025404789fa976f02540498bb6971320dc41a470f8d3211bc02980570e1d11c623886990b5d287619985ae81f31a64237805300ae03e447f870f943a16bc356870f0a3211c62388690943b1a6436386ac81f32e2447d862b08de138404a8091011e01cc029807500ae28742fb86c70c22168432f88f30a3203e45e383a511c52f1e37d84210cd22b3e5678832975f0a3c35440f98122023c19f835508f2238c37d84210cd220cc41a884b106e1f54424881107221aa42be80f905162a6e08688da943b2e2447d862b08de23bc27080950122014c02b8a1d120e2a6c28c87170b412c5e2e48aeb8d422a4e549846495371a6428588f30a4e1b7c432886710161b3c54d88e2943b1a6437f86d3056e0a3c352884710b61e7c13b81b70b6126e65d7848c8fd3025404989b888df23bc270805300ae11bc2b9858f0fd223ac57584a511fe14742c784a511ce12b447184b1143a236a507c7ed141e09e250ec2930882287447d85c9162d2f1619f846497870b6418e4b0195661b7a3f4c7e911fe11bc25d84c911b6239c47784471602241c5afc53716bd2c0623787e911fe132446d84bb11ce163c27086f305b20a344f6c0d701762d3c14289a30fcd1fa6477846f0b1e13840298057160214dc48389ed0fd214725e0c35b1653070c2e147e991ce2ca4263828f11c61bec048808f0d4e211c422885b10ce1fa43d38b4f01621bcc16c8285019e2efa3aac75500dd2ca6473869f088e121c46d84d10526025404786f31782035c3d487af10b61f143f487f908ca2ca424849ed91de2c0429b890708de163c23a84730972142c4f6890297830b644dd49ed812a024c4f688e311f61724350884710b6216456486b89727172456d8b4c960311bc47784470b1e229c04288751782241c58086a5108e2124422885b1096219c3f488590ffa20ec43587f109b2136c36f86e3091a123c12283fb02ce0cac037875310aa1d1c3ed8b9311ce142c4818b970d721af447d813b13cd2e4e23283cd075e176c3464b019782241c237858f11de2c0428588e70526236c26388e30516) (ReplayFast.packedGroup 6 0x1e7c5008a73030630d418d4af38d322bca500c37b11ca22d44418425121a2b4c01e8a15129e0a34353884f102a1dbc06b884710b61e7c42288670f4e0a1c0e181e5036e09dc15b831b030603fc020874110a61d441428241181609b413388b711ce313c4a98c1705ce065c5004c0b884a24341468ad301ae00f418c831f056e060c3d78a73142a253a539c6a714e63122212c885007a010c45b88e7142a253c14786a7108e216c3cf8c5904ce09b46058c5b0332064c02f808306a610941b6839e98b70c6c1cc82b7016209e262cc31903d20adc62bc1b704ed304642a87c8981b010c6068c1098ab0b343694c53859a2f9c36b4c518c5630ec2df4c0b807a31340218ad3116e239c44280cf1816254c60b8c0d898e06740868c0d0635313626586b4988318ac36e87bc8f8302940a280cc8f7b124c1ad85c08733010c082431583060c5a01ecc4115a60dec01e825d04e20c54187894d0732253c14786a1108e2134424884510b620dc42588670f3e20d443587a70f7a254c3e0890d01ae305c1438717038625442df862b0cd619bc30186188f83253c1478c1118991ef65698c41007a099c136830f0732253c350884f102a1dbc42288670f4e213441b8835108e216c3cf828f04e2253418a825d053a239444188b50db61bfc38589511292313448680d7050e0a141208c4f189206240c382e90f7a1f0442a88070e8e1d644f3806f0cd60fcc3384c4f838607940de85bf0ca2313a626c8b711ce22140218105016209ec0db81e50b8a307c00b834d06d203341cf85bd00b6101421d45c583660ab21ccc271129a0c5412e86950e0a1c4438e83990d66254c4a88949121a31342e24c4f841a0ab2626c69503a216e42fb85b08b8b16fc2e1862b072a2b242e24c1f983e006a60bc9490a5a253c350884510ce1fc46138a5d09252fee1ad85bc8b8b2d2c5ce866a8b73035c0e1828d050e2c6c3d443998086132c085403d95a6239c442803d056e0b3416582c912a2017c1a98c170d2a1c1438e86b312a62524265890d01ae0a343d783990b8a070c0ea82870b721ea42fb8c428b8b07840db82770f4a1f1443885c48f5f07a40f381b7038609dc51e8286807b310456988e51106239c4428317030600f44a7828f0d42211c4248845109e216c4258867102a1e7c40787a70ede31240f481e7036e07040e1827704f60a1c0a080d701b2243405f8c1103321d8c4a4805f10860f2c3a480510586254437f89530a5a15da01ec37b11ca220c45a86950e0a1c6c38e86b312a625344a484cb121a035c14687af050e070c0f3803d073203fc3b7881510de17162e28b4a8f5f035c29687a70f5e219c3e2880b0ed621c42bd80ff16962fcc20c80410c6a2fea60bc94f051e1a84423884510b6219c3cf87a704ee305c0db81c303d20a1c0218c4b81ae2432624c03d0086243406b829101fd311e02183a498832b4c24388b7188e0c3c5e48c4101d9311e0678ad3090e22dc623894f051e1a8c423884510b6219c3cf87a7050e070c0f38c1700860c5c0b780ea988f22dc24386950d66132c07480ab0d21311655586ba9887216c42c86ba981b028c6064c4182ea0aba61fc62b0ded309e4a789490a5a2eda569c8b711ce22144a2836f187a306c2e185bd129e070c0e6862b051e1ba456989530d46211443387a7050e033c61384a28dd322dc47386a3108a219c3d38287019e128c3748c2712a5299e18c831f059605cc0cf46e98dd2299a61ec98d131d30ee0e1828698730dbc25a804303d2079c1d181af039a263c24f849b01c6100c0414c378d321b4a61ac8e7110a0adc16682cb059209dc4a8805f036e0d4c35d8c318bee16ca569c6f10de630c42b18043139e099c569461992a6239445a87210ae61b7c3708a7d084605ac172861882671cec24e845d026530ce60982ae98631bc437984110aca15444e7826706320c7c165819e985f12cc35a46198c3201ba533c9c314ce1bda616c527176d30ae4c78c2984120ab2613c521176d3096208808298470abc60983169843148436f4c1f814a0aba60ec2711299306e2598ab6982f0adc1878c16983317e44a54c1784ee06dc0f04bcb82de0c445e54c158ab61bda609c16d0286067a608c043033a131c0854c0f856e1aea606c2cb0199302e37886f3082205f40414c09888e251a603c8e7110a0c7c18b8715056e0b2c16489510d76017c2fb84310d0530161da83bf00be006c1658c0382460aba418ca47106130061a985ae97ff0ad41568147135d2ff6124824f062e0b2c4d74bfb80de2b1c3a04aa58c3e2a923e7c8530f9d2fe616f82a097ef0db42e14bf590ba203c35e813f0aed2fce17385410dc52fc606b849097df0de4200840f0d052fb63528beb939609da5f4c5150a26017a5f3c50f0a22017a5f2c3ef091927864f08be3805616d25f0c029037a263a5dec3e5086d20ee41d868c975b06f42d84255807209525cbc64f05ea1bc25bfc451095211fa4e7c083139e15943794b7382f6128a19dc4ef09e20cec1e34b198d1a2dcc5b34ac790a61d42551c333078d26ce3468b730919209e42988268e4b1be4377451b8e4a1a5428d88f301f211d443b88a91546240c280861111ce16bc2d8843f067e11943f388670fe22b1c32889070a5a12341ad89b30b852b1e2df89b393661a42551c6950a3603e402980570d6e))) (q (q (ReplayFast.packedGroup 6 0x35c142828705ca0b9c0e187bd0e2e254405b88110dbe1ca429f899713cd204606b8c408f7b035c4a48c270a5a18ac3de43138b2e18644a7803d12660c5414a890d166a2124425886b109a20dc41a884710b61e7c42c830d06260a2c4728883116a204438b895118d21d1637082e505ce1ca430280b713ce1d143a3885310aa1d443cc806f04c2105c33740b7816e0b1413c48118db6253c59a884510ce1e9c424884b10d6203c42688370fae20d433088e5110622d4473888512921c842108811185a19bc3348947043217dc34c86d913621b3c2be81c1046a057c29881890402252c37085fb17930b944d5481188420a2c315857d0b7e16f40e1835b050e03cc1c745979792254a18ac619129e00f449988e5110622d45e489530b2e25143508847109a212442d88371096216441a880f10d62ff418a871712a22fcc37086df05ca14fc03787530ea2215442987470f2e31b4408431592a619844a48721084214b4166866f0af6097418a4bfd8c32253c2cb89450d422124425886b108e216c3cf88591792254c4728883116a239c442862b0c6a18cc316894b17fa1c5c4a88bf300de1d4c42a8747180a09b435c85f713ce17bc09a805f07b60a3c1628c7398ae16ca602c619129e00f4350884510ce1e9c423885b10b230140ce8c6597660c5a602c8b711ce2214486804501ae0a4461d81e697fb2f244a9862d129618ac30c894f007a24cc2cb89450d422124425880f109a20dc41a8661116e239c44289490e42108429682cd0af6060c18b825d04da19c42fb82ad0bde08242de8c0518c9165e5e489530c32253c01e89330b2e2544166871712921084350884d109220dc4258835101e2ff4337825d18e30c5c631c1830af92ff645b88e7110a18ac316894b0b7a15f42df837706ea060c2e28bfd1857318c04145979792254c33086190d6e1c84634894f007a24cc45b88e5110622d444285970bf2252c14786a3108e2134424885b106e212c42c883510d61b8417282e7176630ac12e866f082e31be037875310aa1d1c636c9e7159f0b1435e45979792198430c86b70e4231a44a7859704ba2b3c3354c6b83620ab22cbc8b70b2e04ca634c8b711ce221431585bd0b7e0ddc1ba81cd0396020c00d8553032e04a4633c0e503012f2630c894f007a24cc37f870b12a22524350884d106e20d46108bc898cb0cdc1bc4c6398c20aba394c6bb0cd2204416282c3083a1ca23a6c051100e1d325e5c53715b7111c2464597856e2b6c35d458b90ba29b43514133862e162c2cb819b033a065c5e58133055d3186094801a985730ac18b858b0b2e06745e5849c984310846104bc98c32253c01e893317921bda62fc5f90d75308631586690bf219444a54c1f89aa12725e4c52117052ede14b8a149373020c0c984ce936f1a041f28686902319ac35d82c304c1186614b861914291f5641a883710211aae0b9831e8c3318644a2803d12661c1438d871d12a625344a484210a5a1aac5a5886510ce202c2ba46ab8e0a254c30c89450e3a2524296803d12661c6c4a682970c5618d4319862d129616f42df835b038607340e58809121a1f54355480981ae0a341438b7909251f5638289530e3a2524296871112a20adc34a8691087a123435e8a470fe51aae1ad870512a61c744a4852d0e36253421088b711ca220c45a88e7110a1f5400d8c1f015a0abc5e4812f0d5604244a38183088e26e42bd47d581de0d6c1b98337010617bc0ac81930bee01bc18b875104ba214c3388741106600fc42587d5071d02b600d82af015a1a4230cc297142a186414b87050e361c744a9894d156e12dc3558808905f2d4c5558b4c901322dc4738885007a0114417830f03ce072c404482f91ce00f449989490842308c12e866f105e219c43286df0a4e2f5c4a3498f819e0a1a30cc62b116e22142df81cb131e2aca01ec03d052e253c14a890d0c320dec14589b712a6308406b86a7108a219c3f887a7050a0a1c0e188b51106239442788150ede0b941738c5d18822eda62ec52d0a7e01bc3ab87511052214c3bf8741008203f407f80b70319308601e828b052e253c14a890d0c3226dc4a986a3108e216c42c879f186a2124425886b110a22dc4a2836f187a29cc62e8c5b095a308424d4c5d83ae170a62dc8e7182d313e1668a771893066c18e4c0b8d322ba24dbcc0b0d4e211443387f1136d1c9e3938006982f30cc18e49b7916e239c37886f30a422d9c22389b7128d302e45b88e7128a1bc437985630cba273a374c62b0de1186601e8297129e0a54486828b06f6239445a86a3108e2134424884510b620dc425886710b220d443587a70fe21ba406b8287050a0904605895305ce30645058c270a7e1c7c38b806f129a25443a88c1710a6181430187970c3209843374c1983863102605c03d05160a5c4a786a3108a219c3d38295121a1ba406b82870e121bfc385894d12a2252451286a3108a219c3d380d7050a0a1c12081c3109a20dc41a884710b621642df86511832302a512c1c314491ba601e8297129e0a2c4a28a730dd1305e35c89508dd322dc442836f187a170c0e181cd0dd1302e47288830cd619a435d841f058a0b0c569c2610e53014439487988f97210c3e54a738c562a22500c23d04760a0a212c207055900f6212890d051a00f45698a15129e1a9c423885b10b2) (ReplayFast.packedGroup 6 0x253c2e489330dee16fc2de81cd06da020c30cc179055d0c4e2238944807b0c4c47388850e520a543a2894d04e200f44a882cd063a305c627819710221a0201ec619129e1ca414a890d166a211c42d8859176600f21f9c4330b3d00f601e89330c32253c374872905160a544868745129a09c41f98949062622dc4738885063a066c0cb87d7102322dc47389da8faf1a1c4db8681085a017c0418229134d1e66306860f00bd1d1630c894f007a24cc3948295121a2cd442288670f4e2124425886b109a20dc41a884710b61e7c14586e90626239444188b511ce22143eb874512a20b343cc89491552252c408819b0a220c7436b825d0bee19aa554c8e5116a2d4c370816b155217dc61b4aa98cd619a4500841700de1d44429879704c2085610b821504ed204630b86d717ce08041564745966a2124425886b109a20dc41a884710b61e7c42c87448faf1ca414a86e9062618ac316894b0fae254440881d70b7d204616688e7110a0c7462d819b0c2e17c436b820117cd1f5e3748619129e1ca414a890d166a211443387f10f4e2124425886b108e216c42c828b11ca220c45a87c912922aa406b8285050e070c40847c98c6618d460286b88e530c4c30c894f007a22dc47388850e5225243e4894d04e20c7c0ce8045051e1a8c423885b0f3e31623e4c729129218644a786e9062600f449988e5110622d44738885051e1a8c423884d1092216c41b884b10b220d443587c90fae0974136866f0cd6105c2fb8bfd135b1b8417282e718dd1f5e30c894f051e1a8c423885b0f3e1ca44a48313007a22dc4738885063e06740228c588f931ca44a486e90626239c442862d12962c3c13687c912a20b345f3831b0dae066c30b47c98e522524587826d04ce1ba431986350c32253c14786a31092212c435884d106e1f5c423885b0f3e2164189803d1266239444188b5179219943018c69128a2fcc03787530ea2215442987470f921d044d6803f06952f26316894b0c5622dc47388850d760adc18d819b032e017c04183b50c2617ba587c619129e0a3c351884510ce1e9c423885b0f3e0c4c01e8b0f155331a44a247298c32253c374831311ca220c45a88e7110a1a84423884910b6212c42c879f101e21ac554894d04e20c6418f82b7059a0b2c164818312a2017c147872904ee1aec1e5821d0b2e2b3c3708a7f17912b1e563806e955318644a7803d12661a8442288670f4e2124425886b101e213441b8835108e216c42c86e90626239444188b508420a3c55486690cde09745008319063e0b340c189510af614c46024aa98c32253c01e89330d42213441b883508422124425886b101e211c42d88590ae61ba418988e5110622d447388850c5618d4319862d12962aa412e826d0ce217dc2f78c0512a20b3436b831b029e0f744d88518980b165c6374aa998c60c7a4e7c319052a305a3dec22904191ba64a983130c32253c3de8295121a2cd442288670fe21ba44a48aa9128a273c223894713cf152c37949cf96ce148437946e98c32253c01e893312a61ef414a890d166a211443387a7109a20dc41a884710b61e7c14583130dd222dc4738885008a15cc3cc894d04e2273c4a280d7050e070c60b82b704ee06dc0f149cf8de62e5c2b189ce8f3315cc48688e51106239c21086690cde097410c8a0104c21e6442a8747135a25441668c16935b02dc4f347bd862618644a7803d051e1a8c423884d108a216c41b88670f3e20d43d387bd12922aa44a28b0f04ba09b460e88e7110a1ba433585f7135a2ff66298950935b22dc47385f912961bc44d68b458aae1bca587c8b711ce221418c831f056e067413b890d008a06dc06b8c3b03bd2aa62a886f28f7b18644a7828f0d462124425880f062600f449987bd059a254455485f7161e2534138831f0306191c37a86850a42104c2bd4b0f807a24cc30c894f06261ef41668951051e1a8c4268837106a308437847bd86320c6c12e827103061ef44a64aa9807a24cc30c894f051e1a8c424884b101e213441b8835108e216c42c8313155225341388c0f06312aa62108b450cd20974315831f0dea060c55447bd88421a844268849106e212c41a880f0cde15ec31585210de90c4e30c894f007a24cc189894d0e121c5438f895312a225243de828b052a24341f9cb0f0d42211c42d8859159e2124425886b0b2e211443387a7101e213441b87d70f3e239444188b507e61b8436f82e50a6201bc3a988550e8e1e0c35e82c300a20f4c1ea857d072203cc07b828704f6068c0dd43f38d422124425886b0b2e211443387a7101e211c42d885917fa14c41f9857497fb090c56788e5110622d403787530eb22154403874710561af416180510bfe18ea3dec619129e0c4c4a6870912a61c7c4a4871512a21a84424884b10d6165c407884710b6216413888e5110622d43de86e10dbe0b94298806f0ea621543a38acf0d721af41618051056e0f4c6384997843a09da3dec619129e0c4c4a6871f12921c544a886a1108e216c42c82710e52060c63247298d42211c42d88590c562124425880f0d7217dc34184130af90d2e1c7839106460d2a121c24504860a0a2cbc2e7062b14cc37143138c32253c01e893311ca220c45a831505160a544868b35108e2134424884510b620dc425886710b21e7c41a886b0f4e1fc42cb8313128a)) (q (ReplayFast.packedGroup 6 0xd346304311852a24344a9894f051e0c341cb88b711ce221460183110d1e0abc15686e90cbe10a41b68bf703b60e8c256876e8dd30a54486830d072e22dc47388850ca608240418b0f02f205d4251876e8623300c18886e90cbe2fdc0e581d3015a0d342da46e98c2a17ac30986530dd20ac2601c253055904ce38589531372253c1478397116e0c5c0ce890d02661dbe4a7837b11ca220c45a894501ae1a94424884f1416212c40a854110d61dbc62e8bfd85ca1b825e0c1bd03a22c3c2e14ad1929226e44a7894d051e22dc47388850d4a2124425886b15a2254c39086990622184431286270d8e252c02f8b530a42149c2968947128a049c1b78c3d09dd2b464dc894f051e1a94423885b10b20c3437f865112a227565a6894a93730e5c14b87050e3a254c4a4869510ca1aca4d7c68f055e0ab44ea812d184a13b24d6c0430219219625984cb128a24342968b4b01ae0a34435884b0f561fd41438bc109251d460e081e8862316bc2d8831106a6070402f430d872e00f44738885061a1d4449986f112a62edc4a785c9129a09c4340828f0d0e2a94165831d03361d145658bbc8ea30c341cb88e5110622d44dc82b7059a25443a8827106122534378895310ca253c1478a89128a1a9442388491416216c425853f10b221ac4d686ba90cb30bc35a8c4d128a131448685bf0b7a25240e1835b10211d464dc82c911ce2214165805f061a0e5c45b86f112a62edc4a7828f15121d141a985bf0b7a07340e5836d06d2020c00d819702520c7c15a81d3041a184c2d947459292253c4a28a1916951ba6041811f00bd0c3601e830d04e20c3c4a686e912661724568894e8dd30c3444288b7061e2192188c5af0b620d340de8c0300350c361cb803d116e239c4428745129e0c3449985c9129a1c2438f895312920a3c3528849109621ac36f8b4b0a42149c4a28947159616fc2de86e9039a072c1ba83110106006c0968c668dd322dc47386df1696149c4a28947159616fc0e68083025a0aba186c745129e239c44286e913720b34165830d06220b24147805f0ea226ba3d0c84b0f411d463a8894e935f253c4a882b7116e239c442894d0e4226bc5e4c94b162b17e44d349af86a610bc15b89af040e184c15385ef0b6616fc2de840703aa020c3d783a5019e161c0c049b9910a22dc432c8e70b7e07345fe482b8382083240ec85b10391ba63a2894f11ce221438486ff129a254437482b705960b2402f828f13720d4c2fb87a78b6606dc5f64745872e22dc47388850e0a1c6c388871d12a625344a889490d2a1d142df82b705960b240e5805f1552252c2fc86bb10ae219c43286df0a4e27b44a34397807a22dc47388850c560e5c3d3827104da25345db894f0b921bc449989530c5a252c41582cb00be0d4c30985b303a216fa415c2671791204629688088f4f0e5c315803d11ce22143d382cb0592017c4db894d102224cc2e48bb7129d204601e83970c561e9c16588e7110a0b2402f89b7129a198c1668951056e2edc4a7828f06a61bc44a9862d0d76252c42e8613109616cc3d08c568fe310042de47a7872e0c6414b894f0c560a543788953121a0a2c4738c1718d2251435280d7108a219c3d387f1050e306414243978c56239c4428811129a09c438d894f072e0adc16582c9051e017c3528aa5108e1a0c42d83e10f3e31ca3a8cb13180d0e5e408894d0e12254c38a89510e36253c38f894904e218ac4728883116a239c1cb837b0ea20a2c35288471092211442d884b10ce216443587a70b2e090c53f882b129529fe567863700de1d4c42a87470e521ae2415c60b0bde1a0c1ff83d9086d1d46408894d0e36253c38f89490e12254c38a895104e2239444188b5062e060c14786a5108e2124422885b1096219c42c880f10d61e9c567859714fe090c03787530eb22154403874710561ae431d87298c0217fc0284397926620444a6871f12921c6c4a7870912a609c4315803d116e239c58a894b0c7218dc2e583970d061ca42e281cd0f7a0ab2394c1e70086308a1cbc27108560e5a2e5c8e5116a0a2c3528849109621ac2cb806f0ea2214c40d85ca872f0c5c39481cd0b820e5c0f34b159022253438a89510e36253c38f82710c5622dc4738885180a17dc3cc8b15181d2c9659286a4981f0c5c0cc8c22980b1a0c156843108560804103805f138e020a408c62b007a22dc47388851022099c18786e912a618b44a58ad1129e17245e4893297fb16fc2de85c5161d2f261568209161e16f2568c8b7110a16fc2de85c503a21a5456880ac961f0db41b48c2a902300f433188e7110a204415b82cd05960b244a8805f1372254c316894b0d76217442587a1161e17241478277126606dc30983530b652c3e40882cd12a200f433182b70c5626e44a9862d12960b2c47388850592017c4a786951553184c2f783db0b5d26e6382894f051e269e3528c43108d204631586e912a618b44a5881118d21c744a2894f13720a2c14a89a7121926e631586e912a618b44a588110e3a253c6348945062e0674486828f134f2cd406b884510ce1e9c62848118dd2198447388850e8a1c8434c86110db20ab42f783dd0402017c3ebc149055d1d1645b88e7110a0a5c18b85bf0b7a17140e687450d2a1acc056837506e626e23a2c36d0e53020c0b682ae8dd300f445b88e70e0a) (q (ReplayFast.packedGroup 6 0x6a3e1c8a9003501e603c801a80ef01dc00d403b8076006a01cc039003500d601a801a80f701ec00d4037806e006a028c7c300a1001e3e1800680df201c0374731900e1cc23a5c8290e951cce41487328e5f20a4397475790861d5a395c8430e551e1642187848ecf210c3b3476390861d8a3a1c8430e851f6e42a87da8f2321543c8478390aa1e0a3c7c8530f1d1d76425875c8fcb216c41d47df90b61ff23d9c85b0f651d6643387588f8b219c3fd40a18f8a02823dcc7c50f711dc63e287708e9f20543a747c9902a20023cac8150fed0f5e41b83d6844320dc110468d90821a323afc83f0d191d7641e868c8eb320e434645a9903216a23abc8170b51113e3f2844e87af1f7c1eb42218f2a0882050c75f01411d3e3ae80a080df1d64037474b8eae01ba028c74f00a11d263a480508e671d2c02840078e66001a398c731000d1cbe39780068e571cac00347c18d2a16ba3d7c6a512e51eae01d8bee8f4f004c5e847a588c22d1a311c7150c451e7e1478a2e8edf00ec4ef40dd805e0372131c08b04c5062e044818a831b02240c640bf803e02fa130c08b04c106ee01081ba838f00c40e3436580660d921b1c03306c50d26011834888470234211403f803a00fa020c01d00810c3e388830e8ea702545de47478d2e2dfa21dc02b15e10de601d8378886f025421b4439812a10ea064c0950871009e01380c88197009c06540cd804e0332022c03500891d1601d89d881cf00dc07340eb806e03aa074c03701d103b601b80ec86b300ac1ac47298122304a2f5c0270f810c1e1ed8aa2815b010c085403d807a22dc47382eb05da020c056830704e2276c3f88686860f00f4177895305b217ac1458297129e0c244a7828b060d1ba62cf8599033a13422f5c5eb129e253401e82ef12a622dc47382eb05da020c16c86e9051e1ca4435884b0f56212414186a3038617245fb89328e530b6437046e985b20a3c18345eb815a28522e5cb9d0dc1145e0cc8320872f1044201868686231a042028688861f1a4c62a40ad807a02b44a782ef12a60b64186c28f060e0c2650c86e0860f18ac2df81c314550c061418b810dc10bf6424884b033f21ac370416f878204ce32985ee815b00f41778953116e239c17582ed01060b644728883116a1c6c388871d129a25444a486950266212c3fa80ad0dc221a442d885902de0d6c1bb89450a5a1a4421e848c82df16f432989d4815b00f445b88e705d60bb404182ef12a61c6c4a687110e3a252418086950d6602b418382fd110a18ac3168a5b0b7e252c203837706e6072c2fa8aa9099e006c4f682a90402017c28b80c102ad04ce42e886b0f921b82056c36d14b6219201ec03d116e239c4428397061a04cc499816f04ba09c4133894d0b92253c14b8695142a1acc187871d0e0a25244a98421033e25145a5886d106e20d433685f70b5e16c40de81d1015a0cc42e1419f8d2a12dc0cf807f1542197a0cfc0830822103c4c68c3d17a202b20b7c13312660c341cb803d116e239c442816f033e253c2e4894d0c8e192432589db051e254c35288471092216c425879f10d61b7c18482b705960b2413b8aa500be06dc34483e10b650c2645b88e7110a0c740c78197154a25243448527086e251c57f83e3135d067e5db816f826624cc1868397007a22dc4728883116a239c0b7894f0b920a3c4a686470c7e276c38a871f12a6252c0ac895112921a94423884910b6212c42c886b0dc21b7c172853100de1d4c42a87470d722b3c394416f82660c341cb82970e221c7438289511292254c0b782b7033e25145cc8b4a833f1a5435988b711ce221425b890d008a0a340f481e70f5e06dc5f085bb019e09dc25187a50a421f1443886de82df1c144a9871b129a04cc49982970e3a252434a86b308420e5c4738317030605bc4a2852d16962a142bd416f8e3a0a5c25b8c2282670c440b7830904ce09c416488e7110a0b2c02f82b702660c3450a8353129e172c147819f081e197c30987a6833f0d4c2e181d903a2067a0edc837103d05be0998bb70b96254c18882c911ce2214165805f072e0d4c0b78295121a253c14781db06de1dba0edc3530b86074c0ed819f8b660f941cf416f82662edc0b783110b96254c4a7828f0592239c44282cb00be04cc1cb8c0d085e2b441b784ad073905be099831f176e172c4a98311129e0a3c1658397116e239c442874506de30e461e819f14ce05bc25145cb8622253c14782cd12a20adc18686470ca22f244a6431182660c3445b88e7110a1ba4188827104ce075c0ee85cb17ee197c15785eb0559172e133865b01061864379431191ce22dc1868133063a21442e583970dd20a2c14a890d139e0c444dc48518cba21424e7c8b711ce221432389db12a62b940b9876f06de30f425149b98266239c4e746e991ce22dc186813306360c64133885104e209b445b88e7110a1ba2428c65b010605cc37945cb852e0c6c35a8c4d098a30ca099c1331372253c14785cb0f8a1e945898c348b972144352413386f60e5c01e89b9129e04cc33087090e3e254c4a48b0f05161a94424884b10d61b8436f82e50a62172a587c8e7116e0c344ed8271062e064c6114ad18ede2432099c9b9061a22dc473888515a21c2c188813304ce09b4374cbc1055e0ab42f5865f041a072c5fb45eb8bd6194c10485b30106) (ReplayFast.packedGroup 6 0x2d7a59fc0fd113b2cfc143483d8e3a2eda004c009113a1a5441e4ce78e361ad2672cc230d75338e31b8ac682d30b9c14281690dc530f604c811698630b0c61e40d385ce034c14240298d4a2dac248400980520022015cc310d7100a614786a5108e291c35c85f7005600a42d94ce188a6120a006c5270dc6136c16c810f055d002e0e181e480130024005800d100e1a6441e4cdf8d2633763888a5299b70a1451eca3d04f1336614b86b499af0c941d64a118882284266ac0db091d334e4d1828699a32d9c667c795109e2cd2666c70514a5332e14c8104942302ec5084cc9851e303a663c75910890c561718314998b28043374cc38a461b3a660c3d116ad32fe0a08b4e997b12d424e4b018a7e2c0265dc1cd04b7099c12d4cb9857a269a65bc2e504861b8265ac2070be132ce31f8a88996306242be4b5b887e2d6a657c2ef0e0a1bca656c245135532ae3ac8856995310242794c61894a3182653c6150c26017a652c60b0cfd328e21f80bb141e11a2650c0d71239327e1578227056908fe3348a090d4507de11f81a903ed20064798011001e200264ec68f09de13d40aa83dd00bd325e01989a9192d284615e82791422119a64dc5630cb61bda64cc17501cd325e1fc8c9582d62652120c28504820a1a1aec44906ba1242059c0b304f10e8602183a0992700440098036992318fc2df4c8f86ae16ba646c4330b45322e22084da9913028c0134c8784de1a12642c19d0635320e05d8b351397272c13c41f9834a08440fc4b018c660d7c5804c81834e06ea63fcb6b0d4931f605d80fc98f71ed4435829f0baa1b8263cc8570f8a136263bc7b910c531d650b875e98e706742ce475b88a613dc23f45438eb6150a638c337080e0de2637c5110da931b62d3872a98d32e243344c67811a022c3374c658122025423a859e98c70b84605c6350dc11f8631287e0912b31644b288951815316634c8c590c2200a401585b698bb3174048809509c2168a630c45108fd317604880950b41316e347849a962700cc017849085770aec5894c59934a0b5440c4bbd88a22ef262bc66f056e097418b499b895a266a62ac2bf18a731345858c4f8c061ae2626c2c10d790afe15f8c3d8c0a1aea61dcab1165e27b40788b4e98730d5461bc69d0b5d30d65c5857898671d0c3a44c2f8b4a1caa616c35d183930ae1aa8451094e11ea613c69b08a6140423f4c2589962ada4c9c9931769308e4c98278984311442298858983b11242464c19865e0eba428c08d10a1305e21f848c865b0cb41b14c138d8e13b2607c6a5149329245da4c0d88c21a42433c5770aea056c0c5841f10cd301e20e85fb0cd130160c5874b0efd300e0a280a5004d0d961c78365072129d634c8a7497ef18442db4bef87b210da5f1c527176a2aac371416182c2026c08c4be180221ff25e8c9a9145626525e4c26f0d112f063bf818a81eb007c00e80f501f92ef634e835508f52dfe1a8847a889f0004002844e968f17740fc4b13817a09f2587c445016a119a531c53f14c52bfe1fd848c945714c45154af38daa1b4c31389b095e314b44f64ad192e218b44b74abb888611143934aa98d2a16f41ba89e0954706cc1054aa18f5221a414286e3019e28da542c43f12c129be5078b4e94cf12d453743458d4a211c506834494b70ca43f24345958e1d5458583450e5628be22280b514610d16221834508c921ee142824310f60372515ca7d0ae9284e44888710aed27e622185a50eb927b621f848e93cb0aec05e827893bf05cc18e49db8026003c01c45e18bc20f3c2f349d9813204624eac6150b6d273e2048306937318fc2de49af8c5a26724d2c69913f123be05d8a131665235e0d885b691a7110c2228722919f148406789e486cb0c8c1b2437d86fa15d2226c5a5089a1f92465ca0b0d45106e20d8574918f2bfc21b48c392f2108449d4889887e21ac4378b2f156222243ae48bf9576211245dc46904f622de19f81b70b6922ce4fa86de915b0b7c14248a9881e0de2452c45506a20cf2450c401086d226608a89a491230234044857a911b286c369408391de004c0078011010522265d3848d0f8e15d2003c349000e1f323e3c32d07de11941be83d10f8d22160ad809b026e045a3e3c3490f8e22063e7836290f71d9c3aa48778fca21a2438c18b10cf1ccc3bf48658fb60eba42dc447091d216642c885b12c614dc4ab485b8a4e14b44aa485992ee2584291896c90ab158c2b2801290a708245ff4851883e10644d5484b81ae124a424c25304ae06d2421c1cf0b8d21063cc85ee81d705f4075483f8ad6242241ec02917c515ae16f86e28acf15ac03f8566907701ec03b856e9073227447f805e906f035c4884835857a1aea111c2230be120a601d80390b8d207e2f782290be91f562bc87d50ce11ac634e86b090331c5c57947a788b61e9a00dc8990035205e444881e902b221440c48079142205a400c89110291ff644e88068ff7229440047f7912a1ff23fac8810ff51f0e43d87f6810722343fa403590ee1f0a012c025006901160128044807f021c01f4041810e010201fc02d007d010601680408027004c04140118022020a007c00f0105006e465801a903f22ec00d4819916e006a40bc8d300352056461801a900f233c00d480191ae006a3fec8c700351fee459801a8fef22b400d47f5917e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc48188a7012a0244042807300e221d403a8c5d0b3e319425685210a8e241c4718b27810611043528a31108e211405c8a0d148e1f7c3c584650d7a1ae464584d90dbe1b8c1a38839843e058c1fb8cac89f7211c523827f0d72240a1f8c3f107fa19a213fc71704fd12be1e184ec84ff13ec04a809118ba167c2908d5304fe23fc257890710720a4c46d84c711c62c9c5ae861b11f52d762e486a0964f21143c5861b0c2223ec5a988f6907309fc47f84af120e354c04a809109f6167c290861b0c2223ec47b8a1916a51a9e31a899489c3010408044af98ca01c4039807509f620e4041844704fe23fc04a80910b3e148462e84af097a12e446d88e305261bec3538b5d108912be13f88ff18ca13ec41c80950122167c2908c5d11ce12bc26388e30df613843ca884f175d13864f6828f019e1bec048808f0d4e211c59380b1177d12be27088e684ff025404884fb0b3e148462e8693095e12ec26284c911b61b5415b86930d5e0a2c6ab88e7017623ac21f81b704fe2d743ce4d578b6a278419a86909aab1a4c3684d5389f6354634c86d09a9f02540488d4f0b3513ee27d80f89a9f151c4e088ea9a9b068401a4c838526320a6a5c1870aed352628080f89a8f02540478355073d2d962fc8b649a870adc13f4d3d895e3172632c8eb0aa231925cdc31f05de0b5a43bc44710ee33f2055c48717360a2c048808f00e601c403a843f146202c408380cf01da123c67d80ab0152148427780829737024404780711a7d2dee17286350dc92c8e3c58a6093832a6c5cd80cf1a7a1a94422878b155e211c52389c112062c8c6a286df0c562dec6a0c5f70d712dee6a2848700ea2dec34e85af06a22e161bc85bc96f7239c21f8bfb09192c8e4e089031536238c5cd80cf1a7a1a94422878b108e291c50688a7012a024c04288750d721af42fb821f16461b8c36f81670c56091434188fb0c66351c301899511ce32fc4d44b239736033c69e86a5108e03e45068091011e14b447984f711ce2d3c0588107164527065cd80cf1a7a1a94422878b00e601c403a89c10c22186c47b88fb16a614dc2968d45010613ec47949c18d322a6c5cd80cf1a7a1a94422878b108e29ec506848700ea16bc2d8833f036e2dec473835106f22704039807100ea309c041853717092dee048808f087e11a405880bb16f534f6048808f1a792e6e2438d431a822e6c473843f1536238c042807300e221d403a8847108a282c5068a470f162abc29b852d1a8a124404188f309f6119448183470d721af4370821f197e0b9464b4d419736239c2438091011e01c46a48d410d493526315843f108a2abc5fd849097372a6c471809501262e6c07c84f70a02351c479890311f614b46a488471416291c31586b90bee1a0a5cdcd451736124c1ad8b871a93121c6a1cd430d492e6e54d88e3012a024c04887f315621e54523886b109e1a842e488fb0dbe1b8c31582d90d0617dc30d89030d4a1aec1458b9a9a8f03e427b88f30a5a2e0a6a2c09501221484296859b11e5350e048808f00e23506145829111b634fe085810d014603b254dc0950122023c4fd83a3074a239c1ad833f087e34fc3f98795141a213c23486a501620a2c1488a9a9a7f10fc048808f0922033c2328a0d108e1a9469ec28b021634ee14888da9a73072c0f14d378c260d3c2f7840f067934d613886809a6708242f94c0b847a302a698c4510d2e12a423d4d2f87d6055402f4d2d8daa1b441688a769a57110468a4d29839a16fa20ac41b0aea15dc20a813f1355349e17986f29a4b1bfc691c65d05e21bc256ec71515b9348621a871f0b45347e02888250c0d32a62298ca9160d1f0e46d80110026003c3e140cb814e032a41cc6fd107130761918c1c994f01cc0388075087a114c24685230105327632885bc8013002464e4c938012324a3f0c0090fc12ffe0048ca6911b00244464af380122bca4edc00913b5214e004885280f3002403c483b801220ea420c009108101de0048076806f002401b407b801201ea01cc009007100ee004803a97d300245f44aa580122a925f3c00917cd2d660048bfe8f3300243cc4a77801229da526c00914992ba60048ae89033002440c4a1b8012286a311c0090c4526c600489b093c700244f1405f8012017a30bc0090c2d2c9e5068b4e907302540488b5889c3118c02b805500a620e4270807500e201cc04184470a42121c26888db01762d9c04a808f0fe62834593846889c301d403880730106111c243856909c21484147835b091a1fcc3ca8a7b109e1a9c37d88e30972131c1ca869911ce236c2da86d5017606dc15b827c9a3b05540a482b098d331a44264d1b8a6e1b7a68cc3db078920a600488289a2f08941054d158fca211c3534beb851e2fac3514c9587e23252689c1a9038d344629685749a1f12441fc848e9a1b0354247815f01f527a626286ac9327264c4f44d0b8caa32d2684c6510de1341e29b8b529a0b19d42cf4d01888e3402681c413073d0dae1b5839e9a0314dc2474cff885a19fa67ec5370dc533ee2238523091d33e621f849099ef13b420885ee99eb0634679c15d02be1b8a678c1a304ed33be22287e499db110423340a1816a0282675c53f06be1232674c62d0dc1328e3718a6b0a852cee21f80bb194609e43ce87a3155e29c459d4a0f8176283c58e4b5f8882) (ReplayFast.packedGroup 6 0x11d434c89ff120e02cc479807300e2014c03a805711ee2d4c29385210106116427784ed0db20f1c166801702610e9625a83a4960f2c1c34a8d591aa61a5439c88fe960f332c35c8861174e21745978d5905162f5447380b311e61adc14688db16ee132c25b8b0711c623ac4838b570a5a0df413f4d59851e23fa665cccb165e354a665cccb1aa7217435c4ccb964a23fc5ea88e71562354c4758b1d169e236c0588ccb0d2211845cd4ccb91d602cc4798091011e01cc0388075010633ec0678cca9aa72f544738d531666355e21e86909aa72c9447f8bd511b612dc14d8b769a9f0af46724d3d81760a3413c4b078e0a0a5c5834b9b80a60334048808f00e20a6c5bb8b9b020934e6049808f037a34e25eacbd500ea2e8422a845708a234f26a2c56b10d2291c41a4cd18d3a01d428d8cd109060d4469ec03506f22632668c69d00a63344261802699a3014c3598cad8536009a653cb0d0d71319614d86b297ab1a741aa8d470b6a0da40de8035177b115c3484b9b896e03b25b1c2090be1281e22c8a06960f024c048805500a62e6c1904a9b85de1bc2534c45d08b600d2409c07300aa01d402b86510be217bc2df85bd066e072c5518379006a0f1422c812f14d1161e05988f308a2329c47544b997321b8213fc52d087e32b424640f987a615f205cc6350cdd02ce54d8813012203e404a80b911ce02cc47184b90b3601c403a827f120e353c5de857084ff1c2c54d40b38172239c0598ba311d502ce54d871f11f61c2c483871d11fe2d74422878b06f603e405c88e700e601c403a84871382161c5b185370106114c05986e10c5618b447b84ed07862e12059c0b911ce01c4039807515361c2c4838b630a6e020c22985410a7e1c7447f89c1097a236c2c3871f11f609fc4818b5d108a2abc3c5884714f603e4453808505b2319446f84ed160e035c1488b2b06ba26545ea812f114e21d41e180350342082439382ad056e02ca632c847148e09fc481890711f6229c042887505c2317615f8c53958e314a5b1c0b911ce2a6c38589070e3a23fc4e084bd11b61c7c47d8b5d108a2abc039807100ea2d8c271808296c702e4473845301722e844734a9b84fe240c04a809101f2167c54d854b120e02e44738c5d097623fc29084bd11b6319459a4a9b8172239c62e84a511d612ec47f84bd11b6025404880f90b3e1484039807100ea020c2238cd081f302e447384f701f102e654d80b9012a0244039807100ea10fc22088eb08ea020c25885470b352a6e05c8b63099223fc59b8847141a2a6a69dc6e316eb059c2474b27965630c44d54a9b96ea241c05c8b63099223fc25888eb04fe240c04a80930122023c039807100ea015c5a78465016234ec6a2853f0a8214dc0418a9b11f61c7c5938d3d0d492c9e04a80930122211c4228a470f161ae435e85f7056e1a14593831c95372dd448380b9099223fc26388e3096223ac54d827f1206229c042887516ba211c4228a470f161ae435e821f197e35365858b2b158d351613f890308ca34ec05c8b63098e238c25888eb169e02c45ba8907099223fc54d88a7010a21d46a288fb16ba2c044238845148e1e2c55786b90d7a1b7c371848f043e32fc31a8167135535165ba89070172132447f84c7096209fc4818463012a024c048808f00e601c403a80570e3e319437486a501f234f61458689063e041430582f90f4a03b269dcb75120e02e45b184c911fe131c47184b111d609fc4818095012614842c38c650d422d741bf88fb0d1212342fb8cad96361fca632c0930122211c4228a470f161af459086e296c72dd448380b904fe240c04a8091011e317438e871f11fe23ec4e084750b3614845e1846701622d8a5e1c7e7141a2cbc3c5884710ba1b7c3508baf8cc61ae2539c7e70f1629cc36f4a9b84fe240c5d786b910ba215c59787c501720254048807300e201d454d88eb08ea12c42cd85210a8e020c22084d9079a119254dc0b9087e2eac47184c71536204c62e4baf84fe240c30185ff11f61fb447b4bab868e11925bbc091011e014c086810b014603325bac70b017209fc4818c5d18ca1324263843f11fe238c5d588fb0b922e4c35088f7108e291c3ef827f120601cc03880750ca21bbc290854b01062dc626c86b9074e17dc2f74b3b80a22cb63e68348964f0b6431586e08173236c05c8b2716ee23fa593c0b9164e317446d80950122146c262859f11c6148421f80930122035c5b3828d0ff22cec36682b7178626ea595c63517f92bfe1fe8afe94c72abc3c58a62937f11844df4b2796562cb45938b7511c602e421f88db012a023c59a88ff0a3613146a283a507460cfc1ad8b7096eb2c9c5ae8812964f2dd405cc8eb017223fc38e8d3c959321ac4348b2f148e119441cc6b909f70cfc56440b991b634ec23a88eb04fe240c453809501220214039807110ea01d427d84ad0b3614842a88547120e020c22086a51462211c42280b9141a291c3ef878b08ca1af435c8c8b09b21b7c37183cd107113ee46d8d3b175e1c7c47d88e311d62c9c5df86a51906211c523827f120630c405d8a0d11d601c403980750106116423a88a7010a21d416282bd11be13bc276812f09f617e4301846711ee2c2c46983c31a992efe2208b7c964f09fc48188a7010a01cc038887500ea14842a88547164e241a5d7c47511d6)) (q (ReplayFast.packedGroup 6 0x2f3614b8ce6977b101c19b83c4877f00641df820c973700d41dd805f09fa04842774b778cba1bda473c17511cd19f62ce867d0b352d6e38f8d3496b306742d04b5589be13640b28c3c961319343774b0782fe167a554c0350d0219fc137843317ce286c36b40e581ca01da551c17b015d29a61ff8bee94ab0b7c1444a3d81be01da505cc3b0aed27ee0e581e493b71f9443486e6938305fc2df85bd081a01d24c8c78b0f8a1b8c36f84d9048a0fdc584490787ba0f1a481c36f18b523fe291857491f710fc47bccab0d7123ce27a84ed029204c2475c0590a3d239e0548130821b00d40078c92819b0384066810c91c7237c27a84ed02920f8c28f48df87fe0f6421c48db81c61272453c035040e2d6243ac5630cae1bba433c6590de1204e51e89ba900f00d40088013001e201a3f6c04303d11fae12b8057806a015a3e3c68b0f8d1fa614689ba88eb1a7423a4747806a051402f46fb9122219a1d8c3b11a6d1a9e1468b5a8b0f0224602451b95122aa223ac61d191d0ce63258d2884ab023464a40b3849e2a8a049c1b11a2d02460548c98811f2b5c042c035001e004c008882880eb00d412a40578022276a02ac95113162bc44af403580ae00d414688da806b015c145803511c6015461288fe80e70b3436a4057806a238c02a88ff0fd6239c14b8c1b11d610fc049808f03d206dc61288ef11b5015601a88e3016623cc02a8057010a239c34e835513f6351c03984c100ea16d41ad88eb11b6332c60f81b7052623ec47b8629166a3524423884514f61e2c5578d5b0b0e241c24186ff0162350c36a4085851e0ce448186990126023c3528847108a28344d18085036e07a42da8295067e2f6446d408594f600d447180930122021413d827711b602c415b829507322f6c18b4339806a238c0498091011e2c1c2fb8b37108e21145068a7b13460a3c19c88db052a07a40f381b7038609ec058898f07310ce605d8b61066b11b40db80b9867e16ca042ca7b16c101d601a8c3911c501ce2438475006a30ac471407185be0a0a029c33508a20d6201ac07106f601cc02a807500ae021434a80b906720d6401a8ccb183e18a432f871114aa2e1201ac07100ae0dec19c8359010a1a542d88bbd0a36014c01a8c1309521d1c6568ab6867301c419a8ab3010902e604280ab8e0a2eda04ac5270ae9021647f80851206025448380ab067223ec05c8b5c86731fa448140b9908a1e2c4818095120e02ac038837b00e6015402b80b9067218ac2f8899106b235244cf82cd1a72082a19cc0b311e621143c58903012a241c05583390a5a282a19cc903120e1a6423a86d9059a267446f40b9816623cc47b8b771ab623aa055c0b311e617dc6658c1f11f623dc21085c916ba18b463440958d3202cc4798071067e1bec14780ab13fe332c04a88fb0c561084354884d159a2fec1c440ab88ea352435288e7108e28345ab4095816623cc2fb8ccb11f6108411f408591fe02540498b070bee02146ae85c9016623cc2108071067e2c1c2fc88f7166e2134566838906b63272042c0b311e623fc58388a7010a21d44838b37108e21344228a6d148e2e243c58acf015623ec21086030c0a17245ea86a7161614cc5638c0b017102ae47f8907166e211c5238acf108a1e2c58385f7016623cc45380950126021443a86830c561fb437086df11ee0b9429885330c0217fc4d54071816623cc45380950126021443a80710d321a5448188ff160e17dc05585c911f61a0c3f6862b0c8e23dc48386010bfe2cdc4238845109e291c3c58ba70b2e2b3c37082e517a102ae038869912062c1c2fb869d0d2a23fc34780ab11d60dec04a80930d42211c4228a470f162ed446f833911f61a2434187090c56241c37082d90d7a1b7c15b852117990ce605988f300e21a5447f869912061a844278ba70d9e10842be815f160e17e447b86050c0621143c58847148e17dc055847506f6229c04288751026241c2988acf1a9901c605588eb0b5e332c47d807111fe172405988f3084217dc2da8b5d109a2e24334862b0b7e06bc534869080e302ac47584751a62239c02a80570b5e332c60f862911f616d40db807300ea34e46af8375006a3334483865f0b7e074c35988f70c5a02cc479807300e201d402b84b7092e236c05d828d04f61e743c58b53133a149c46f87a5010502ae1bd8487015616d44e0805500ae16bc6658c1f0c5206dc03a8d5f06b60de400b833919a2239c5cd843f11b602ec1468bf116aa09ea6afc07300ea170c2de81d30cbe1be450a4c1380ea00640d783790b85270605988f3015616bc66588fb0842121c1bd88ff0b9227042da869100ea115c22a8379006a06bc2e149c1816623cc66588fb11fe015402b8c1f0c5217dc243807300e201d447384cd087e1a844e0884d108a241c5c48aaf0cd218ac2de835b06f2123419c83370a42148c3778c13010502ae059848706f6025404986990d2a1a7448188ff099a2c1c4e085f7120e02ac2e48d5d91f6191c34140ab8d3202cc479869d11ce10fc34a88ff00ae014c28f86a1163e211446d8aaf0155356e2968b52983f17dc3088c1e9ab3124c4fa8a8e804f00540134ccb8bee186c60fcb0712052f36059809301220c5c14a8bcd183d1a9e05988f310d62f5440788a7010a21d45fa857b0dbe26a467986a697ab14c45304b77890e) (ReplayFast.packedGroup 6 0x373a716c3c1103d05c60b8817b021538ae17882f3100d38a6136831696a3016c1f58b509c4f254458e895e9c030bdc03b816d88c23802098c16d028604c2712c3dd09e9388e0cd859e9c430a5418f46eb81c200da154c6eb055213d26e2c6fb13d933866e28ce08eb7031c3ad4e1f851e0a120dac20903691ca616682eb0e520aba4efc17f13bd094612882ae96a313b45a884f09003004c4004e1d9a5a0bac18e4e1988a6386270dc08d011215f270cc69b08f5384e6968e129b8f0af449446458c8600443228dc69c2f0a540ce832095473804551800e9c2b0bac17688549c270abc15681270402017a708ccbf0d79383e1fa8cd69c1b1c7c56fc19d15bd1c4e38986d69c1726744954e09857a0a7a582c2bd16092c262af8b08859f0b3c6a84e07856e2faa702cab50dc1380e22f84ef09da049c1db805e9c0304bc4df8c9f055e13d45f08db702aa0f7428f4009993e00241574855801e21526c7c45f08c201da68ecd1d0a3d32d63228cb4884b363c2124db789f236da6ffc4b118dd190e1e086430bdd379e1758de69bfb0b0c35e4dfb877a004a475c05d11d537e6643805e9bef117c009812d09e91e9e24d84b10f4d37d64a484211265164e2c9831c9be7089c2f94df19a5a0ac2574c69315d137be2af85611a5e004a6f6c4110cbd37ae2a4854d002537a64a6895b0d4e245a6f3c26b063937964a7843f12b9378e06b82869bc3203c2bb4ddf92b625345b78916972f1c045cb4ddd825a0ad20ffc1ff036901e603c807b00ee369a374c71f0dd1376e10482b489d313a415a4d919b220042654c4531b8a32a418380a580fe02924f3c70313cd37662fc866a9baf15ac6eb8928815302a401b4a3388b228ca6c0cd8113112a1654289529baf2d4c4954d5d818e357267bc3c119ed07f60fe826504693756493852d1245374e1e0854909d9086633782190cd121264248d968e530c6418e82950e51210e04288431051272e4e586a28147028c01b4dd18bde094c2f94dcf976a24aa6e6c12b00ed171e0e685c69b97102c1834dc99262262c15e82a29b8f350c2f84dc589da13cc6e1c1790149370616f892e8263003c0984dbf840217ca6d5c17f1b5536f64af87e9123536ee0bd810c859f26c41678af29b732ed44964ae98e222ba26dbc4fd00bd36d64a8843f12bd36b603f8dac9b672d344944db19246035c4844daf8dfe2ba25acc70b16b11a1612c86849b5b020417c4dab80fe05dc18384f49b2724b44bd89871b2626026d4c9311316367c41a4da78cbe02126d2c3db06660d626d1c2a11259368607a88789b3f25fc2fc89849b3b353c4954d9b87c210da6ccc00f0035051622f846100f5029605281449b07253c4c3895d087e360a6cbc45f08c201e26cac49706f1364e2fc88349b23080c0da42f585ea0bdc0084d8f84b209442f84145828a04c26c6c94d087e256a6c5c923087e24826c4c98b12be14b44ba4d87930a256c29689709b0b36144b04d839b0626026c2cb5712a5360e4bd8b65129d36064ae852d12e535fe16686d89afb05ec0ba82b481db05d405480ec9af7016c02e82d698df1c7c5ac44af88be12ba16ec2db05ba265240cc71718de20623fdc0110ff5323638f8c8c9af30f841f385a29953114c654830709e52b7e21a8ade9aef111c291848c9aeb194437b4d73837a27826b8c49b093a0ddc071810c9adf197469448998222226269cc2bd106a31dc15049ff9a7227fa6b6c375007535ae3f585c29ad3213c5d3857a8d0b092c34247fb801e004c3fd4d678f0a1d226b2c6470e121bd26b1c37506ee3586007803a902f004c0078011102d357e02f835708f5052e02d814b0192166a6aec4bd180a11fa6a6c65b0cba04325cdc54d173509a613486829a930a540ce8108950f2a1c2bc4d47852e0c6418d826d029e017a671c63919c534de17986f098bb17d440f80b2968b1a4c3484a438976290a454c5bf1152170a15fc847108a291c3c58c63057e2d143198c538a761b7a5a2c2e318b90afe422878b18c6211c52382bf0dc629ac29e8c528c9f1c2469b864f0c9a00441798b449a8708140084d398daa0b543f04d378dde1bc40bf855505e20042698c1cb036934be32e86f09a5b0b2c164805e85a30b44167805e9a2f072c2e34cd188a233442e184550b7e103c1bc8457102e0d5634783551a0b06f42da4cd188a2115c22a81cb102d332e3d98bf885530aa45f74035806a34ba663c0351a59002601a80088fc300d43f04895806a22525ffc03517fd316601a8c58911b00d44464af3806a2bca429c03510a5210601a8840802300d4008400f806a003a009c03500252fa601a8be8954b00d45524be7806a2f9a3ccc0350f3129de01a8a76949b00d45264ae9806a2ba240cc0351031286e01a8a1a8c4700d431149b1806a26c23b7c0350edd278e01a89e2808b00d40224745806a1d1202fc03500bd185e01a8616995b1a6434a8986993b10fc66386a486db19241b685c097c300d428184ff00bd215601a801317c11ff601a87fd0aca158c00747fd806a15942b1801110aa1ff264cc03517d218a264ac0350c2e17c2649c49b094612d40734c698ce6341261ec8310cd130ae2058c1f88b213d450384ed18270524473461982fe1862602c0350a12143402f4bf18be617bc129820a81d303a40c04bef84a2082a5edc21f1351))) (q (q (ReplayFast.packedGroup 6 0x317c74e81b30ade125c66c41b398be06cc008824c8367192c1358aed136e162470e403b80f200ec096817f0366376c6c78ab289d32e6436f41b380f200ec0bf812d00fa094c03e807f0cbe06ca01dc07909d22acc22f846108b200ec41d83730add00ee2a482cf1d3a35ac2a4803b049913a603c8c5f1b4e0b3c12784e91565317e20684110b792a9e4ad8d8d0919094e73782b48077195410385f5154e0f0c01d424d8a9a37ac0078eaa8493093412485be849f093c12985be969325843f4891c968b37744a64aa38e3a399a529c9531cca258203cc83d00f1277638e8a52909324f4316893a90870e4c2cd482985da3a623ccc12f0f3226fa03dc5bb0d0501e603c807b0f4b072c20743738782194c4ee407b80f2394403c81450f4a13b427a88eb024e04bc02f807b069e0dcc19e47a5828a2d123ccce250f4901e603c86a785da0b3a185c45f08c23aaa167ce9d00ea1d142df41bf84a22a8a074c2590cbd01e603c80e908b22b2c1678af90d220044096800881d301e40df816d01d2192420785bd06e6072c03d40e9837e05b438d82cf15f200440968009055e1abc14c830b01d10b3e38d81bf02da0b3c755845f0d4e23ac6fb8e9d00260da4135864b0ea51a9e27684ef025a3a7419b803a859f05b47358ea30c7e1e640428829024e365c51141bf8d260b3a03cc07908b22aca03cccdf02da01e40df808111d61a5420786a71d1a16c42d781af07ce083468e46a78ca6214c2de8373105106fe03c8cdf11d605b40df8e8d0d2a16c42d78e9f06620f9c01d8d2d18d506fe66f8ea30c26384a03cc9bf037e3a946fd80791bf626fc34a840f1ca238ec2e28e4b0b6a0d4c69641bf9566117c4df884300f23aa421e868f07b60cec74f81b3184a049c1ad862b0cbe212412981bf055a017c15b83531bd216bc2fb86a712a625844c5891d01762d22353cead0d4e25144a4895116962aac62f46a78d4e317c42e8857165e1e843c58b531d5e2ccc4874eaf8a5a34f448946a79b12257c353891a9d5b3ab44a5484395663aa44df8e6b1ad6117c4214ead92de256413f897c9d5700e401d85c29d531a4c38880729d4f004c0088e8a9bf7020403f845f1bf613b2752c9bf0ca612bc429807a9d4705b47358d0b00263a8600888438076210a74fc5c30b7a095c32f4d6b90a6195400848439ad6210a6eec62d12952b465688976836716fc0e781b31bba02126f4cd871bd13a762e187eb0b790f6e1bc83db13c1394620584070b79392e4df84ed08be38ec728440f8b7e103c2e143db9c76170a19dc4f106760f6c7254e9b825a05ec0044e998a9a39aa624cc491549311662286e2996b182c65a4e9784ca387274ac20117fe17ca749c2310b5e0f7c02f42318b6a08c42d74e6b9cd604b40b68ddb00ed39ae03e807f1cd53a4614d8ab69d1f0bbc37948c5817609f2449c893118a23d44d54e8d87d618a2745c03b006e128a744c91b1d0f0a345b04e85852e27ca6fbc07f00fa04b403b8df7041a0f746f84cc789661aca128c25105650b3e38682cf198e141c53b4e8381760402740c443167611b273fc29b1559241e27a890709dd39f60e085b29cf702ec59f4e798a0e26c43f08e77838216c2611cc230d79351e17787050d260b3403985051a8d39d614c84ce9ce717dc05c4e7180b601643144c2f8a5614bc3aa87350fba335c2f185df035a30ba154c5f5028a0aa2737cc9f041939b606c8286831306242bb4e0185ee04b46ed807d0ac239ac7004c6589963192735c3c31bed39a65068a4710722d5a733c69513d12de65bc87e88d571c6c14b8271072e15bc0bf86aa8ea71a1c3a9868090cf0bc44334ce78532132c6734e65963a2472731cb671239205600780130022205221cc3e50871398613681c10fd9397e11785b29cbb131c0ca859c9cb70d4c02f4a9988622a626e7c0bd08cd2bd64c38cad1ca529fe31c8a7e8f4f116c3d348918882137a40cc6990e2e206457a8a1a8d6b132c35a441591221052551c12f15451ca61338728964714fc59147a786ea1e9a0a5c153029535ce34c888c995315346e7447988f232a260fc0191ae52aa62ad8c1e888b1c7c55440a1888a02823adc4bd0eb538be2ab8e2e90331a6440c4e1988822cca64cc3eb1931225638b88949c1f140470c43cd879a383a6d7c6991b5d36562068d94877f02041df4cd7879a335a62cc71718b12bce34c8af29a330ccc68c4035846600d2655ccab17691fb614a87ec9cb310fc59985750afa14bc0c54e57817a2d3a72ac6110d3216c2321c60b0c85394e3088e458b5e39142d84e5188be2782681c35b1a05393e6c6895b122e361c5b34e4d8d120c4421b4c4b98962512725c3df0b5d2d062258b409c930f9c2d74e47976a2a5458e481381760a344094e459b4a374404985f2984b0a6c6124e438e3a132435ac2990d69002e0db800a9c833904721851e9c830fac7204e4382aa053c1904e4187c61a2271fcc7508c9332e0878cca9c4f389c48d4e3d92a62584507891c9b3300446cc4c3d987a1ae23afc7950ebd38ee0d7803881cf005c0734e3985be2482115c22b045e0c7271bc6250a0a3542609c4ed182613d211ac1c10469336e06c80b519b538d617882f310a938ce20583c69c63051c02f4e2f8e16349a6e7cbff0bd213f409084f09857103c61549d5838227526d9cbb51b66) (ReplayFast.packedGroup 6 0xaa60e089e2801300242a5812b0de638bc16741d58bfe18043a4416d94a20a0a095c70b0011041e0c98e208013157c0048107021b194438286ee820f002434a8bd7020e00243fb812b0ab6023c3b78e9c820f157c00488150256279c00486950fee041c086845f08c20f6a086c9e70012043434a8b770abe13b427a88eb1d1a0484724805e82571c143e141078026041a086c0090abe1be439286f31516194408681770d262bcc71b833b006a35ca086c10d0012157c37c8a8b1d390436004855f0e4a194437c8a8b0de61a4c3b782a902ee1ab4203845f06f20e5411889b1067500263fb855f13ce05b4004894f021a24b40ea8987025617f442a82f7140e038c2fd89188bfb11644f3807f0cae0f0452b89a111e6049428f8b510bdd17ee15e828d06e702ec61142f7825600240b6855f1aea0ddc71a412b825605b408682f70abe17ea17bc16d06ee04ae0b6855f0fee002442a82a9182a18ac4f3894f03aa04340958a071552038c48c83a712f6261c4fb8981169a17e442e885f165e076c2ef868b166504ae0b6855f0fee002442a82a9182a18ac4bd897313ce07544c3810d08b227dc2dd836f06ea260449f89b7120e2d342fc8421093a04ac42f84d51ada2e24336825d052a06f40f041d58abe0bdc46b81d505ef04340b6855f05ee30ac4e942f78012157c0b687f710aa0aa44e8410d80121fdc2af8373021a1bdc693410d86e6157c4e2865b02190bd60968906801305b42af82f505ee00242fdcc2b0b790bde004816d05de326a17ac00906ee05b2158c33f08d907562af87f703aa05b2112c0e3197900262af87f702da00240eac459001e0bcc6ba400982da11642af89e70fee003c15482251aca238c60a800905622aa4519849b1b96038c0ba84d509de23ac74685c3073e07542d942b18012157c0b687f708b2003c15482251bc6359460a862b06de0ac415a82f705ea33244c142f7999225f217accc91202227c4a0828f16ba10842e48847109a211411f8a7b1712268c2fd85fd13ca19bc5008ad2856b0ad44ba42b1925224ac4978b93123d0aa622c817b02ee101c50342258abe2742007c00f1d4d00260b684590fee157c3cc8225001204360b6855f0fee11643cc8225182a279c086812d120e13bc00c88eb1bed089617b82f500263a2a004c55f0fee05b460a810d025a0024379845909de1b1c27a8dcb120e324c36582b1044a16da086c10d0ede281a0b6c16d05522c541e086571c5a33062fa80b30b7d2e5e0588398962b05b43fb855f1aea19445cb48d78cae274a37bc65713890aa62af816d0fee0aa21b9c55f1bb90aa66ba865105ee1bbc04283c106e638b4154416d93ce157c6d7816d12e6253c37b892d13ee261c4ae897b13022d3442e8861174e215c3d88ab10bf210fc466889b09ae2cc447d8b2f087e373c46b46f79b5e157c177816d13ce1fdc4fb86f71b06196c19f8855025a330246bcb2f161e386c4fc85a705461c8c20f877b1cb10ae619b8c1282db0ae40b688d6961b1a94734884691af157c4fb8b0d1b650ad6493896f12e20af41478b1482db0ae46f4855f1b5e271432d855f13ee05b44ac895b161a2d320b6c55f05de05b44fb87f713ce2a9c147812d0d4a002446b884711d63a3450682b4954f004c5534cc18012235c2d782311d1931b63a485a518d92b661478c9c8f0f1e1c0dd42b99bd236bc15c895e8eef1d24585872b15b2036412042b9887e157c4fb898312fa25d4468889f051e1a9442287590b4a169c66042a38e461cac585877703e20ae408c82a299831a944238a0d1cae213c5d38a2f16ae1c8c3bd8e591982108400342b596ae37dc19f82b491af002419d42b591ae0ad26f4cdaf1bc7279c4a8894b0abe27dc4a685f9051e32e401e89209bbb1bfc7474da7824e1f8267cc033005e33e445c4ad9958e1c8c06c8d0e86cf1f9456c4017802e0d9a649c9b11c050d9e1b38c9299ab0c1c7494ca593c6070402f4b318a5e33523fbc55f166115863208ca48abf35bc2af85610fee2a9e0078ea081e310fc4238845109e29b45068aaf174e2fd45a78c1713da2c4c2ba857707de03c20a6c319063e34b4119814d05ad171e1ad85c681e3056c078858686fb24f41be8aa69b2f37d44a64407880e13d26c7caa51cf935ae4af891b0526378a479c07f078223ca6a6c1c103c1101e2038337120d02b614a80ac9a8f260c15e892a830f061c4284d2f87a215d2693ce0110a9347634e85b098e712f4639475184da1d4259ec413167932be3f0805f0db208bc2d84c6b9ac616f25ccc09109452e5e179808496ef394418385af1ce23a4a598c2f116ed2c2641a892695f30b24132831693ef191c59849e788a62e824ebc19317a526de60983c7120e016c473483b866e16f240ac64713ad1fde2af856100251fd62618e908f87157c54547018d2e3332357c69713ed156e38285611a4d06ce32a8d28820f0de474e40799246362c5b38908804b19542fa401b8076006c2b08cae803700ec00d8701172e2c243238084803700ec38282ef1a8e32bc3788d2f13ce37bc68485210ab6157c6a6881710022054008800f003600943fb8807087e2d3442e8861165e2ac45d38b4f16ce1b3c2bb80b10f861fd40c184cb020d00ee03c81b30a9a00ec2ae86aa8b1301f412944979cea1aba126caf9002106ce01d871b00f2)) (q (ReplayFast.packedGroup 6 0x1a3c4c684950d6539964a9896d116624725f1c2df17c5392e725894a9cb706a459c4e4b922a38644b24e3b839627aa71cc925124238644844e378eda03fa716c50f143538964b0844712d9388e71c89529c430b7c4dd4ac5815e3aaa17bc2f712411c361ad8ac48ab7156c4a943e787ce3542349c6930e19385620884989c1f1c1454d4e03833a1c7c1904a8196ba2a0454145a3833a131c2d147138a161c4a3dbc2a50f6e137a0c3c577030e15d2700c7170dad1e6636a87990da537de25b8e909aab0a6453249b78e3a133a1cdc5b10b5e1ab44f483950c1e0e6a386c70d0c3626dc6aa4df59c92286a3e4c5550f9137ce20885689bdf2e745a947c98aae2a9a3dbc7c90f6d37a600c88a899b3262c4bb896d0d722e2c66140158032005471d85b0892f125c66c4de388ba1a425fbc69917ed37762f8840b0be5117622e845b1d55372e0bf8aa69b5f031c0aa847e87470b641d14da9852e331a6ccc565154d365e2938b949b0712ec681847f0a3635ce0628eaa9adb34b41574d61859a0ab24dfc4af137e3aaa04ac9531292251c6cb8094952b1ae454a8cec9447117c51142b384120aca63ccc790d71357e38f8e2286ab115c22a83551d5534be1ba8d278936153c24cc49f0932126a681cc051abd338648e862d1229334e22e845b131a3aaa65ec54f0aa63a72650c49f093605f464acc5f1d39324e35c898a988f110454a846a985705f469f4c278ca61954553451980be14641368e16982b16fc207865e9813128c24e836f09a92dce0bf8b72960f1c5c0cb8b07063530063168980978709c40f048418c1609c43068bc30c7e26243418c91038616f4200843700f62a2448e89610522035c3528cd31089183631f805b0c1a1a0c1ec884097871c7c31f860b1a692e1669682ed06392dfe0ce84c701592dae14c8a14936b16ac4b08a53136a398a5a8c64b0c922a9a268c59f0b3a10d426844858e2e286c18d447d88fa1a3c2424b158ca6023a274c98709d22622579ca190ad52bb6293859713ca1052554c64715112a1638385510de9297e22088f693eb33f44fa8d0094af02cc2fa4a4b8d16291c3ef86b91487175c26c4a1f97c23382503c02f00620a1a4f2c6df048a1b8a4e9c29514bd274634a8a3a938b35444dbc5af07cf0f9c6b9474788f611fc1f48746934b180416186ba934317fc35c49079a5e1192479c4470a6e1364246832b075d23be30b86d891c728ac46bc5870aed22ce22088ee90ab340429b88b2907701641008c94904b11242d287e4902f0d6c425476f8ede1a9240ac4ad06de12821f0c3e107ce167a070c4bd0a3500de07180e1049a00da24cc49902fa3a7223cc96d184e11e4707481194961a8a403c03502aa0f9c1998df300bd146e34e8b7e86b323b400489048283291c50684410d7a1ae4232821f02820f545858051104a146c1ac87e48a37283423283d5161e0bec3914003800602644488c8b07eb0fd41d741d383a6146a400c1f3053d1fee4c5852712d51fde498801b12d91d1641d8e5117091bde22f84611d56072c45446cb90d6289c456460792ae10fc4a445bb8a6e305a2d5ca850012130626086cb1289166641b895489831b2c604424984922bb223bc5510b3110c629386ce87470b44157439f88c6130c6508ae686b3169430342fb8c0e0ad62d387e482e30e541ac837908ee318206fc9311246249c4088908814f0cdc042ce51078d01de7308e5a8027010c14a8ad500ee130425a84c7002501de1d1817106d2358202bc953150a11a2009c01305e60b3a009ce6100861f0c3fb86b505b201ec14a8ad5002602140c9817b05da05fc0bb8077020a10c405380df0162079402f867903860d4c2d9839f17fe0d6c4838859056a1ea44348dd7050600e614789888027398402187c30fee1ad403d829515aa03a42d5839f067e0d4c02f803903ce079417d8431134a0bb401e8e15100e200440b80130ff62d5c2968bc28073015c06f80388b570a5402185bb0e8a079c0f282ed04da10c60db87f70d6a010c3e182d900f60a5456a82f9032605ec0bf8177020a02c403b80c100be19e416b835306420e7c0e8835b102a16ac2df862b01d22fc41dd88590dee283453d8431051e09ea37bc84710d21b9437b481586a616bc7498bff07d613c442c82b5108e21a46eb86f7966e262215ac859141a291c2188da9056a375c37b886b128a251c5588d768fef01ec021829515aa0c140f387ed00ae05c417984cb098e1c840e0867901be38ec3e1c369069a0e7a33cc69900be1f8460044318dee253a03dc043052a2b541388a1f0fda015c0e0804304e20a5450f87ed00f6064c02f80df1c760da41a6839f0862041c190817b02a20412218c6790b79037e14a80c101bd01ee02d843106a62a9403d839e8adf1bfc179831a8ad315a4004856e8f330fac28c4789833226b23b7cb6b13d91bde23386cb888210fc4aa460f83a2170a2afc5230abd17f6040807d04ce079c03a831681bf037c0c983988bf71a5c521455f908e21144278a0d155e2e9c5ab8d770aea0cfc681439b8b5e0c44344839b118d156e220896c801f1274071800e8a970a5c55b4361838e1e243c6872700de1124295836109190f6e6a7892c86772a14598896082b705740ad82848447183c1118680825710a4623401380263662004c12b0f86002217bcd3d1211) (q (ReplayFast.packedGroup 6 0x24842368a1f867e1f02505c0df124202ec59787a108da0cfc34a89bf0b69037e3fa8697141624ac2fd8297199a2a44520893101be247a505c6971d09037e49189270a5a037c2958b4a81bf1b6c31585bd0b7e0d6c0e180de93cf14fc53049bf836e3a1a38cc6950e3126d61ab8a1a917f1e2c2cb48b78bee0dec574892f0bf21a5472289288007110426d84d90006045c03583ae90eb2a5c34c861b143616c436b81c117cd11a64cd8e3b08b90e062a980e310290c8e497892d12120a442438db111ba22bc352876f108a150429f878b13460c8c65b89948647121c6d8892d12120a44352884f14e2211c506843f0052219c608887508d203f41918381069121d605d890890cf1a944238a4715260f5435c48438d3a248241fc53319e615da3adc5331a950506506814119d91cfe05a827a8df31f2437946f78f1a071a2f4c1bd1a6116260b2816b1b45160e41a858198ee382216ec72b0e4e1d5416e88008a5f12b4693452b90de2e9c367437d897a11fc1be80c284072a9c012c2030049146e2848c050b02160c74b44eb8df21bc2273c9750842260a257c52d1ab111861868d8288b7116437b401788b6005a22fc1290b11115e22d8d2e872b19442f7437d88aa146a0bec17d1d350c3622a830c8247048c755411d823a3aaa094c1291d5503060608eaa8187030c755412f825e3aaa186c4571d55025e04b8eaa85c311041a38aea85b725ac4ba852312bd091e7448950828b0df448b40538b6a014c34840eb8e0a219c08688751b3102be4f38611028a17dc05780c501d6261c496894f024a24620e7cb2f0f4211b445b8e8681d7004406286950a9603ac5eb84ce81d7184400480110a9605142fb80c5039e12cc0758247040b070c1024247931636246e086e3170236f2102c2051262254c48e8e4712c1081635c885d144e08142968923121e0b7c1468282840b1ae44308ba710ae1e2c42e84e709d6282c41f40eb8012184430a814501d617dc06281b3154e2ffc09086950b7e170c31585e9072a341418584f50a4226d436f886b10d22cbc52386b91c4d073e493897512262524092c0bb051a353a075c3c10ca6295c20740c5815e18440758987195a0312075c0ef0012182c008814509ae2ffc09a85f70d7221744308b2f174e03ac46a8985131224c44bb89530d2a37dc632896112862c3c21086cf1cb215f4297852b0ef6161c3b9811905b634e2075c011024a03ac4b941258bee0514008860b0d7221845d388570f621e2c42f8b8901de2ffc09a80eb130223344968125127e15ac00485211b0211641128143836608b2092c4210d9e15f429985310b0e18d4170866d04723822075c695018b37dc63286f70d2102be0048611028a26fc4c58dc1061901e60928eaa804b073c5e74011802217a42378078802301e430a8145004a330403c865319520042012c205004901e630a8db7028a2ffc03c869d08a61d6c0a18eab024a03145108c6101d602ba0a1c4530d3a0f0c1a88a1e80f3064430a8db717fe1184755845f095e0f0c6f585210a8e13cc08781470286051430a83c3004a2fbc00486110bee210c12381eb0e7e1a9442388450f662abc6e48af317a601e2421c843130d11863088009032218546db814517fe17dc230812509de374c29085470a9a3a741ad8a23130e257c45f8950944713ac2738843117f0a3c26248439312351449644e79242254c71184e689d725846a2892289cf0af462244c5887e22fc35241918d2a303430a8db703223aac25783c31bd6093c012419183221a540a28bff02421a442758b6b0ca6317420741918d2a18546db8bff1446116427384f1078217a43a285bf0b7a2bdc26281af002216d40c8884289cf15342a484e716d72a9c6a18024944718546db84f31ba62e6c2f48af7154d05160a281bf93ce006a0a2c145037e15342a48bff024e2a9c3098d2d04a106fe0a285210c2617dc0df8a230d72215c3c5800913121b8c16c8e12944706fc4dfc28f0bee2c920dfc6110c1605145ff898312ea261c0df89e712a106fe46880091316227c2908135037e0a3c3528847108a213c53d878b13462e9c5bd85770aea056c20c885104363a1c2c341bf8a422344004898b026a0a3c64186a5108a213c3c589a3174e2dec2bb857502b610642c3414597fe049c30981451a5a0aca0a2cbff024e288c30a8611137e0514755803502a611840df4145937e05141e083b189ea0524097805f07623aaa58ac43f14c52a4e21f8a930d490fae0ce84c70b3508b658a8aa6829f0fac18d8319029e08b402f4881890e15cc2918b6b1b0d1b9617282430dc90fbe60b8b570aee15d460e818b07de22043bd40f1908a03c43c589e499cf087c4384b6b8012259a1bec7f51bee2b8c7218d8712e20df4506880d0fce2cbc5b5898512b603bc464894d1b1a339c388898299cf2abc578878b17ea2a3c4f28a630aee059c2c3437d85320df42618ab686fb37dc4ad894d16ae2dac388871d129a37dc5718d8712e2260c4ad8c250d2a39a43f9880d06f9235e29687e7141a2cbc3c58a63101a2fd45f989e511ad2b8e3828b6a953f2a7c13b46ab82fe0b3a2e0c297183504c65a885c08077390c14d80090076339c38d82711c821aac37b84ed09de0ce45718131154e05dc4e94d9598be365474f4e6786ea16f24c6caa701c6128224ac29708ba) (ReplayFast.packedGroup 6 0x2b44275c70507350b6e14d84eb05b516e666f898a89d70024574898a85b705140e9829b05b638942d58447097e2db44b542db99be18ac0e9897d12d60b6c2de835b091a1fcc3ef84d90bb626ca1ebc52316750e6e37889c10ddd051614b8a6503a60e6c14d85ab028a1a544e88ab712fe23544a18ad112a625844c584cf0c6218bc2108b4d1cd203bc42e87f3101a2cbc19d857d1b9e161a1cdc29b0d2e1fd46668297123a299414d898b1b3e074c4b0862b0b7216fa0e9c6951cfe28fc315839b0b7e1a545228a89090e051414d81d3147625fc46a890512862b444c5891d12a618c43178421169a21744308b2f174e1b3c2be815f0e96201470c8544873716fc3888a65173e074a1a0c34107ad05164bc829b130a13ac315839b13060514146800912ce0514707870500a62e7c508894c89d718ac1cd89830012259c3818971028a256c29184471c1e351c5dd8b190fe61744621439b89d60b64381800916f213ac39282f10ac50a6e14d839b19be260a264c69514890e6e1cd8b450536051405d89790992006c5e98441152a33b42e88c748993051414680bb0d6e014c6a38d9d17a20b7c3d08c7a87370a6c464889711f205144bc86db0bf62b4451f895b1b0e18ac40b8b6a8537199414d87f516890a6e332829b1572199431689591d2219943168cdf12fa1b6c26584c910922b442108d1107362032332c62d0cca20f44b746658c5a337c4be875b101e203459786c3148e2e7435c86970c5617dc33286630b5e16f461c833f06b60e244244b9d92fa392c00d8db28eb718b466f897d0db63384319863517ba2d1405d875b051a308c5ce82c50586180c4494b9d952a353c5ce896497bb18b414b8a3f15222564424852d0d9d205e2de8ab1102d2f5e2968d110aee199461d8d5297a7259c316896496f305144b3897112b62de45dd4125895212dc4a9891d1b3e04925e8c2bd1a792f3e4bb8ad11339072604081c91b211be63858d230df11ef63de82aa979b114c5ee4a678c6614ec46547f194ce12d43f84b9d8036014a114c22905552e6e12c8dba8e071c0c5db4b81922202ec4a345818b022ed25bdcb9d1a352dae42e886b0b2e29fa59dc44718f2176c47b44819806120206ac4470a7203542474b2795ee211a2b1c5631b312bde22387e495bf1c7c1388a9b886a1a22530cc0518e5295e2238d1491231f24377467b832e1c7c33d84331709210e2ab889085f71c2417d8842920715742ac8aa6915f1c7c5a88cff108522461798d6490872d44553826b0d01208e669849f0fe3126c0718c948e9b0f8c21b403786ea0ddc01b473b898e3482322c5411a750cd6137805e85f71c2432387f10cfd0ae638486471535059e25283770935037e34c892f1206014c49680df123e210c43e88dd115e0a3c51786a5108e21145068a4714f61f7c4d186bd0d720b0c2fb833505722eac23287e50e922c2c3a683430ece1cac3b9882305f6169c0d5892905060a1c0b380dd022e19144988009072a24941d388908c8b1e2c58a8b26857324bc029884308c624b414786a5108e283453d8a470d7217dc19a89090d7a0b0c4278ba7108a268c3c58a2f120622bc22084431b162494004893102d232dc15c860307a6268449589290c8a249c2be8a2b0b0d1916347854709621cec62d80e318260cdc32286ea85730024498890912061a3c43e88dd115e1d245e8872b124e06842a384b10e76316c15c86ea866b210c05d83351d0d265e16189970d75288631f898f894e17ba481c699125e22dc4238053166e24b245bca47159d1cb614781688d270a3c307c2c51021129e1388d350d061c7c5344323833a1c7c4e940df80a624b406f852f094e12d4191890912620a4400486a5108e283471c452f95120dbc3478e1512050c8e06f832315120dbc2e181c30c56014c49684a7096a242414886a5108a1e2c4d18053125a2424148868f0dbe14844c78c0886470dbc347852e81bf0c8c029892d01be1a92191c053051e24b206fc6930c1e24c44918053125a21f446e88af108e2114523878b17e61a7434c8921125e2c541478acf10ce2c9c49580df125e1c7c330805310fa2374457832315be15340a089248d27183c4988923124e14b4029892d0d3a1a64490892f051e03c4352460f92460dec0048925088e014c496887d11ba22bc34e8699124224bc14786a515b2211c5188a93148e02f419486bd0d72050416186031675037e21a871f04922d44047405381be2484349890900a6248c6d88d8b11ba22bc05d828d163a1f9c3f789a3155e1dc439e82870482343c6868e8703461cb21cdc6951cd1014e0298cdf125d014e45b85c3038616f4315829713a224c4349839b0d2a29142e089271256247c210890901be248405d828d0602308c16c82b70c1e16d42d883e900a5183e0db860f1d0e0c5c3d18183175122de349839b0d2a170448f89091256037c490837513c206dc1468e8711661e84492885d116e1ae2505ce6910191a4e3498d55125d1a4e1cd892b01be248434a8e4318ca0a64493891f14762ab421089311246125e734880d1a210e6e5e680df092e12cc6c584cb121224845998b2f10ba1c6c349892f0d2a35041cd449781be282c26484b70d2a1c6c24b4a0b9212282c42e80df124202ec349892f0d7217dc51087ef0e7a037c4908695144726fc2d84a2181be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5473f891d01760a3474281c512da399467681b7165e16c442e85f71925132e25f84b30996254c2d58961123a391c52989310fce006c55788591cc51a8634e8aa50c3e3572327c50d0d3a278a321c4bd096237921cbc19d1c0610b41888687072e00d4634463d8e161be4178865b1c69188e385865105e111de7178aa688331c1c20c84a50cea11da2c5c64f061910ee19c8aa688331c1c54284a5146a11dc0bd842d059d0ec6466889b13310bc637886ef05e21f221cfc843115d0d2e210834a864f08746b38c80864b317c35542a9851a1b2c2b54225948e2ed20fec009117907ee1938a5a82fb017402c851c82df162c35c403b845616ca01cc00902de05f474286230076247401c81fb12a602ec4c589890d4a211c5068a47107211b20fdc17d02de2f8428182a882fb05bc004803b123a05f40fd850117c204fc16d8297008a1d420fdc009007624740b7817d0072254c05d81fb038b00244c5813f00360e7a0bec039001213dc0be89dd131105f600489530176355c518416f801200ec48e80390d321a7434a898b12a626240be8985027e36dc59a8c83108e0adc15e8a4714f624c45a686b916c20c944bf85f7036e05bc0fe8aa682fb002434e86991316247401c817d1b6e1c7c137861f0d121a0454d88af0b1a070433d85b3126210ec15e84571c7905f6004869513121a744a98699131607146648c8312620adc0be40c59a162a9a01dc00900761a742808be10a0613dc3fa822480770a54004803b13121064347869913160ec44c2813f1b6e09b40e08e611a9a250c0e68b9316ba25fc42380c502de291c2d98aa70e0610ec4038816876300ec14a80390012210413881c51b6e1c7c0ce81c10c3e0c7c2d98dab07610716004898b131225dc66486a51262211c0e28545948e2eca20cc009007626244a980391cf2262c20c8e611b6e04fc352807b108e2b2c73489608833002473c898b007626244a18419130a04fc5c98db712fe070406285b0883300ec0048419183e39e44c5898910822b2c19c8aa71992038c519893106ea04bc17682528833002473c898b1312254c01c8b0d12c100ee00486951c862ba46328e7f007613aa1d8c2711b6e1c7c6a68d3506221faa01cc00907621a5401c43b180120ec4057828f13123a1409243b1801216c40e089b117c2262c01c800912a616c40db87c100360cfc02982bd0e06217459787a11b0a231473f891c844b07044f1813e83f71a6473c41c58012262c00d89890cc22cdc42388b70012006c4c4828f0012006c4c4895313161a9442289a312fe291c35c86011146135c1ac85ff1616209c3ec878f141a2c3c40e857311aa089421e868b0b56110c46981a1038a09441758127025e0ab40fd805f069e0edc1ba833c838b0684192800912fe0a7426b8903154e0fb41d882d9050607140fb863d16710ec615782ad025e08344758dfa864b04b44de4225941a11943f283d518d905f63218cb5154e0bb430c8e6a82bf10642928574827f1d6c2fb813f187204fc4c5875b1b3e26144c4815f166e211c2fb8a0d0b5e0cfc6c2836f19a61a420afc98912a60dec4c586050c062414451822502be262c302860312ee26244a988a3120a0dec112817d166e211442789a3174e15dc37d887102bb057470f4225966a02ec14988471462283445b8e8082bf14843478977131618142fc86030bee2414451891d02fa2c2c3b987d902be15145068a470fbe1c0c5da8225064a1a8455383c119ee36fc69983b08d430bac6e883bb1c250c964a9896d0ab633b42928b5508ca0c941d742258a421a3c17682251cd621622a2c80d108e15f433386a082fb22dc4238b36827f262c3ad8d9f130a1814301898912ee241445189430b9210845ae8847109e28345d3817d067e04fc34e895308da1a4c5c1857d0176057e399815f178104fe4c48977128626145ae884d159a10842e4875b1316367c0be833f0722213c5d38847141a18143018905114615145c1857d02be04fc399877f031603dc236895318421a422a2c75b0bee16c44c28989128617240db8bea82fb262c30286030bee25dc4c4894316ba213c5d38847148e2834210898b120a228c5c1857d0a42057c35e82b7027e2c2c39988030efe062c0778c3712a613542d7868f0e062ccc70c8b1d14a610942ad8545093a0fb40be8aa6902f05f40c9812d05da18640c048058d421fde5048670846316bc11886288eb7262c65389888e4b1a640394703976a24c2361c22f02a2017a332c71d13d116e65a6896e89d7254c4b0894312ee26140928cdf13161a54734880d0d9e21641ebc01b078b02bc722439f80a60a6e15e8c22847317c42f9840b0789049666f883d12fe26144c585f9053621845d3885f03b62e2442e8b2f028a25dc1eb8943084219b42a5839f12a62c3c3678239096e24740928e190fed08e64bb8905114623544b08d8510b223fc00d8c2f00a608e411e8582873f0f5c0a2829b10be2e244bf8985131617e44a189770a961084336825d10ba289c3fa891d008a0e7c146828703860a5c0f343d785b60a6c42e8b2f0d2a30946d48a5285b70a5c548429b8b7225fc5a68984828b20f40a242059a6e074e62f8568828b05140e9829b09d625820a2c4eb053618ac0a282db1b3e25fc33281d3052e2a441eb896d003616fc612820489d718ac27546658c56) (ReplayFast.packedGroup 6 0xee40168aaf19f222d2016c02d11622a8c3f3802d116200c40048705117a1abc45a8e190d6a22aa018c3b91172230446a852d006600c445a8c170ff21b340338a650516281a033c011116a1f9c1dc88b9087e373c46a852d1016215c0338873006623445ab827f1666344435e857707a2339a018c3b91172230446a852d006200cc3fa8809115500be0178033092633ec29681fc805b00b421887f5115510c621888d5077222e423e852d118217ec016447d80660ee445c8031101110c6380802d805a22ac34a829913e6390c46488c1084210c20fec1fd11a910c634a88b5077222e45328a3b11a2125c46a40fd901a15d2016c37b077203bc016828b156e26dc50a402d916a0ee445c843f005a00bc05d80fd0ed62abc58943b9893222f41dc828b0d2a02ac46a8a070f5a2e9c23e86ad0e36232438e85c1118210c4458449995d223441dc828b140e1ea411281bf00a511f61dc828b006200b401784a9096e22d473d88aa8773290434a8aad115622d405d8031005a00bc1468b3e873b004435c86bd09b2136c10f83cf0276347a1cdc36f151214bc2e1839d0b6a06bc202845d09310d662588b5885eb08241008129023e0ee402f408d8ea61004343408b8b6a0cc44f040898bee0e52043c5631ae101060088bcb0fe6283452386bd0d72313c65f8bda803b004400e8c330081011e008801d005a26aa008c2f511d2004447e80870112011c3fa85fb11b21be406b828d1c6e203a023c2f511d2022c4808047002223f4472808d11da006c46e8225057a0b7c4348813157a236472188f0811b0bd44748047002223f4044808d0a6e2d7c46c8e4311e223fc543880f0c562ac45fd8bca85eb004447e8695002223f417a8a4511e10bd60458901002223f42b982971482239417a86f9096e203c40688d90f42291c35c85f71446004434a88fc85eb00442a588fc8117004447e8a6500220a5c47e40658c8e0e6a023c905002202ac47e401185ea23e400888e10b920a3c351884d1712319c3158bfb0d550046045828f010e022461c88e50022019446c40118022072c0e1828f083223a40238b3711e221144d18287019e2dfa045c2f511f200440e1828f011602342fb83590b922384352884d108a213c5c489a314e219b4143862b019e2a2447480470dde1e3c478441988ba0e2e1b787f086b317dc17a88f9051e022c04687f70d450bd617a871f071624141ac86471a690d6617a838b120a0d64472858b0022070c147861f0d42301446c841911d21bbc06b889c87170bd41ac88e50e3e09c454b836d120200440e1828f071617dc552819b0d4a269c42282b713460c7416c8282880f211c4228a470f161aec59086e0871f286436f438b8e3e09c400881c3051e34d418886890c561fac33d88dd05be0c021b6c61b14361c4a1acc28f0d4a0bd400881c3051e021c0448845109e268c53882710e3e2a5c1ac807111ba34b470b8e8311b10d6617a871f04e2211c5238a0d06b220644808ced0d7a0adc70b80bb11b10bd6478828f05ea1a9207fc68f002a1172031c27110e901861388a9680933534530401180c6236402488f1002223841478087011a1a9442688450b8616fc566878b06b618ac1c785c911f22b040304063851e021c044806311ca01961b686a480c70044470806311d20124478828f010e02240468cd1094a2cd44268845109e2b343c58a71020203fc05880cf146a127c032849d120a0d6c1bb855305be0e2c55388dd067e146c23e436d909e29c47414065946a12740328904849b10b4553422d8a123232032c5210dc5018e00888e1009223c41478087011a1a944268845109e2b343c58a710dde23644f8838f0b9223e42df8ac10c56018648286e100970b641914049808e23a400888e1051e021c04686a50e0621344228521159a1e2c2e1835b071e172447c83770b7e0dd46488ac10c5624144ce852711ba23b422d824c8023004447889eb11d2011e20387028023022c032806300c2012c023808d00920db447c85bf0c5608b403f807d0022224c32f8b37109a2e2433685f70bf2240437e8699138900461b688f90b7e18ac116808b011a194448289eb0b8623a41ad8739002217dc4768b7b0cd91ce61478c591872240447286a5098a211c29b822511da20a446e422d8b7e1ce447a865504591ce61b688f90b7e18ac045808d0e7219b42fc881912011ce6147873910651f665a885be86db2b04482828f010e02242df862b06da23643528845109e1e2c53886df0dde03fc29088e9019e20521b6c36d00f51f060678e1e8f1f2dfc46c475b855e1c66091805e8ddf0a3c04380890ddd13ee27d84648e0f0a546424703851e02240468d690d49101e291852d06b1059e2a7816685eb213c5d38e1a849b0bd4203824d025d1be670d88f08ddf035c07f46cb8c1618fc2f846ab810e02341c78a050d4513ae37086df02d6132c275899511da346c47444eb917a346c45c44cb8a7e14ec4aa4461981609820f3c19110810716136805e832320f40e24125838a12ec0f381910e3204920f3c1c509ee347434b81bd038211820e2c54b03ce071434b8e85024a261414b8a65097e250c2318ae70952132c2d785b106a2074445444cb8bee02bc66c41e7838a0a5c25f84c3008a07a40f381af061a2e820e2ccdf1316132c34a81c51d0a13aa0e2c6b712a6)) (q (ReplayFast.packedGroup 6 0x73c0a2801b00a62c140c841cf80361a541e24041808221ac59788690882119452386b90bee287a020c041039e110434a84fb079d0f5e5e285ae879f064429389e50dbe1b8c22086b918f2215c1fb87c509b6058c35587750ad6119c14cc0990272045a0e7c1910a4e11043f38b2f0f8a217435c86bd043e136c09d85f709b20f3c1d386e30dbe27940b1862b0ba60fdc2f78892801b1e2c3e2800c81d71a547428c250d2a01040c8854b096604342318ddf01d602ec05e890f111239a45a5859713ca203431985870aed03ae075890f087e1d2c5a740eb96de0a340e788871846203c4358bf5058627940c3404188c6010434a8c2512262724146854b0b822bbc086860708462abc5b44041899e03ac14c84630d2a2b8c0c885b912e201041eb84948b7736942d745b98d2a27ca267c0eb05321a544f984cf01d62b8c0c88463021a25bc4b885f900822d4c24a88690036291c58444cf9bee03ae27f897101d625c448984630322010424a801b00a608943d48869051a388416f80d318c61d52020c4cf0d2a110449c888f1cfe255c0868b011592346c67e89e50c5616f41ad85bb00821fcc35587df10e9133e22089131392119c54a87ef0bee1a5439e8a2281d7118c34a80eb099e132638286ac81d700244b184411392119c59780eb10ba16e2211c7e70f3a22ea16dc129055d08c621180510fc502be2c3857a801702ac05784951316002c4af823112821a54742883d13060b6c407880b15621e2c5e58a5d1a3502be05785fb01561fd448d800b1b12257c4c580d7055206fc49740af907a002c0558d8912ea006c4a880530016257c055898b11122af2005c4ff046228fc055898b0992006c6e086951cfe011460f89510d3e0a5c3a88ad50416002c43586e1100602bc404400b92360a343d08a271d12002c14144c98d2a08c44a08983147e132473f891b0156254424a82db101e2cbc70c42db92ea1fec36742318b8202ac16d895f0d2a309448d80d70cca25d402a87f3141a389a111c61d1c91043611180ab10b2006c029810d09fe06443fe82310e3913fe38d8bb68447088c05588588463089443489ae84470a5c34b8e85156e114c34b810d0d6e14845bb84ed09fe11cc118410d8a42043442c8bcd0a42043442c801b10621c6c059c63f1922088c05986ca9063148408688590036014c0c8869f044a21a434a80af0b6206cc0498809133920a641886bc8ffb21cc4b84789816a02f43bb46f78dfa1bda38ec96f12b21bb629685230322002424a408d84e202342de410785e6041a36ac2950f1118f631986aa892b1a545db87050e221c6c38e819112d6259c4b18515128e0a5c24a8c25198e24444aa8859163a222436f8a0d101a2f5a24ac63d092a2aca31ecbb70e0a1c7442c89550e2214544a389630e36259c4b58695126e282c367451585b6152c25488291565081637f86d30daa349431e87fd0e92257444087e10a2a253c10286ed029e0a545b7891891032a2c44047fd951a1ff4440ce350de521ee308869d1caa16bc0e0835717d2286c53a48799436380243bc56b119e22b23e6c0510f9921d60b184da90e722044ad487188a220a2428c5af136a267a420c4ab010d20e61ba88a49067033c1444829902e0c32413c49d0296322240bc1cb1bd1205606788ac9027031c0ab45ad8b5a120a404c62b0be2200e0a28802900f0a3c4bd4803980225ea3fbc28f17d91fc644486e28ec718042ff84988e9325cc4ae8d810a4600244b444c38dd6127225fc463097e130c485891310f21d8c3f98ab1148e203c43586bd1bfa1d223b1c7f1088e30b46758cfb16621d8c434886f148e2e9c5678dfd0836284a3b1c0d9151e279424b82810c3e1e843b186b5034e09dc13d82c5017d125e40784968fe3111c43b87e50eba0b9c3f9880d10d22eec24b47eb8d6a187a3c7c6f90ef1144e2898be91436189c36947778d5e12621d8c58b0931004600883b0864f0044193476b8022347a0a0c01110e100b6016801102811d56016801119451d4e016801116d50b76016801105b91d2e01688d68e9300b45764187805a061a1b0c02d00220d82151c011005a0a8a39dc02d00221dda0eac01103a91ce60168b40800f00b4003473580222b4a2a1c011005a150a399c02d00222262398c02d0022338a15fc011005a0afa397c02d0022264220ac02d0829095601682548e57004462a47278022325a391c02d15750d1601680110689161e01685868e2700b44284703805a004443d46fd805a1cc237cc02d0e5d1bbe01687268d6b00b439546af805a1c8a355c02d0022265230fc02d00221d522c5c011005a2b1a2a8c02d00221cd228dc02d00221d2a037c02d002201ba284c0110e6501460088050896f00443a4449f802226a224cc01116150ff6008802d14fd084e6028c60813b064c07181088137004401687b3133a15ac16f88ad196e05a41fe887b00de027404d87930fca2fe41528213168d125e01689e517ea238a0b0c29f054a04ec0b0447d888228c2218c70b0aa216721e8c54f0aa62a9a1dccd01050233f20fec19d0e75059e0cc8316823b11440b34067831e35cc08e8156806717245a1402d805a21144d18033140d00b601688cd0d4a00ce016828f1199005600a85c2806335bc043402f86de12d4411402d806223040168aaf077200bc45c40318bf6) (ReplayFast.packedGroup 6 0x24440be858f0d3e15146148c050d3a0c341008dbf0556102c68c848085fb05f4222896701a625ac28785f912ca18ac125867705fa16442a28c050d3a36fc2058d1913a9151648884950a8a25a234fc49512d20adc3f186bc8b230bf424a896902fa11144b380d312d61da428785f912ca18ac12584c1033a164415b8d2d10220f8c2e485a1098e24da17ec17d088a259c069896b0a1e17e44b2862b0496130433b82fd0e0e08e22c8c295063508e624a896902fa11144b385f912ca18ac12584c1122208e42a2cb350d3e211a260c6530d4d08e6614830d0a8a13041a8823904021d6a260c69d09811516186869d06ae13062418c03055d0bf6069896b06ce1514423424b960a2492069c677092a25a438b80d3033a244412586d7056e320c4a3869b0da1092e24a896901a6067448882930306142c2c8894717022cd44278a3114e210f4260848b01f5034e38b849512d205f431580d317ce092c169826d12220c7459a82d905f9034e3b487170cee11144b3849512d205f431585730dae21e42cf82cd082610bc3528937109a21142e48b890f16034c33786e10e3309745c846778bee2274287c44512ce12544b4888b0ed2143c2e4893708d20d544aa84c1128e19dc352819d098e010c5bf82951a7e21144d380cf02b2268c16282c3048200e233bc94709821da424a896911161664014450f8ed212540b78968888b05f422286770a1e25aa33bc6750cee1c7c3108a77143614440cd831d0b3e146612c817f08222a9a287c769088a17dc24a8b2512d10fce38f83f310f1111638f817d092a25a4138806316a21a244b5867b11550ed638f806282fb05f41da8967096611144b583b512ce143c2198d2d124a0894423817d092a25a41918b351221143e222896b0ed20ed44b3849512d2143c2fb8aa5059632e4492450f876a259c38f867e888b11141dac3b51139034e24a896905160a5435180d310890ed6287817d06ce211c5248a47124a214c58d85f70bde17c435e82b7055e0bd6103820105ea2a9c1da83bf0e31143e4b28367108e291c5a6448b819e1272242cb4d12c90d9e3b48422838b1c5c50d84850632066c0e2417d8ed205f2125c7170a1614445f3850f05a614620bec49512d2224c4b5817d0496259c21686a71131092e0be8413092a25a4448896d112625ac16c85730846211c426884514922b343c589a3124a1b8467486e314d61a9c31a842902d2387c49b82830c3e1d5424585c909120d9c1c481ab03f61d5a0bec8371122224c4b6824b12ce05f42114837892a25a4448896d05b215cc38f89670846211c422878b13461b843718a6b0c6a05a470f82830c3e1d5450184890fca0f560d581c682fb12544b4896b05b215cc422878b13461b843718a6b0c6a14840b48e1f0eaa20dc0ce859f07aa168425e817c8497092c3434893912225b416c8893088b259c30d844491230b641778925103225ac11287a902d90c0e2e486a284970c14125889105b225b413889670606224e4498894860725b424a8969060609c44b384130496097416c888b12d622a42e4893708522a9c17688ab99922492454c6a3108e21344228a4717121e2c4d18c310d2619c45958a6b02d2229630183b086070c0c44ec81912d5224e31686e110d616fc5138abe860712544b4830305de2262181c49512d209c44b3830304960c1416c896d04da224c1768899981e2492449c49512d22a9c1f68a1907ab12544b4888b16561b8c290859f180a1a944a38847108a283452389a318622b3c70f816907a92206091820c8f7f21ac5368422831b056c0c640d393461e2c24a8969196e034a3b4c495051e25a2393c2711c051be637c877e8ab71cd433743d58b16146c24c876910ce1ae451783d517b20372211c4950d4a25a211fc845155e21345c48aff07e22f9411f42e981b60a140b5876e80731a944228a6310ce0ec2014c6a5108a268c3c58cb7108e29ec5238997159e0a145be890f10ce00a4393876e800b0d541bd89530ab600e42d58004807300e4544836f08b2170c12b8903094602442774005832226241478005131631fc514891d12c2035c0c88989051e2d24120891d0322262406b8e631a1e05ac28d87bf181e0ba2002c91d12c2035c05d819113120a3c34c842313462abc5a482870482398c687849102d6187c50187d106c600140e3455b86aa254c2ad81911312247414780bb12a606445188988820b0a54060810485ff072c0de883f05fe078a43ace3b06de1174251420d841a0aaa439c6a507b5077618d81dd06390d561aa8ba0841b093c106483f837a27ea418c63f0d0520261038aa68ff729b427d84968fc72ee442e447795fe18c435542f188ee1c2c17844778cb6197423b4751908e1f7c52386b914862c9a046c7090c8e023238ec47f08f6031c1ab8cae8e37261c59a891a8e0b2a9464346ad8eea0a6234fca7b128e02ec24a8969052609ec0db8a47141a1a7c015c33f00551a7e5ec8946886312c40ce843081a7244449282911c420b7c06987548b8309bc5c245b980de1e6a2a5c3a909b1145e14a851689f7213c5d388450f1620fa267c2711c2d12ce38f8271189234d2235cab519f9006e41e801a879f008c00f846a878b21745fa8c311b89006e055801a839f2e3436740eb982e1f1c47f40418176242a00dc6951d0a118c0758041092a))) (q (q (ReplayFast.packedGroup 6 0x21ac3808abd03210c3e0048072837f21ac3a98b4a836306c44154145892a1a5c2fd8cdd052e3a146668a410d6606440df830f001604340a286df10d2291c039848d12b22d344ad4495807a108e00d8cdf00150c3e28a84230c220c3a208c411080a166a246c8550976035c25f4485888e1d7c24744238016006c01e40bf817e09f21d4c5730982087c293807315d21a642908749059a116436c8da709dd0d9e029892c843f06444c440d387560ea43bb409b836e2fda041ca6b013600043814073892a25a4039896b0ed2020c3528847148e087c4b280d312da27dc5a6896681a712544b487690d4a21144d1878b196e034c4b1849500e625ac4b487690d4a211c523821f159e222c4b289a1134a127c422878b0b2e0d1429886aa843f0d9c041807312d6125406989690ed21a944238225124a05f44b18a47159e25b44278ba7108a268c3c5888b09f61ae435e8a2b043e127c65b86aa86cf020c039896b092a25a43b486a5108e0894492817d06ce259c31f8a4707961ae42fb85ef07df2ef42de436780e625ac24a89690ed21a944238a47189e034c1b3896312da14cc039896b092a25a43b486a5108e291c61888450f162f54567888b093e2cac3554367892a034c4b487690d4a258c4b688450f16165c24a80d300e625ac4b487690d4a21143c5896d13ca211c5238c3112c62b3c4278ba711161c4c2ba417d85de35d2041c17d12da01cc4b5849512d21da43528847044a249415c8967148e12140be849512d21da4041896d0aca1a944228aaf12aa148432885bd06b613142468947087a2e820bec52100e625ac0be892505e70894434856a82fb034c36d8567010605fc0bc8521092a25a44b182f312ce0d9c6ed817d108a1e2c36f862b151215120bec4950ed225a459a817d083224421b3c07301060564290896b0ed2222c4b2834508450bce06986db0ace01cc04181590a4225ac44582f312ca0d9c1a2c847108a291c3c583fd0dbd0bce30582f28107034c1f7808303a735bc2b1408381a6074a039c073010625541b0896d068a12544b485130ed22bcc49282cd0c31144e039808312aa0d8406983ef98be15b21b0cd250ac5020e03980d3090e159c37f808305b21bc46f98159149e259c24a896912c60a3c352884f174e21145578847141a0d1426583ee8107034c03984870ace12544b48963051e1a9442289a31c3e166406c80db05062abc42387b314f61bfc445829501061bc46848df312ca064c2b782b7059a33c4492880106c1020e24a8969051e1a9442289a30506070c28c85be80e7020c4aa823912da0d1424a8969051e2bcc3528925108a268c2898a4d00e6251c16c82ed098a0a0c5a8870c8a27259c2898345092a25a4069896306aa15165c189368a270d1424a8969051e1a94422823912da213c5d3808312aa034c4b188bf155e211c50683ef928e2da472b8b8307dd01ce11c896d01a612544b4828f068a2bcc0398924810708e44b68345092a25a406987690d4a21143c58af3124a020c4b28b530dc6259c16c8073949a1a6403943458ed2034c2908239068a30842bf43458a42034c11c885912da144c4b28947092a25a4352884513461e2c4238a7b141a034c4b185310a66222c65b86ab0c3e1d9c2a2868b0b4e16946e783450dde02d439f821b04f115163ed8947103a29ec06989630a6214cc2968521111633bc3f2843d08861c8c2a280ef01ba0a1414386dd1cb515164a380d3092a24446048e87019e068c14341619a26058211cc6ff1a4a08e2289c52101a6144c2a288588a27148428985458dfe2f1a289c49512d21484352884513461e2c4b68083124a2674287ca2500e1020e166849512d2143c289837706ea020a289cc2908ba0a3c25180cf0d4a21144d18b29050d020e61482af055a04a410380828a1f1a9c32984eb86ee16f2039c715059a1e643eb807289971a6437f851309831a6437f89fe8903161c2be44458bde29a43414309834606ea17ec2c302810bce6598a2084971cc44ce42398de60bcc5458aa682fb24dc24a830312d1034e0be862b01a6148411c896d0ed21efc36f423981a605f432e87c881a7034c178896c81a711144b3817d0c5612544b4888b0cee034c4b587690a1e17e4302860312ca092c275865305fa127c11c830885fb04d4162805f153e36fc0db8d190b6508e60be862b088a034c4b589670a1e17e44b2824b092a25a43b484c10cee0bf411c84eb1a5a194c1728655154e056461486ab0902172449b8b7f18721064067894712aa132c3b7448182fa18ac22280d312d6259c28785f912ca092c24a89690ed2130433b82fd047213ac696865305ca195455381590d5630a435188cb108a132c3c584b1090113ae33b80d312d6143c17e823902fa11144b385f912ca18ac12584c10c0618144458367108e2114523878b159e1af4370849f056e30a4275854507ba3744240c62b0ca62a9c172848089d711144b388450f1605f431584b1165613aa2a2c49512d205f4222896701a625ac28785f912ca18ac12584c10cee0bf411c819d06ce211c52386bd056e30a444586050c062b3c24f88450f1621345c4859b0826101421783d9126e37442e48aa70cde302c240c4eb08ba236a11cc49512d205f422289670bf22594315824b098224442408239056e34b42a28c83128d151634e8c8e8903) (ReplayFast.packedGroup 6 0x1ccc3db41118f6a21ac150829f022604442ea81f309321b9c29d858a80931a740ba85f7009217e41b1850b191e21e2024c5f70d3a16bc0ba85f706ae0db41b18049094a12f41548191060e34b41b38225051a1ea471081d0860f12f40c884a5055211cc13880d70e3e0c443408689060e16142ca831d064212bc35382590516087c1b38aa71c4205dc3d684f10f2a3402024c1750bee01241ab869d069214346524349915e065c38f859d04e2277a024c1750bee01241ab869d08a613dc23f86c30b6101262fb804903a30e7c10f404986ae0db41b18d2d06ce089443487a90ad6148429b82a908a2122c38f8a55115a070c145828d04e201240c841398882136464583ab069204e43e6417582ea087c0e88cad00cb17e4384806483a305d410f85f70e0616c456086470b5e16f40e884010dd907460e886828e0705d410f85f906c617dc1f3c5af0dfe0f9a376c393118d10de27a84ef07ba0212134c5210aba15642ba8b51082609a2129c78b0eb2174436f41758bee05d42fc8cad175a1b6c1f786ed0352108c6f1870283ab0d3433c8105833204120bcc2d9069a19e416a82df11020d9a0bac5f70dda06a42258423089207540ba82a909aa05e41298cac82f310fc2fb844b0b5e0cfc44481791c7d094e21f81bf11121d740bcc5d1169505d616c833915962a9c16f8367086e072c07f845f04a60dd40ba8179094510de4f585c306ea01140de845e808b09c40228bc283ab17dc19c81a90da60754184c44b055213543f841d5889609c42fb844915962a9c0ea862b0ba21d4c3418a891cce16fc3ae8437039603fc22083e30b32156427741d58c02112437084b910d60adc15e82c50f420d9c0ea82ed0f0a275c0c8828d1d0e0c2418046d386c632b438a89c485a31c94369850505a11c761438e8701b91bb62fb86ed06c617e438e872186ce0d8c34e844b06aa09c411288690e422af415447219596231c5ef471d8dda0d8c2fc869d089617dc23a8d2d0d62083456586a70e3739dc6528bad1101083635884751a5a0d5434e842308920aa44388e7704e232945d687ab024635cc0df820d158a289c16c82ed019e04c40e182888ddb17dc37687118d3a2142376cbe90d3a17dc73b452f8a0e1bb200ac41906de14bc00a470788b21a42381c4d50552112c10f870191122d4a379c3a709d91bc629084d28ddb141402f46e9825a0aba368c715059a1acc56e86d70c921d322acc55d0ab22a9a359c7151a691a7e2768dc300e502964e78307014a13ba2fcc4230bf20fba34bc95f06c613144a84695884215f233bc441148e1f7c5b8466581b21bba321c5a70b4a28343ef8b4f16ae152c6458099000d1906554808c885310a42638b588bf705e45534571888e1d420a8c29506420544084407580ea1f62230c66b07a619ba075c52301d5098e230826281e314b4078412596c6049228ec0591d29135e26b857089e7135c28e43c989ae0f22039c4f300e513b6276807289df13bc03945999b9a01ca097c12f00e501e603c8072877b0ef403945038a0601ca283c50700e513962728072824304840394127824e01ca096c12d00e514062808072876f0edc03945058a0a01ca2aec55d00e515362a680728a93152403945478a8e01ca27ec4fd00e513e627c807289ef13dc03943c1878201ca2acc55900e50ece1d9807287870f0c03943bb877601ca185c30b00e5116622c807288a7114c0394591851e32da2c4c7fd1bbd15be34d871c872f1c7c1cb433182aa1f5a0b8c33102e115b66b58362821b1174086454b8882152a00fc01f0f11159e2938a4a88f31a6472943278d3a340a095c30f08f1008e263812a800f008c003402180420c9a0e4c07d0391053e01a814e88ab192456b40e188aa03822b2c2eb15f1158602e8e968a8b1e7c2244519843a32020f3c00903cd145614781a88a270a3c10f43a1869a0e82278c4f100e513d627a8072821b1bac086400b80161c6a27fc00b10e513a6005880689ab002c3a442058016081209fc00b027d134e0058c088023002c00844d18016190a266c00b0b11132600584d0897f002c27443db80160f6a25dc00b15e912be0058e348953002c37444958016364a246c00b1b71116e00584cc8897002c4b944498016226a211c00b12f50fbe005898087b3002c39043638016261a1b0c00b127d0bd600584d28553002c4ae4297801613520f1c00b0f5d06a6005894e8323002c48c404583c60a54022400980121c242b040098c82182c2f7800907b20fba0a2c00b001201cc4ae84470e921362092c5f105ea17ba086c0c11589034e2a8882c8157002c44d892d12f6045408880d2812b262c029c4511399006e0058b6712b9002e41e869519ba02ac34a84ff0a2a04341bd814500a6002c00d8225101a025422d869082330d8411c410d821a04642118932821b02ac08c8191028a014c34a8665184a0a5c66f8c1b0016006c086890d18960aa208cc3550d2e046449a84a90992064408c89351482051402981250e22002c11288690f52046449a828b10ed049608c8b9f1269046608c8355107a24e208cc7f5028a014c37686971d0a0a5c548890b127a21fc06b848d00e60024574812500160b7c37184af10d621a45138ab1148e1ecc52a848f089611243958c4d0ee61f3c39c81a906c60a940358118891b05140298cfb1562)) (q (ReplayFast.packedGroup 6 0x2e9c42e8b2f10be11043678dcf19da11945878bab0afa14a413a82730686161c0c581410ef6097c35781ed0441023e040807f0cb6023a057c6990fc20b54102402381560a2c28980230ae60a3c1f7828d032202bc1b083550a2a052430884e9005e0aa4183c4d50e0105260218e610ae617dc1b183d90d72215c3c581490c520c1c1f283e906d505265ff819902921b8c2b582d906ce0b2c18d41498ae6148426a8527096a11641e089ad02a613b2057c28f051a02ac1f780230ae6144c2fb854f17fe18441b180af0a4213542938459078213d40a484ec815f108409a83ed172a18d435c885710c21e2c5d38597015d153e01180ab051e0fbc14685730a260a2c27488030a9e0d8c1ec882f0bee008c2898d97051e15cc145852109aa11647288e050c930b640a784ec8a9f0fbc21081910fc206640ec86e110d621bc5138ba70682103e68882a886830ddc2078c5f19a6070c41984a283b31f8416a86250bee0b6416f85d906360d9c12e86c70cda0ea46f7403396ba28240194023851e112c0ec851301562ffc40187e106c60a340c8819d0bee0a2c011805d04da1764702402397fe13a43f0836301560a340c8819d07de144c02f8e8d084e0f7c1f480230682153c2cd863989620fbc154860109da18863478c1f0615180629b882e8a9f148441743418d3a12f4438847a83b3112c1468191033a02ac289807f0bee0a2c02d80590682206431483630c020aa40ec8d3f097a1454329854f107e0a042db85371a0219dc3f941d983b2103a300c44b051a064425885d186ee208a1a0c28d03220d0438b82d50a2d0d0602d8059015617dc31483630516016c1468191033a144c2ec83410a9f317c32982a9051a06442e884c70a9d174632982a9051a06440ce807f051634fc021854f963621a467e85d08683153c32985b8815717dc14582710c362a9430e860b026a13a40558341051e112c146839703210d062898271051e0a2c1b1828d032206642ec8acb0681176616c82df062e34b41b343418ae6135455a86e281570fb42fb828b061e1c24326828f029a2b84343844906c60b64177836108260d9c35c85831a72217c0fa81f103e602ac08a81130d5600441a0849e8baf0f042f745d594ea13b41dd8a1a8ba7017c09384ee8ba31d1440b881f0616039c27645b98962399c2df81cb08ba130a2dbc0e7061616561e0854909d9164e696869d097a142c1ab830d037a16da2c2c69d064e031c109450b85920b2c193443d8962115a215c5330a621b743378219181610062dc826287e721143c585270ff50f1e1dd84ec876f1c7c50d82d5059a29dc71684331b5a1a146e583f282a309c46ff84b1086612742ce815114362bea085c10b185616721cfc2d50cf10d2603d827106921a0a03dc64900f50db60c98b50869310ac03d433d8e2a09c456e862114ee286c28b4337824e01ca199c043069a041403b430788460fbc1b184d5105d09be35382ae84970edc1998e5f00bd05d609784ee803300641ba845d0679039e27c84fd00bd034638f842d0816357c6fc40618e3e0182032c6a7063501260ba80e700ca20641b185f90bee012427c84fd1a5a017c137871f06221a243538592809301940ba80e710320d8c2fc80490bee034416c824b115e09ae38f812d0a9a065c27784590991092e38f819d033e092c553854d0dd2167c2198d2c8497067438f826b152e38720cfc42d0a92167a09dc6e9154d03462fb817501ce019440c83630bf20b04187821f0276108c02481a90892092c0cf82b7058a1b84180876310d6289c4fc8285060e064474380d103461aba183c71f099d0b0638f828d04e2064418886a70645067e38f881906c617fc300830f043e17dc1258d3d04f206440ce82a5033e10fc26882a90a8e16720cfc75d033d0a962d2830684970c3c10f879d0f16268c37382850a42033c457812d032e0bb40c0406580ca10041b141d19bce2a9a0aac2e50b1504ee2fc81750e3e108c22485f70c5622bc340867f02b209bc219873100be04d43b1406580ca0aa42fc80e702ea0ce45658aa702231c7c1388197152e2e12032c5f900ca087c024842302ea14dc088821f0a6e06a42208b5f032204ec26c85d70096276a09dc7df10d2346a088c0490352110421185d10ba613643ae87fe81cf05d42fb8349073e108c20083630bfe18041b380490352112410f82df01ce07444358111058226742b58a6b0ec618e429e858a81cf087c200836306920d9c0ba84230bee039c457813b0ba22c1209dc15908921a343ae87b910d60db416f82a5053e04ec125876281cf05d402481a9043e10041b183490bee055421f82a90a8e10f438f833709ea13bc27c84fd00be029c13784a309362b94258858d01ce38cc6434337887e0aa42a3843d0e3e0cdc02d819b09fa167427684b1014e2e6219bc36705be0f1a0aac1a9087e0aa42a3843d06ce0b7c1b1833702aa051c1e341558a8e13bc27c8155194911ce25184730935122e1468190866f10fc1548547087a0d8c1b38d7b044a1ea419b8155078e13d40538c5b094611ce25880cf03220a3414243c786ce043c4738a9d093a1ed425887a117a2064219bc54709da13bc0a388e709460cdc1bb83c686db1d74435836c880320640ba436d8baa26721a4c1750bf220641b143078b4e007a0e8c44113f21d742d385d90bae) (q (ReplayFast.packedGroup 6 0x112407781d30a6614c42c3863505ca381430186050281074e22583ef01de07644378ba703a5076659585970dbe18cc2c341d387de0d84367844a838b2eb46f141ad87de0d8422480ef0a5a06b4367880d1016291c3c58baf169506b629681c5084206b42bd880d1016291c3c58b23117e30c4595806f0d561e6c24f82630c061f520e2c6cf17162b3a0d6c52d035a202c36741ad8f162c8c45f8b2b0b0d059632985d6829b2b2c21d4115822a17ba064c19d0191052e34d801308e1051e38b8e170dae09b45f341158776017a007c3d1001d041603d8d3481fb1e2c58a8bf30d550326263801881831b7c59e8574817f0d7c24940ad851e122a055c0db01b20042050c41d0ce1027e1b1836107de112c26a8421163603f204ec0a10ddd020622389ed08ce033c5cb4065824e0acc0ab830b01820f0c0394013851e004a00fc043098e2b5441f8439154e1f0c51e81048033010c4d680ad107e028c1b483a08027007c145828d03220064289801304e2186c552861d0c160d8c0cc85d909d204d40c884490bee01943538367044a0af441a8d390b0621a4622885d02ca07c40fa81f30dc229ac3d0858b0d5617743b087810eba06ec391809f017d01960cc82710bee0c5c18f8323056e0b2c3398c4506ce148426a8583015607ac65d8aa680270064289828d0322007c2fb828b07de004c1b1808108960f64032819303322a9c5ff826709d2200c6cb809d10ae1e2c2cb8b530192148426a814d029e11641ef84ec813b0d8c35d8495056e1a9c18c40658026006404083d906c6007c2fb828b013a21a452382250d760d9c15b8064813b004c00c808107b2112c1b183ef0a26007c2fb828b0b2e02741338aa70192053c18d811505be0d9c1658d2d17fe0f7c274880316a6365c29084d508b2192208ac44b19d21b8c211852109aa149c5ff845901d3048427740c98bee0b643538ce90dc61b8453583670846149c31a851b0d560af441a8d390b062ffc3bc879110ba07e409a87a113b209f204ec44b06420c7c01a823305b21a9c37182d70a421354293814708b213ba040c01306c60064289828d0322007c2fb828b033a02045538267019221a4074831705b20272074c28b0bee004c00c8363051a06440ce801f01022a9c13380c910d2144c074836705be0272074c0190026144c2fb8363056e1aec430885710ba00d4145828d0322067400f8081154e099c0648869046e0fbc1658d2d17fe0f941ef84e919d22d4c14082e70a42166c25e84b109a214541548a630eba27e430085a709e2004408780b50e9d032652382250d760d9c15b82eb062d0276370862b1a5102061468191033a004c1b1801907de144c00f85f702b2020404e82b70d76217442b8a270f1603243098bff1a5a051c1b382df0b061b8c6318a6b0a42187c0c08a03019e344c14440c98032004c28985f706c6027415b86bb10ae1e2c1198035051a06440ce83ef09d218a45a983e507be14841f5859b097a18e204ec01f051a064400c851307de004c1b18081033a17dc1458e29013a2ffc02f84e91d1a0f9455a89af16a60d9c29086e90b36341c25882a8813b0a2c1468191033a007c00c851307de004c1b1808100fa17dc06484b107a204540a5809c81932ad415480c905be271c1b340c98dc633f429084fd024213bc0ab81810616040c41f408182b217dc16c86a702fe0d9c11282bd106a34e42c18869188a217467486e114d6318c3d084230c56146c3558bff0ef21e442dc813503f20aa413e853713b1004e1468191003e0a2c3f0862505aa020400987170a22385c1338aa7160e05ec5bf80c88027184400c801f010203a416c8513051a06443f0819910060b541f785f7089610e4370886d10de2e245d3801306c21084336825d0a2e1b1c0d68e67059e16fc0bb81cb0182055a0d6c40f0895004e146819100860bfc00940818032144c30884e9051a06443f0819910060b5431283ef0892007c2fb828b038a0c6c18b844b0d8e09741338aa7010210841b083550a2a044c435886910da2ac44fc8b890cd604541548af1087e173406c82b50d5e206a08ac0e30045044e4d786df07520d9a040c5f70cda07642e54023896a02b200cc0af003e12bc145801904e21874384814c8033007c257828d032217dc14583ef0046112c04081d30bee0fbc145801f051a06442578023089602041b186b910be2e2421c801904ba09b408983e9011e0d842108c3f0cd9044e6ba8628803317dc1f7828b003e0a340c884af0046112c0408019015635bc55340ab8326275c07182331c62060200cc5f707de0a2c00f828d032212bc011844b0102184c1ef83e91ade0064553819313ae038c6bd818108be0a9c2f4408f80860e92040c363061e1ae44308ba710ba2ac459782a91986111c1b088f706aa03ac28a4023833a1c2c18f814f04ce2a9c3e48e5d0b3e0f94064401f8bee0fb40558023061e0a3c1468191015e0d8c0408555033a1c2c2148361011e298428a844103da1bd416c82ef06ce0af435f885d10ae2cbc3d882a1053e045408981eb04be0d641548b4f08ca2eac3ae8343035a007c0f7801084bf109c1ff85f50c5107b62aa8657080a3a342cf408f84da08cc70b4081851e0d8c146819107de112418783ed0102112c35c8861174e023c1b08cc3055205240d484511081052621086b910c2) (ReplayFast.packedGroup 6 0x4c011805b051e0124289804d06ce042c69a836d0101042e16f844b04e21c541b18b05057a34e45f18c450c56043c2908683094e16f427883e311410206147828b015a004c011805b009a09c472683211af61adc369405b84e20674393871f06462d6c1cb8b511736154c0a8404d8046004c1a480ac804702b4026802f00b60a2c056804d051e051c10f81490046112c18783630a2a0fbc22480ef055213540858ced04e61af45c78a4703061fcc040410b8fce28345978aaf101a0f12011c30f00860674263870b135a008c0858d3f02a613cc2ab842f16b1008e263819d135a008c218414986aa0132011c1530045051e0a3804d051e02b4145802f019213520a3c04d015a00bc0a3804d015a0a2c0644147809a0d54147844b0552016c1b183ef015a03bc28a843f0e96119c6e78273171e1af455581d8819b377411a405b80b6286c14780ad002601340a3844b0d6e0fbc077828b195a39841aa820500be145428981350332033428381530a4e26b41cc84b5019e0aa467d8889156207646f040cd8d6e32b46bf836705be00bc184405b80ba016c33c804c804712d402180cd0045051e38b81471c5a168c2178a1a809b0a3c00980ad009a05240a5844b033a1c5c0a38a1b18b21a642d7834f07c236546bc414b809a0a3c00981cf03521c44026828f039e052c0d441cf8292144c14783ef009a1adc1b080130442073c283850500be32b473b4235840236fc35384e51be1088629384410d9e203c406880b165e1f7c3c5846509b22d4c36f813d068e0d0c1fb8864839f01340098221039e3542110c04d08c60524289828f07de1adc00984e9100632b42d781131afe1b643108da510d20d9c15b8ccb00e5073e231813b14ea286c16986c50776307c5f8413b859a07ac68586530d4e04ea0a4c04d00261bfc35b828f195a2712035c2070cb217c2026c04d00d60bbc14780131ade05240248651072a35d42b1874482930134187828f06c60bc42258d6f06c20fbc22480ad01de027c35c823510c214545d3814880d70134147836307de02b41458367057a01ac11d885f039e1814125819d0e16188c27481f10b061c64110424b851e0fbc1b1804d0476073c3028d6f06ce0894406830f06c2112405680ef0896027c11a85150293057c0a4423b891a0d8a0e7c28f06ce0af40358d6f039e0bc422541cf851e0d9c112880d061e0d8405680ef19860aa411a85150882073a11ac8711081073e21088570f6221743d08b2f06ce089440682bd08920aec5d581cf0afa13340a0406b861e004c0db82750b6216cc34e833f0a2a311c35e404d851e004c0568513009a01ac31581f91005083e258800e83f317bc0fc8da50d3a076c73b8c0483f316cc0de81b302661d120edc4bd0d3a21c423f8e77018e0c9a0e4cb2b0dbe0954370406b809a0a3c1b08235051e0d8c2898b0506ce0fbc00980ad0516076c107866700d62e540fc81bd0392072c60a420f851e0fbc2898363002602b4145820f105e01ac211420f851e0fbc28981db015a004c145806b051e0d8c1f780ad051613a40248b4d10be2e2433581f904ba08ca0edc41d082e0a3c1b18b0506ce02b40ce857300260a2c0f984e900922d344178e0510ba217c290828105ca0b9c5588b8903b6154403785430fba1e6c11d8dd904ba09842ec8233041e13e418586f30bc508ee1c1835d09220eb434585de846b0a3c1b18513160a0d9c056804d033a0fbc009828b00d613a40248b4d105e381442f852105b22e24336825d062e17642c982cb046607e427c862109da092c0ba4233837a072c0f0406b86c62c141b384490b9e07cc68581b503f21b7c25f8b9510d621a416182c50c061f7c28480510ef201aa0dac1bd039606d2035c7dd03f204cc154844709b2136c3ae832f075e16a40358001022d04ce25883d1026507e62908537055212c4099c45d087a130a092cb0506ce067422480ef187a01240f981f502660494434886d148e2e2462b86bc824b2cac36f853d0a760492099cc3d00922c141b386050c06112416c86a70dc212e4435886910da0b1451387df1712127c284866f0eca1de439a823b00d20a246ee820902660e9c1df8097022e037426f848909b907d613682c9040208d20f9c19d035a1a9c0f982c91c5107ce0ce80e703a60eec696806500bd074e6e88d33154e0c2c2a684ec835b0f0428e8d330b6d049661e86050c0601bc355879b093e098416288290cdd0136009828f06c6144c22580ad035a0aa4145804d03a6149c092852107de0d842108b0506ce07bc2748b4d175221820f7cd0b03d6194c3538aa70326038c0f6c12d030107ae6858b630bde0f041e183bb0d4e2a9c69682da824b149c31588030dba17bc2f883c1077607ac2c08367024a1a9c6b641d387de0d84225842106c6112409b41858c6a18f209ecb2b0b2e18f436f4137826e15e4543880d101618d43198a470f1630c435c8597114904de61a8ace809b0f6422583630306074c02682c5159e061409b813d10ba217c42b8b2f0f422e243c587b10f8a09f45fc836703da12fc371862b10060b6418d85ef1a5a0e9c26e83ba83db06dc1f7878b16560aa41b084210a4e14c422c806f0f36098c0f6866d0c56200c2d985ef174236920f6c78b165614c430f87850a36149c0db851903761d6422780b908d9074e225836307de))))) (q (q (q (ReplayFast.packedGroup 6 0x1f843358135047a085439a407b859a1a64277807b0db1047e00986a5109e2e9c42289a30f16211c53d811e838b0a3c0e2801317461a944238845109e29ec3c589a3174e073c293811f9bae047c01e428f9032244c009869900a6252435289c9108e283453d8b61036e0ac42da41c58c221a640e2420d9032244c1068a7b108e2cd2106c61101c639544df8948840308bc28084ab01490626210842a830f0a842c587bb0581033616680cc80c711642ac8062827b165c09e87750511058603888ad05be058208fc54500262d4c48a86e519062d840c4821b030d045622c8e3b10ea050c04880e5078613d2066c0cd023e0804347842500c6156430c8df3041a20ec08a406380c613bc13ec12d154d09d624388450f162bcc4ce82df0a4209f2106c2010d1e0b3402c8127066e09d41e0828e823f0334100868f0d82185c394811f066e0f045534201859a0bec477820d0615033628385050c2e017c10080cc85f70b3436c88ef066e0f042f686a71ac108be40c8dd703da08bc6ea42d792e224ac117c2df015907b65e7892681930a54064416d85be1104423884514f6113415a89a300e205b41a081ed0cbe06dc11b822e85a725644d7892285a325145a28d1b0e1e21aa167c3d500e10b0635b80b50e7e09e410d82c685771104189411f859a0bb436b82af023e185a159c0d91a010aae08e84a508a22e9441342a7941a0a24587878e82731104233857308920aa426a8cc3120e04e2150c6ef01b90a6606e815b8a52056c2bb40dd8eca1aac06e82408173149405c428f8c3215a2146c35b15b50a2e2938441108a13ec39740938d960ce4049427584ea13bc283805e8513110450687df08ce0a646454281819e134a13ec847108a1e2c4d188ad0106033c07784d284eb14141e3427394b2221a12fc6990e4a0b4428387e084b311046e74257825a15342774255929a320c48b424b8c622bfc23b861f0dde1f4406c832d092108c622c85470935089e2308226845f1cfc37b422d88b2266a000c5cf067e0d0c5fb85a9036e00040d5871c844f08c433742238a82036c3b741158c2e0452106c1270565034e069863a83db0d040458e9e839f1a6438341bf983e378a0d8c7e10d9205d609382ae828f0c2c0ba406b80d619440a389c316c631aa0c9c8711741060e50c815082ff0cac26c4073824e01cc241847b018e0bd20b5c5870282090c10c41538d5221145578a67128625841af853515b5029634d8453014a11fa0a8cd1b0dbe149c4ab407380e6273c27740a58d36114c34f80a508f5052e291852712c1052651c8cfd12ad051e1ca86510e8902fe29f80be8217067425e822c820f05ac5ba40e38d3616bc73b835717d2286c4cf40b98a521aaa056ca3908a615fa040c7fd19d2256203dc1270fc1018e1e084ec809b064405688b28047087c1b785c31512095c315844b009206c40268363004621ac4ce86df0dc207041b3852705b219e416681270555008e1b785c3035e1064011819080b711041eb404d86de170c0d7841903221ae442e80238f4226fa009c023002602b41a48023010218fc040862b00c60a3c026807b09aa016c1878513004609c400980ad09d201245a886df10d2291c40e85df074e02e438a8363160a1aec1b382b701c502e60c982710d1239344e983e302fe05dc2784081851e018c026807b00b60c3c289802300260204024844b05521acc1b188fb0352083439040818046004c4c740638046004c05683490102004c03d805b061e0a3c1b0868b009a135428982a900461124056862b0dbe21ac4348ab1148e123c61680d90c7e13a403185a7134a2684567877681030a3c01180131a6a1c541b1807b04e21a0c534808106c21a2c02684d50896016c18785130552112414585ef09d2169c2d281bf156208cc2478ceb061602ac2768073046e100c2fd40818d160a3c03d844b00b60c3c289804d0552008c1388013015a03bc04085af0b62088c19f81c11c9a017c38a850306c614543a58b568103004c03d805b061e1a2c147804d09aa112c28982a9004609c405680ef195a1a743a58515169e22241398b8d018101ee02d830f009a0a3c1548023002602b4145819d15be1c9c19182b7076e0d8c03d80e709ee08bc113851501722d5c597885d0d7e01242f98da50b6501ee01180130e3e34d41478023051602b4393819d00b60c3c19183b706c601ec6968367044a21a46d682d90e3e004c56f85130c5609643738aa70a4205dc639862109dd01ee38f84f91af6067c353405b851e02b4009802300b6018e1b1871504e232b469a85af067a0c4403d80631b35016e02680230cc20a3c00980ad01de016c289808106ce042c0a3844b055214dc2238449020e2ac41dc8869148e1f7c2b3839c828f008c14780130581042e147808106ce02b40098023009a016c28982a9088e09c4077828b0eba041c19183970d4d041e43582a90a6e112c2cb849681030a3c02682a9015a004c011805b0a2614dc179405b84e2016a026c02304e2004c056804d00b71c2408382fa809b01340118013015a0a2c02d808081c70bb44eb405b84e2016c4dc860d114220c2040c513009a008c1478013015a0a2c024805b0896020436883630216051c3158b510c96365c07182ed0ab207b20a3c0230102399c27586a7087611bc22f410b83260532040c28b015a) (ReplayFast.packedGroup 6 0x6629382211c3229cc1b040018026000411c852109961b6c08c85ab1a4a130434c86ff061e0c9462f8aa702e600640a78035063a07740eb85b50b860cfc1ad86a5108e21145068aaf08ca2b6c4a240198d320f9a000c0130002206403b86a5108a2abc4268b89108e1ecc4a98057052a019c02d897f0d3225dc4c288a300660dec7308043005e19e41cf852f107e2b544b085ab067604d40cc86d9061600642fb801f00fe01e44988c9d05f2209415a824b062e09743368413083e1f0c04b82a280f30cdc204807a8067004c000881900ee1a944228aaf108e28344a9806700ae016c4bf869912ee26144a185c9039e25842d5833b1cae00cc73b85b10a5e06dc70386d88067172400986a5109e2e9c07786990bee189c019823f0a5e18c407685870a422a0a03bc057052a019c34c8001103225dc4c2850108a60d544a185c90842038c2fb87e1100a0b540cc80c704ba204c241823306a201e2033c05701de000402d897f002620644c2806712ee228c4a9844108fa1a9405a8847108a213c506844d056a1f944d18aaf174e1bbc075815f0531019e000881912ee26141aa894316ba213c5d386b7012a052c367405780ee2064000891d166a211c53d8a0d0d32019c4a98e87036e24744a980bb000a0a5c310808b0b6a328419f805680cf01dc02d835508a6140434c80011032038c3f0806705ea01cc09540778002247440c800112ee261402d8b35108e283470c895306aa250c21085c9108a2abc5dd8961109e2e9c4268acd14f6004c34c80670b5e16c419f81b7072209ec07b869480cf00041aa8943103225dc4c285f70c4e1f8464c803305aa18ac2de8d291cce11bc0338d6280b701dc308800100261a6443d89530d4a211c53d805b0102398404d816c810304ec43d847880b71a944238a0d00b501de000891d166a211c5068a7b023e21ec4a9404f8aba3252006c5a705450006000804f01de1a6440c8013001a25c43528847108a213c3c589a3174e164403b825f030625c42cb80ef0d3235fc3f08a2b026a161c2bb85210ffa116403d40778b2e24ac70582df157a020a006c08100260034000804f103205240848e610a5e054450c8dd70a4214b41698459096a13bc27685eb11be1b5403b808e82a3000402781091cc214bc02182950102004c34c82cd04be35fc3f086a50332049c42385fd02ae29ec058827b036e07a40f283050b8a1ef2084c08100260034000804f0d32206435288450f1605446eb852101da14bc3138e7681db0a5431084ef09da17ac6d28e93033206fc22d80ed02110546000869904be05440c1c52f0d8e39da0a8c00d007a0b3400986a5108a1e2c4238a0d0a8a05240408001009e1a646bf85f70fc2054409a8199024e24ec46181570b9200cc40280b1139618d410b873502eb0d1c23641498102004c000804f0d3220644b781491cc214bc0f188450f1607b46bf815184be33a416c81b0829320640408ad112de223c00980010d3224e40a885c9108e21344228a7b17121e2c60381ed19d208546bf8e770a5d0206000800d009e2064040409b856e286c13b8353013504ee308813a81030524730808082db14bc53a4149819a11e2006c355000221ec40c804f001a004c50c8200801b140422986991afe15bc3f084ab00e5000640c8175000225c44a6800d12f21104293889700261a94579884709f60ad422682a6801b2064000897102ea25342e7828b166d00060008175009e004c00685270292010c01786a505a221142af878b16a62562006c013000205d402780ef0d322064447896f15a225240c18441090e00bc0a88939108e21140b685c9141a29ec22682b50f16268c5338259165605a40c340018c22013c14a81750d32004c00081a51cc2010c5d685af073e19e40ea834d033228f437585fd05762a9c3528ddd108a003410541a58002149c009861102ea1a6435288450f161b7c31585bb0bdd0006009861102ea013c34c8819129200047308043175a16bc0ea833f069a1bac5498956800320640ba8949002624e40a885c9108e21146958a670f16268c59581690d56187c2a8877508f21d9c5068a7b08820a7414484650a6e00020bac69906aa21c43484151860624e20a4c38f17622122056c29318f90206297823c809f20640408917052202b43528845155e393c0a4881912e20a4435288450f1625e42cb884f174e268c423881d14f628344a688971c3234f4743859108b209d410d80bb1c321adc5998b0f145611b434584430b16187c2a887bb10421ad43ee82c7034a335c02786090bc905260568081122e0a44352884714f628344a6811f8176047c74340ad810220644b889170d322cd4422878b05ae02b416682d90292140436c81750fc1052648b8b35108a2abc5dd8cd11399047e0db82b117ed020640c8013038a05440a486a5108e21145068a7b103a1e2c106811f0a4e14b4299853112b2243c4a2808105ca18b405d8d3d1d0e162c2a8821b0f021f740dd846d0b4e06941e685e6841b004c3528847141a244c4ab8b1d129105260a88819038a004c1aa82f50d4a21143c5822f06aa1a6440c80e310e2189c3f0862519321d1c03983a30291054640c81c5002608343528847108a1f7c3c5887b0c221a6473b8151019a14bc23c823d873e29d20a8c6110a4e054415d862b0bde0e9c26c42158bee)) (q (ReplayFast.packedGroup 6 0x2f8c1b3804f055207b421180491676365a021c01f0086087c09e844b0352024c02486b910ba21845978a27174e015407482a911f609fc3e38d1080ab09c409e836707b6264c05d81b703221fb404f4043803e087c229835508ea1a7409e8271194a07b4281804309aa0bcc039836680871a7423a8ca50a06114c060401f803e25dc02a804281031644396873118a6162a02cc7630d71015644781190cc201544a4805b0d49015644781190cc20d5449c86a5108e2114112878b13462abc49385910e5a013c4ab8081088e298c1598825056a1faa027c4751a5a1a746528271159607a419c83c90d4e2a9c41c8055031e1c6c3398b848087007c4bb804302321a944238225124e25245238acf108a268c3c5888f012625bc07489a512ae181c2c880388087007c4bb845306aa11d434e888f023209c465281ed026a140c4b786a5108e211452382250f16268c4d289270e5a049c03984ef0a42075a00fc661009e0544089801f00b204ac3528043051501660278113003e149c35288450f16268c5578a390dbe18ac16c84750d3a09c465281731a5a015404c829502cd015634e8475194a016473381e908de220200fc04f01a61a944228aaf13461e2c423812b02260544049814b003e038c2c880e9020a06c402a882501fa03d615a866481d30ce42ac8122803f21143c5812b062a03a400f810481d3116413a40d3809e044c35288450f16114c1aa84750d3a09c465281ed0a0603040828abd00e6038a060cacb067215640748aa6812b213c5d38a71108a1e2c29383f30dbe279427d8a2b01ea0d14069404f8cc2013c3528847108a213c52389a3155e2e9c04a895303ce2ed435e86b9116e0b0c4bf89310bee17fc19c820b00ce0302105c8a30b56258419d81eb856a209439d40c184d2048a04ac6a5109e2e9c422878b04e20254049820b007a151459280f10bee0ce40608521024605544ac4123959611643538aa7025a13d4277833107ba03b2049c2710c7e182c41881ed03d6024c2d983930b79013e138869d08ea0d5465288710d4a211c4228a471346013c0f38225126234b435c85f70d622eb46b9871b02460b643e08ac4809f1a941aa84750d3a025428181ed0416049c19b807309de029c027420b8d4a1514423822502aa24a20f6c63f03d908263308209005a21a2104c5270dbe030431586771019081e09582251241081627a83c104dd080649080e301e2248a0aac847108a291c3c58acf134a26840aa849883db182c22241e98d3a182c3488bad0619042e138813d044a0b7c3d48283050a26ec0e180cf0322011425e810b1c2e1b0c6a441e588a613dc12b8595184e2a9c35388a6813f027c02241e38c6610020f0c1cd0caa0bac103825a83bb1cc45fe858a83af1b8c36f82d90c561cc4733846f093204bc1e58d6c82ab165c1fe86df0dc214c40aa409f838601c2000c001013d0756000823a839f000434b400b8002002a09fc001027d071600084e6837f000412341b1800236d20d2c0011b790666000856c830f000473841838002389a0c0c0011c5505e60008d8882e700046e04055800201520b6c00115f50596000862882a3000444f414b800225f20a4c00107b104f600083628277000448d412b8002254208fc001130504660008974822700044c5410980022502082c00112bd03b6000851e81c7000449740cd9386202415640958a4e0252063c647108609c4343833904990316301816e815f115c0d983d1154e127407282091af9029629b84e28137059406240998002257c48d856d0e1a212a025c0010ada012c1414095909e2e9c422878b108e291c35c85f70181023e557878b088e14dc68d8a630c8a2794069408b81ca0602041c3fb01a500ce0cd803281032abc3c5844719fa346c3228ceb048a034a03dc4d516de0aa203cc7371a9101de16280bd184500e63528845155e1e2c322803880cf1a942a2805b805a211a02bc54708b21272029c547045900ce1658032809b04b41358c9f01cd010e29386a5108a1e2c36f863713ca211c3ef844108fa322c26c84fb056a02641d587ea800300041da80010c362b7434c871504e2010c54c888c803f14b426286a506b62e1a000c0010d32007c10f84c1015e37d4102401f803e0004029804d0846206400082a903520fbc183844a809b000402981a90d32007c15483ef0d6e3164308844b09aa16bc5d6804d15e22da4067819106660d8425d82210199014e00f800110f60d54211805310320aa429b836107de112c2958d5a80a7007c000887b08460d541b0801310e2200c024869907de206428080e30896044c3f0842110d621b40398a2717120d9c05280710cda0bd40e1825d052a031c2d681e0809b007c00081a909aa112c15483ef0fe62ac44358abd06ce04f406640358a6e121200fc01f0e2a09c430d8add076a010c082803480871c5430d83110d32231a01ac01f076a1a6430d8bad08ba2b7438a8271062234d45268b511cee231c1cf8ae513be134a019c6a70639008e3f387ef13461cf40388e87038606dc022401f9032046400f801300a600040d48699043e200c0198e3b13d6070c01183010b6a16c43138178806700040d4821f08960fbc1b08221039d007e43d8001043e112c1f786990c2239dc0d98e55175a06dc22e801f0a5e15642ea401f83520884026841906c1) (ReplayFast.packedGroup 6 0x1904006403392422efc4844023908e089449389291246007e2918570801b003401180330576011410f896112a6007c002891d14a6250c06b8ccf163e1fbc2488771070a02b2022c03300460034330801f004e06440d48b5f0551009e15d80430d4a151429b8847108a1f7c3c58aaf14c6023c32289e51a022f2c0bf80f50d55007e0138061003d00ee0408058804f00cc011800d0cc2011401d8049004d00ee01d813c80930aec3528043108e211429b808f148e268c12986b9006d011600f809f0e3e00340118033057603242678323056e0b64024811312c2254c498897f128608943d48283038601140db82770f3a1e8c3d88759142e38240f880d080930c8c16c809f009604f4154804908d5012e06482bb0cc21a94423820700ce012a021c2bb0552243c5be8944804f009c089403b86ce064450881a88067007c0198111003e008c019803b02b21c7c1aa84750d3a329409a804300da087a021c0230d4a211c42289a3006e010c01186a5108a268c01b878b108e291c2a2801f013e1c7c006805b0c5634d42fb89a71b8e1cc402c405b9a362674491403b8e3e0d5423a869d097a21c42678daf194900de0898173034900ce1aa8023003e003401b8b510e3e11d434e887104e2329469a86870a1a066c2fb842d154e135c01981cd0cfa04c40228171036e120c058803b00b501b61b3810b0551016e27f800a8077211c53d8b02806f2d442de8037081a135a01bc4bd033a1c7c6378a61006e10b403a822a806f1a742d8864f0cf9008e006801f0076053403680230352064409e8a1102220d9a011c01f001a00ec0a6806d0046044c4a9891d142204444984023829a04440a680370cc200ec02d812b0882038c036813b0176008c233405b981e1a9443e805b124101b601b807d1596013610781330d1e307a01dcacb08761294228871f032e154c2ce849d180a193c0bd822a806f065c38f84350aa612b42d04027926224745088952801b007c0268027043e04f400f8367057a02640ac807306c200dc27b84fd03522a9401d82a914de10fc05a80bd027a0d9c15e8449013e012421186bf10ba215c59789f90eba1ec45d5800c8077039c09e82250f5200ec2c7858d179100de00f80990a9a009c10f8037032201b405f8027043e00dc0c8801f013201b42a6809f010901b62a6813d06ce08943d482bd08b200ec25281a9017609e43ce871f013e065c3d8859f17f210cc16f810f08e6029c278403b902a015a01bc027003e0264039821f006e01b40ca80a30a9a04f41b382250f521c7c254843300e2070c2df867509de13b409081771b4a00ec02f4073827a0d9c15e805306aa0aa40d48a0f00e502fe38f8197099102660138367004e2d4409e82250f52087c528807080e702fc0c84027803e0134013406d88a61882027c4ef09da049c66a404d809e01b403982ed009901ce38f8b5100e6066c060406d8e3e01b40ce809900e6034c27c85c101cd034e096854d095213c433d874480e71c7c5a8807301832a9433f868108660cd2039c71f09fa0b2c0cf81d080c31c7c0308d2d099d013e23a845309ee013c69682570d4e2d44259406d80da2b2c22c854700a60ce4553812d04ae13d427e80e71b4a363a036c4591741009e0138113181e24c2013c027003d00de22c84b1006d009e04f802700da038c039812b0182034c09d80230305034e0368027013e038c039812b018206c402540d1969e2d5c1a382a480970424071809f029604140a8871f099e05cc15b8cdb01a21ea43f9804b115a33ac0e180db008a06dc13b879d0f621d642d285a705b9034653d87b3104a0ad413b829f0dfa08443c340c18e3e10d422a8249154e065c2a6859f09fa039c5528bc8817f10d438f8e0d03fa153427e80e716a21c12039c1050e3e1a7423a84f700e604ec652819b1c42067c3d68795010a14842a6884b16a2171c553408589ee1c7c23a869d194a066c0cf8355194a0ce4553812109e202143a28c69143901ce27b845306aa1a7438f819d18e61a840708055033e15342d88379035e04c2036ca2d00e6009c04f8a0d148e08941038273159e24a46c5892313422694352849900722114034806d0f160772039ca2d09ee114c0138a7b044a27f403986a4814713dc229871f18e61a842a688ae80e721143c5892317e62abc4d18355123e027c49484750d3a1c7c1388ca500e604d40cd89091b621fa414380bf038607746208763080d009e04f80530a8e116405180e3004e1e744d188ad00e2033c0e184a30b7e01840228375014e2d440e081bd0b32039c27840278e3e009c0958acb08b2151c1388339154e083c0cb813b1a7a0adc18e8b7302ee0dd421b40b38d4a21143c589a30e5a16443aa40a3814628b201bcd27006e015a051c5730e3e009c2438a7b044a1a94422878b13461cb42c8875505b2037c38f806104e23294191819b16220bda013c5470d3a13dc63984a518c2115c02b859d0146066c013409f8e3e02ca04cc71f1c1a06740fe85490a9a039c2b08aa68127089443487a905be2c140b482430ea901ce34e86a1175a015634e837c809f13dc229842d0a92357c2768aa507660342021c2251261007e00f804f0352010c225821f089204f413880550c16082202ac4410a4e04f421180491b2e297c2ed8c78809f007c021821f06aa112c293813d04e2))) (q (q (ReplayFast.packedGroup 6 0x35bc2b180310a4a187c50187d106ca15f407980f7050e09ec0d181c6806304ac1aa81090b9200cc658841b00622a0a019c243198900c609583550212054401883ed030235d40a5862f0432156a018c61f0d561f2c24f834b043203cc6284023803e0c3c00680130012047c08c815101de017c0848b5d038a1724423884d108a213c5068b8913462e9c011812b05c209640af857d02b605aa011c451095600c200fc013001a002408f8119027e007c0bc86a5108a213c3c588bf174e2f54595861f0fa2008c016c6cf0211008e082837b06aa04ac0e7832d15b1007e004813f001a004c08f8119090e007c09d800b109a21145c48acd0f16268c5ea8b2b0b2e187c2c587d10f2e008c08481c50b920d94053862b0b7e070c143828301e6062454040238012002c42289a30f1604fc0098094803f121c004813f001a047c08c80ef005e04245ae81c50b9221344228acd0f162f54595859701790036006830f0046004c02d86a50a8a00b400f805912262efc0c98948805b00340098023061e00b44898bbf17462522016c0090026008c006805b0d4a211c1128a47141a151418786bd056e2e8c01982ef193600b40348b4d1c32252c32880cc80b7004c187800906aa1a944238845109e283452387df044a268c5578ba70d7201842c4805b12262efc4a4406186aa2a241b7865d0b86158c0e185f701fe0a0414340598d4a211c5238c31061e2b3c4278ba7108a2abc11287df0d722d342fb860300c212643b980708047003418780ef0046004c02c85450d4a211c4228a0d148e1f7c1128aaf159e007c0358c3112ae24e422385c915ee031402884990fba1dcc0518193129233b458b828916aa0a941a18535075d007e0048847148e2b3c4278ba712e224f43fe895b1bfa1ae420d801f0ed50166009802301de003418785450d4a211c5068a470fbe08945678059186201a449c85c9174603144a4849919da1104695877316aa0a9435c83a7011225ba034c00900261a944238a4718620c3c567884f174e21144d182250a8a1ae45a68603093e020c11b80690ac605042be8421118605f448f408382be1aac05c85770df6057202cc009061e004c3528847148e2b3c4278ba7108a268c2a280ef12e224f40338dfd0d72253435e815b0956114402c8237010d01ae18786a5108e291c567884f174e211455782251bfa1ae42fb8b4d00c2148c67d89ef0df501864ac806b1245008e006830f0db600241bd801306aa017c2d586a50a8a211c422884f141a291c3ef822500462abc5d38acf1862016c4ab8949189e2b64232805106522cb202fc41915120dbc25a8afd0cb6158c4c6405b959e37f435c8b4d02be180c02d87d31105016e02884990fba1dcc02d80711289008e011894c801b004c02f80090d4a213c538884513461e2c4238a7b148e04fc0068da100c225c4489895718622cac39689e7016e034a030c0090d4a213c5388da1108a268c3c58847148e04fc05f80090d4a213c5388da1108a2abc4d1878b122e1ff44ad8cb70e5a055442580830dbd0036077805f00121a94423884513461e2c4268b8914f6291c09f800d13fa01844b8893912ae30c4595872d0b92279c307806f0d561e6c24f82630c060282030c0090d4a211c53d813f13fa21144d1878b148e02fc02f80090d4a04fc0778060801b017c00486a5108a1e2c4238a7b148e04fc1aa800d007a27f406d897112ae023406ecb2b01f9036e02f80090d4a211c53d89fd027e0d54006803d108a268c3c58a47141a0184078808d17aa13ec58780dc817f2cac39680da80bf004c02f40bd8b16187c3a087d1007e0d9202fc009027e02f43528847109a21145238a7b17121e2c4d189fd00be2cac396809501b624e42e480be81b730c456780da817f2cac05f40db97aa034a04ac35513d62a2471d81c30c56117414386df019e1bc202fc84714f627f44278ba7044a291c004897112560554567809512f2116403986b900be1daa05ec009027e02f435240d1844a0b7c55040bd805e211c4268845148e29ec5c4878b134627f405e8c3101a2172449c8bd5159e165c2c880d38d56313c24f40d193fa031e3968591017f1a4c05f40c194ce03141d840bf98620234627804b830a012a05ec84714f627f41128a47001225c4495815512f202540d986b90ab217dc0f740b189621144285809e814f0864131866e814714e406d885a813f1294228819d052a38a42c24099859208d46148146811b30c46278acf093d021612b8595154d020628d861f0efe1d0c0c684e080fb0a540ce81f30c2a2ffc07382cb00c901d62a082e30dc501ce16186bb043a1fda02fc3cb1a5a1ae42fb83d303ea15d402f8521024e0812038ca7919f62214561402d805a2532036c459078d0186422878b00121ff43fd405b8d4a211c3ef8a0d088211f42328b5503f60eba02cc4150a4a02e42c380f9093d012e24f8735039219ba024c2c30375011635c88570f8a136a004c0130011008e50682730059003642382250402249a004c00d0e12011400480c7055204f418784d50c8e0ae42de836706b608943f98ada801300240068709018d0026022800d00120c3c02482bb00460414095814b0232148c32385bd06b626cc6bb87f30c860dec0464023808a0034004830f0572008c3524049801a0d540464045808a0034421814c808b) (ReplayFast.packedGroup 6 0x4245ae884502262c8c4d1800b0f161cb4595806f0f1a1aac3ed8aaf108e2074012813b006e06640d280d703ca070c0e38c4106ba052c0d58e5a800b000c0058009023e044c0a88015021217243518847109a21145068a7b159a1e2c4d1872d16562e8c095800514ce096469582e10d56162c24f8741001a04ec0df821b1905003609580150212121c0a880ef0962013421e8823007e00ac0d9835b071a025c0a583430b4e0a82002c003001600540848ba30256002408f81130b921a8c422878b1656268c396884d159a2e244238a7b090e15cc3aa82d902e6007c09d81bf190606dc15b80230c56232c2a18a7d07e20fe473983888007004c00680030012002c0078985123a228c4b086a5108e21144278a0d148e29ec11289a3155e29c46188931000a2d244a180d70b9202dc1208027003a035406281530761009e4b085ab12a62eac0838d0f008e02b200ec9850b9207946cf816e801f00340018009001e00741aa86a5108a2abc01380310b92242c0528934804f256c0528916803b003c02182bb0a8a1a9429b8847108a009c523878b155e298c04689e50c8a1aaa007c00b005a0074014803303ca003a019c6a5108e291c01985c9007500ce35288450f162cac4d1872d108e291c618884d17121514349803b0066180c20e866903c62012019c49f006500ee5a6893a80531a944238a471862211455789a30f1621345c48a7b181e151448f8909124636c465b81690fd2172459180b7050e01bc35581c30f36127c620826308c10076005802d0ae60dec1aa85450d4a211c422884f148e1e2c5388c31005200f40468c4f159e1df400e8cf51d0603744874029981e24846d88d8b005100b60058009112e256c48b86a5181e211c422892b148e29ec40e878b13462abc06b872d0fd2164405b8073050e070c62086df0a7e187c03786ab14061e4c24f81c703ee219c0d5894d0bc207944bc400d8006002c0648009001a2614451894312c217245ae860f108e21344228a470fbe08945c489a3155e30c4498802d088e03140a98a57093e014424c87dd0ee6028c35582430482280406c8dd9022e306426f402d941a03244a189611146009403e85ab007a25fc5d582e903d50036001800d005a15143528057006100e634e81b500aa301430a8e76805b003400580c9004a303c2a286a5108e21344228a4717121e2c4d1802d007a30c40468acf189e00cc2e480dd126900ce3968b2b009500b648f85c9018d0096064887109ee205c02a400d8012225c4ad86a5108e2114523878b13460034016808e801b002435288450f16268c607892b0b22211c5238a0d12b6225c00580c900fa25e44d2800d129a36347088038801b12f434e887109ee015423d81db039606f40ff835702c9000e009800b004a000c0068033123a2efc4a984a508a200144a185c90d46211c1128931023a02bc5c9897e8067002c00a80310b92242c5df8ba3126500c6351860f108e21145238a7b0f16268c61889fd00750056234836f197900360058003001a014c352884f14e221144d1884714f6291c2a2854708b200942b982251862003c48e894312a624c405d8d3d1d0e1724349808d189e0adc3be84b7031a1e1407d81bb019e06840d184a305060dd416c812f055d003e3528847148e30c44278a71108a1e2c53d8545001615cc00785c9121624cc02080b7011a313c3be801d19ea0402007c6a5108e21144d1878b109a2e2452380c680070024005819d002a00c4012800f1146250c2e486a3018a183c4238a470fbe0894618893100a214243ee87790066254c2208aeb169a28c40fd8b5507ea000a019c11d0d4e02c2007c00b001e00ca01dcb2b0e5a030200ac4b1002900ce258802f0ba210f402c80330d4e00f401d85c900b6215c3c5804d1a5200ac315845d0dd628dc36f404d89621744017804c80b700bc35e8b4d056e24ec61481e10265015e4238845148e1e2c4d1808d0d722cac396866318a61aaa01dc4410d46299c4238845141a291c3c589a3079e023401d40338066247c03b85c900ad016658282f30c5614842dc40578d4603145338811108a0af4161878b134621f424f803b96561cb435540339106248449982bf0605003e00584b1023a11442c2800f04ca0a540e68d4c8063002c25884590462015c1ba83770dd6003c015c29504ce08ca012c009130a00940158917177e2e8c4a6402d959e00ea015c0090056261200ac38115120dbc1c5839b002a309c74e8353030e05b4208402b801612c40048025052a17440158067129900ae258819d08a21614068800f0aca24aa012c009112e121c005857300a611642a38093127a24ac00f8917001a253412a86a5016602ec03b82c3108e2134422884f05ca0b9c5068a7b159a1e2c5388e8702ea142424f877f0d5633d453e80fb019e128c1ad8025112e15cc284877f19ea04041c3846c804b06dc523802b0711008e2de846f1a52399c16d8d62803f1164258823100ae0dd41bb86eb004a003a006c547001213dc34e82ab18c1002e004800d0232047c009801f061e002c08286a50a46111c4238845109e1f945068aaf174e03ac09583550059002e00f830f00260034004811f0232008c09d800b108e2134422884f141a2e2456689a3174e38640958355021207141878a0d1c3204ac1aa81090b9200cc0ad8a7b090e)) (q (ReplayFast.packedGroup 5 0x11740998ba1032206a42208077017633b454a87e70fde180c3ac873d004209ea00ac62b1cce16f42378d2906ee358c1e886a7032e04a4045400f8006087c1b3813d044a1ea42878b04801b000c00b82a9000a002410f800d1006005414e8423027a17e41f7801d035210fc03b800f06c22c044178541003e0b94702401f887e112409e86ab0eea023408d885d10c627e43ae85a701560272007c13d035201dc154857306f603240c880bb01ae3394161882f0a8214fc007886b0eda289c1208080801f112409e8b2b03ba003c40d85cc803b000c1aa869d08a613dc00e852109da013c638840b077a345c0a3401d8012108c00cc13d105e0fba00bc0050006002410f800d100600542a38459002e01fc3d28e510f4e04bc27a401788b23a7c1ba8437025a080c09740158006087c09e8b0506cd0036002800d03ca005c6968015035a026c35386e8802b005c696861517fe039c0cd812702ae019400a400d800600341548009043e0fbc09e8367044a1ea4434807518c6279c037851b0f1a1de417988ad059e0584244875d0f69003600285730006087c09e8487001a024c1b3401789f2184c1dd81ad03a500560658251010900362a3800d00ba147430a83c307821a9c04c400f80de1aac3cd808d04c2217c5c48226801b11642a380e700da174a005c451094a142c0ce82950b0a027c13681c10aca0b6435383d10dc20c0443581c3144e077c03c8103094207fc1b880c2800b000c225813d000a06a4004821f07de112400582a909aa01ec184807711120b9417381d9026e2e3c16187128017000c225813d000a06a40048149043e0fbc03b800b160a0d9c00681910176308c15b800f06c20a5c110845919420ddc35382ad055e093c13e400f827a002410f81a908960fbc544836f1c7627ac66981cd001e17e432f8ded1b2e01fc72884d3002e02a427a400f8322050c00c855d02290036001813d0012087c582836707de03bc01783610842088400685f90d722e5470288610a6614c41728ba70901003614a81e100c615640f785f7029e0b64702400b8352112c00483ef0c56200c544846f1a5216f4733836108ba358c11080e50aba166426984ef09ea04341dd80ec800b0d540c9400380060bc400540038026000c0898009023e05440058005020a003409586a5193a088c423884514f61f7c3c589a3155e2c5459586ab00de1f6c3c682cf01c6003c0a58015019201f408485c905c223ca00ac1bf0332069c0e3400f904a169c37781c71cd9003600181050016002408f811306aa21c40848b5d108a1e2c557800d014a33f4683813b02e600e40a5400d8012000c08f810506aa) (q (ReplayFast.packedGroup 4 0x10843678bab0afa1194294814103160d0c0dc86f880170014328830f000604f4225800907de002c0d4800d02fa148433b87f3101a1b3c1b08a890b7a0a34154400d800a0c3c001800b03521104328813d089600241f7844906ce075411282bd1956264c14d885d0f521fcc4068373034e02d459780eb05522a241b0815f02b611941a182a080170014328869d00160bbc429830d0d21002e001844b00120fbc1aa8361000a0c3c09e8367044a20346618ba305510016007800d000a0024001821f07de04f400582a9088e14dc0088361002a346c43588691562291c00d8191003206a400b8b4d0845006614a84471a3621ac3ae8ab1165e14dc09e8b95182e2d5c2fb87c706fe049200ac2a90a6e111c14e800907de04f431588030c6a18cc00a81f90bee005c0d4804508d62a540b186ad0309005e4388038802b0aa429b84470322035c00d89f5006a1fe417386cd00de0a1c3c683d480230d5406481a916be0642005c003001e00340028009043e0fbc09e8015002e17e421180190a7614f400581a90d72297c702885d0b4a169c17287a100221aac05a873f0f060124611400b8006087c0048005001a003c1f780170846006429080150d3a1294228811d00160aac285849d0d4e084c04882291ced006600480030031005e09e81e1036a) (ReplayFast.packedGroup 2 0x4c00282f1000a0c3c004800307de112409e844b001617e421186b910ba215c4308b2f0f421f145d38001035211045998b65161e0644006836100be13540a281390a960eac161800703722a7a006cb0f08822ccc03b84210d9e2eac006857d0a520bf413b40018006002409e800b0bf20d545d18000801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2300350 : (runProg 6 (evenMask 217) (s2300350,get4 s2300350 0) p2300350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h27 h44 h46 h58 h59 h61 h64 h84 h89 h96 h114 h115 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2300350 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,(R u71 Z1991 71),Z2762⟩,⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1328 27),Z2167,(R Z2907 u116 116)⟩,⟨⟨(R Z553 u44 44),Z4011,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1620 96),Z2361,Z3295⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,Z1803,Z2464,Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,Z2028,Z2793⟩,⟨⟨(R Z391 u25 25),Z3936,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R Z1451 u25 25) u61 61),(R Z2221 u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z610,Z4079,Z610,Z610⟩,(R u96 Z1639 96),Z2382,Z3311⟩,⟨Z792,(R Z1849 u116 116),Z2486,Z3566⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3841,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1127 7),(R u57 Z2070 57),Z2834⟩,⟨⟨Z448,Z3963,Z448,Z448⟩,Z1491,Z2264,Z3195⟩,⟨⟨(R u6 Z650 6),Z4111,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1694,Z2401,Z3351⟩,⟨(R u114 (R u84 Z884 84) 114),Z1892,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3611⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3878,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1184 u20 20) u32 32),(R u121 Z2109 121),Z2859⟩,⟨⟨Z504,Z3991,Z504,Z504⟩,Z1549,Z2303,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4131,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1757,Z2424,Z3412⟩,⟨(R (R u84 Z999 84) u116 116),(R u70 Z1944 70),(R Z2722 u61 61),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R u71 Z1999 71),(R Z2779 u50 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3920,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2183,(R Z2911 u116 116)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R u96 Z1624 96),Z2366,(R u96 Z3299 96)⟩,⟨⟨Z752,Z4166,Z752,Z752⟩,(R Z1820 u44 44),Z2470,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z2042,Z2803⟩,⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1468,Z2252,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R u1 Z1650 1),Z2386,Z3320⟩,⟨(R u1 Z804 1),Z1860,(R (R Z2511 u50 50) u51 51),Z3574⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u57 Z2078 57),(R u115 Z2838 115)⟩,⟨⟨(R Z468 u90 90),Z3971,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u96 Z1509 96),Z2268,Z3199⟩,⟨⟨(R u70 Z668 70),Z4115,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1716 u50 50),Z2410,Z3375⟩,⟨(R u84 Z925 84),(R Z1902 u69 69),Z2664,Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u84 Z1196 84),(R (R Z2141 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R Z524 u91 91),Z3995,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1558 u32 32),Z2315,Z3245⟩,⟨⟨(R u7 Z704 7),Z4137,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u115 Z1775 115),Z2430,Z3427⟩,⟨(R (R u84 Z1003 84) u116 116),(R u70 Z1950 70),Z2729,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),(R u71 Z2004 71),(R u114 Z2784 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3924,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1385 27),(R (R Z2194 u44 44) u59 59),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123) u125 125)⟩,⟨⟨Z590,Z4023,Z590,Z590⟩,(R u96 Z1629 96),Z2371,(R u96 Z3303 96)⟩,⟨Z769,(R Z1825 u44 44),Z2474,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z2049,Z2810⟩,⟨⟨Z421,Z3955,Z421,Z421⟩,(R Z1478 u125 125),Z2256,(R Z3101 u123 123)⟩,⟨⟨(R Z627 u69 69),Z4089,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1670 65),Z2390,Z3325⟩,⟨(R u65 Z824 65),Z1879,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3589⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3864,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R u121 Z2093 121),(R u115 Z2843 115)⟩,⟨⟨(R u27 Z477 27),Z3975,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1517,Z2273,(R Z3205 u125 125)⟩,⟨⟨(R u70 Z676 70),Z4121,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u114 Z1727 114),Z2414,Z3382⟩,⟨(R u84 Z978 84),(R u6 Z1918 6),Z2701,Z3645⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3886,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 (R u84 Z1207 84) 96),Z2148,(R Z2885 u64 64)⟩,⟨⟨Z528,Z3999,Z528,Z528⟩,(R u96 Z1569 96),(R Z2326 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4143,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1783,Z2434,Z3439⟩,⟨Z1013,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3774,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),Z2019,Z2788⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1420 96),Z2214,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1635 96),Z2377,Z3307⟩,⟨(R u96 Z777 96),Z1834,Z2482,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1113 7),Z2060,Z2821⟩,⟨⟨Z434,Z3959,Z434,Z434⟩,(R u26 Z1486 26),Z2260,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4105,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1681 65),Z2395,Z3333⟩,⟨(R u26 Z850 26),Z1884,(R (R u114 Z2593 114) u116 116),Z3596⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u121 Z2102 121),Z2847⟩,⟨⟨(R u27 Z490 27),Z3979,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1534,(R (R Z2297 u46 46) u61 61),(R Z3209 u125 125)⟩,⟨⟨Z686,Z4127,Z686,Z686⟩,Z1741,Z2419,Z3388⟩,⟨(R u84 Z983 84),(R u70 Z1935 70),Z2707,Z3661⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3903,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2161,Z2893⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,(R Z1586 u91 91),Z2357,Z3291⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1794,(R (R Z2459 u46 46) u64 64),Z3446⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),Z2755,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,(R u71 Z1993 71),Z2767⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3917,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2168,(R Z2908 u116 116)⟩,⟨⟨Z555,Z4012,Z555,Z555⟩,(R u96 Z1621 96),Z2362,Z3296⟩,⟨⟨Z739,Z4163,Z739,Z739⟩,Z1805,Z2465,Z3489⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3816,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z2033,Z2794⟩,⟨⟨(R u65 Z396 65),Z3937,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1453 u25 25) u61 61),(R Z2222 u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,(R u1 Z1644 1),Z2383,Z3317⟩,⟨(R u1 Z795 1),(R Z1850 u116 116),Z2487,Z3569⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1129 7),(R u57 Z2072 57),Z2835⟩,⟨⟨Z451,Z3964,Z451,Z451⟩,(R u26 Z1499 26),Z2265,Z3196⟩,⟨⟨(R u70 Z661 70),Z4112,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1695,Z2404,Z3353⟩,⟨Z898,Z1895,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3613⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3879,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1189 u20 20) u32 32),Z2117,Z2860⟩,⟨⟨Z507,Z3992,Z507,Z507⟩,Z1550,Z2304,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4132,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1769 u51 51),Z2425,Z3415⟩,⟨(R (R u84 Z1000 84) u116 116),(R u70 Z1946 70),(R Z2724 u61 61),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u71 Z2000 71),(R u114 Z2780 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3921,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1375,Z2188,(R u57 Z2926 57)⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,(R u96 Z1625 96),Z2367,(R u96 Z3300 96)⟩,⟨⟨(R Z760 u32 32),Z4167,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1821 u44 44),Z2471,Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z2043,Z2806⟩,⟨⟨(R u65 Z409 65),Z3943,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1475 u89 89),Z2253,Z3090⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,(R u1 Z1653 1),Z2387,Z3321⟩,⟨(R u1 Z808 1),Z1869,(R u114 Z2585 114),Z3575⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u57 Z2080 57),(R u115 Z2839 115)⟩,⟨⟨(R Z471 u90 90),Z3972,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u96 Z1510 96),Z2269,Z3200⟩,⟨⟨(R u70 Z670 70),Z4118,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1718 u50 50),Z2411,Z3376⟩,⟨(R u115 (R u84 Z928 84) 115),Z1905,(R (R (R Z2670 u20 20) u50 50) u51 51),Z3635⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1198 96),(R (R Z2142 u46 46) u58 58),(R Z2881 u64 64)⟩,⟨⟨(R Z525 u91 91),Z3996,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u96 Z1562 96),Z2320,Z3247⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1777,Z2431,Z3432⟩,⟨Z1004,(R u70 Z1951 70),Z2730,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1065 6),Z2011,(R u114 Z2785 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3929,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u26 Z1391 26),(R (R Z2195 u44 44) u59 59),(R u121 Z2973 121)⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,(R u96 Z1631 96),Z2372,Z3304⟩,⟨(R u96 Z771 96),Z1826,Z2476,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z2051,Z2814⟩,⟨⟨(R u26 Z424 26),Z3956,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R Z1479 u89 89) u125 125),Z2257,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R Z628 u69 69),Z4102,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1673 65),Z2392,Z3327⟩,⟨(R u65 Z830 65),Z1880,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3591⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R u121 Z2096 121),(R u115 Z2844 115)⟩,⟨⟨(R u27 Z480 27),Z3976,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u96 Z1522 96),Z2274,(R Z3206 u125 125)⟩,⟨⟨(R u70 Z677 70),Z4122,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u114 Z1731 114),Z2415,Z3384⟩,⟨(R u84 Z979 84),(R u6 Z1921 6),Z2703,Z3653⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3895,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1281 26),Z2154,Z2887⟩,⟨⟨Z532,Z4000,Z532,Z532⟩,(R u96 Z1570 96),(R Z2327 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4144,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u115 Z1784 115),Z2435,Z3441⟩,⟨Z1019,(R u7 Z1968 7),(R (R Z2751 u113 113) u125 125),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),Z2022,(R u114 Z2790 114)⟩,⟨⟨(R u1 Z379 1),Z3933,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u84 Z1421 84),(R Z2217 u123 123),(R u121 Z2978 121)⟩,⟨⟨(R Z604 u5 5),Z4030,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u96 Z1636 96),Z2379,(R u96 Z3308 96)⟩,⟨(R u96 Z781 96),Z1836,Z2483,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),Z2061,(R Z2829 u51 51)⟩,⟨⟨(R u26 Z437 26),Z3960,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u26 Z1487 26),Z2261,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4108,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u65 Z1684 65),Z2396,Z3337⟩,⟨(R (R Z868 u20 20) u50 50),Z1886,(R u115 Z2639 115),Z3598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u121 Z2104 121),(R u115 Z2849 115)⟩,⟨⟨(R u27 Z493 27),Z3980,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1545 27),(R (R Z2299 u46 46) u61 61),Z3211⟩,⟨⟨(R u7 Z691 7),Z4128,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1746,Z2420,Z3390⟩,⟨(R u84 Z985 84),(R u70 Z1938 70),Z2712,Z3663⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3904,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2164,Z2895⟩,⟨⟨(R Z550 u44 44),Z4008,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1615 96),Z2358,Z3292⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1799,(R (R Z2460 u44 44) u64 64),Z3469⟩,⟨Z1032,(R u7 Z1977 7),Z2756,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,(R u71 Z1994 71),Z2768⟩,⟨⟨Z315,Z3918,Z315,Z315⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2169,Z2909⟩,⟨⟨Z574,Z4013,Z574,Z574⟩,(R u96 Z1622 96),Z2363,(R u96 Z3297 96)⟩,⟨⟨Z743,Z4164,Z743,Z743⟩,Z1809,Z2466,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),Z2038,(R u114 Z2796 114)⟩,⟨⟨(R u65 Z399 65),Z3938,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1454 u25 25) u61 61),Z2250,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z4081,Z613,Z613⟩,(R u1 Z1647 1),Z2384,Z3318⟩,⟨(R u1 Z798 1),(R Z1851 u116 116),(R u57 Z2505 57),Z3570⟩⟩,⟨⟨⟨Z189,Z3858,Z189,Z189⟩,(R u7 Z1130 7),(R u57 Z2074 57),Z2836⟩,⟨⟨Z454,Z3969,Z454,Z454⟩,(R u26 Z1500 26),Z2266,Z3197⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1698,Z2408,Z3372⟩,⟨(R u27 Z909 27),(R Z1900 u69 69),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3880,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1191 96),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2862⟩,⟨⟨Z513,Z3993,Z513,Z513⟩,(R u27 Z1552 27),Z2311,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4135,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1772 u51 51),Z2427,Z3424⟩,⟨(R (R u84 Z1001 84) u116 116),(R u70 Z1947 70),(R Z2725 u61 61),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u71 Z2002 71),Z2782⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3922,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 (R u26 Z1378 26) 27),(R (R Z2191 u44 44) u59 59),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,(R u96 Z1626 96),Z2368,Z3301⟩,⟨(R Z763 u32 32),(R Z1823 u44 44),Z2472,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),Z2045,Z2808⟩,⟨⟨(R u65 Z412 65),Z3944,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1476 u89 89) u125 125),Z2254,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,(R u1 Z1656 1),Z2388,Z3322⟩,⟨(R u1 Z811 1),(R Z1874 u5 5),(R u114 Z2586 114),Z3578⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3862,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),(R u57 Z2081 57),Z2840⟩,⟨⟨(R Z472 u90 90),Z3973,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u96 Z1511 96),Z2270,Z3201⟩,⟨⟨(R u70 Z673 70),Z4119,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u114 Z1722 114),Z2412,Z3378⟩,⟨(R u115 (R u84 Z931 84) 115),(R u6 Z1912 6),(R (R (R Z2671 u20 20) u50 50) u51 51),Z3641⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3884,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 (R u84 Z1200 84) 96),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z526 u91 91),Z3997,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u96 Z1563 96),(R Z2323 u125 125),Z3257⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u115 Z1778 115),Z2432,Z3434⟩,⟨Z1005,Z1958,Z2736,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),Z2016,(R u114 Z2786 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 (R u84 Z1418 84) 96),Z2198,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,(R u96 Z1633 96),Z2374,(R u96 Z3305 96)⟩,⟨Z772,Z1827,Z2479,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,Z2054,Z2815⟩,⟨⟨(R u26 Z431 26),Z3957,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R Z1480 u89 89) u125 125),Z2258,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,(R u65 Z1675 65),Z2393,Z3328⟩,⟨(R (R Z840 u89 89) u113 113),Z1881,(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3593⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R u121 Z2098 121),(R u115 Z2845 115)⟩,⟨⟨Z481,Z3977,Z481,Z481⟩,(R u96 Z1523 96),Z2275,(R Z3207 u125 125)⟩,⟨⟨(R u70 Z679 70),Z4123,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u114 Z1733 114),Z2416,Z3385⟩,⟨(R u84 Z980 84),(R u6 Z1924 6),Z2704,Z3654⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3900,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1283 26),Z2155,Z2888⟩,⟨⟨Z533,Z4005,Z533,Z533⟩,Z1575,(R Z2328 u125 125),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z723 71),Z4145,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u115 Z1786 115),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3443⟩,⟨Z1022,(R u7 Z1973 7),(R (R Z2752 u113 113) u125 125),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),Z2023,(R u114 Z2791 114)⟩,⟨⟨(R u1 Z383 1),Z3934,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1428,(R Z2219 u123 123),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z607,Z4031,Z607,Z607⟩,(R u96 Z1637 96),Z2380,(R u96 Z3309 96)⟩,⟨(R u96 Z784 96),(R Z1846 u116 116),Z2484,Z3563⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,(R u7 Z1118 7),Z2064,(R Z2831 u51 51)⟩,⟨⟨(R u26 Z440 26),Z3961,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1488 26),Z2262,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4109,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1687 u113 113),Z2398,Z3339⟩,⟨(R u114 (R u84 Z875 84) 114),Z1889,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3608⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u121 Z2106 121),(R u115 Z2850 115)⟩,⟨⟨Z496,Z3987,Z496,Z496⟩,(R u27 Z1546 27),(R (R Z2300 u46 46) u61 61),Z3231⟩,⟨⟨(R u7 Z694 7),Z4129,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1748,Z2421,Z3408⟩,⟨(R u84 Z988 84),(R u70 Z1940 70),Z2713,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2165,Z2899⟩,⟨⟨(R Z551 u44 44),Z4009,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1617 96),Z2359,Z3293⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1800,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3470⟩,⟨Z1034,(R u7 Z1978 7),Z2757,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R u71 Z1997 71),(R Z2776 u50 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3919,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2170,(R Z2910 u116 116)⟩,⟨⟨Z575,Z4014,Z575,Z575⟩,(R u96 Z1623 96),Z2365,Z3298⟩,⟨⟨Z746,Z4165,Z746,Z746⟩,Z1815,Z2467,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3818,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z2039,(R u114 Z2797 114)⟩,⟨⟨(R u65 Z403 65),Z3940,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1462,Z2251,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,(R u1 Z1649 1),Z2385,Z3319⟩,⟨(R u1 Z802 1),Z1852,(R u57 Z2506 57),Z3572⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u57 Z2076 57),(R u115 Z2837 115)⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,(R Z1505 u32 32),Z2267,Z3198⟩,⟨⟨(R u70 Z667 70),Z4114,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1704,Z2409,Z3373⟩,⟨(R (R Z921 u20 20) u51 51),(R Z1901 u69 69),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3881,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u96 (R u84 Z1194 84) 96),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2871⟩,⟨⟨(R Z521 u91 91),Z3994,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1553 27),Z2313,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4136,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1774,Z2429,Z3425⟩,⟨(R (R u84 Z1002 84) u116 116),(R u70 Z1949 70),(R Z2726 u61 61),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1060 6),(R u71 Z2003 71),Z2783⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3923,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 (R u26 Z1379 26) 27),(R (R Z2193 u44 44) u59 59),(R u121 Z2933 121)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,(R u96 Z1628 96),Z2369,Z3302⟩,⟨(R u96 Z768 96),(R Z1824 u44 44),Z2473,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z2048,Z2809⟩,⟨⟨(R Z417 u89 89),Z3951,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R Z1477 u89 89) u125 125),Z2255,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,(R u1 Z1659 1),Z2389,Z3323⟩,⟨(R u65 Z821 65),(R Z1875 u5 5),(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3579⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3863,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),Z2086,Z2841⟩,⟨⟨Z474,Z3974,Z474,Z474⟩,Z1516,Z2271,Z3204⟩,⟨⟨(R u70 Z674 70),Z4120,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u114 Z1725 114),Z2413,Z3380⟩,⟨(R u115 Z937 115),(R u6 Z1915 6),Z2700,Z3642⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3885,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1204 96),Z2144,(R Z2884 u64 64)⟩,⟨⟨Z527,Z3998,Z527,Z527⟩,(R u96 Z1564 96),(R Z2325 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4142,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u115 Z1780 115),Z2433,Z3437⟩,⟨Z1006,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),Z2017,Z2787⟩,⟨⟨Z368,Z3931,Z368,Z368⟩,(R u96 (R u84 Z1419 84) 96),Z2201,(R u121 Z2975 121)⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1634 96),Z2376,(R u96 Z3306 96)⟩,⟨(R u96 Z775 96),Z1832,Z2480,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,Z2059,Z2820⟩,⟨⟨(R u26 Z433 26),Z3958,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1481,Z2259,Z3158⟩,⟨⟨(R u6 Z635 6),Z4104,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u65 Z1679 65),Z2394,Z3331⟩,⟨Z845,Z1883,(R u114 (R Z2592 u113 113) 114),Z3595⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3873,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),(R u121 Z2100 121),Z2846⟩,⟨⟨(R u27 Z484 27),Z3978,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1532 u90 90),Z2276,(R Z3208 u125 125)⟩,⟨⟨Z682,Z4124,Z682,Z682⟩,(R u114 Z1736 114),Z2418,Z3386⟩,⟨(R u84 Z982 84),(R Z1926 u46 46),Z2706,Z3656⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3902,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2158,Z2889⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,Z1576,Z2356,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4146,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u115 Z1789 115),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3445⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z2753,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),Z2025,(R u114 Z2792 114)⟩,⟨⟨(R u1 Z386 1),Z3935,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1450 u25 25) u61 61),(R Z2220 u123 123),Z3052⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,(R u96 Z1638 96),Z2381,(R u96 Z3310 96)⟩,⟨Z787,(R Z1848 u116 116),Z2485,Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3840,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1122 7),(R u57 Z2067 57),(R u115 Z2833 115)⟩,⟨⟨Z443,Z3962,Z443,Z443⟩,Z1490,Z2263,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4110,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1693,Z2399,Z3341⟩,⟨(R u114 Z878 114),Z1890,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3610⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3877,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1167,(R u121 Z2107 121),Z2856⟩,⟨⟨Z501,Z3988,Z501,Z501⟩,(R u27 Z1547 27),(R (R Z2301 u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4130,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1751,Z2422,Z3410⟩,⟨(R u84 Z998 84),(R u70 Z1941 70),(R Z2721 u61 61),Z3675⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3915,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u26 Z1295 26) u58 58),Z2166,(R Z2906 u116 116)⟩,⟨⟨(R Z552 u44 44),Z4010,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1618 96),Z2360,(R u96 Z3294 96)⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1802,Z2462,Z3472⟩,⟨Z1035,(R u71 Z1988 71),Z2761,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2300350 ok2300350)
