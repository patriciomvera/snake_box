import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2464785 : Store4 := (node (node (node (node (node (lf 1597587) (lf 106115288719529) (lf 119311307448473) (lf 140204310388959)) (node (lf 101715094462613) (lf 106115691372703) (lf 1826911) (lf 3522871)) (node (lf 53330676293663) (lf 127007083520195) (lf 9076870067985174806694) (lf 3473779)) (node (lf 106114751783081) (lf 6375989323) (lf 17114783975) (lf 116560447045686))) (node (node (lf 1695903) (lf 7084382990303170461848) (lf 122610379350171) (lf 141304224555201)) (node (lf 7969822190145161560200) (lf 35738356228129) (lf 123710025195727) (lf 3490121)) (node (lf 12080971941) (lf 128107132035269) (lf 136355080093864) (lf 3441021)) (node (lf 169328549208084) (lf 1712209) (lf 136904835801273) (lf 139650862661696))) (node (node (lf 117108257235091) (lf 68723839311925) (lf 68725718605901) (lf 3227913)) (node (lf 6241624093) (lf 7121298999747529801888) (lf 141302345490653) (lf 3391835)) (node (lf 101716168335497) (lf 120410282221763) (lf 8523735143) (lf 119856968712216)) (node (lf 105015642742935) (lf 696403) (lf 17114816731) (lf 123159932829786))) (node (node (lf 3691192343) (lf 139101174472885) (lf 139103053766869) (lf 3277083)) (node (lf 4228112411) (lf 1613893) (lf 15436898498) (lf 3457383)) (node (lf 12684992677) (lf 13758980293) (lf 1007699) (lf 136350717116456)) (node (lf 66524279136297) (lf 990910679573217476) (lf 1153060609606910172) (lf 138553901154406)))) (node (node (node (lf 145140367032329) (lf 136901614297257) (lf 136904298930329) (lf 9445881521099733975230)) (node (lf 119309428007063) (lf 12819292335) (lf 6510338127) (lf 3375425)) (node (lf 10625612834976808796184) (lf 126457663258823) (lf 7047274537) (lf 3375481)) (node (lf 105564995961000) (lf 7449862223) (lf 2039929) (lf 126456051843126))) (node (node (lf 10403094675) (lf 12819341467) (lf 9224371956933029675210) (lf 1157564759124213952)) (node (lf 10671579283) (lf 11806208975238779568176) (lf 140202833862815) (lf 3375445)) (node (lf 127005875314855) (lf 8560262142083443769540) (lf 1630370142700273738) (lf 3383707)) (node (lf 846777897163571364) (lf 5436448841) (lf 1121531562716496056) (lf 1638472))) (node (node (lf 99516339658901) (lf 1423205656064065564) (lf 53332555767837) (lf 3260685)) (node (lf 14832345243) (lf 9445602264933327044768) (lf 123710025179297) (lf 3342685)) (node (lf 128105521160357) (lf 119860459299010) (lf 8523735119) (lf 136349643374616)) (node (lf 9076626847213796245654) (lf 14295916739) (lf 68726792364093) (lf 138553095848026))) (node (node (lf 100615985504407) (lf 139100905971869) (lf 123709890928845) (lf 3506473)) (node (lf 10805829783) (lf 117111478853827) (lf 196819561537606) (lf 3441003)) (node (lf 11879702695) (lf 14832771277) (lf 2023635) (lf 105565196386356)) (node (lf 66524816023605) (lf 990909030104334484) (lf 1153060608667254972) (lf 139654889193596)))) (node (node (node (lf 13423149193) (lf 136902151184565) (lf 1117015867454554264) (lf 141304359002361)) (node (lf 119307280490633) (lf 17114325151) (lf 69825498701855) (lf 3547567)) (node (lf 123708011454621) (lf 12101532530700077023300) (lf 8121032777) (lf 3473785)) (node (lf 12148170899) (lf 16040730831) (lf 206716307046456) (lf 109964048269376))) (node (node (lf 14161207443) (lf 104466222563482) (lf 9224362949183415074970) (lf 3350935)) (node (lf 981871590655615122) (lf 106115691389089) (lf 1144037465621381278) (lf 3539285)) (node (lf 126456052383911) (lf 8560262142083443769480) (lf 8389501005) (lf 3506559)) (node (lf 846777897163456660) (lf 114912858317001) (lf 1024123) (lf 139651399532616))) (node (node (lf 810733705035423890) (lf 16980123837) (lf 68725718556701) (lf 3244303)) (node (lf 12684861589) (lf 14161584323) (lf 141302345474209) (lf 3440993)) (node (lf 6789194545579406164104) (lf 6241755211) (lf 139654017630414) (lf 100066832859176)) (node (lf 35737953558581) (lf 1744981) (lf 14020088513050138345532) (lf 136354475212896))) (node (node (lf 100066162565266) (lf 69823350956087) (lf 139103322218653) (lf 3424565)) (node (lf 12819095707) (lf 116561655931074) (lf 135805726957799) (lf 3408241)) (node (lf 16040452263) (lf 15906611405) (lf 2056371) (lf 123157382692916)) (node (lf 35737953443865) (lf 188022797254726) (lf 1720444884832075838) (lf 35737953443865)))) (node (node (node (lf 1679533) (lf 106115288604825) (lf 104576584825608357357961290) (lf 141304358969537)) (node (lf 7969714099905612644488) (lf 1581121) (lf 69825364451407) (lf 3227975)) (node (lf 1008911880453079196) (lf 128106595147973) (lf 136904835915945) (lf 3219847)) (node (lf 1482805) (lf 14966972615) (lf 141303956299961) (lf 1572928))) (node (node (lf 1220629) (lf 137451571396762) (lf 53332555817037) (lf 3514795)) (node (lf 2214830101) (lf 141300197728441) (lf 1585320401457348640) (lf 3473751)) (node (lf 1333122667527872520) (lf 6107553867) (lf 1957999) (lf 100065759117336)) (node (lf 170428060852246) (lf 123159329751244) (lf 1007707) (lf 126458065109076))) (node (node (lf 954862087519273109) (lf 16980091053) (lf 123709890977997) (lf 3375385)) (node (lf 1302559) (lf 15235342531) (lf 9445746397716005126304) (lf 3539297)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 1657385143260479568) (lf 119858042454056)) (node (lf 35737953558569) (lf 121510599237829) (lf 141304224653533) (lf 2031736))) (node (node (lf 10330428896601853558792) (lf 12953575599) (lf 8265136760400524181660) (lf 3408183)) (node (lf 14966841503) (lf 6912811079) (lf 9076870068535266394278) (lf 3506545)) (node (lf 4362477609) (lf 5436465223) (lf 1126035161941164210) (lf 138550545711156)) (node (lf 106115288719541) (lf 123709622493385) (lf 141304358953183) (lf 106115288719541))))) (node (node (node (node (lf 1589394) (lf 106115288719513) (lf 136903762026649) (lf 140203773386943)) (node (lf 119307280507029) (lf 140200686117047) (lf 6510338139) (lf 3277117)) (node (lf 35736342732825) (lf 127007486189767) (lf 1908841) (lf 3506547)) (node (lf 106114751766697) (lf 7449731147) (lf 17114783927) (lf 119858981978166))) (node (node (lf 1695919) (lf 9150449853405433495704) (lf 121510733439131) (lf 141303956119745)) (node (lf 1269787) (lf 35738356162593) (lf 140202833862875) (lf 3162443)) (node (lf 12081004709) (lf 128107668906181) (lf 128108541313192) (lf 3473789)) (node (lf 101716973740181) (lf 53331750412361) (lf 1153058410315186392) (lf 116561655005256))) (node (node (lf 99516339626131) (lf 68723839311901) (lf 68725718605853) (lf 3178765)) (node (lf 10805813403) (lf 9445602264933595545776) (lf 123710025212065) (lf 3440987)) (node (lf 128105521160359) (lf 120410416439491) (lf 8523735119) (lf 123155503644696)) (node (lf 7010591510958326464662) (lf 6107603027) (lf 2089211) (lf 1785946))) (node (node (lf 3691241495) (lf 139101174472877) (lf 121510733455517) (lf 3277089)) (node (lf 4228112407) (lf 46734412161093) (lf 1892455) (lf 3506535)) (node (lf 15906218149) (lf 14832738507) (lf 24831279186) (lf 138549740404776)) (node (lf 66524279136281) (lf 8117540287063797563540) (lf 1153060609606910140) (lf 139653412798566)))) (node (node (node (lf 110512261243017) (lf 136901614297241) (lf 136903761928345) (lf 9445881521099197104318)) (node (lf 88520954912905) (lf 12819292319) (lf 8523620447) (lf 3440961)) (node (lf 106113677910169) (lf 126457663250626) (lf 66527500755017) (lf 3408249)) (node (lf 105564995944616) (lf 14027448523) (lf 25233924200) (lf 136351656640566))) (node (node (lf 12013707411) (lf 16845889725) (lf 8191345281055680184474) (lf 1157564758855778496)) (node (lf 120407194820755) (lf 11806208975238779568160) (lf 140202699612367) (lf 3391829)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 1941613) (lf 3408255)) (node (lf 846777897163571348) (lf 6510223437) (lf 1153058409375531192) (lf 126457259802696))) (node (node (lf 117108525703317) (lf 12953559221) (lf 68725987057741) (lf 3326221)) (node (lf 10805813397) (lf 9445602263833815416992) (lf 123710025113761) (lf 3318163)) (node (lf 128104447385737) (lf 1679437) (lf 69826438291535) (lf 138548666662936)) (node (lf 9076653869361651826838) (lf 14295916691) (lf 1711436586065690716) (lf 139652607492186))) (node (node (lf 86871620378770) (lf 9298023808193998979228) (lf 139103322218709) (lf 3211569)) (node (lf 12819112095) (lf 117111747289283) (lf 1612349146718330950) (lf 3457387)) (node (lf 12819243183) (lf 15906513101) (lf 2023603) (lf 109963242962996)) (node (lf 31339638497305) (lf 990910679573102740) (lf 2089087) (lf 31339638497305)))) (node (node (node (lf 17985798172) (lf 101716973658265) (lf 1117015867454455960) (lf 141304359002337)) (node (lf 119309428007061) (lf 140200551833775) (lf 6376087631) (lf 3178821)) (node (lf 123708011454617) (lf 12101532530700077023240) (lf 8121032745) (lf 3506553)) (node (lf 1499315) (lf 13893198023) (lf 206716307046456) (lf 116561118134336))) (node (node (lf 12013756563) (lf 137451705696434) (lf 9224371956382669815962) (lf 3416479)) (node (lf 2214830107) (lf 106115691323553) (lf 1144036915530023070) (lf 3359063)) (node (lf 126456052433063) (lf 8560262142083443753096) (lf 16913375436) (lf 3539327)) (node (lf 1499191) (lf 123709085573321) (lf 8389615707) (lf 119860995244116))) (node (node (lf 954848893111279762) (lf 12685058221) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 14832345237) (lf 15235326147) (lf 9445746397716005191888) (lf 3473761)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 139654017630382) (lf 105564391079976)) (node (lf 31339772813353) (lf 1531274456545771588) (lf 1711436585126035516) (lf 138553498501216))) (node (node (lf 1253401) (lf 69823350956063) (lf 139103053717709) (lf 3506485)) (node (lf 14966579355) (lf 116561924366530) (lf 128108608413863) (lf 3441009)) (node (lf 16040583343) (lf 8707854109071898132676) (lf 1859795) (lf 1474612)) (node (lf 66524816023593) (lf 188022797254678) (lf 1720444884831944766) (lf 66524816023593)))) (node (node (node (lf 13691617436) (lf 136902151184553) (lf 104576584825608357357961242) (lf 141304358772929)) (node (lf 7969822190145161576596) (lf 35738356260921) (lf 69825364451359) (lf 3342663)) (node (lf 1008911880453062808) (lf 119311039013063) (lf 128108608430249) (lf 3375485)) (node (lf 1387141674337476628) (lf 16040714439) (lf 141303956185305) (lf 126456722931776))) (node (node (lf 46732801155093) (lf 137451705614490) (lf 68725987057755) (lf 3547567)) (node (lf 4093911069) (lf 106115557105825) (lf 1585320401457250336) (lf 3490135)) (node (lf 10920940896786848227336) (lf 1486237360290627659) (lf 909415) (lf 105563317338136)) (node (lf 105015777091751) (lf 123159329751240) (lf 17114833147) (lf 136353669906516))) (node (node (lf 1237015) (lf 16980091037) (lf 139103322218715) (lf 3490073)) (node (lf 2214846487) (lf 14161633475) (lf 9445746397715736690848) (lf 3359079)) (node (lf 11879686309) (lf 7315497029) (lf 1657385143260479536) (lf 123156577386536)) (node (lf 35737953558553) (lf 121510599237781) (lf 141304224653501) (lf 2064508))) (node (node (lf 10330428900450345582600) (lf 12953575583) (lf 9298167940976811344028) (lf 3424567)) (node (lf 8191210140627843104918) (lf 6912860231) (lf 8781695141208057757862) (lf 3359091)) (node (lf 167130062790696) (lf 6376005711) (lf 17114800375) (lf 139650057355316)) (node (lf 101717107974313) (lf 136904298930389) (lf 141304358887647) (lf 101717107974313))))) (node (node (node (node (lf 40134926082057) (lf 136902151184567) (lf 136904298930377) (lf 9445881521099734106334)) (node (lf 119307817394327) (lf 140200686117039) (lf 53332690034767) (lf 3309885)) (node (lf 53330676293661) (lf 127007486173379) (lf 8121032807) (lf 3539315)) (node (lf 97318457409704) (lf 6375989319) (lf 16577781943) (lf 123157516910646))) (node (node (lf 13825851550) (lf 9150449853405299277976) (lf 122610245066907) (lf 1157564759124410592)) (node (lf 155033153011739) (lf 35738222010401) (lf 123710025195679) (lf 3178833)) (node (lf 100617059377319) (lf 128106595131529) (lf 136355079848104) (lf 3506557)) (node (lf 99517816152213) (lf 6510223439) (lf 1153058410315186360) (lf 119860189937736))) (node (node (lf 117108525670547) (lf 68723570810909) (lf 53332555767885) (lf 3195149)) (node (lf 10537361557) (lf 9445602264933595545760) (lf 123710025179345) (lf 3490139)) (node (lf 97318121808009) (lf 113263389532354) (lf 8523735143) (lf 1245208)) (node (lf 9076653869361651925158) (lf 745555) (lf 2056411) (lf 126458467762266))) (node (node (lf 87421443301523) (lf 139101174472861) (lf 139103053766861) (lf 3424553)) (node (lf 6375858207) (lf 178125984563269) (lf 1612349146718330950) (lf 3539303)) (node (lf 15906349229) (lf 15906480331) (lf 2056439) (lf 139649252048936)) (node (lf 35737953542185) (lf 990910679573217428) (lf 1153060609606779068) (lf 138555109113976)))) (node (node (node (lf 11275534473) (lf 106115288703145) (lf 1117015867454554312) (lf 9445881518900173848766)) (node (lf 101715631349909) (lf 17114325175) (lf 6510338079) (lf 3506497)) (node (lf 123708011454623) (lf 1646665) (lf 66527500754985) (lf 3424633)) (node (lf 12282405043) (lf 14027448519) (lf 206716307046456) (lf 138550679928886))) (node (node (lf 14161191059) (lf 12685041819) (lf 9224371956933029675162) (lf 1157563659344150720)) (node (lf 14698143899) (lf 11806208975238511067168) (lf 140202699612319) (lf 3424597)) (node (lf 100067236446375) (lf 8560226109437932765320) (lf 1024109) (lf 3441023)) (node (lf 828761849185206420) (lf 6510223433) (lf 2056315) (lf 136352864600136))) (node (node (lf 117110136316053) (lf 12953559213) (lf 68725987057693) (lf 3162383)) (node (lf 12684894365) (lf 13356277955) (lf 141302345490593) (lf 3375457)) (node (lf 128105521225897) (lf 5436448843) (lf 140203773452495) (lf 139648178307096)) (node (lf 9076653868811560468630) (lf 14698569923) (lf 1711436586065690684) (lf 1835104))) (node (node (lf 100065759912082) (lf 1564735) (lf 123709890928797) (lf 3375413)) (node (lf 14966595743) (lf 117111747322053) (lf 131407277777123) (lf 3285391)) (node (lf 16040468655) (lf 14832738501) (lf 2056419) (lf 116560312827956)) (node (lf 66524279119913) (lf 5570617367) (lf 69826438225983) (lf 66524279119913)))) (node (node (node (lf 1417373) (lf 136901614280873) (lf 1794139) (lf 141304359002305)) (node (lf 101715631349897) (lf 140200551833759) (lf 8523604059) (lf 3162439)) (node (lf 864779649745649816) (lf 12101532530700077006856) (lf 7047028777) (lf 3539321)) (node (lf 12282388627) (lf 14966972619) (lf 141303956300009) (lf 119859653066816))) (node (node (lf 14161240211) (lf 1126004373065187482) (lf 1810525) (lf 3449251)) (node (lf 1946378261) (lf 141300197744801) (lf 1843297) (lf 3408215)) (node (lf 1384489) (lf 1663051) (lf 16913375404) (lf 92369177608216)) (node (lf 170428463513655) (lf 123709085556937) (lf 1040507) (lf 123159530176596))) (node (node (lf 954862087250813074) (lf 12685058205) (lf 105181121531399715726917660) (lf 3293455)) (node (lf 14832607389) (lf 13624729795) (lf 8302034753247350751392) (lf 3490145)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 131407076245678) (lf 109962437656616)) (node (lf 31339772813337) (lf 1531274456545771540) (lf 141304224768237) (lf 139653010145376))) (node (node (lf 18143619768341) (lf 69823216672799) (lf 139103053717661) (lf 3522869)) (node (lf 12819095703) (lf 116561924391109) (lf 131407143526567) (lf 3457393)) (node (lf 1071961176731410598) (lf 1695823) (lf 1859763) (lf 126455917625396)) (node (lf 66524816023577) (lf 188021991850006) (lf 1720444884026638398) (lf 66524816023577)))) (node (node (node (lf 18120032286) (lf 136902151184537) (lf 122610379350219) (lf 141304224751841)) (node (lf 7969822186296669536392) (lf 35738356260913) (lf 8523604047) (lf 3375433)) (node (lf 99517413531813) (lf 128107668906183) (lf 136904835670185) (lf 3391869)) (node (lf 169328817668149) (lf 16040845519) (lf 141303956185273) (lf 136352327729216))) (node (node (lf 46732801187861) (lf 1548349) (lf 53332555816989) (lf 3383707)) (node (lf 6241394717) (lf 141300197728433) (lf 1585320401323032608) (lf 3539287)) (node (lf 97318121824421) (lf 113813212455107) (lf 1040495) (lf 109961363914776)) (node (lf 105015777091735) (lf 123159329734856) (lf 16980599003) (lf 138552693194836))) (node (node (lf 30238650343447) (lf 106115557138605) (lf 123709890977949) (lf 3195163)) (node (lf 4228128799) (lf 15235375299) (lf 9445746396616225063072) (lf 3408231)) (node (lf 12685025453) (lf 7315628109) (lf 1657385142991847472) (lf 1376296)) (node (lf 66524816023607) (lf 119311307415701) (lf 141304224522429) (lf 2080894))) (node (node (lf 88520954929301) (lf 17114341567) (lf 9298167940976811278492) (lf 3473719)) (node (lf 1318945) (lf 1468229558850879559) (lf 9076843046387410583718) (lf 3391859)) (node (lf 97318524526761) (lf 7449747535) (lf 16712130791) (lf 105565330604086)) (node (lf 101717107974297) (lf 123709622493337) (lf 141304358887615) (lf 101717107974297))))) (node (node (node (node (lf 145138219417609) (lf 101717107875993) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 119307280507017) (lf 140200686117023) (lf 69825498701915) (lf 3350935)) (node (lf 53330676293657) (lf 113263121064130) (lf 7047274569) (lf 3252619)) (node (lf 105564995961004) (lf 7449731143) (lf 1144050661371723958) (lf 1490998))) (node (node (lf 10134659219) (lf 12819341491) (lf 122610245001371) (lf 1157564759124410560)) (node (lf 14698127515) (lf 35738221944865) (lf 140202833862863) (lf 3342673)) (node (lf 127005338443943) (lf 128107668971721) (lf 7449976907) (lf 3359103)) (node (lf 103915996881045) (lf 53331750395977) (lf 1153058410315055288) (lf 123158724870216))) (node (node (lf 117110136283283) (lf 1423172670715232284) (lf 68725987057749) (lf 3244301)) (node (lf 12684861595) (lf 9445602264933595480224) (lf 141302345490649) (lf 3277149)) (node (lf 128104984289445) (lf 119860593524939) (lf 7449927759) (lf 126454038577176)) (node (lf 9076653869361651925142) (lf 14698586323) (lf 2072701) (lf 136354072559706))) (node (node (lf 100615582834835) (lf 139100905971885) (lf 139103053766813) (lf 3457321)) (node (lf 10805829787) (lf 112713432342723) (lf 196819964199015) (lf 3391851)) (node (lf 1062952877965025444) (lf 14027432133) (lf 2023651) (lf 100067638165556)) (node (lf 35737953542169) (lf 972894631594852500) (lf 1139548160517701820) (lf 139654620758136)))) (node (node (node (lf 13423018121) (lf 106115288703129) (lf 1008925627771322520) (lf 9408965512754617893054)) (node (lf 119307817394325) (lf 17114325167) (lf 69825498701903) (lf 3522881)) (node (lf 106113677893785) (lf 44535120437257) (lf 57731273269289) (lf 3449251)) (node (lf 1482931) (lf 14966989007) (lf 25233924152) (lf 139650191573046))) (node (node (lf 10403111059) (lf 12819259547) (lf 9224371956933029609626) (lf 3219847)) (node (lf 14698111123) (lf 11806208974138999439392) (lf 1008928926708908190) (lf 3490133)) (node (lf 126455515512999) (lf 8560262138234951729288) (lf 893005) (lf 3473791)) (node (lf 846776247694688404) (lf 12396644407632502292552) (lf 8523849851) (lf 138551887888456))) (node (node (lf 117110136348821) (lf 12953559197) (lf 68725718556749) (lf 3211535)) (node (lf 14832378013) (lf 13624713411) (lf 141302345474265) (lf 3408225)) (node (lf 128104984289417) (lf 5167996997) (lf 140203773452463) (lf 98967321215016)) (node (lf 1515577) (lf 14698569875) (lf 1711436586065559612) (lf 126458870415456))) (node (node (lf 100066162573463) (lf 35738356211743) (lf 139103322218701) (lf 3391797)) (node (lf 10671579287) (lf 112163609419970) (lf 128108608643239) (lf 3375473)) (node (lf 12819226791) (lf 15906480325) (lf 2056403) (lf 119858847760436)) (node (lf 66524279119897) (lf 6375923735) (lf 1720444884832075870) (lf 66524279119897)))) (node (node (node (lf 1679517) (lf 136901614280857) (lf 52233044189259) (lf 141304358969569)) (node (lf 6789122479188201341064) (lf 9371810785588483047582) (lf 6376087583) (lf 3211591)) (node (lf 1008894837821505688) (lf 114912455614661) (lf 136904835915977) (lf 3187075)) (node (lf 1466515) (lf 16040714443) (lf 141303956299993) (lf 123158187999296))) (node (node (lf 7748434236364146507923) (lf 137451705696410) (lf 53332555817045) (lf 3482023)) (node (lf 4093878299) (lf 106115557171361) (lf 1585320401457348688) (lf 3424599)) (node (lf 1333122668064800809) (lf 6107537483) (lf 15906472108) (lf 98966247473176)) (node (lf 1396149973103861782) (lf 114912791199944) (lf 8523833435) (lf 1736788))) (node (node (lf 954862087519248530) (lf 16980091061) (lf 123709890978005) (lf 3326223)) (node (lf 8117414157133615939732) (lf 14161600707) (lf 9445746397716005191840) (lf 3514795)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 139654017433774) (lf 116559507521576)) (node (lf 66524279136309) (lf 1531270608053633044) (lf 139105067180253) (lf 1884262))) (node (node (lf 10330428900450345598996) (lf 12953575607) (lf 9298167940976811344076) (lf 3359031)) (node (lf 14966579351) (lf 1630279) (lf 9076870068535266394310) (lf 3482023)) (node (lf 1450033) (lf 5436465227) (lf 1728691) (lf 136351522422836)) (node (lf 66524279021593) (lf 188022797156374) (lf 14093884496544365527102) (lf 66524279021593)))) (node (node (node (lf 1433759) (lf 136901614182553) (lf 138003676373211) (lf 141304224751809)) (node (lf 7969822190145161576584) (lf 35738356260897) (lf 8523603999) (lf 3424585)) (node (lf 11544101029) (lf 119311039013061) (lf 136355080093896) (lf 3416479)) (node (lf 1387141674337476628) (lf 8781650092566125297862) (lf 141303956054201) (lf 138551351017536))) (node (node (lf 99516071190675) (lf 35738221977629) (lf 68725718605909) (lf 3178761)) (node (lf 4093878293) (lf 141300197630113) (lf 123710025212113) (lf 3359067)) (node (lf 128104447402149) (lf 120410416455883) (lf 909391) (lf 116558433779736)) (node (lf 105015642841239) (lf 1728595) (lf 2072827) (lf 139652204838996))) (node (node (lf 2080579607) (lf 106115557138589) (lf 121510733455565) (lf 3244315)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 15504007363) (lf 3424615)) (node (lf 15906250925) (lf 14027432139) (lf 1657384043480219696) (lf 126455112319016)) (node (lf 31339772715033) (lf 121510330671253) (lf 139104127525053) (lf 136354877866086))) (node (node (lf 84122774184073) (lf 106115691372719) (lf 9298167940976408625308) (lf 3506487)) (node (lf 35736342749209) (lf 113812943986883) (lf 9076870068535266164902) (lf 3424627)) (node (lf 106114751783085) (lf 5302214727) (lf 16712130743) (lf 109963377180726)) (node (lf 136901614297269) (lf 136903762026697) (lf 141304358756543) (lf 136901614297269))))))
set_option maxRecDepth 524288 in
private def p2464785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc435c86f70dc213924e6c8ab0971229e08384b9114e164a479c61511e5238e39488e293971b5c33f81b693931b5c36a492b9256163a319c6330e3a271e2d8892892a700040578952938b15ac11949c383260a344e0c5c3046526fe1e28968937b15841f949bb8e1618cc38e89b98b62172a4dbc8cb0d9926d62d885ce9367064c11d49b189d226be4d486dc935b0fcc4d5c6b5135318cc37e8562934f15042f7467b90aa1c6a31ac72d0c6a19ec0dc49a58ab21c9e39386ef8e521bba31ec5cb0c7a1c6a4d1c18f0469268646a85ce933f23542f7499d90fe1b3a4cdc53b09c926262888989130d266602381ae932f063c11949959032162a4c9c29f097126464ba85788c6f1b8431b867d0369263e2c5898d8e1218f631e8727131716d448e4989914e162a4c3c3ad096d21d62b184e710ea1bf24c2c27111a2260e0da89818e5a25fe387867a92fb1cb44bdc70f0dbd24d649a83d48df71c2431e86fb10a125e60ee858e92ef0be41d683f10d6618f436684b692eb000427049738d6a1c7c37e46ab8d5618cc36784b892e30b64169832c914f229c38648cd919a190a4b7c061020e0fcc4b6c6b30c7a1b3425c48a58afe22924b5c8cb0e1124d649a86aa92d301841f949678d52018431e86b307e519b6030803b07e619b40cf496582f2156a4b1c3c107a525861d6895f890612da336c8cb0cd92576230842892b708240e446a3842a1692321c3c107a90cee009833b0d46190a4acc5bd12af116c2f24955820e23024a9c345086525462dd85e08cdf066c49a866e929f07d42c8468f89c215e231dc63b0d1d253617c88b49297122c2f749498b86181a4a3c3ad0ab125161d6855e8cef10d417083e88cb319dc3948658928716fc1194821904200724a0c0610371205e17c83ad0ab21bbc394881691bb16d42a288dc911b00ec446493f8a8a139a49ec81d0b2124ee3218012927300ec0d0492b8b6224aa49bc1e91222242249ac63312671c2c2c749318e4224be31a8671033d24b6495858e9017202c386492b8e1618cc38e89298a5a172a493c5110b1524961e0892380760f52490c1ef0b1d247e1368232923b14f42f7491b85f20fc248cc58b122f1c2448ac63d12271bec2b149118e4218d4386858e921f172c486c71d0c66242e385858a921309042e7490790321642482c03b033d1a8e38b86a292070b3c1b082f292030f1c21648ff84021abe094815684cb099435748fd8402071247dc6050c120a1c42548f986da0bca47bc7a90a2a1d7247ac5e10bc6098c412c467104923ce14185bb0c1123c610c8113013d23be13081aa91db0c0c27b48eb83d2163a474c5b711a1239e39688e5913a162a471c7090b19238624184b891bf21b438548dd84e217c246dc2170b4d236610b85a491af172c46ac8650e35234e24588d184e217ca467c85b07e11ade38786b6919b20c41f848cb8e521aca464c161035904ee0bc813a918f1414462c2f909c90df61bd837c918706041604657831e092c0d44631803a18c432b48c1875a12ea34ec6db0e521a72358c6b10cea066a45fc6ab0e3e1b3a45ec54b0bdd22ee0ff85a8917302bc11d48b784c21792332c70f0cc921ce2c1828310e5202640486ac916b150427248b385f213a2447c277111d22c609484f8915f122c2f948ad8a9a1812455c8650d9922a60b78024914f18d4368482b90561c9a452c1ff0b4d0df61be85ee914708442d348a18e3e19ba32dc6d70cb5227e17683e0913b18d4386489b8a3a21aa44cc5f3071217c244bc19304a208d244ac3f1070e17ba449c5430bdd224612b8234911f064c0e3488d87820f5a445c57f031a07fc0e346678c6e199a444c5630cda1ca437d488785d60f82442c51904361692441c5cf11031c2c43fc71f0e3921f631185a290f708442d24879903619b240ac5c304fa205243bc5bd085921d631986dc90e706340fc81c690e30f1c22b842c8ceb18ec33a46af84c6006a31cc6390d5d21be30f85a690db1c7c355486b842a16a2434c5410b2617c4433c70910cb1ca4393486390aa1c22430c70d0e1e1bca42fc6150bc119a633486a18c721a8242ec2fb07e20e24272485b8d6e1c3c39646998e0e1a62249c3c509260bec1f84841908219ba42cc18d0afe07fc0e448578b76185413085e290ab1ca436d48538a62004a428c5b90786158a423c363108d1a26393872d0c7a18d433686890cf6067c1558075036d0d3e1a7833b05ca1a8c38b869290970e6c425484f8a9e0e6c012484d8afa15e2425c173004921264148428908f0d942f048458aee08b4216484385220a3c01248418e3e1c2a41fc6f70dc120f601c83d4907700e40d0483981aa08d241bc0af085920d613d8234906701840db483190561aca417c4ad105b12ac012482b8c7a1aa2414c3cf104f0f34001482588ca006a411c57b0c221822410c64f0c5f004c3178644903f14ec273481d8e1618cc337819c90371ca433b48198e1218f436d84e6902f1b6c2724815831e092c11a48038aea15ac401481384821732408c2ff101f0d0c16f480d8c9e0072405c5cb101318d43904807840e027a402c5050b19200e09484fc900301341f347ff8a0a162a3fec5050ee91fee0f4877c8ff31df43fbc1f30ea11fd628287b88fe7073c0d487f18fde1df40f487668fdf075c0ee87688fdb1f643f5c5050fad) (q (ReplayFast.packedGroup 6 0x1562584c0f3006d198e58284308c9703cc21841098212192c3314b078256140203cc05b00f12c16062802900a10d761ae862e94df111c5374b03819e0282363c8d50be5114e22986490d8d0e8e1d184ba95bb081456e4895893a22521c3c38707e10df6247837c960315f42804aff8a821dd257ec435047a179257dc48b15e90df61be84b691eb16f447a4af98a821e6a57bc40b15a92bd61e083f295e70f0432a4af1807a067a577c0ed058d0c560028314946316f42f285e1146210b2576c395142d2bae22484450c5d29fe1d68a7e8873244c2c643a788720e9c25b4ae982f20aa234ac6950d252b9e1e08acc95cb216c2f74ae38a8a26a4570c72b0bdd2b7e1cd830695bb15fc2d34ad98afe2b6256ac57d15a92b6e2bf840315b3082c2d34ad788062b3a56ac5170b452b4e3e68ad189061f0a567c21d0b4d036e06d80b301492b364d4872a9597211c16f836f06da1782564c4830edd2b1e2228820958b2b140f981e90e9d2b163a981ed0ed12b0e56181e103da1d9a561c74f03ae1d42560cac1091612543e04ac18faa120c3e54abf871e0e641984abd87560e944104abb809e097c0d54ab980c20fda55bcab70ea207dc39c4ab783c6078439a4ab581da045a559c399072a0b7a558c0f700dd2abe1c783ba955b0e641854aab8a7614a2554c3ad000a0c4a553c0f700d52a96174832a954703dc0384aa189be13da54fc5130fb12a764c8875103b61cd24c8c1f103b21ce24a9c7cd112f10ec3e1489187ce034c1f04869809a026a38fc1910e3d0fb61f681b88e531e1c10587448e3f011c387c1ad03561c1e0b0811e8e0b0ffc381c5170b511c0608381f1055d1bb628288688daf17144a946cb8b7e2242343c277112d004e3438012803b1b2c00e464b8dda192a324c6ed0c91190638386408cab1c3c32a46c18e3e1b0235fc7290d7d1b1636b86c48d771b5c35d45638e0a158a37fc7030ac5195637f85628ca71c042b1401d8caa0072325c6530039004e32580128c931924009468983aa1a22019c0331321254e1e78952918f14ec4634a9b8b7e1792530c21f14c1294e10f8a52952b161454a4a358b0a28d250dc203143522460c78890912f16fc44b48458ae2211254cc5af1025298e30f8a62952f084432b48f38b0623ca50bc361142d2a560c98a349527041c0f382aa9523035423f8a8f803209aa546c00b013d26364c6858e95171cb44c54a8987620caa4abc25112ad2a1e29e85f0950b1c9c2f84a638b7e298a541c8670b1d260629e81b5130227ba540c53d11ce27ba53fc53d0ab11bde0ea88328dd71bdc375471d8e3a163a53ec00b014122162be88848ce31c3c3384a7b892a1eca53cc197046929de38586e78e3e1b9a429c0c305891c662c089488c9f15ec4a446458b5e29e42a4801d0c9e1c64322885314ed1c7638e870a897b03f425e4a79889a09142e74a778b9a172c122844b002529d624885f294e716c4538c52d0b9929be21d87b2934b0eb44d2894a8deb1bd437b86d294db033c00d4a6b93fa262a534c5af0b99299e2b2823294cb10ec4e3466b8f7215143df417b8026191438c866b02f5298e12885e294c3147420585aa94bf14742d24a5d8052031402b4a5b8016025a52cc23d0465295e31a894a94ab1c9c2ad4a538016102c04f4a518b66293e21d85ca8c8f191c0094a4d80c21cfa525c7b51493122c4c54a47847a14b44c588d50b991c7638f871d0b99291611e82c293d3065c4f4494384a2250a51ec2f71479290e07380c3022d290608680ad01f5218e431858a947f15044ca4a3d87420caa51dc5c5047528e639685410dbd1bbe2ac86db8dde1b6a4bec54112fa24fa4dec0ef04751c361e287b28d671c2439486b30e1a1c3c39689bd0bdd28de2ad85cd0dc321fc378464d8e2218fe37b853b0dc114d600e864d0c7d14ce29980190a69264601a89908e2f16c42e646958e2e1a5251ac12903891b7e38786df09cd28ce00b80150a6d28c621481650397031c423801a8387072c2b581c2916316144584a2f8a160be42c5896b07ed28b639086d1089a173c05d84b8945709d4514c49f0be5207640e858e944f11d4239801a944b11bc238801a9447122425d8a2186f20fc250fc3ad0a76141c2968558943b06b40d480d100a5286e1408069038d2866147860685b710b421782db0689193638b864c942f0b3c1a24a158f8e0ffc3d249738ac625cc1f84a138c1e181413e862c94231acc39487090b15283e38b864d0039283603a8642941718442bd89dc929716bc4a54a098b5e172a503c1790abd281631986dc9407141c45946ad8b9620241e946918e1e1ab2340c6810d221ccc4f84a018c32169a4ffc2210b5127f6319872a93f724240e889f68d3f1c3c34f49f9832609dc11949f78e4225fc0db49f5808e06aa4f9c6910d0127c629e89ef8b6a17c24f6c18d0af127ae10c82c093d300bc11a49e7820e12f24f2c01d0c9e197638c865d0149278e41f86b893c316e4471491390ce17ba471c8e3122525f64be85ee93bf22042c649dd8b7618124edc6f70de9276617c83ad0621275e2c589cb91be0f4a370c6e109cd233e2a082f9119e17ba428c06103b625a413889cb0d751946328801c8dfb1c7c37e885093ab1444306c90d138d182e30585650c19274e24186d5875a12dc36a86d70e62262a4e8c2f9139f) (ReplayFast.packedGroup 6 0x321620083e4990701340d74c81842610040268a7c98ff09f43034c7d8b76185445b4c7b831a07fc3874c79850623f263bcad71146014263ac00100a126864d085f08ce7079c33946e58dca27cc5c248e9890e23a2639c6b70e5a234a071c5f301c60fca4ebc3c113ad090e1218c7188a2173a212c425047531be2c182830c1131b602d888a932f17144cb4c6b879a15e21c4c05f093e0fca1c3c389070d22564658865112931a61e780af0b8a10b2633c515000a07c409d437b86f60e242ac4c6584e220ca50ec1ad004e2872631c2d90615318630985e4918f07340a181c690c7218c4634c5f815e08e262ec865134d316e020841293bf277c2e546ad8a5a1ab262cc83f0e5e252a62bc2d305e53156057843098a7287c22386338c661bc2628c2d305dd313e1698c0e989b26a433c883298970f145668bda98930f1c2bc4c478ac217ba622c5b51351310e050809f004e01c227fc56709fd31062c28578987f01341f24c3d86622d241994c3b84ee30ec0628230987707e40d54c398412169261bc257132d2f560e48bd5038d30c60d681a901a230c261ac18f035230ce1298255003530c60b2801a985f065c0014c2d8a3221aa615c215042e003206bc24f014e035a614c37101aa006a613c18f16b5279606180b08707171421440b58d8216dc20c8b2d0be60e0c07080b513c9309618084fc98470a1c3044c218c2a16ec2a782850c0d307e30c88849133226406e880c983b0c040014c1b808e013c0584b61878e2d8448048bf807a305c45f8642983307440da4c17820a112425c4b5586662d541974c1581a20142609c609154e0732349c69305c9304606a80c9046d303e1b782ee93a3141c29d89d0981b16dc24a85ee981710040284c09878a245a603c3710a6d0ac613082b1019e032c2f28c058ae206aa601c0cb058d3006067811697ff0324058493d83ae24f25fec1ab035e085408f4bfb83f6047a5fcc49f04e617d24a8c61312a12fde12085d297eb080413b8a9497e70a0c10081c297e3018403b4bef880a2b521ebc8df07ad2cbe3118b2e97db03bc0354beb892a262a5f4c3c509060fc25f3c3c313512f8e1e28be297cb0a040354be3892a0fca5f0c28d12912f7e1fd86170b4d2f76139882097b716dc24a85f296b30f1424183f296632d641f84963888e258a06fc5191661037606e80df0be52f661cb834497af05ac0c34bd582de04ba5e9c179048228da326c64d0b152f460308af4979f095c0d74bcd87821c2c5e5c5b113512f261e1843f07a92f1e0bc8bc5875a15725e1c28f04652f06388883f0a0a207a5dfc0ad04752ef62db848717772b344684bb9851e08ea5dbc5b90ca9191e3238006976b0e142724bb383a22e625d8c173052d2bc611f8af0911322240ce40e981d201c25d7c5190b512eb62418968969707445a54673848200ec223819f0ce619c431c872107aa158448443a389120e8a358c03b0d6224924b3c3c3124a12544b349ab935625a25d5c9310b992ea609685008a9315245074ba78a7a247c4f74ba5878226a25d1c27500ba06da5d0c96b07e919ee33d893e973f11845cec3c707d12e6e24385b70be6106c13680a304692e664d4867903692e5e22785ca90f321e40cf4b958af6181a5c9c5690ade1812341c06307e5091e3248683048d2e4622389c696eb007c5ba49078a0a241a490c50912412e3e1258232924314ec43a48fb82da06122a1c1ef1241127630a88fa855b150c24e85f481770ab405d82a8971b0d541ab8962817302fc15580bd0172190a05fc0c1017e190a5c5c5710ad609f430d8b89894618225c3c12504fe070a5c2c27103692e0e2d78908970303e4079823696ff188c4514b7d8d421a3259bc179166e139a5bdc21f0b4d19b61e0866c930b16dc4c24b7981420274074811892ef0f044bb4b0f865e2c3c1994b77820e1aac4924b75804215525b9c27d0c321822590cb21130d2dc64c386330d9d2dbe4c386d10d9e1adc43f83f10ac2172a5b6c51d0b512dae48a871a96d30f045b3c9691062248a5b2c5b716c72b9c4694b61872a10c25afc0ed02312d7610b8b5b809a06aa5acc9e309d12d5e34e831296ab0b5c1c6830a84cf099c134801a96a7096412d8a2700362d461b785e0969f11842f285e104b2096c1b7801a969b0f0c21b8922969709040ce4b49859a0c2a5a3c3c50ca92d16030874c96871b742734b418aca15ac11d4b3f960a08ea59ec559167721842c649f782f2144c2ae46a784e227dc54c42af8486040c15743218b9a172c12183570d4d0ade23585e10bca0594190801b06d6134c26e82b7167303b408a4321819a03441904b378db6156a59ac20f0cad2cce1c280e510192cc6094820902a92cbe1fd8adc893312642f74b2d8786106a490c03b12422106420819e9657188c56b4b298c462b72593c71b0d7e1062482c1e712090c8630e846b07d60f9426e84d70ad20e3c1b385a306420eda592c319059a0bba352c3c708ae0f921d7c6a5075d1a9e1d780130d4d2c8e11e82c4941b1adc3488a0d15e92c864ce85ca963f07c408382ac963b0f8458dc2cf06c20bba58ccb0507d1191e3208646962f0f1c23083e4962b140c28485a90afa15fc3c44b13878a26a2588c3c107e11c0e20587028e0b15f43824b0f871a0ee2325c64b08512c361d68987017a12ea585c3a90a5e))) (q (q (ReplayFast.packedGroup 6 0x36fe0bc87989b7b14b43ed4dbb9b6e1f726dccd2f0b1936de3eb8a39947232926d9c5b11b6536d6561858c9b6716d43f4442f81f203c4215c42b0ade10ba4f1c7750ee21dec3b589e31b5936c63ef87ad0fa236be50186db8db6287a6d6c77514061daa1ebc3d70b1536ae04e809f0196015a6bfcd7f0f6d36a62e084ab085d369e4bd894d8fae25343d44da5841e2d6a6d1c8650b6a36366528d8d0be536862a287d69b3f2b142c94d9d8e5a22746cdc58b0fb1362e6c587ae9b331f744c58d978e5a25ec6cac7d71b27280c3d44d91842a06a26c7c7e909161f4a6c6c48b0f9d362e3f487d30fc2278c5014d898f6227443f14d7b8f7635ec3e84d8789161f426c2c8e70be5360e2f385e104a218aa339c6730e89360624587cc9aff111c3e64d7d835206bc10980529af7111c3564d798efe1e2450f87849aef14b443f85b11aeb204c2e58793088e1e5a456c581115935ce0c78b049ae303042294d6f9866337a4dec0f5137935b60b782969ad703bc01780709ad316fc0cb823a906f0f3c41b4d678dce1b726b2c36706da13726b1c82504c6119c22d868704ee02b416182c70406045a5e7c18f179d0fb635a867907d935861e38b611abf285c218466f87d200e43374d5d85ce0cb41af82de967714440f981791675356e08e81b08c8f0414083864696772cec4a24ae983e62ba26acc9030659355e01d87389aab03cc4d94aa98e962aa43e94d538b8608ea6a8c3e7112201426a7c125038535361f4808307c1130626384c09007146c1808802898313041f04d4b8a36344a6a4c5bb0af1344e2a68d129a8f09dc11a4ab5956a0b1a6a2c28104fe00926a1c18d03f628d26a0c23d035534fe0c681fb039134f606980529a77055c0aa815b030d34e60c681fb196134de43f8a509a6b056c0c24c1187fa11b41f24ba182560a4c0e24a6d851a170c3074973878225ca4c9c7c30f6e1f5c3ee83c30a82273a44cc1690309175e2eb861f11320b1c16180cf043a08dc1198a4301ce065c22d80b091330dc42eb815f1822006a1aec21b05860b140c18a6c854b080c44742a187822e842c541c9825216140e4429b891616bc22382a10b9e0a6c2c787090e2621944e48993115d0a6e245829b054a273445742a1888e16bc24587210e361c9444e88651392163c45782a10971097e12f825d003502f612085af0d161c8439682ab1532242444c80bd06b934ce1e7800291b3236446d840b0a45318623585bb18c134c628e83ff041216a2697cd2f0e76077439c4d2f83ea078c3be4b3989ba2ce42694bf38bc61784239826691fb16fc2bc484f825216141418bf311fa01a42ba8803109e22c2696c5710389301e130856b0aca06a42f188b702c6301a695c179163d2b7e27c8adf09f934a6006832a9a4f153c3034d25847203c40584d23849e093400d4d218bce347e12d8d1d84b2006a68dc3371041346613b81c48a1b1d7428687d69a2f1f4421b87c697ff08e411980f117fd34561e08917922e163a689c30309f53446231845f0035343e1e28483123534361e483cb000520160f488049a1705840914d0984ce178c683c163035d341625680249a07181c63281cc9a03135c26d8369076d33fe0b28163036133f626f800299f7145c19683290816003267cc3cd003620941a08428995316140e484fd195213e267bc6e10ab133d63c487ff0f1533ce2e18bc299e305c40964cef87ca0fa41fc82ee88db11a4236801a90b3065442c81ff004e1c3a676c2710be921462b0848b10a1311e62387e90b661f2a623c5af0b6e1f22453c483114d2ebe4068b8d0c5d28062be8bae93c720fc39786e30d7615042458c471235143e2bd8a0089d3143c27443f785f2280c4f183f6961315d42b980f7161133ae2be851909f133a6000806a99cf153c3074ce581960452670c0f919c1338e2da85f299c303c443b4cdf814e08e266ec5b5115d336e5668ca499b31c2c66bc5b9135133562198cd3815e000a208c00b0821237e07c84d88b23237c2c8499f8b5e267c5044cd193521cac2fb4ccf888e331a666c9e309cd332e16688f89993111c1e085b1198f2dac2e54cc58a761dd2537ca6f0f6a10fc3e04cc398a61ea2660c39305aa0c2a65fc363068932f665c84330852032465dc36908fd32e61c5835f077132de4818433085203241b6847e996b03f452949b18b7226c2659c1070d56248a658c125038932be148802497330f045cc4cad81ee3192419c1d100c200ec08388330cb201da43cc879106532ae197833106ce0bca654c0f51095329e005815898cb05c40124553814608ea2a8c1db18c913fe062801a89f713fc27d447b8aa2008c2a9447788ee005c23d46ad8b621ab2571c5b515c5218e28588628d4f0744353466d83aa19b2453c1f5114d32962a289ee8e0715f43814c378b7e30da5efc57b17bd2e1e1008b8691db23b40124bed805e2fb2651c251153532860998156993f16bc5734c9d84e2326e2a285f4993307440ce4c97942e10a240ec1e90482207264ac3ad0a0e14ec37788b29127160c0c9828d0389123e247889290bf16ec42f4911888e24445044c938e42271a53fc51514fd32462d788d2937726ec2c74c8f809a084c0d64c8d9376162a645c20d035132262c085c30af1321e1388c1887db0fb44b44ad78af6186456b453584ae179a003c535000d) (ReplayFast.packedGroup 6 0x946f682e90a3e149473fc5811c4139f67218e19046539ee1268e4291cb120428187d91b662394396891d0fb939e63c582710f3939de3cc88d10f0d39d65e8873a9ce70f0448d4e679cce059a3fcc7f91ce307740f087529cdf04b473445458a8a3992736c57b0c1139ae6d987dd0a7a17bc395887f14e21f6a714c5831c45150e6b587730132150c3dd8e290f15150e3db85430e8934ce6998ddb15da21224ecc9d9003529564c5853d14a939a61cc839d0a01276612c85e68d3b276434e8df69ccf04fc0ba4e658f3609c43c44e63848229c2730c58d0e16397e43f8a729b6f1e1c3cc82711b6d397602380029cb7063c1258da49ca7063c7294e59835e024c0d44e119b7a1f5c3ed875d0f3235fc2d8853b02f237a47084e57815a12942154e558f72389c3564e339c661e2a729cc33046536663ee8d811b31394609581c496632cc43df4e4f89ce1dd2713ce270fc139360d781a9042e014a5c4c57b0b82185c5c449d98fc21f4c4ec87ae9c970ff461f4c8b84be322a724c039035d391e07b8e469b0f361c3f34dd99bb21f9a723c0ef085539161e087be9c8705fc0b34e418ef607a43d04e3f831a07ec0d449638f261e7c4b187969c7b31940e14e3b8b8210b421884ab142d38e64b487469c6f248439a4e358f6a1dc444687429c671dfc431878890a7031c4294e318bf60b1a4b5c96b15e9300e0688c029c5f285c07484ab0c1538b62ad8dbf9b7e1d72420c8410b1938ae111870e9c5319b43a44e27888e1f3a712c7bd0ef222343a54e23804a374e09281c5039a081c6e94e218a9e049c2804e17805e000a6f6c2e1120610a42518ded13ad383608e81a89be3009c0014def8fde1dca6f6cd7f0fb503a61cb8a168143028438f80e9013904c609881749bd72c6c177836d085136ee5028dac85e317146f583cd1bda0b4c16682cf1be20bc421a826d1b76115c23082e91b7a38346d98e21004a37bc2e28e1b0afa2ea42bc839d1c2d38866d98dbd04da05cc0b78b011bdd387e10881aa9b7717146f583cd1bda0b4c1678df105e20db417a85170a0638346dd4e1d89420e7a6ddc26d1b7538361e685c51c1e15ec7064e1b832615fc2bc4e17845e10ca113c28f04fa15ec0c482270af137ae178836d1be210d417982ef078e115c2308d110a3a145c70b8db31b7a09b46f4872b1b1a37ac3f44e178b8a0a3c13e857b0312385c3478e19831e048270bc5c5044e1a3a709c16b02cd38160c982389be3171470283cd1bda0b3416782f106da10d413685031c2e115c23082e91b7a0ef428f8e131be21f743ec858b0e16122c43f8a090fa5385e1788e15886a0b8428189d69c270a3c01284ab0a9a0e7a708c6f10ab5383e147882c9c1b10cc11785789c171e1c0eb87729883064c6204e09886a38226f8cdb31be13826281890b9b66242a6f6c0f91bd938161788e0508c210d4281890b1c0f16c43ed4de5831e3792702c8f905e1380e2d8852d0a762f4a113c22702cd3806619823893db160c4f64dff8faa1efc3bd87a119661d326fec45d003537ee0d781a903fa014a6fcc23d02cd37de3d78a030fc137d6388863f0f7137860fe8de09be7097c0d54df19b7a1f6c2e5871b10ca17cc3ee4def9bd6362a485c7d9121637a66de8de89bdb00840788a1708652b7630f8adc93af1edc4eb87d89bd7172c38d88650fba36842f84de990fe379e2e587da9bcb30cc0d74ddd8f0e078c3a24ddb8b8a20dc6f18428872b00941ca8c558b8a0f3c62a4dd98f62218c3f14999832226626e6c93f0fc1372e40f87ce96631ec43f182f907822cc26e1c79114061e6a6cec7750ed61dc4629876c85e309b428182f1078e370c2e28d61015e08a42f38de30852367413c827704fa376c6e684810962000c1ce839905d20b4c5d48d989b3b0bc41e385c51ac202bc6f18429090208a42f3822f014e370c13685031b3a377414b8bb11ada05ac00182cd05d20bac169801b02ce37645808523023a372a6ecc4810a06149408e87730fde37626eec5c5051e37726cec5c5051a0f1c6ce857f0af20b4c0014d9d9b6612041368d9c9bc70b3c0014de1831a06b253fc9db0f521d7453f87cc86330c646ef4dc38042370a6efc2cd060d374e017806a87ef1ea43c387d707ee1d124bec21303550bc648185c505e2179c114897d079a10c26e6c4a1004925f648188499a661714669843085e325f4481842f1b9a09b42818ddf1bc221246f182f1004a0b4c1ce8dbb175314642be8ba885e3140c6e982f09bc737842e281930afe378c1e682d30af1378e178851709c220a42bf81930b8a15e2424c5c5120621226f0cddf1b66240c13685031bc217144244de1890236726efc5c5120610bc6eecdd5004925f62e2890304da05cc0b7828f105210c421480af0452000c2f38ddc8ff716d44be47ef8fde1e2c0e8879c8fdf1fbc3fd4ddd85a637342818ddd1ba6376e2408dda9bbb12042818ddb1602140c3ee8db30be6369e6d3872c9bb736cc6ce4dd99b661f742f9872d113a16343ec45958b2a15e26ebc18d11dd3756255884892e70be44b94d9d8fba36742f94dd38a2e36ea6bdc7bb0fca0f046bd4dd1803e373e01184b09b9b0c6416682f09b9736cc3ed852d0fba17cc395887f0b9a37263cc82410ee5371e2968a3687ef01841fb4dc58f5e218c3f04dc381f203c46e0ca170855)) (q (ReplayFast.packedGroup 6 0xa400c3c710010e161bd83850de625ec45a4e439bfa344458c4de3878e013c6f14e35878e115c7254e319a46351a64ec5450b5e1f843c68c9d0f3d15162f985450bdd388612682329c2b207c3ef4e118c4a0b2a704c6e70a5138060c782389a8f064c6a347e79cf21f9a6fecd11120127ee2d889fa9bf716c468a4991932237526fcc421047537a611783430865379e12c882498bb16d462e46e58dca24fa62fc19718bd235e46b85f09bc734441f44823831e208a6e7c3cd085a10a40538341003537361e38d1107d2302c1f04dbb971e36ea408c811000536ee26c832709ad36762bb823a971f11646fe4b2588ae0f8241bc3e107d201342094823815e208c41b48b9832e22e2551c1611a2126461a1800291cb0d0c012482388660d8c700459582c209aa0a1c5c502850bc66c087dc8287208c178814306da26441e3851718a22c6c2ca843305de115c2308d11164a146421a8e1b11ca36f45d48c570a9a36cc3ee8de714ff29fc39142f185e2208c2ca8aa30b82160430780e90a9a339c0a18c5711f20f1c5c74d99815a009262bc3cd171f009405684329547050c55184611c292d0e3d88bc50fa92a8e7048142904716541788b430b7a36644118aa302860db417983cd1b322d0c47a85bd18ae140c70d8b8e9687050c1b68aa305e60f342ca82f11b322d0c2e08b89196d2d0e0a184350a0636cc3ee8de90a7a2d0c3eb4d9982862a8c70a4d9584ce37ea5b7c7b5075a1e8a545c48b15152d2e619818f1c992a8e5b7859502860db455185c105e239b430c845708c20f1c21a8e5316960ba46bbccd3059d2d2e6288e1b0fb636ec2d88dbd1bd2172c36e86f10e42370c6bc867116952a8e2e285950286115c1e382f11b320ba45514b6f878e1654178851f05d21714551ccd315452c1e6918232954710cc11d81971bc5264628b82f48ce7348c11b45958b2a050c20f8d770ce6209430882590bc519ce6bb82f10b2a2e240a1841f06da140c4c8847f002a033c06a82f50a3a145c3398e10932335dc2558319095a0bc42ca8b890af6050c210841f09020db421a83d908c60f7c6ca85170a320bbc628801100020094522854f0c322c1c5af8aa3013236f411b823d0eba1f6c3d487cd0f321e1c3a289910ba62dbc43f83ec9b2b35dc0a183df08c60f642ca82f11712108420f836d047636541748c2e9b2b08ec0cb81931546120429182371a462d7c1fb821f013535de2ca81430842107c1b682f11aee118417a85171b2923d630f88f49b2b140c11d819314c62e3a6bbc143090210d43ee8db3123a37a43954d758e12291e4328d64948b12ac25684f10049290e4128421083e258e12c8236921706346fd45958b2a38540a145958b2a0b4c1668143086a140c17484610a3e1494485869d9cfe20ba2cac14305e21336210841f059f30bc11d41439a660f3416782d3099a16540a18dda8b2b16f42f385e1086208b42ca46738af6186416388fb0c0d193e1ce85568a87128425280248287150c69982cf079a171421880a70c960b4c26682f105c2140c0a18b5f148a15ec25580250c9e19cc28e85190d3a258c6ce89cf831e15e24b1c69d1aee1b746ca467385a60b3417085030ce6145c70846739b7a148c008854f09e22c042cd859d0b2a04ac621818f0ee61f6c2d88d750e421a444b18e350ce61eda327c57b09020b4c16682e905d6386c2bc801b045a23940be85191cce059c2fd81490b4e100c1fb41438a8634cc16783cd0b8a10c4053864b0902133417882e10a06291425586190c9e009444684f10a72050c521851d0f6e1a741e08e55139e0be43d44a438242148c17389d882870ba41758ad70a46348c5218142948b150c69982cf079a171432584cd05e229146e785c5090200941ce8db31b9a064c3ed87dd148e08ca6e6c2d3059a2ea43ee8db30a062474396872b12f621fc6e68dbd1afe2822522c5431a660b3c1e685c50862029c325848105a6133416682f105d2291470d8025073a2ea46cc45439a660f3416785c50c96128401282f1099a2e2421880a70a860f345c482d30a0636cc2e284811c362e3c2be8579031e349e6938d6593161f72693c72b10fe1f6c63bc7731cc61e625c7cdb70fb9291616982cd05d20bac00d88e50a3205f423d8e67047a39aa472c5230afa15e41168e1902ce20ae0b681691601150e24086230a86086c0c08a451cd5150e3ee8543105622360c78b8e90570b4c3118481024223942be85170af208b441585a109920b12415c2f50c460b846b281130f6e1dcc3a2898b10562232472c5231cd60b9c11e88e493b3348c472ce430035150e311800107f60bac1f28d23138a31da266cd33099a0f346ed44f18b02349a0a1c143030238c20a1c1810582050c0ba44cd9a660b3c1e685c50862029c47285350002347402b82d30c96120416682f1099a12ac251802509e216042a78c211c4214045af8525024205a40958323064a0b9c2a18df9003513c628f852105ce006c12c817d0bd217ec73344cd8b8a23946c188e505e234cc16985c5059e27641e68431014e0b9c2f3822d047a347429a800100ae192c25080250902147c29281270a6a17842bc8c41098e13342788175029e150a6f6c2710ecd276669985c5059e0f3421880a713b2239268ec5e705d63472472cd33059e0b4c2e283cd0c960b3428188e50956) (ReplayFast.packedGroup 6 0x1aa44328ce30fb92ace12b818f0b8a364408e88251ade380429a836f06ca02b441484291566000a545c5ef0b5e2a2a466c3c111992a2e3cf8a8b0f19058608f816118bd297e52f87db0fba3b7c3eb4ab3956612c279dc7e1192a1eba6d7c7b91b5e1ef279ccc950f213cde0d58f359dfa3802274c2f909d13cce0bc8a549e631e843f487650a5a2cde29d8b3699db3c5c39a4ccb98be39325e2c50717892b1e2bf819303892a2e3f48d8f19d920ce4bf8b848dbf12b4148860887131dcc41987b70fba1f5c3cc87cd1b023bb41c4875d1516142436f4389951622fc1e087d712fe1adc73983f10a3a0bec64387870afe08242d4840b0e8a2ddc1c48ac6998314742e2800b043e102c6658cc090673cc42e286111bce14ac3eb87b70f321f343b9853b192a1ea4419875d166f142459b46ef875a280c28386ee9067184461c8a610f0e1d144198afd04da12047364de78b8a17846f385e29e631dcc3ed87b70f3235fc1e0852d17ee1c842d886549e5f102c77dc51d1df5287e2968a1f069e2aaa77fc5af1dfd3cb60e88b989e5705640aa81690265297e10a8a5e80d706540354d4f840e353a794c21b0a3a16aa793c00d187924163cc89050e893c9653087aa987315fc61c4f23924a1d32790c74d12d21e3a78fc40b0016147455f84b101ee03b45294afd8cda2bf45b44f1d83ce1ce261cc51d18713c6e1b583b899970cc46658332889300f422483d4816b0f0c05a48c79a72231a6cac18d1b29312e2db8c4a856f187415b4d5581f235522ebc5d714c5373e2e28dce9e33171445c4f178a12207a15ac255056924e60ea8938848716bc12142278b86089a609c58318251b6e27186da9b0716fc6c14d038b06340a509c5c314250ade1fd82b69a53132c6944e8988c23a2268ec5bf1a391b960f286e49bf316c47314dd384f208ca2efc01f1ba5175e2ef85d69a13006468448bf889222fa20fc41f1bf13a6613c888c902320a44084c578b8a315a729c0191ca529162e08a4492bf10dc4af4b4f8b7a2d3a611c4a9184539460c18e989c1f16147284d6f8b8a35ba4c8c5c11321258e2df89629bab17046ea4395872a31a267cc0f91c1d2e862c18ba098f3160c63c4ce78b7a33e261dc58119cd0ad60c68c3a85630ad4158449d8b7612725a9c5bf16a53c1e14c8f069727128c5c94e9388c23a4a62fc5c518bd1fbe0cc87ee9baf07e46eb4d3187320c1a610c57f1a6114d62df853493cb160461040e781ce2792614c1651851329e10c8ca69e2b00f422486429e2712345a1c10109712cc624589a689131f8c3d087d50f6214ec28382f914060eb45988b5712f6122424686f3168605e40034cc1881616a42b484291972330271cce390f113c461b285369e1f0e4c19846b18d621dea786c5070a121d52785c5090eb52026404892480270d6400949af8a820f0428389ae90f300ec0ea88789e1314b46674eff84e2074477f4e8b89b23a2c2154f079e02076c39b4f058c46102410e85aa9e07185c2bd85a29983240c66083289e0307440ea873a9dff195405e492f925e02f277ec029018a014a77dc21f0b5120f641e81aa9df3059429b4ef7806600041e78bd9086531b62de8465104a099c0b185e296fb0b54001402b82c633fc01581a8914b1874452402b8056014a554c26d18d91b6e3b8876b0db636b2380c1790fa61d2c5548b7d0e013406311840902260874680802118853bd629981429de7050c1f04ef182de04ca777c5410fd13bb62a087dc9dd7102404d84d10b4d3b06760874a8d631efc358874c9dd308442874ee7878e115c772c3fb07c136be3d18daf0f692d5e5ab84e4876f0e2c1af83b6935f26bc4624ee380de00da452c405114933de67b85ca9dc318646374edf8f521edc3e68d7f1b0225da050c04d042e100c0504ad988122b6276ecda10fb916462c886429db70f1c2308a309db30a1414380249daf1e4c3b489390e753b5606181189da728cc2f3499b85f6266a5c9c45b0c262e4c5184e899d123a4a768c7810ece248c39c4ecf823a38fa766c1fd00d53b2e1cb85549d93186c6374c238c36308a763c4351251231e0128069031a231a762c0eb01ea027a6f9c20d1be53b0e0c182c09d831ef449287789047208c0014ebf8b820a446bb4ebd86c610ca55ac24b1cb62ad2667c3c1199d3aee27387d69ce739cc3d44a6d8b0629b25f8c7990f9a1e1c5f887449d731e7c3e9878d17e21d2a739c7d71ce61eda5f8c10717e1378e00a8de29d6f15ac0d54995932a1f7275ac4610b7a3ace12b85e49d631cb44bf8550932b1f644ca87d69d5f2c146b0415182c205740a84ead8f3607a43ba4eab8c422562754c33f06820c2a364c26d186d115667f8d108027004c36484549d4f075c0db40cd819603340d54ea588b20ed42694ea3880230fa577c0f915dd3a860a183729d3f00e43214d298992044c6944e9d87821e0274dcd2304f20b1a74cc20d023a054274bc9751d2b065c2bc4e93878e0f824d3c5b5134d3a46129811d031e06a2747c21902260b2a6b7c18f1ade006a6ddc2670bcd31c600d81111b752f7622c8372848b09146384b25878e0fe4592424384862f72746c0e71d17030c08a4e89973a10045824e8783e607d439a4e85808e2e72741ce090e15265629e850313293a0601084a505b539e6375872e9cab100440048b580ce)))) (q (q (ReplayFast.packedGroup 6 0x3a9469189c502620e0426184050c463a946918f290bae3c642998dbd16521dcc2e285a30b4e31c410e880900da10d452084d3076639f401248098f6e1f6c3ee874510122822452c3b5160d062e1298238826304c40c58f3c88f714244b24131831604c41c084c3114a379c50e826d0512273423d8dbd1b6638743ed87dd150e1cac43f8a09086a0e540014a1d8afe0e0426181ff114a063c0e389971866094c1da811f143a019c00182e7068214cc5ee418b82620e0426184050a3a08542d5861d0f6e062c1368db31cea1f720c5c1310702130c20287b7197a062c3ee851d080a08542d5861d1b66063c2998dbd0f0e17147328a870e5621fc5388a09047a10d46c889a3023a02bc0018d6f05ce2ce61da867986820dca0c5c4050a3a08542d5861d0f0e1fa43cf83c104e236cc5664131870204c4136818b0b8a187422d85e50bc2347c1148365105210c2009c7e90f3e1e343bc874b10f21bdc11f867910da3b040098e248317062c3ee4ad98a122f4a0c5cdbd0a7a1f6c2d785f10e5621fc6e48a688263130c1c08ad902622ce43c387db0fba1d1473285af150e1cb44bf86f70ee504c656c8e9b1cbe2b642e283810986187422d85e514c2096423d818b026121e63cf827110f138761d982ff11ca387272fcad90702397c74dc7b70f0e1f6c3ee8e650b5e39d61e08acd959a2a1a72fc54319d92b661c084c3080a32f456c8b390702101465e81930b8a397a59cc5c5080a187422d85e504b6347c1da8b3895b3064c2e28ad90c3a397e1198e57847a26f271cce750ef932f62bf8cbc9c473bf411c44e98f521f5c274875c91ab16bc2f988d514d126862d789a09b3b000c6c4cb8f1b9d327e030873a98db367421649af803e008c2e28c65047608cc0a980a70b2921e63de877910f21d2a4d5ce5f0e55130e1c089af0942129463686231356130c22c8b8f004a2b1e0bf8e9a93570e044d784a1094a31b456386230902328c01287b70f0e09e43ed87dd0b5e0f0464f89ab0e89327e3118f05043a044c2048c430a46053c1644ac78c462ca413b820509920b245638169004931b61c089af094212042e28c6d0842116c3ed87dd193e064c4e6823a98db26bc2408c6d1b12388c3db8db315ce2812711c9af090231b41c084a10612171430e85e50bc2347c1b28c5507ee34e42b385691596000a69cc40916f6148c2d14c9f8f6e327c64e4c6d870226bc25284a1090215fc6c48c6d004a27346d98dbd0fb6247471c872d1a7225ec72b4c6d935e0e042e2861d0bca178468f8365090236240c9857f0702129425085c5105210c41148e23196231b26c4ce451b1138e648e872d0e5625ec43f8e389e6337e46d64f1f84963ada786c8e5000526be1c08ced0f6e1f746d987d7135e1ea26b3cd670a513b7e2d788d69c7338e46e14e6584e21e6272bccb1129938e654c8dac9bcf02b42e28d63851626ca676c5c50c3a116c4ac8de71946096c68f836b108e13642698e57081204524decdbd1379333e13e860893f71e4c3de89fb0ed9332e053823699931714010801f015a000c62b83630ce5175e30f85d6998704940ab44899e0e1222660c331065e0d9c1dc4cbf8c8e12ea65ec20916d932c6786875f0a2a1eaa244c271091132ae2198cbf085922ae3cc87cd0e8a1ea408383ad115531ee19782d3195531b63fd87d69567064c1448cb094bf07440ec874e946f179c1b98d1e836f07440db4a1f88ca283668f8c5e915712ec45589a6940b338c4d38e648dcb142437249cd85120a2c012498382da055a244c9830be10e061c0848911ea1edc3e68dbd19921f6a47ac27d0c32175e2eb8ca28913122436fcdbd0f9a1edc3ed8db3199d12263e687b70702187c65188f5104a057c6b187dd0782187c651843509161b7c10e85d704da3374244872d0d6e38e2244c21d0436122c66e84890e5a25ec5068cec8dbf187c651843504a20b0c165826d01fa122624589cd19b9108e1e089690d6a228449c43898b8a1b7a1c0c7b707020e2421184891b7a281450f87ce940b1f343ae87db1e2e111c50249bd8fae1e643ae87db0a1205e42d8853b146d0e061c087b690ab2fb411d4381871208542118489031e17144de83811b2206ac08e8d6f1c02005c0568d6b1dfa0464529885487030e2421184890af6105411e8380943f33243f04381878236f43eb87990f9a1e1c3ed8855088e174c2d886ad11361c8c20589db0dd61d145558a1f070225ba4dec28d111612240c785c5047626f47148bed095620a465e8cc110ab1f5c3e68cc30fb512260c785c504ae18442f185e5146631b46654423871217142118dbd0f9a18a43db8db30912297c3ed84470b961c6c43288551e621f8a52fc18f03fe15fc5ea870f11b228745f681a7047112263db87cd0c52297c2bf84890fba21562458c9c89130f046d98acc8847122479e84890712063c211897504ae171470080a71c9a30dc13687b7023e058c29a843518f600e432186a90beb1f7443289f08913108c270838904ae063c2e282151b2206ac08e88251c02373c77e84811e3e01cc2448c370a7a09b42fa872d0d6e39ca211c38904ae317c1c48257031e171455987b71c02029c726811f186e058c13685350bc610d43e68423031e23f42cc870f00723b7c321848b0d521f8c3b288551e2d3cf63eb87dd0eba14246db4edf8c86) (q (ReplayFast.packedGroup 6 0x129436f405782c2004c02a857d00ae175c13b8279004a193c1cc8ba908b9015e41486df00aa109428c85c5155a048429981610026128401282791cf6015c163cf190005015e5c781610026128401282790c4617142128533028636f4281848110560b5421880a700360dcc2658057045a0b1c0bb8a550fb920ae13c85c5104f0b7c21384c9868219ca212c0130b8a01542be845d160213242bb8424899301542be801308ba2c040128f1902d204c40b0800309620b543118827058e13242d1482780aa15f40b085c51a461164547843090131e7c138878c89df3a741f8445d87320e7427b416180aa15f422e8b7d104e01542be845d16fa058400985c51c3613bc00f80030aae20ac4048ba89057171422e801302c213bc02a857d16fa000c4fd880985aa192c2328d1f170113be02a80130afa2df447e80030962171430e845b12b2347c116834108611176414801300aa171455684811b66349a0b4c16d02d213e20b0c0130b8a01542be80231cd20e641ce84f70a3220a442240139012015400984df0aea15cc2778623110a21342e280550042000c05788b918d2058413b845d11f22a5c41580111a02016477144ef80aa004c26f857309de213636b800289df202467680550026137c2b985c50042008c00180af117231a4219826d052e0e5c1c989a10a0614642778859109926862be84fb0376169426785a8920b1dcc3c386f70e8921e63bd878f0dee1d32426c8a50fb636f46d9884d0f421dec5e98764909b17c4395887f18ed20ae1d98ac6802701542e2801310522024676857d105614cc0a1880f185e15e2415c80900aa17140098829004615f404a8111085210cc22c80af00060c1416f84f7072220ac422ce1b025920ae2be82f5080a0cc40a085a88d633c8c3df419d920a1eda009c829101233b402a80130a6614642e28aad0dae0484001819d1b12006473d824d004a02b471886b0833b202467680550dae000c00985190b8a2ab409085331b7a140c6d9819d00ae064c3ed86b1015a00944158435171e059c0bb85cb0e46276c452855a905717146e7842902ce0b5441546b18dae000c28c85c5155a04846768533086610b416a8b8f138a384c11b419d901233b402a8dbd0a32140c6d9823d00ae211421a87db0b9e1c8c4ed88a51c59015e02a85c51099004e4048ced0b8a01542be882913f62ab436b800316720b54180845908ba2e3c62b843300ae007c5808a910a66004c3118e7b1a460d740904013901233b429980550afa13e40b68539171e10d42e28829155a36cc25a841516c608cc0b38193024235ac62f800f02ae073c0ce8dc90fd21e343cf82710025067635888790b9e26843908671033a37b476b487990f21e3262fc21f1dd52d8e02a857d0b8a2a3a548caad0afa05a409385330242059c547c22d0af128362f6898a8daf171405786d718d10b6e54882db002e2a3a404c5c500aa20242b984df000602bc634843306c6283423fc47f01aa317a506c5c5101215cc02a84df000602bc2198c6906c62832559c21d0e05276629e8b6290132764011880900aa15f4638827715660e5c088839317512ace40489d9105201542be8c6b0b8a10cc0578ab298e320244ec85c51052008c0108e1b052d31ae41485c516fa23f46f480028daf3af436b4bdd84f609e401249d993b21b7a580c1311152212c27c49d980aa27644048b0100a92d8e2da85291cf227ba580c57d16fa209c2be8b7d16c6171447e8e1b045e10cc00182d5138a05cc0b78b0096fb0f3c0cb88fc96c717142be8003079a23f4117843305aa27ea5a5c06d023603ea59cc5c5085210b40568b7d02612ca65488236958f0c0c67d4ab3956601544148003196e203e182880e956733f402a48099012175c36f4aad831e2132543c61f110929c652487a69483187c6514a1d804600841e688e50851202602a8f1919fa20224fdc4fd09ee05c42ab48099e3220224ecc9d908ca1b5c67e49d980aa31a467e49c58aae2ea2404c8270b8a0154620880892af14f43ea48a58a7a1f72404c7b70f321f343ee85b516c61e1a26dcc690005130e1048a94826313f463284f682230e5c1c984f6812b13e41cd84fc80ab01541c084a317120a442e0857b0c2e18144258b7319da044420285a30b4e210c1d984d309b614cc22e8143022a02541954111870201542518ced0b8215ec30b860517120a445b98d390222210c1cb83911d161f6c21a845908ba2e3c77b8b4b023a324c4bd84e882230a342e084a30c0a0a441368843072e0e446de8e8b0f321f6c21a877304822fdc3908671026204443c08a4d13f504c67838f1c822332646ab819a81af08245594055870204c431184c3080a3ca42e28055031e2a5c12582111d3234d416581ab0226388a02ac3810262188c06b84c3080a015413d8279004a12841d984d309b610d40898dbd10121dca06bc5c512ad01561c081310c46130c2028f290b8a175c29989c50942129401280550ad6035c08881431ba6348c22c837309ba3aa469441118c4610147948f051e4d035e2e283b50996348c5638cdf003501561c089c5094a04c431184c3080a3ca42eb84a1004a14cc6de87730b46169c0a1821d1012003421a88a5032e386402a80031672276408880d6914b12842e288a5155a318c63548a5914a0caa4e2c1310702188c26184050b8a) (ReplayFast.packedGroup 6 0x4840cb80af17720092090c5c1078e05cc09084ad090219b42bd882f0a9e0a3c27880030c22166c26f8111154205a417b81670cc60fa20b3c5331b7a23dc21a8d1102ce08f438085d30e4a27243e689870f5120ae2bd83c70b4e0f842ff841f032e063c6a848018af614642d285fb004a049c67584fb09be34c2113c4ed01962dcc41585c1078e05cc38f85c1078e05cc276866d10022e2400a8b4b00a2089c21a8b9c81972f7c27681730cda0f1c20180cb14022244256801116be310a113c6110a6615ec090885519fa089a42acdbd0b8221525c4c1730b8227fc2bd8b7d94ba2ce61c48024905705cc5ef866d0af60f1c28c8b4b000620ac26f86df08c62ce25a5c3c70002065c0578ebf00de31a41ed80369057170400184df10560a440568b4a96e7032c0b983c70b8228045b9871f955a1c7c67e4b73878e0f9c01c83e1086a3a4c3368dbd09da1f6c3cc8a9d10971dcc120884a81972f7c27681730cda15ec1e385c10806280474983e11b7a004421a80cb1d8a215630785390fb618ce3198b628197032c62144ed89da215458d85c1078e05cc70d84df18a2117c424485583fe082c0b9857b0b820a3442a859f14ba0e245b9802490ab0f1c78c8d5089db1704276885496e70a4c2784b6391ee38b242ac57b051a064c42a81c689db15ec1e3840315b616a43088533028613b41f04b498ee2261c3b544ed82e615ec1e385c1051a386c0c9841f09da183a59bcb4919812a960c9841e937b0a4c30741e583ca1cd2400c3c71c8505ce0b9861110021f6a498c24117ee0744498484d9962281c3af48018cda1e6440081730c2219b42bd85c107fe213422a8efb135f37244de484d878e3a5c1ff884d1aa2260e174800291b300e421a83e4909b36f40c487d7166e1d72065c1190196033c1f2484b92622fda400c7d702e6185c3e687a90c2236f464a46db804a31944c1445588060f1c61f804d042e115420182171002050c2d443ed8e4221fc35b83ed157108be296884c83130ffc44d41738cda15ec1e385c102e6008401184ab1cda181476d884b0a720e441cb8429086610d46888457051a08bc1148dbd0af206241fb86db102f100c5bd46db960a26bc1ff884d0db63cec3e946db8db609045fb87210e4619c44ed8c991af10fde10a8e9083133b6c299818902ce048427088d9001a0fdc1ff8aa487ef1f5c6de8cb10f52205c3e641738af617040b985551a0a18120b9c3f702e52c06627814287ef0f1c2e084571dce128c64b41738af6170450c866d0af617040b9860907ee100c5808b29969e3a4a580c4030b462dec1e3853302860f842108e57046d26be2d183c7162e3bd41f343f782e615ec1e385c11e322b1c4d7857907ee0ffc2d185a70a66050c6a881a307cd0fde2e0857b078e26bc2bc8173032617042bd83f70c112b5e60a8236935f170400f817318ca3c64563857b0c1215d46098ad7152e170400f817318ca3c6456385330cda15ec304857518262b5c00783bb083e08cc11d8427135e1a8c7508c32935f05b40b989af182a050c5ce4ad798c60f1c006853307ee0ffc6608143065621141f04ac7878e118475a85e5169e30541f443f789020fda54bc3ff0a3a168a548c3c71c762e7236dc6db0ee921363cd8f390f2d19b630c884d0cda29762e084ab115919b62e08619109a25d4336802492eb0a14278484d909a25d452e4a8f9806014252ec3c70af621342e08e94909b15ec2e0884d09562dca426cad7109a19b430c857b0b823b8414182050c0e2a9c71e484d8b8215ec1e3866d15ae186401282850006182424083f715ae0ba41ff8ee91aa119b630c85c1095a0a1c736447f8c3a168a088c11105aa04c216dce390f25067602a857d0b8a004c0ce84ad05220e245b98b890c2202b414884ad0042171411d818f05b608da0cec0130cda06741468f19002619b40ce828d0326171402a884d08fe12ac0128ba10b3a13c2426c66d033a004c02a857d109a12ac012854f000604ac416c4df09f119b600985c500aa15f430c827d16e613c4416419d802611fc2558a5d002611fc03880550cda145c28c801109561714012828f1052000c27884df0c22166c2ce8aad1b561f6c6e48a730e4219c40ce87728cdb004c23f84ab0cda2976012828f1e31271610b87028cdb004c23f84ab0b8a01543368611004a216614784f08cdb19b4009847f151e01c425585c500aa15f4012854f051e20a40018aa11292137c16a84f9155a049c0088a5d138a216252ec5c5165210c24e2c0a714ba26845af89c4951f004c23f84ab00aa15f40128a1f8a9e000c1808aa088ff0154336847f19fa19b423f80550b8a004c4ff80250026171402a854d1052000c4078a0b196d11fe02a85c5002627fc1e780af18d20094219854d067e282c23f49ff851e30ea380c79f0ec61c043d749c58b3e025a4d0c0a714ba046404c4859881e27fa426c0130b8a01542be8cfd105521161b483b89057000c36f8b011876009236fc54d060a13da336c0131712171402a84a30c2e015e45688428027171402a801300ae137c33680ad01f20b3a336c05500ae19b467e80131ba20e5402b805519fa287c36f41b792fe06da336c05500ae15d42e28cfd015e08e40098481047a39ac2e2861d08b6347c265c84718a91096336874282c30db417a40578026015c07c81610bae))) (q (q (ReplayFast.packedGroup 6 0x244147801f0046147c3f6858b0e2220fc18486db09d10c263078a6d0ad62964184422f845e1e7a415c5110f5513ce6d887e4845b1fc42c78711107e37dc6d68dc3048219ba0d0c0cb02e61fb42518481034210d423087d909e6162c388883f0b6237da0d0c0cb02e633e43f684a30b8206842fc858311221fb41e38837173a0f8401c8413011e024c41587d91c66162c388883f1bee36b40eb822d0cde2c8c117482b9946179411e83098fda1f642c587f10e161c44450883f033e36b20d0c1730612068416984e0834305cc1848575019633e43f684a3095a12ac1e385c1106e2e741f08039082635340498091038e20ac6de8a191c66162c3858711114220fc6d681d7034120ae1f084131a9a15d40e388370a3e25743038ca30bc214e436d852b1055257630a87d9106e1fb42c587f10e161c44450883f034236b2184c0cb02e633e43f684a30b8225742fd83091123291442acb530bc90c26065817319f212ac3f684a306120f1c2e0883710aa36f450c858b0e161c4443f883f1bee36b42d88813112208ba4aec0cb02e61fb4251895d148b36f4522495d8b82181c4ae8d61014e2bb462a80cb02e61fb425180031a3a14ac522c9eb14331eb43e88c950fbd27ae2c58711107e207c3eb495d81962154251862d078e05cc25583090b822246448895c931316c438e495d9d2e000a448c3c7104d21560b984ab0612128c06583c70b822e7c7498e970826000c02582df084e0d044b1801a909702ac655460d8c1a1f6a420cd2f0b1d20b628887a8905723dc4158d9f0fb120ae38889db16c520063b189650f3d1b7e3098eda8d3b16042a7812709f2048609084fa89e736f427987ad0fa22c843f244f38b161c2c43f85cb0fa626243d744db86ca179a266c4df101e009218cc28f099905d626f82df09e605d20d1c389052202b40d14173863205cc1e385c109b6050c58d895d0a65136e18c85c113fe0f1c26d845710e218ce2148c69015a3c3226dc173019614942e0831913fe16041e3863309b61184509854d1b3232aa26dc31909b519662a680248c67170418c89ff0b02032c1e3800109be203c62b802506820e2414880ad085a08ec6fe8461031e18b469181830c6505fe126817f05810c6625581730196149432c831916021a7232cc82f0196128c1e385c1051e13c432c86df000602bc5488c5b07c11b7e06584a3078e170414784f10cb220dc0b98525024e153c09a8aaf0902140c26f8e7f05ee0b5421880a70dbe27945cf8a37188200e4295817502ee05f429b834b0d3e1fc42c5870b11421c444ed81a10e3f1dc44a2876a8d3f1eb43e8879d075a251437986f90d3e272465f83128dbf14cc31683731a460604733801a8cb3117c2308421034719cc3164173878e05cc0d185c113fe37ac58d83d918ad068e0b98581095612b45768ddf0262137c0d1884887b3160426f86de82e705cc32c83d88e0329b414681930a9a2efc01246598b8227fc22b865910e119b653b858a87b317040b989ff078e0f6423088770cb331a4056899100490f660b980cb07b20f1c2c08a130a9a17044ff86591b3210b232cc27d02e6032c2c08a130a9a17044ff845f004a02b4339463389da104c6a844ed821627aa1ecc0cb0b02284c2a685c113fe18b459c422d848221020b9c17307b209f406584a3078e12b42c085c1173a0f842098093011e0104417800309be04442bc8169086208b416043d984fa170422f84210ce505ce0b983d91d2505ce065817287b3032c251841302e611842c084ab095a128c06583c70b820fa402083d9155e16042fd80250006137c08884f9146e049c295879907731f643d487cd16761d720c5c7d90f5226243e641738b0212ac25684a30b8218b41ec40cb8af6032c1ff81730a2e168c30b8705078e17040c589ff077200842a683031a2623b45368aa1025a15d426d80031df60504057806f065e0f7c01b43b9878e1b5c4c183c707c2117c00183b906020ca20c5c5c1078e05cc2bd80cb07fe145c2d184ab095a17fc0128a1f032e02bc20f8d6107c1032e0c58b1b019605cc2bd83c70b8218cc27689ff1bd6137c36f8c5689db032c0c5863302e62c6c2bd84ab095a377c0d18c5509d918ce2ce8143169e14ca276c57b19fa04c20d1c45f08c2314429981430261062e2e083c702e6032c276866d0af6062c4ff81a31d260f841f38dbd086a196410f8041171204b42ce87db0c6614e441680028cb30f1c773818b03460f841f38039086a19b47498dbd0196073c27681730b821c0410a8d511e3209b438f878d0e961de437b86591d711c7e42587988e0308845568663808e33f20d1c1730b8227fc065857b0b3e2df20c5c3c702e63b9c06584ed0af6198c74983e107ce00e40c58455034633e452241a3884210d46de84810196073c2e085ff046e08f40d185d30fb5068e39087250ce227240cf8b4883170f1c1f084211a220f9c0b9866d0af6062c28c82150b4635442ff8197083d062e2e082210346062a331c4ad095617040b9857b0b3e0f661ec854f105d0f6650c8024844f063c0c540cb878e032c58d866307b2376c6ea8ddf044d198e2bd85a70b52184477a422782e62c6c2bd83d918aa20bc2a7828f000629142cd8aa082cf0b54550412189be0c1a065c0cb044e20ac0b984ab095a20042e083c717be1c7c25684ab0b82) (ReplayFast.packedGroup 6 0x36fc09b42d99e32287a153c5030d3a23da061c0c30a72153c3ec822f8fda05d62c588190fad030e2e0828f000e030c2c085f90b0608bc5218174845f36bc279822f1c6637145e6897882eb17942f0823d0a5628643f687870b161c4441f893d1b59030e14789490c5a290c061800709021f640a6c7ed0b161c244658e7281870a3c78c84ab095a20a40a6869d00220a3c4a4862d000e103455784810b82000c67e80c309f204446ef812b086201c44d08a3711ee14ac3ec858b0e12232c1dc82da829b0a3c2e0814d0c5a1c6430384f3045e160c319414d829a160428f414d851e2abc2e0814d028634841b98679084e35a4001414f8f4622cc3dc414d851e25242e085db029a02bc53c414d851e25242ed8829000e000c0a7814d0a3e00644b1815f05ea109c0ba414f851e1704665414d8a56140c003840d051e12b424085c10036149428f8f1106960dbc09a8cfd18820b7c038817505ee05dc0a6814f0d3e36ac2c587110e12276c46584ef0e3e157c5b787cd075a108c39e422d8a1a1632112c1291a2504562e080ad05222d0430740c38b022a82019cc291a0d001e00383c70b8200cc22b84a307f221c436f84290a66089450b814300420ecc1c984d309aa0cc430d80c3022a022c352422580662c9400341a3832206aa0d0cb7501e2183a065c219151900ce06587d90b820684019800703460ba41848d1119a6089a0d1c1a10b8208b468881a3015e089a0d1c5c10342063c1168d1104a62f0c0d1845f0196089401982a70fda001c72a80251022000c2b382d90b16284c38983910cb60f8c08e8e911916379471f81cf00722fc2116c0330342063c1e385c1085210b474280ad045a094c78683198b822f0a116ce850459089601981a10b820f1c0c7846110ee095c21480ad04660a3c4728224854f063c06583c70b8216044ff8c8909be08945098ebf0cb108962308e850005068606581a10fb1068e2e08291177d06860d080330346068423087db01961fb40d084611b7a10d464641a388c2117c06585c10b02284c2a681a313fe00920d0c3c70b8200cc21680a718d2001c6ed82a68067032c3ec84ad095600942e080070342180c30083c70a9e0c6411282e915da00cc1d18430806700cc00142258632068430182250747063c20f42258632032c2e08007034217ec112854f095a378c72a816d0c0612ac5ce8e8500722a9c0c78ab507450c6606581a10a9e170400385fb0c0614e4306842105d20c62210c7ed044a36f420e842108be10d41e38f19083e2a9433982370aea1fc4001823d0b1a0b7c385871105ee21fc41f85d309ca1f82306c1a10c063c640038983034217040038603078e0f845ce8401160a2b5a112c4611d6a17842f282251df106860d084ab095a18340008319004918360d08461083a001c06583c7130610d400186470fda1832323ccfd0b910d666dd82671a0d0d561ac8355096d172618082de88a716046a443e38a42003419641a1895a12ac0d0802487471fb42c587130cb618b46818d2f17e10c4667e8c888343032c0d082c78fda27aa153c3c707c2302c5ce41a183420a3c00380cb0b821c6431682c7078e0ba418084df104d06860d0828f000e170429a85e71a3e096412d82ed1e3237320d0c28f0a6628cc61b828f0956001c2e081a1044a0d144244225878e0bb41b28e890861068600082e91b9a3a244b141738b0626f2049c3c7085a2c145ce409183fa071a003c007034202440b9861b0b820f1c22b842910e209f40578b8b0c1638bc1cb855507c20fa40b683fd0466092c54740918b820f1c0d0800708ae10a419a86df02e6032c04887ad0fbe1f942d8853b0a5a359c50140918b820f1c0d0800708ae10a419a86df02e6024471a8225054e1eac29d852d01261ffa153c1730342001c36f80911c6a08940c785c1078e115c2148335096a032c1e884150622094c1538a6d19e63b2a153ce331a5e210438587110e2621fc37389db107e196c6e182a714e616c44e385c915550a9e3a385110a5a275453980610182114c1d4855f109a0a9c08e8e4900ed0c460d080070b8221c40578d9c844b1f843d7879f1bee1d2c285883f0e22253a048c3c70196068400384570b8221c421480ad044a1fc4048817306220e8c3c8876b100a22046fc43a3878e032c0d0800708ae17044388429015a08940488173074508962c1819314da0a341cb80e918ca071471481cd044a02041fe83e287471fc4188850b0b1a1c2c388887f107e3cc46e143118b621e6c3ba852d018b090438e40918342001c36f81731b89001e00380cb012205cc2794007812206840b980cb078e118443b80c50f3a1eb43ef85070a761f441d68461078e286417c8a030a5e2d5c371897b0d4227243798311178e0b843238837173e12ec1d18b05091a01cc003409181960244230843502e61fb46de858b0e161c4443f883f137237da319c7f10b1e1c4441f8df7103a36b2274c011012d0c261e38dda82ff14144154091834202441e385c10c6610b2049c5b11d0502460d080910b820f1c2148023142e032c41b842d0dae0a145ce83e1160a024c047817f045b373c00140c58c2a3b6a048c0cb012218b42e083c7034210a40118a1702e620dc14786090b0608b2048c0230b820f1c0d08429142e10b40b980cb173e3a4c01c80c500520a3c61b80510126)) (q (ReplayFast.packedGroup 6 0x5ce0a6822f02e6062a171c291015a2d041c4418b8492062a153c569072e10a422c8b068493007425185c10b022974657860882e709240a68025003a128c2e081730c12116c5c983971b5208a44ac4249803a128c2e081730c12116c078842f108e3a02117c01d0c261f6a0a6c007045e170400e84a3029a0a3c304856b046608f412487bb0b620f045b58a728493053400e84a3051e1704304856b046622e4124824d1b3909260a6822f003a128c14785c10c1215ac119858304920a9c282823d058f243453942a78f121e6c2d8852d03ba0a9a124c5810a9e1812117c14d003a128c2e0828f0c1205cc11787e482e715a400e84a308b628c20a6c5c1003a128c124817302e214e41498583029a184c30d801f032622e4449823b05f6073c2ef82c70fbe1f943ce87770ec216c42968ad8858f0b1c0038dfb0f721e4c3fa876d1c061d5a163c9070fc10926124801d0c261f942d8861b0f3a001c3dd82e307260b1a171c5b1031e2bcc3bb87211bf109261248786854f0a9c38e42c794e60a9e11e831884930924003801d096a186c309814d03ae0f046de87ed0b161c2c388870910fe20fc46587990fae218c29d81dd0b6221741908b3c84930074309822f829a062a0ebc7bd0f021ee43c987f50b6214b40ee858d10c614ec3858711167a21fc41f899b0641053600e84a3029905864ed8800803b001c0ce801c822b1aec1fa40c3815a32aa00ec01d01861f942d880070f763c243e840c3822a075c0b080c30b820a0c2c1860f0a7208ba0eccdbd0fda243a0ebc007003a04540b0841506ee062c2e0827d03b222341f1858f0b16075c67a41d987821f3c3ff83110e15062e14f87e082c3007408a85c101861604153827d142622e42a68025015a33246364115822a1f620a5c5c1015a0a4411a4115822a1fac08a89ea82930c842ac41158b82007431680c30b0222b41538b38803b030c00e86150b8209f4304856b1c422094651401d8fb2007408a828d186e0a7c15380c314da15541ba83970a72001c3dc87cf0f363ab43ba81490fda163c385886d1e2a1c444ed814a8293163c38989c91e2610d46ea4115803a05243c5879d054e030c08a8161039e1fbc0ed81d90eee1d243b0818f04ae25f401f81a9023a20944c8416181860a9c00e8149022a1f7c3c581610dba1fb440f416182c21f7c3f6818b0c7e19f20c5c7770d9206d20b0c7ed0fbe14ec66680070f7621b43e883750fbe0f04224853b103e25ec3798160822b155408a802482c30f041d1814b901a052c297862e82972ebc2ac4149858e007606185c10b02007430a8cce812306340348090803b030c15385c10e02007205dc5110a261d5205cc1070e7900761e68291054e19643ec83cd052202e40a5841f000e0a9c13687b70b8e162c3848715119618ec0a48199004a1e1c3e687990eba36fc1ba83c10746077457480bb003a1a141244149879a0a4405c814b083e05220a5c581054e030c00385c10a36009447683d9060615cc1948cd48173052c05c82a7079a0a4401280c307b21704414882282971f641e684110293162c384881b04da1e1c3cc8c190ee502e6003840d079a0a442e085250172063c12b8239031e029c05781191afa05240a581ab18863bf205cc829000e0a9c06183cd04da0a4428187b70b8205842168433086a119447289d7068a1f343ec83750fe2162c0c5870b0e2a21b431d87990f5202e424682e31041058614880af004a000c00385c1143a0584266441f953e1d721e6c5c1083e0f346bb441f8b021704061860f0c120a9c32c80ad085a177411b4411905a1f62153c007033a0a9a1f1c88117210ca64818cb905b2104419441d783ae1ff21dccbcd0ffd0dde3da83770f790e8e246868286ef16c43dc87f50ffe14b429d870b0e2221fc37389db138e2aac2ac844b089a0ddc19d434f83ba1fda17dc18d038a3b340e642a78fb20a9c16342d999723562153c0c3029b17044ff40c3905e001c2e080c3029a015430c8974829b030c2408007082a0a9c0a687df05b21f942d887bb0fa235ec2968b9118a61c8439186b70dd62c4455582fb069d05361538481029a0e8c1dc83e30a0a144c3e787e11c4e1d7c5c887210e4a1a4435b889d1392190c57a858f097200e403a805b039e03f452d874687c7162c3858711107e21fc6e58b91103e1f821dcc0c305b31854142825114862a6a0a6c2a7000e12040a642a78fb2030c142858109560ee42c5850305b20a9a1dcc3a301862794385887f0f9a2e443ed43a3800e1eda1c9caf30e410c465e587d28187030c184c00703390a8e55e8a068187030c3ec429f97821ffa061c2c70186153c2c0828f031e2524414862d0d9602bc18840c38fb2001c24080c3061a0c2414782a30fea1ff428285130f9e1e6c756875f11d60f0438587090e26228440d88cb13922bd402d83b91446041c3a38d4f0f1206d414f8c9885470c242c58711107e0e4c18480c30b161c4441f8dcb0546207c3cd42a38746162c388883f103e1204147830d0b1607a438488cb15ea016c1e087131392206c38889db07720e9429f8a2313ee157408382a30ebe1d1c0da8d4f0f110ee658882fd0d2e1a6c3188aeb1e250e8e0038df50b150e4e6628e4e86131f64147858101860c2428182d88613030c147858105b2146c56282f58b1604de38886670eba) (ReplayFast.packedGroup 6 0x1ecc1f78be885671eec3e38d1705f6120c35540f58106019406580fd0016086404e804d007223c424080f5157e140c28d851d065e1f346cd81d98e161c4c43689c905f612e453787bc81eb0194065810b001623c413f408380ca032c085800b0432027401f804d00e223c4130800303b20acc07a801b023a060c6538d950a36020c13f42b385fe09fe257800709610766005821900ca027401f804d00e2000c065810b11e2076418082ff004a2e1c13f80070702339c4ca811d1e5509fe032800b0432027401f80030196042c17f802504f20194065800b0432027401f80e70d950766005821900ca027401f80710006098447880f50036047459a40f585ce0cac1d88cb91e360da4185408380460e3c099832b1ca20b9c00d407d86e211e2038c2190092043c53e406583b2147428180830432002c038806900ce063407a838d0072012403e82b300ca09fc19482e10f6e1f641e083d684ff0ecc1da802504fe0212194c00b01060764038818d01ea1474281805b06520caa159c261121637c408e814700360b041738d4505fe2a22032c38d00fa012401c8071031a03d4033806503b2147419785030106016c10c800b069e0acc2c182830742000c463808505ce0bfc195438d80e2063407a806503b2147419785030106016c10c838d14f903d6041804d1a1a0f9c6f9836d1d4501c604180f519020134686810b07ce3a8c038836d072503d603281d90a3a0cbc281808300b6086400580f518860e3607e811307131f341c487bb0f6628445ac43898f9a0e243e38d17090625b45ac43898b161c2446583f4869f1edc3ec8ac112d6162a197c007132903d60ec851d0a06020c02d82190016042c53e804901ea0ca617b82a18f6e0a843ec40f581ea021401c851d0a06016c6f882e706560e841da836906d60d7c72382b304c20c2e2f3856d0ade0b7a159c7cd0566162c385870910da232c17d8b590f650bee1e0839507a90ace3dd87c716b226dc4af41d981060864159810b14fa0194034800b01de03d479581a5034e07642b2823483b30acc0418219021629f46f8800b00ca012417d832f05aa008461e80691e56047400d83691c8e0ed463182f7034a2d5464080f7113615e42d6830b093a1f6c53781d90fb10c2e3f6832885670194041805b0432002c1c48a7d06420d3c089810f11360c2c0128abf05fe0e6c1c680030666019c7958133023a055c00d82bf05660bb430583b88617020c1a780650432002c0c08157024a0c2a1c4c06501060864005803f009201f46f882fb065e0bfc01280710302330a17dcdf105ce097c00d81830711019604182190016146c2138065004a0c0c1a78331009a00fc1c88c7b116201c2032c51b0432002c041806501ea042c0018a7d06020124198832f06ce021612f8ec30035020e04180210496108a041c00b04320bec28d8427079a020c1908085080e102c012830307c6097c21081b1027a13f42ba8df28843097c28d88ff00e206444778e1087c70bec28d800b07c61082213c1270302055a211c08305f6146c1908219001602140d88377004a019407a800319fa0b04180813d09f91086181840d87620cb21f1c08304320b9c0018191049606aa1e6c08304320f8c12583cc87eb1f0c5ac87cc879b0bec28d884f01060c8410c800b010a0ddc1e6813d05820a1c0d18070879b344c0128065000633f461242fb810a020c10c83cd049606c475b827d0b86268c16089e91ad603bc09e82fa87c7092c0d843cd8802101c205805b07731fb43db87cd0fb2162c38488cb15f61f721caca6f086e1f221c9c1911be50e261bb81570582070409943778046007c0c0815711520b021a7c219001629f4198832f021e0d9c19dc25f1ab6006a185c1330046007c18543299582264a190c2191e3d0c2e1858319800201c2184c10b14b50b8e2f0836b09b90a9e25a8ac112ed099e23782668493063c0d58c35009e058c00d41d7896a1f2c560843b12dd062e3bd88790e9a25fc3458a92817b079c138855112fe02f20b9c3c5175905366c0898c82971f643ed814b0902001c3ee898b0e5a1edc3ee85b515e5052e23083c70902001c0a584110fba262c396889d0b1e1e1c0f18e0b1d461d120a5c481131e05263ee80078612001a00ec1db0e91001e3ec814d02e6052c12485c1003a128c18882e3096a001c01281490316171c0eb83b90f35052600e84b509460b8c124802506ea170418882a702910c462c1828d0c1105262c781dd02910a9e17182a683ef1d4c0fb873a845f14c45cb414b82e616c4117814b06ea007430d8007096a105418883190f3614b43ff870b10fe1b9c4e38aab08a2113c19d4319803a12d40b9814b06ea08bc18c81dd02920a341908721113a1fb42c543218b8222e44e384351321052629685b10f1214140a44319829a052c0108173054e163a188c5b10f721e4c3fa852d029314ec43187ff0e161c4443f89db029108be0b9814b003a128c2a68a6d0042186c117843509a2133c49581cf1a5e310c188877d13aa39c40058790862307741a7800b13aa1dfa117c14d0296008411742a78e1621fc4e38435045f0e544c8414b829a00942e08291015a26cc0b9814d004a08bc0a58786845f007430d8798829725e4385887f015a007425185c114e6271c11e8435029615dc216418b84fa2e2c30482a70c15))))) (q (q (q (ReplayFast.packedGroup 6 0x3744258859b0b2e0ffc327839900062a8426987d509b71f8c64a87b089a7368c36684d191561d1c3e789550f550c260c7823901e207fc615859d0b3e166418482971ada008c78d84cf0ae60f241e384f9187a306c60783ea899f0f841f2836f09fd0fde257853501a6184430f861d095a063c12b85bf003200541fb8249186e08e4251800d03fe16742cf8599015a0f1c749829711fa31440118cfd166d12be0698611031e095c2df84cd17fd034e12b85bf0bca034c2578007099b118400940d384ae16fc2f185e506e2063c069801b1c0200a468440d3802a034c5fe44af84ae16fc2f2818f17fd12b60c78257042e309c0d5819d009200fc251c18f04ae16fc25144ab8d6e05ca251cd25186d127630f8798891b1b04237c41b089b028c11c444b8d9e1b34360886517350d561aa83d286fb22f42a58bb484cf184c4a882670bc504261be81090971112628382f9136110be5f1849515c9108e1e285b7092a233a210c28303851036030885118e62bea1fac48312dd0fbe13881d102650f8e24a8984879b3184235816512a10efe23583e487733c143118b05042216aa18ec6290b4d08de3e984b5063908c611b8571046102d62db80b50bdd0ec667884fc8743150448987fe87370ce42a38528872b188c2028f288727220c2c64391841a3a421c6c6211946289408e86568713122c241878f000e1e0a1c1c5c3199d0dde2a0850706ed0e061b7826486ef3164462434f86da11f219fc3fb0d490cce00a847c865305cc3a243238fd2121c3e4431d863a1d2a0ebc7cb078a075a18ec79f063a1e32190ceb119210c763f48d8f10a20c7218fceb111a50c7675888d086370f043da430b9c8a001c17d4309847208cc0788bb085ff1e0c138879485f70f0438642d9825a025216bcc470fd23bbc2f742d5824a31e215fc4a10766134a15dc5bf08d62152159c7210d861da42d785ef08760f1420d841901460acc11e85270ba10ace0c785f304da08c20dbc8d104e206dc39642878b8a2402140ce0d0035076600987ca834f100c5a241a39a2e1eea0c0ca6f0f921f4c21b87bc82df16fc0b741718b7e18740b7c5e30bc209645124133848224ba07ac57d0a32169204eca010252072428c80871a75023e1e28cc6810b03dc13f408382ae05540c1812280e31eec68b864280cb092c10c8065007e068a032c0f5010a006c0418071183a0192038c2e70005019607a80850036020c10c800b0a36109c032800302660c24038808f01ea021400d800b0106146c200840705b2027410c84270816137c09985c90ad213f40b781a7027a0b0416582870c4905be10c8656813b03d4042801b01060864005851b084e01c40b8816f007e000c18082e706590216041851b057d020e07a807108160864005808304c20274191831d03020cec00d808f023a39440428e3f1de106061308219030223bc6028191000606941b184da8303023c19782610432060432b814704f60b020c0c03f016206020d2c5750aee0b7a0c0c5bf04c2380204ec08304c203d4038840b00ca0864005809d0306060400d816f007e023c001817105ce25c4099832d05ae069472c813d03b20acc14081c28567161c47e41d98c2a0a1c16241a5831a0694795416f80ca086400588ef14b60644085816e813b020c10c809d031e23ba04ec0f5194e047400d82190016055c041826100e200fc047800306ee0274099417184c2101c18f831b19720da41b585e70ada15bc60282df021f00fc00140838fb6043c01c8083032201940b883cf015e00da0b8c219021e00e4038840b0fda101c032840114b603f43e687d90b161c4c4e481708107019410c810f0072296c07e80710802102c20380830a060cbc3e687d90b161c4c4e481710f7a1f2421b88e082e329bc56884b88107019410c810f0072296c08580f50676002c0418157030205be001813385ce04cc012408380ca0864087803914b6042c07a833b0016000c1738083115204ce17f840c810701c4205840700ca0864087803914b6042c1908133027a092c60280830c4a0b0a041c071080e01944398083004605c40b7827f0c1d04ce032821914b606c415d8ca6821f01c4200840b080e1fb43db87d90f9a0f042c5870b10da0f5422387da813b04f404e813281eb019410c8049021e296a04ec28109d9020e10c800b194101c603282190016027447880cb0072013407e8083056601c40ec80f507020cbc66041d985660194065810b0016086428d8427004903d6660851d03b101c6032800b0432027401f80f501960acc04180fd009a00e403888f100060c0416b82d506160ca428e82fa86530194065800b0432027401f88f100e2013404180f50566042c001830105ae0b5418580e7004a2e1c0c08f2b02ae069c0d288a904610c2e1c0832f070632ec61e42b3861603d4005821900ca0274026803900e223c41598381065e0ca40c1801b07620cfc19982e106da0e0c3ec87ed0f6e0efc1eb43298616019400588f1043202740268381065e00fc0388ca70006047441482ff18f6357400d430b80e2002c28d830306620ec400d82bf823a060c65342b380460194065821900160acc28e8cbd14c20afc65042b38106019406580fd0016086404e804d007223c40ecc7cd0fda0acc0ec838885f7140c1c487cd056607662c5870b0e12076443688cb05f6) (q (ReplayFast.packedGroup 6 0x67423b80d3086a112428080b48893298461c87390efa2ddc3b340b58f6e068c21a80b50a4a1eaa05ac19d00ea1edc0d180cf08ee034c21a89770f4a1e443bf876b0afe064c10484490da21b3c36686910d6e21943218b5900b602d40e3828d0f61112645f895f074a3c4c1d5882080eb1edc0d1819d086a01d427782fb14c211243d4852592ee1f5a224c7c10f9e11243d344ef80ea06cc3db81a3019e067423b80d30b7e10d417d85250a8e14bc39b873b0e822d944bb84ef0e7a14740ce87410af616940e7855504da16e45cc4555833a11dc2bd85bf06b9151e3ba8b690e8d01d63db81a3019e067423b80d30b7e10d4271857d0a3203d42d1821f081e01d42a387191cda153413f80f308ee16fc167823b09be0c042bb8acb08f2347c2a5ca330bc5151e148828f004a352c4568399071e0f640a088f9065914be57e896f0ed114963b88b670e8501d60ce82fb1bfe147c03a877112ce1d0a03ac5b700ea2344396872b0e621adc36089c9014a0fc228fc76f0f2a1f0465987408a0315f428c80f50b46087c20744a38f461ecc3da82fb12c226dc48d435d9cda252419dc39d16ea09fa16bc6f5096d068e0ce8ad2828f0eb44f340cf833a11dc06984350f6e086c1288a630c3e0dc41ae888508f209b413b827d019e0b2c0bb814703461f2c3b787c10f062b042a08c9b0e5e276c5e287a514c22da43a041a38f9a067423b861f14c60dc4128835d04fa2b043db81a300e6067421a847701a6187c531837104a20d74136827d04ee0b5c39684a309de1dea16bc07307861a4435b89691da1068e3db83c3033a10d423b80d30c3e2214531837104a20d74136827d028e068c3a6848715c5068e3db819d086a11dc069861f110a298c1b8825106ba09b413e814714c22b040d1872d06761ae441f8a0305ad128e2db853d0bed0cee68782d799361ec20d1c3c3176d051e3e787c50eea1f8c24385b70be61cb4398869113922d344c38f250e8d04fe11a8e210192006a022c045000504c622b8286821b36cc48e40cd85ae1f8204ac0cd022d022e737802480a71174098404384f608ca01fc4f7027e1402013c20d004e014c13080430baa00fc0d58eb70aee273a01fc0430baa17643108615041a009c0298065021a0984024803f17ea022c4148ac11aea011c3ec408b8b8e273c2b581a902c63c44251814b0851011e208858a8087009c023804304c2001c63e83711466006c23c81831d1d010e0c78047021a010c281820d004e014c13088ef035200e401f8163028e000c29b8f111d1e0dbc1b888b70ade16f416f82f71582022c6ba858a8117068c46687ba80a715d426f810f11dd010e013804304c208340d881a9009215c445b83710036060c0ac808b0595010e0b180950a6d009e130820d004e014c0c888ef0352010c0b1801b012b0dc4651407189f202542ab4053804e09841068053180a22dc1b88a330675014e01380471a7a098410688b700a63012013c0711a7e350c6eb802717c901c630a810d008e1884130820d0a3e01c40c781aa80e300e4038451f8bb2043413085c7008e083428f81b103523bf42bb814b10ed147e0b188290baa17642e3814b1e2210a2038c51f0fa21d243c580710f8e20c40b9451f85f62b041c6870911961d144b48786871b37742c743058322000a086c57d0a320f2a023c20d031e0a041b7836506d60dc4023853304c22d6c00184df0792172416f83e1001e0c141c68427004a043441b857d0797187c43d410d8c42043446f82c4871b08341308b5b0a320e342094047808e0f2c1f44281841a2aec12f828089e7104c1f540cb8226101c06544ef86161ac44188f2089db1efc21f87ca86af0d5c50344dd9ae610c2256c3fd077d12761e18cc687ef2f6c42d8be285b7344475142958f42001c3ca422585260a54112802480eb1e4c1e0873b091616dc21b80750da21b3434886b710ca248c5f182db0be62aa43b440758b6e122c03a8731123901d639d848b0f2610dc25c83c10c721aec4918be30ed201d45e480d30f3d0de623585e485df15ac2d34249875a10ec67b40d38b7e095c0c780d30c3a187c308824900020de427183f7093a0f2c02381ab17fa07fc615859d0b3e00641f3822705de02a459b8023052d1276256818f04ae16fc24e44d38b7e08e224ece230026034c30e818f04ae16fc5fe8019002a11e41ac437981a61874308801315820924256818f04ae16fc24e83f704da0de43ea87cb0e9a0f1408384d30f7e10dc4b784b90f1e1b440ff86911079134e1e58047035607fc2cf878f07ca10d44b740138492034c3088013099a31a462a8aed1d090fde124818f04ae16fc36580291ca62ff21bccac106f2063c1e5804703562ff410a859f044e0f9405184350f9a16d4524872b0e661b0431d83f70eb212be1e2841a87ef34ac3a243798f9a0bec0c783790e821ecc206878303fe3cda1bcc5b717b61cb439587310e661adc36089c90c760fc41f9805b014a1cfc52687b91a561e0469f8756814b305c21b895f1e26106c1bc80a50cbe1a644b082fc849312b40c78257095e14d412483f70356014e519805287ef09242578535031e095c10a830914663932184c163023d0926069849d07ee12bc29a852b0c22187c30e84ad031e095c2df8c37047209b407883090356092460d836506de0f1c2148e930902) (ReplayFast.packedGroup 6 0x1cdc1908770824f1e843bd87e90faa09040c5411987121e12074cee708ae3aba055c5190afa168c500821b0026001c05586288187171406140ab815606740578325078e0cfc7738457160a03a42e2843081570674500821b002614642be85a3078e001c0cb81270606009408c84f70602000c055833108ae129414b4331800e168c009862886070c0c27d814106620ecc314411982320092093c19d0a3215f42d18a01043602bc1928013000e008c0938ceb0ada18a41e3833f1dce115c5828d5e832f14640cb819d0a3215f42d18a010436004c0578325000e0e5c314411999fa15d42b680ab023203e411d4397867e3b9c22b8b051636150c21543258806087c50041978046049c0908cea82cf082406f86af02b6048a08cc3cf000200844254053800e0d04029411185960b0c0758c008027004c0ce40af8afa30b203fc2091401005e00b8a331b75014e02981670005014e1cb855717b2007c67e81108027118452087990b7a132c30e801308c20f1c0038053080601fc5cf8093160a2d842588ce1015e305411840af88c216f40cb407f8b7a132c029859707fe166c20181490c3a118452083c7000e15bc6b080af015a2c6c21484811ba209fc327839900fe247439889c909a101fe550800280a705242de84cb0c3a11845208013078e001c2b783e1162e358405380ad160a0464029807f064a3cf45298b1b085212046cb891c864b16f42bf820b1c3616a404f8325160101fe00380130b7a132c30e814908c20f1c1f08d61162e2c145208053010201fc09a81790fae3cf4284857f0b5236040a1852b14a901fe58b801308c216f41e383e11ac22c1403f8081099618740568a41014e0464621857f1c3616a458081b78a3a1d72029c5bd08c20f1c1f08d61014e02b452084cb0c3a046458b8013160a02bc0a4856f0afa376c001848109be0ba468e82cd1c3614ac02985030b3a1464008809f00b61dcc79981b70ea115be2b780070b6a1f72266c5b50f41065e1e38007015e065c6348b610962338411d44cb800e13340ce8b290bca100c68f84cb158d166610f80f480af015c7364587897626dc4b4402f83260a341888607073a2dd468189c30476096c01780b08adf16e43e141eb92421d3a0f2c1eb0e76079439b41eb8ade07ac0f387528adf1da40f8874e849316cc12445559c6e1d1a2a5c75712421ee22a3c9db0ca514be7838f010ed1149619c8d1a856f0fec15b85a68a3f3b742734501878a1e0a274c4df022100de01b800289532c2467e42c78c0e03e44ee42a589d2103a127c4950f89093624a87c2827f170c2bd861918fd039e1b88c29027d019e033875b0e9e07bc39a8ac51586073c07380070eca1624524872d113a107c2c540e783261d6c3ac848304ee0934368824f0ec6094407340fd881a181a073c75909061a1c26180fd01ce12e44608035005210d421b8755190a1d5a127c7210da210ec2d984b90b9e03f411e84c2849b1adc44e8b590ffe016c3af8585038d019e3a781ef0e6a2b1456181cf022612a4310876304ee130c11e80670b0a1d7c28282c680cf1d3c56281cf158607bc25486210ec6186c3b282770e6a064c08984c3047a1404126824f14360a94033823b016229cc38d8865131612046ce45018b8a1d644d58bea8987064c16084c3002a08c411985650b8a286c15280670161130e0c9889914ce0712254c735022609dc16482c502ee09dc0ae818511f6226425487650b0634b430344a9847a09dc0c982511c1e1d8c3af85af0a0a15046e344a78b060a0c2dd88f31846181c253816d00490ec61d884f680fb179403e85e284d309a42a544a39592122c23bc0070ef5112e3328c668093012458140b981721e42153c4a7054d11262dd861106b910361ce827e87c70b14165816b03090a9e2548024852f37041f04115822a1bfa06bca51019f26744b040b5964e172a025c04b01aa0f92052c21d10dd02760ce847700ea177430880cf01a616fc21a8ac105f602746ff8297014a1e4c3da87b30e7e25bc08380d70f010296560851f014a1d0c49286a910ca255c60640a58b6e02d4396872b0e621a4435b86c1139224941f8873b15c6029205acc0d17b609b405a81b304e2068a05ac0b50efa130c57c40b5996602d41048a950a821d1a14bc2fb0eda1cdc3b8876f0ed21034083876701af12e40c9844a813b067417d847700ea184456080cf01a610d410f809d0ee21dbc3b4877b01ae23a46068bdb0ece2bfc11ac26d1529035e39687310d6e27241f989870972016c65a876a813b087c0ce847700ea18445608435013a035c38182350f6a1efc36a87a2846b067423b80750c222b040678435089208d414b8790846b261c52386cc81af02740ce847700ea177430880cf0b7e10d406b8449054e3cbc2b58234854f2b042808297054e1f143c48b650fc50a5e3d2877f16ca1ec2078c239046603c414b4235843e1474005840b07c60084011829718863b5411a43e3908a30f206bc7930f661e041f187be813b067417d847700ea184456080cf086a15fc0c980d71e5e027429284a30f71149656087cd0a4a1f143d589d30fc514964bb8ae30f6114063cb879112ee1e6a04ec21f013913be2a08c0c88931f043cb87850faa0f8e0e883e283471da43be8b690e7502d63c187670e720f0c65940758f9a01d43db81a3019e))) (q (q (ReplayFast.packedGroup 6 0x16c400987c30ba21e1c2d888a50a720c8c2bd86110b760b1c50584810a32141c13f83750f9a09b43ae877303a606d41e2867f0d7627241d18b0d074e20820eac3c503a904465138c2902be04422e8c539114a16c414683228b63054429c85b1027e22922e0c3fb16fd16c62d88507114916c629d8dbd0a3216c428187cd01af17043b187590eaa10ec06b45c18b82225c3ed45c18f3205e43ed87a9052f0a5c4e345b18a2e14ee29d87d682a3001c45241259a8a0094761812502a116b628d86ae82d309840b481a88a93083c43443778b02186c4ba83768933126c50785490931165e47b8052852b120c24582948b2b17140ce857d189115b672e83e48acf041c1d685868aaf09c44f843eb800230ba0f5c1eb0ee90b8e01a868e851f170c4a48605051e0a9a046cd1f07d6023417145078a0e001c3e1856f0ace1f5c4908cd70eba1b742ab8d928a0f001c1e287c283ab0754626414f8f721e8c283814e8acf185c2e1805710b20a9a2abc4050a3a3c0a297c5191161125e4b287271819023e21d808e80bf0f1424b805f07e5048610981208a1309cc53a44fd83fa2d6a27cc1431dcd1376669803689b72a0c4a544d18b1e219c606449f87822462071c49f01c503be70b80ef000112fe2b48ee4862f12fc1f083171bbd12c62c588810489126e24d82730be5124630e8bee8913102423f445587f621f2215c9c50141109e2018c748817145450343f587fe2b521e7c40911b50c7e428831e8703187423583fb0ad215941f085e5070217821ddc211180d029620580a4872f100c2d442c98226080c164435b8252161405481cc830f163c385887f089e061c1ad8a08871309cc51440dd8922037425c4377854e1822198c4df1be10cbe55584170b950c8e30885bb17290c8668685788567122c159402f800e00ba16dc5eb151504362f5810c859f171c4d740478b12011a0ebc32103ad068607981a0827b04f4197400380060b3a0cac8291bb502c61e382da8153200c05840038152000a020c041000500d601a8002805b00b400140b1832a000a018c0310005000600080b080db0004036431d886e2d0a183c00b100d0c0e3e484830fa5033619180cc83bf120c1d68961097610ec0ef42c5878a0fd215ec8090fd1065e0cb8766852f1b844a241df8fa61e7c083874a8363251c4b28790835b1e9c3d2873d0efe1e4421d83f4834f2a7439d875303be1df20b4c2cb02d20b120c8caf7156618a20c5c3c11129061e1e089cb0b1d05f6089840709a905b62dd8c7d06e2178a0b5c5670aea2f520b4c16b1a6905762dd804d18fa083c5f98cff144d028600880a082b301346f041538496195c74c8d35059505262db8bba827b013c2914127878e34441f083e51ac20bb427f4121809a2de2038c3ff0639014610a83c708aa100c0268c3f0ad625f455181ac809f00fc0ce80130a660144281851d0286001c0098ee70f9a013c029cdbd09b614f44d287a880a30674028821f042a014c19f8ee708ae2c142e28d6080a7004c003805104121e1c10a8773043e1d1410d8dbd046e0184038879880a3067401f805300a216a41ff812080a3067401f80530026013c00387cd1b7a15bc2b2812107fe049c21a80510b95049e1e383e107ca3584091c2e9005300a40014121800e004c3e68dbd1b16136c3d483770fad01c6353814880a7014c0ce83fb067e3b9c22b85ab0b5215ac2b2857f1ac200a40388e0d024235ba038c19d1dce115c6b08013000e1e1c311833f07f636f41e38b050fb601c421484810fba02ae7328dc911a901c658d8a170716002c787405380261f6c0098533033a014c7738143067e00e422b83fb047a36f42b780710aca358401480ab1866048617580028157067402983fb002614cc7738143067e115c2b7803f1b7a08f401c80710aca35841dc857f0f0e03443b98b050b2a09ac2e6821f02ba1c845d5815912f607440058dc280e321ac2d48773039e2eaa029c23d000e004c6de856f0f9a013c2e680518e3621943ee848b0219013e00987da807f067400980070afa146419280ab07fe0fec00780510d4608542998629084e01c40ac824b007e06444fa403f8106047468883c7000e000c029804f173a301416684290c9e00fa027cd11078e013c1ee801b101e0eec33c4071878e001c0c182bd1a22020c038813d035226640d88571060a014c26e40838aea27d467e4051833a0c9405583ff001e1464028821b010604a40ce80ab064a001c3ee800707f615bc3b98745114a36043c381d50bde018431a4051833a0c9405583ff001e0fec28c857d002615bc0c58167000e003c6de812102a6342c0918019002a01442b68575024e03c2028c007046e13e456f84fd0a7200041668051173a10d43ee8dbd0b961c6c4328d811515049e0038dd1004608dc2b6857509be314448f83070126049c27d84350a72235a090c17d030e008c0b6812102d105f6003817d02ba01c42b6857501e1059e28c8166831702ac0ce832502520fec00980070f0e08dc0d3876903161dea0d3c00700260fec11b856f03ce0a5c3c381a70f421cec3cb848b00c20fb40dc864512fe1cb451541a787f6001c2b781a712fe1cb43ee8d8111a1069e0dc8b85034d079e29787390ece079c3be42978f0e001c00983fb0ade1f74244879f0e761e5c0308a56832f1da4138877a8317) (ReplayFast.packedGroup 6 0x16ec30a81d8806300c4070c24b031e09f44e040b18b12107c2c6403181c200c420080b104ba0c62018c03103c21f740b4858f0e1221946d98d15149505a60f080e10b1e1c2443282610fba27c41368996821328b408440e180622b04207403183c20194089840703be05a41f1801906960ed4149817d090203840c2839305fe00c21c9cc47041e066414c858f0e12219412583a505820e4c13685f309d90e962c7870910ca1f245f587e88727163c38586c110fe21b46238392852705a41f181df03c211a414943938b9e0e4c1d2840a8727311c22c82fb07260f2c53d87b3048e02dc20d43cb87960e4a22cc7e90f7e0e941c941698c4205a21f1c40704be0c640ef81e10527163c3848c4705f624520efc11308b2101c1f181e11c6a077c12f8eab052600941d984d5086a163c385887f10da083c2e2845d007236cc76386430f7911760c7809b1ad608e2149c25f031e0a4a1f1c4590226101c0ef825f07c51166240840f83c226343ee440b8a261d5a1f1c279132d0f2e2c7870b10da061c1d2c0bf048d0c6617f8da482d30984032820f022605a42b883ca83c30e940f0878683bf0ed422c84d48063044c0268da503be097407b8319006230421e5c5e305970b2c0af83e285ff0c142bb804d05fd05a60898065041e18840b443a580ca1d721d1c511128d0e661fe861308d631845a983e0822f01541fd861d022d0dde0c681291a8607ec69f8ca9066206aa1a7c4a30ee10c7600f802101d603c218bc77303121ea2073c2510aca15ac65180e70bc505be2b2856b0c4209440b780e70bc90c56686804d191e0474608431383263462187c2e907c10c0e42980ee85ff0ba41f342fd841a195a179c01b08da227a028c61d0b49012e10f804d16b630fc02883e700960d3a142c5810c360ddc142854d1db10b963db843f0f850b1e2628316850b181c3028285054d0afe172869505f90ac61748c7507cd0abe6178238852f20a42e2819515da10c2149c5c5015a20d20f8c3a5090a12da0efc4010a9106ee325827f085106d62c588610abd054e2e28457015a129448041398bde054c2f84095849a1d145e88786811f023c202862316fe159409c408f836a145c02a81bb0422098430f8c07014a023c04a857103b309a403e409584c205a40d48095003e34d20eac19d188d06d60da81bb833a1f74560818114d61f6a0dac2110796187c603417993fa17ba0a9c49505fd05460268b5b07ce0bb46194141842e0154058804d11922d6a09dc04107c904e620288a30ad6084474c824b02a6387c700804302263bf460d802508ae0afa08bcb2900a903ae4e6823281c3008c00f84b281bf14b431e40d796d6271a067c46b0c3a159442a84be811f187c108826105860b2c07582b1022d01d629e80050a0e1f72002c0750a720014296808f12ae04fc3cb408f82a2023a002c7cd00ea14b40028007011f01d42b7808f0f8502d62e18023003e09fc4ff400580ea0a642e380050a7614f42b789570a5a18a41fa808f03b101d629d82c70a7201d4452813b0fb5021e1128d4280eb14e4163853b000a15f43ed88a5141616ec2e883230c220ffc07c85a504fe008c1cc8d1307b20e3c0968141065a01d45a882f2800b0c4c29c82c70a76229400280870fb61f3445280070ade02d43d2852d011d02d645280070f8610ec4b086cf10fe2992043c0070afa15bc2c48a0b0b7617441918611090209b407c85a504fe073c011839908ba13ec2ba80d3025a16642078087016a14040da867f13920f1450a874112aa1e5205ac087081e033c05a8a150f2a159c3c140cf8e761ce45d98736816b033c05a86d90d7a05cc3be89550efd033e3b4876b0ace1d9a05ac63b13e61bdc3be877f020e2a4c1d6823d0976179436784350919021e3c287c10ee207543a14005914a14ec1638539027614e4163853b06260014043853d061622940038181016a1f4c3cb87a70f6a1d6c29689c70d5a05e428a87210e4619944ed840b061e04e205ac181016a1e443cf829516e1021e2be807f0a5e04a406f840f0aea021c4ad40b5830215bc05a818101ae1d5c3ac8763019e2e4206bc3ad02f2145406b87c90606258436786d30d82276c20c85270815035e2968296816b1e8c3d287af0a7e1ab4241852d172202d4392833713920c745078692800b229400383130a7615f416385390ade071400780df027600143d387910e7a1d543d287af020e05e40f88483078a10ec25c86cf0db21b0431d841b08322c7c15780e10a4900163e683130a720b1c29d88a5027615f40e2800f01be001c1d680d7000a1cd43a0874b03be14b41d186d281af0c4c3a98515114a001c6de80d6827715f450583230c220a4c07c85a5004a06ec1cc84fa800b14e4163853b0afa071400780df000a1d7203dc52d149d00161d6853b0afa0b1c29c8179000a07c409d857300f61be4346840b163e36f4136832280f707c40028515020e0eb432d86a1139201ec18a8147007219da09dc51509ee0bdc09d41c584160e5a06fc57d01be14bc09482090d5e15d40e2815b17ad174e10e8396862714f429c813f0fb904ee18986690275174630885a28b63034c11045538aa6106a1bcc6630b290aee4478bed1a8d0ade13b85d6811b0fec30e85a708d616fc15d8379011a0ada163c2c70a750e8e4ed840a858f145c3d485b101a6)) (q (ReplayFast.packedGroup 6 0x39e6868ea281cb137c2e440df8d02154206cc7cd0f3207ac16280cf8fba033600387c2818b14540d640c38f4e14543ad40ab82c21c42050ca0f075d026e42f85e308e60992044cd0d07d1020628280810b6a15041c285ef0e5a1cac4bd86e709ca0dfc55540818a0a02244c5866d0a0a0204072880d0b6a2aac33d8a690b9603041a8862e8113141447340818a0a28e2036c0230402351446140558a3e1f5a010c5c5015a00840c7823b01f2089c6fe4021815a171401085c708c2004c1438d550295008606180ab02a602b41e385c5000e022402a848101da03dc6aa8021018a1cac43f806d052e0f82036cdb3086a24a411b808105d20f7c04c809b043e0042010c5c500aa001c0448d5509021f746d980c302a60f1c20182370042192c21a80de804302ac01083c7083a285c1f480a1002a31d202ac5c5015a022400387dd00aa030c0a980ab00420f1c1438433086a118c50b82dd1c360c8403680810a5a0334201811b01f609b40028ede819b001c6d989290e36219429687dd078e0f9c01c80c50232048c46989310ee103160038d6481031f746c78779046e0af43cf878d19c60744201872d07ce19c441d406d80da100c040862905dd022605685c51ac6001c0a980c30fb237bc6d980ad01b202242408d8f050e10d449640898fb236cc062852d011103163bc82bd0f3e1fa42f9886711d502263ec8def1b662a0c044877b018a1e82044cdef1b660b6c67181970b1e1c74385824110fe19143cb4081811202041f340c384f602ac05683c70b8a030c264864a8187171413d80ad08be19ca05ec50d13bd02ae61780ad00420f1c06180f9147502861e385c51a22192c1f48b810682347c0688d2304d502563e88d870906001c3e3408f8c2a09f4073404b812a012c04780cc809702ac047805503b215ec3ee80a10f821e5c1e280bd00963bfc3b840bd8af601540478ac1012a311c05587dd03b202843cb88d10e561b0443f87c1078a15942b581810b9e033c20d40a180aa02ac04a80a10f2a023c2bd8c471582076408487dc814315ec0ec87dd04e23244395887f03ae312c02580bd080615ec04a8055188e07643ee85690ede242446c83ee809702f42018095011e01542bf856b0ad230fc5ae804d009603541f380a105da11f20ebc1d90af61f74648872b10fe1cb434880bd011e025402a8c470302173c484823d03ae1dbc3d982171d3e3ada0ebc08f0af6025402a8c470e5621fc0c085cf047a0bec3608ac10aca15ac237414f8c92198205ec57f011e15ec0558095046e015456081d90fba15f43a281df049e053c3b880bd0f2d053e0eb814f0f35093e0cc808f0af602ac02a81d90fba01840ef824f03ae2d6435b872d0565093e030879704e20fda0f0c1e107c907ae3cc831f0f99077e3e081d70f29033e11e844c8157023c04a80ab019b1f4c2bd8055188e15f406680cf0e59050620181090e8502ae0558140830b2b8c3ee416f878a26b20a7c3c515c505062bd87dd011e15f43e781850532015404a8c4715820764084c43b078a312c4d4865504ea1ad4367872b02e60422055c57b0fba01540478185078a2b0457140958ade034c2bf80950af601540478ac10fba15f42a2872d03b219542a2872d12fe05441e28c870f2902562bd8055011e2b043ee857f0afa187c0558095029e01d42fb872d12fe25ec0a082fa82a30f143b7414f8c3e0eea0a0c7d7120a280c201821d1e2e1ea40db85aa812b02ac0478005012902ae30f826d01cd02562bd8055011e2b0466887dc811f01540ec857b0fba15f405582fb02a215bc03a8095072a023c329854b029e20fc2aa8f050a06050466884e7049d05060a0815104da05ba0a7c56303d619d449c40958afa05442b281410ade188c02a80ab05f615ec3ee857f03be289413185e302be1bfc32986bb107e053c04a8623043a044c74782ca83bf054452081418282077c2bd8055188e02ac17d892083bf02ac3db80550f8605440ef83950eb9077e3d4857b0fba12540a08055188e25ca0a8c151030b01543e1415183b215ec3ee8e650af61f740a08055015616dc17d8cda828315f43eb41338fae1e643ae86e50ee5033e5a387c881570fec02a81d90af61f742bf857d0ad202ac067824d0f323274138872b10fe05443b9818503a210d41f28039026605020a8c0ab0af6033c2be87dd0afe01541268c9d0e5a25fc3cc81d902a215443a2415187f615fc2b58569062a085c0a880a0830b09c43b98b830283312c3e440ab815615f40e781d9043a1d1403087d703b201542bd87dd037225fc39684ef0f8502ae2be857b0fba01541c0824d00ea0fec31185ab0a06311c48e872d12f63aea02ac57d00aa15ec2bf85650ad615a405581851dce0fec6b08141099e0594119856f1dce1f740278cd3032a0ba42a18481196209e46d38544828315f402a856501563b9c0c28d6107f60cfc27c83b90afa15ec2bf804f1e79048e14a87968157004c3ed857b0fba15f4009805503be1f342458dbd000a0ffc2b28127003207642b58569028202ac4cf8d23086a0f841f28123047105062bd87dd0afa004c02a848b1b7a0ffc2b28127003207642b5856902821d1418f87990422097c4cf8eb7086a07861f082e91cb9077e009857b0afa1f3402785971b1507662bf8786830b115c02a417d81e610320b4c00704c2) (ReplayFast.packedGroup 6 0x71c1058b3f01920fa42cf82d30622181c001840c806f0a3428385c306460acc16e400f8f8600140c9804b0fba16dc03f87db01a616fc190808909be01d4059813b085e016c01b8b05047201fc3ed80d3000a022400780b30b7e012c0c9832109be1f0c03a87dd0b6e0adc09d842f00b600dc01c81e5181a1cb4338823d03361dca01bc5bf000a012c0c983211a1a04841f4803707fe2154627859f0bce08a40e3413b9a1a100c09d400f864a003a059c07f00ea01443e684350fba1f0c24383c50b6e303439886c50832106c4e4842f097212dc05980db069a053a044c07f0fb616fc002804b03260c8406984e10112041412d8ed280ff01fc3e18ac10f9a10ec3ee85b7026506ce3e687dd14fe29420c0ca510b9a1dc4120879682a709243e6407f8fba1f0c00281b307f62cbc0c0807f0f3214b43ae81b703fe2c540a941b78f3214b43e185b70ee6204c38d81ad90ca2faa0c0c005165e07541fd87dd0f86012c3b987990fae22ec28181810eba14b40d641818fae1f740258423062d00be606872b10fe2a643b94005800a1f6c0ce8193005e141c14681810a0e03e40ce82fb01ae1ed42e187c30b6601ec38d86bf0aa500be0ce80050fb61f7406b8a7b05ca29ac3ee40058f6e171c02880050ade06740db802f0fba2b0457385ee836f171c028819d032606dc308828d0e320b74079840c836f06dc3ee42dd8c22056a104c0d70f6d06de03a87c30b6e2b9c606410580960f2419082d307c2109c1f44089802600bc044861f032616fc02585dd08ea0412044c02f0026064c2df804b036e0224513847504b2041619084e104720c7400040898026171c028802f158215bc3ee81b7123a082456d80750326034c2df85e110aa14ac519808905b900be2df804b0c2200ba044c00f020a022216ec72f13b638b2104c04b0a0616942d1820907fe23da082c04b18ea13841904045944e0112080c10102090b6e026897c85b3095c4e142d784ee064c4a141df8b7618540ef408f84a2185413e8ca308e611d404742638496063c0d781ab041a047a079c0f304c503f62dd82830c2a108407b80fc80ef07a42c6870b11422bc202ec0ff00ba01da022cd0d061e0112167c25706ed078668681e08597064c07581b1836208ea149cd0d110e0a4a073c0650093100402480e680d3042c03442c58a16162a137c26f10190af62df86130b060a3c01786090a9e0a9a159cd5508190a5e38488cb0e22276c1c3837b14422cf20c3c58f0e1216bc44a818710410a5606b87da8383070465440459a1a0f841f282ed008a006a149cd0d0ad90a1e0038501000e1e0c2dc891484ff0e1c406427b89e20a9a13cc5b91811052e382814b07e903f62c180fd18dd07de74381f684bf1c2c43f8716846f2fb4118421d8a620d5a102c11303fa092c13b84c281bb1c4c4e4870910ca0372064cb3f07ca0f9c1b6847d019220e2086c5c7107e25ec397825f021907563cc85070fba171c2968a990e3621940ea804f0a0e1f74126810c83ab0664167417989be043c387417188122b3a09fc49510ca1afc44a82790cba106a06bc13f07a206743e1843f0786171c28381d501ad04160828820827f05c400387c30f9a111c4e385b3027d05c63e687dd0b8e0f440ea8447033a1f0c2438132827f09ec390413380ea05e208bc13f0c32012c102815b0626223c1ce8cac80e731d4607405182660a643ed81170a0e1f7430e804b01a616fc0b884cb011a15bc03a852b0f8601443c381e70ee609c42f882710e5a25fc3958be70e7e27643448ba306720cdc11f882080a301cc3d485070fb616fc30e84cb0f8601cc02881710a5601d409981170fba1d1410e875d12ca112c379421d841203d421187d680a3012c28188f704120142099c7db0c3a04cc3cc81b78b7e132c128823682671e1c0698773009602343db85070b7e187426587c3022e1f743cc8745194610d44b341178c3a012c20485a7043a12242818b7b1b7e141c3ee861d0b7e05c4265852b049a2952039c5070fba1f6c30e804b0922101423f85a70a3a045c03983cf043a04cc39441178fb6012c202847f0a3a1d743ed81b7080a2b743cc85070fba012c202847f092214f428181170ade05c4046852b05f6151c4b241b784fe06dc13685d6836f0a1c0258405036e11fa143c491080a012c30e85a7039e1f5c0eb878684ff187402584050b4e11fc28e85b084f70f0c32a427989362032132c18f0496020c2ca856f04c909d602583ff16d909963e1853d085d098e2e18291047502865c680a084bf14b42d986e90e420cba0d8c0c701dd056e2e1831081f31f3407c848b0fb9055e56080578b86015a0aac1b1128e1d52013c261004e179a090c57307c903b61f082e900810126005821300920482034c069060d027e0aa815b02ad021655f808504fe03b404f425d96c209fa127c20714f901f62f18a3300f905f630c8507009620541c1817d027d08de0258205111e09dc1818d46842f142450741a5834a30ba0f5c023003e09fa0efc581115a3b64304408f8b76001c0478673046606841f541d980960d720ebc6371e2d06b62a0849682cf00641994161831a13f20a9c53d092d03ee3e683ad01f5052e30f822082370eb416b89468213008c16c400f82ce308400741078f860ca43c340fb8f9a1e640f581070fba161c07cc00715a5)))) (q (q (ReplayFast.packedGroup 6 0xc79e402f80ea1f6c296856f0fba01fc3e6402180f61ed2008c011004214ac00187870a5a1f6c02880130b7e298c2f187c30c221f343ee84870119004601f802f0a2e0044010852d0fb616fc29580371a3e11cc2f0859d0b36000c3c386110fba15bc03a80130f8601440378a630f9a121c2f7872d0ce21dcc12d823d01322de43cc803914be067a017c0210a5a1f6c2df852b006e347c23985e100061e1c30887dd0ade01d400987c300a200fc0378a630f9a121c2f787330c7608f40258099072e1e640e782711b7e0aa2010c02f00de00fc01b80030f0e01d401080130b7e1f0c049861111ea0fd402b87cd11ee1ea403883c50de6046c33886b7086a05cc1f885e50bc2215417b823d04b6096478881a5020a04ec39d8c990ee5024e01080130f8601d4017806f007e00dc2b780030f0e012c3ee8ac10bde1cbc4ed80710296145c2e9808d878a05243cc407191ee1ea44a387cc804300bc037803f006e15bc3ed80f900420ffc28b8071000e17141e381270fba064400c80150266003458782b1086a34ca038c03700420fd401780f900ea15bc3e180710c321f742f78b470e5901c63e1802f0fb601bc2b78181078a2daa010c7db00ea00bc01f88f70042001c3e181530f51008601f802f0fb603e429980750ade1f7409985ef086a1cbc4ed8071004206cc3e1402180de00fc01b8003009617141e3802100fa02341f48093160a0972046c5c51a662c6c0a184df021206ea03ec3c70096100c77985d280e31f3447b8154805f01c403a85070fba000c3c3807d00de141c028804b006e1f7403887c300ea2cac017407d8f86303439686b70f8609344df8744805f00bc3cc4071806e012c046850708ae3b9c0ca8d330a66128426f82cd028627ea037c037031e01bc1fd80710f860de4352407180061e1c03785070fba00fc01b842b009617040d3807d00de141c24a87dc80df034c3ed8003007e00dc215818f0ade1e1c037817d049608443ee808300ea16543e1852d00fe1d0c0388ac10bdd01c6038872c80ff121c69b8ae080df034c3ed8003007e00dc215818f0ade1e1c04b87dd00ea18a41fa80af00fe1f0c1e380210b2a198c26f806f09b902be3cb875b018614b41388a8512c901fe20a803701a6025c3ed80030c520fd401f842b00ea000c3c3852d1a6e1ad437883c500fe03140aa40978f9a034c00387c30fb6000c01f8037085614b469b86b5020d01fe0b9873480e31adc07c89be807f00dc2b780030f0e012c192807101a6063c057821503121f6c1fd852d007e343407c80970fba05f464480830f3208f403f87430b9a076c1f6407f8f8634dc21d86cf00fd025e01b8071007e1f0c06987db015e0fec07c80750a32012c351852d042a0c942b780030f0e17ac2f786290e5634dc3a1806104c900163ed80f900ea1f0c2b78003000a1e1a038c03700e2012c28c821b0006307c3ee856f150e1f6c22a80f900ea280414c8787007e00143e1407f896e12e41d680b880e300fc01b8519009601c42d183fb012d01f603f898a80e3000c03e85070fba00dc03a856f007e04e4396897f064a079c038878680fb01f404b80070c51025e03e856f0fb61f0c29681810e422d1c3e1407d806e0c9400181e70ade1e1c009807500fa184404b87dc8133000c3c381e70c221f7403a80130ade025e03f813880fb004c01b804b011a015c01b832500061e1c00987c30ade1d1402cc06102dd015e2408156806f000c3c387b701ae1f6c02880d30b7e02cc47a861100ae120401b809d01ea16642f281cf047a0164212877080b3035c3ed80d3033a1f0c2b780030f0e10dc0d187c3086e0f0c4b788890e6d00de05987b701ae1f6c3088057090201442df80b511ea034c0ce87c30ade000c025812d00fa096c5af805915ee00443e680c90072035404c80970b4200dc17b83b109f612a42064037886e2c4435b86d1006d0356240805b02dd03261e1843707aa21b4367803680b32d7c0258221156201642d285a70a2e0a92059c7b701ae1f6c2df8051033a02cc30f825100f902ce3cc87b700061e1c3ee819d0f860f0c5de87b701ae01443e640a78c46012c0b840898f2610dc3cb407f8e5a25fc038cb85193e06e2002c005085d00de4b087a8800b16cc1fd80610281000e00185c5032601c411d800300261f6c0c985c5000a00dc10581ff00e22cfc19f80f9000e15bc3ee80a719a6041421a813280e300dc0ff800300261f6c105856f0326171400280070fba00841368289004a01c40538b05067e03e4044810519a501c600987db0ade001c3ee8b61086a115c07c807e806f000c00981930b8a00140258007006e0ffc2d48127003214cc27c807104ee2c1a01bc0050006064c2e2804b078e15e401b804b07f63b9c58085a8806f000c00987db01f215bc0c985c5000a012c1e38579000e1f74010803709be334c4d9826d051200945b08089886a01fe3638928806f00dc00181930b8a001402583c70af200840b584e119d204f40e24037809e000a007c0c71385000e007828d0b8600140c98003006e0c8c16e8a27073a03cc12c8bc3004900de001800f051a045c283819302ce270c06a8037111603bc6a9403781aa09aa001c00f0b860a34002819300960c840018d0d1aa6385c5f682d31a99000e00785c3000a012c0c983211a1a00dc14685071116) (q (ReplayFast.packedGroup 6 0x49c113415589be01020a9c2eb0081054612b818f1905053e01189ea8297184c0a5400589be06340fe88b5039200120a5c58104f618220a4c58b087e202a0a1c49f0f25036600e8bf081af09dc06c40778a2201da015c46b01ad005600a802a803300641ac40c7837a031a008c6150021050614682bc81871854061413d882a12ca09dc41508f1000620a8000827310541a44133882a0d1a098c4310f8504be21487c2825b10b43e1412799a61f0a092c3430f85048622f87c28237118c3e1411788ce1f0a056c0ad0f85044623087c2821b0d043e1410988ca1f0a083c4a50f85041625087c281f7116c3e140f988ae1f0a07ac8290f8503ce1e387c281df16f43e140eb8b8a1f0a074c5b50931036610184c2814f008c05340d78bb2044206ac38f058d034e10081248057059401540c987f20bca063c1bf038101760ed805c8087010c18e40878a36021a062c19301d5030e130816c817318540ae40b58c26129a054c5b9073502162df885480cf382c01b400780ce0212001cac50006073c00381e903de1e5c39d829f0f3604a404f8791124e1c244328a4911261e8204fc00b013d001e5628003039e1da40fa8737016a1dac00580071c82027c75687fd147d027e28d809e800f02d43b58ac50006073c00387750152146c1128a34800f001c0a887c319b21ffa05ac0b90ee2000c0e7834f01861dd405a8709124d02d65628003039e219446580c507e6016c05a40c5958a000c0e7856102a2001c72082350be5030e1628a2f0e12016c43288cb0386246c136856102a222bc23b40b980062b1409487fd0c9a3ab205ac1930391027e09480a90b5a027c5eb8a34810314b40404003800637ba04ac003012902ce00184f2815f000c71540ab80063852053c003054102960018410813b000c20f409b80061f9a04cc003106d025e0018dd88127000c6c1408d8006088a044c0030c4d0216001876080ff000c3e8407d80061e7203dc0030c5501d6001878a80e3000c312406f800618b202cc0030f59015e001841280a7000c3dd405180061dda027c0030e9100fe00187de806b000c290402380061fb200ec0031a5e1e2c00e879c8043002c042401f854e3b22007c28d0326170c2c18007001e007c01081cd025608cc11d82e3018e0002010c021001f064c003828d001e170c011400f851a064c2e18583000e073401a812904760684171800f000100d62c18193051a071c0e781cd0b86001c3e180350af204bc27a8a6d054e36f401b80b10fb61c2c69b87cc806b000c2c18193051a071c0e785c3000e381c11d8035046608f4063800101e629b40ad8539057236f420f80370b1e1c74055403780061f62017c3b50659008e0d8823280430a342e1800700460b2a009c58317c100462dd809a800b15d40bc400380a203e401b8005002215bc01f87dd123a1cb44bd80030f9e3c2c6e5400380261f6c027843508761f0c00987db0ade014401b803f0fba03e448e872b10fe00bc010872d12fe001400187870a661d7403e81d312821d12027c05100261f6c01b803f0fba03e45354013806e01442b7801311ea175c03a87c30fba2b0413683c519a100de01b8798809729243ee400580a2000c0178199006e00440258005033a0bec3e1804f02461e4c0448cd703461b747978dc2809f0144002809d0f6e290414a400580a200dc02980570f3200fc3ee804f0009015e02983ff0806014401b801100261f0c02b821b0c3e29040888a6280af048c3cd8791078a2742029c05100061e1c01b856f00a61f6c00987c300ae048c037821f00b21cea037c0130f8600dc02b83c500221e6c02881230096169c308818480af012c10d886e80a7014401b80110096171c3cc821b0a1e16a413a87cd0a06014a028c057005e066403783fb00a2171407486a480a300443eb87c300960044028802f03aa01bc22a85030a0e1f74086893e80df08240284057805e014406b801103aa141c2b7804b16563c140ce82fb0cd61ee42818874805f00dc3cc802f00a2035c28387dd0022012c05380570eea1db41fd84550a061fec24084950f861a94582813080af014406b804b0b821eda017c0370f3201d400880030f0e012c01f87dd005e004c06987c30ee2278c60680a50e5a12ac39b402f807e1dcc02b802f009e1f0a02bc7db0ade03e401f87dd123a1cac43f80210422012c02b806f0b51008606b856f033a00843d9406f80061f6c07c803f0ade140c03a87dd123a1cb402b872f13b61adc3c38e5b001a01bc296802f0a661d142ac87c3028628f455c406f8022148a02bc7db01ae00fc00887b70f9a0ffc2cb403f8022170c30c827d03b100de00887d7007e00dc3ee8507000e1f0c14c80570fb601d40018787009614b43e689531a6e1bbc06c86dd0f521d1478b83ff1df61d7202bc507000e1f0c14c801100061e1c02580d3089218441368773078a07440eb875d152e205c3d480fb0e8900fe01b87dd0a0e00442b780030f0e012c3db80d70fb6034c224826d1e5a1dca01bc0110ade00dc02880030f0e09c43ed8d8d0e5a25fc60c80d30ee500de296829900061e1c13889f1006e00446db403781ae000c3c38271006e067462587b2806f1cac43f856f10261cb428185c70bd60a640258773006e0fec01f86290b4900fe0018787039e20ca01bc503009616a410a85eb0022) (ReplayFast.packedGroup 6 0x2fac24a80a30e55025e3ee80970d9202742db84951b09025e12b818f001a146c08e82cf179e1edc3f98039078624d2017c00d005e1f743648053078216d4566402f8fba1b24017407784ae063c2df8a2501f600cc0d0810f1e6900be00b802f013a2a02017ca3304ae063c2df800d0a360b3c01788411e6a1c2405788651c02006c7888beb024e0dbc07a80e4805f146c0c7821312fa002c0d48e0102c6043c27f830105ce00ba016c107004900662da802c802f003405280370b161c4441f8019002e253404b40198fba16d400c402d814a246200cc037014a162c3b987dd0e12219438889db0f321ea43db88a516160e240c580771041005e052858b0e12219400b80ff01f5005e0c782570b7e003400b80b3003207f400280c5035631040d0802c803316fc12b818f1e6a06ac5e7801917f5031600280f5188102ce052858b01371c2443280518f321f742ab8786807f1604421854d051d00360068036806b0eac080400d807e03342dc8035001a000c2c78051007d02162c680518e162c4c06640459e22024a01fc0350fba003401b80030b1e00fc38481ad022100fe01a87dd001a000c2c7870910ca2fac00680350006163c384886500f61f7404d80d8806b00fc0a08d0d00690106103809e806b00d4006846b07f20f8417483bf00820f8417482ed160a040a01ac0371a1a00d4256803f0b7e011402880a5012e016629e88e7181901460aa8c40808b11ac01a83fd07c200fc2df84ad01de041402281531a3d01162df80c4806b0294006858b0e2a18ec38488650e1611ac2df8d0d006a179c02280e6809f07a43cc40458fba16dc5894035946600fc0c985bf08d60034022823d01ce176c68f808506960dac1f48b051ac6339426c813d06ea08ec13680b3036202cc5ed80350f410116022836f07d22c147024045832608e40628043160a33bc0008124807f01441e6803f07f2011201fc051001a019c06f807501da01640278061019a16e41e285bb022a313401f826d029503b6686839881bf0144630823d001a1dcc052893d0f0d014668680df00a20ff423580ed0959037e006806701be05c403a40ef81e62c7409740df801a019c052858d0e1221943ee8beb01de01441fe846b17d603cc1f08b1b025e026e240898a80a3014403e807501361f7406f804e820716fc68f82ae80a301441fc800d0262040c420413188d603bc07983e1077e2c140c440d981e60592028c0d901361f74006805100ea013c34086f681b303640068067036d040e384886501ff2fac3ee4073946601ca07bc18907d1036600680d901cf03cc077846b1a3e06744238b53163204c206cc00d01de11ac2f285e70f3202946dc8709103603643b5877f0e7a1ec403082711d4d0366052852b01e6019c07380d904da065c1188b050cde06cc1f240e79b721c24432871113b603640cb829d047e156c2af8a0d0a7e0ea43c7862f04dd03666dc870910362412006c2570019021e04e8087004500d601a82aa81672f6c3a6403581fe040a006c0b3006e067c09c8c61001a039c04e82f4801b04e463080cd006e003401a818d035607ec04e80d9086a1d143cc88a70f99036609c8035001a06340d581fb035e16ec18485e6806b003409c85bb0166054468685e707d20bb41748537060a02ba006c1390166036451384731a1a0f7c1ed80f718c206347678173001a198c01a40f7827231846868039006e067c0de8663031e114a06cc1390b76179c2958037033e036409980230b261c444ed80f70f321d7429d847b0fad03de2dd8133031a07ec07b41338cc634344f640d98272318401c8037033e04cc04e80d8826704e463080b3006e03340cf81bf0a3606ec2bb8305032a0f641b28132837f00e40dec02301b3164c389865b01b106ee3318d0d08a504e609c8111006e067c0dbc7dd028f06f42c74035806a2c3a09cc1b7016611ac0dc40b3816606ec0a3804d144e11cc23583bd014a11d40888037033e164c38488cb0f9a16ec0c782271ca6342442182910bfa17fc0008139073e0bdc5f44147816602942358435006e067c2c9871313921d143cc87a9028e1f320bec4830b7212ba0a8c47302a2289a057c0af035d05460c78de5015f047405740b3837616ec63085e7016634340c68173189e0262059c1bb0b76179c6308037033e054405285930e26196c059803901b10496092817c837716fc0dd41bd835a1c220ddc037033e1f7405285930e1221940c78ba68167015c05941b987f207820dbc07b153502ce05983e505a2303a0d9c4c7163604ba0a8c04d0b76063c0a882db0032047a07bce5d051a160c0e38ce916ea03dc30741a58b7e06920d8c1f50f31067e12b8037033e05840d3c79903ea1d120d2c07b1d65068e0ac870702c1068670080430001067e00e81cf04ae309a081c10310410676079819d160a04c409683610981067607983e507d2131c1b0812e833716ec133419585d203920b2c0ef0bc217940b2812f039604b209cc3630271064621f849c831304b4576813081571b74055418597ba0b0a0c1c18302ca3a3a0c0c92710c20e8a0bec105025d05e62dd8284800f06640f6800682e7160c6a440a38d822cb405184d282d71c84396816a805300040144171813626043ee416d81f614d208ac2f9022905ae1218ca482cf219444a821682bb0cd409741578036))) (q (q (ReplayFast.packedGroup 6 0x1f72010c0030fb629443e6401f8ade163421c89df0e16105c7044009800615bc00380cd0fb600243e6843b125900260038773126621fc2e182850011006e0018dbc800f1f7400a80070f9a229426d40079506000c2b78007003622946de80f901e6262c24080eb025e0cd4741858e80372294268401580061f6a008c0eb00b1001e01b87b70ade000c0088023000e1f6c6bf87cd0ee6162c258870b10fe08bc37e80cd0ade1c2443287dd01ba123c4104011800615bc00387db1afe1dcc49b8799003e000c2b78014800f1edc0038773009e163c008870a800f000c2b78007019a1f6c6de8190800f0084011800700171ea43eb89271dda2062003c0030ade00840118773000e163438587110e121f6c3ee87d710fe20fc4328245045e3bb4376862f0bde2ccc27540078042008c3b98067000e07bc3a28407022601a4065800b049e016c01c83c1014e0f5c17b82e106560ecc1da802501a6006c068806c80431dcc00f87dd0ade000c3ed858f0e1621fc12283c10019007e033801997ea001a007c003001d00563ed8d7f1259004643f8008801b15bc2c787091196219407181868013000c2b787991cc61f6a001c03700120034014800d0012000c0b4801500060024006808f000600440fc885718fa289c0b1815f04c218544f281df0b022bbc04585750cc606ba00ac00300120034061885718fa1854066820d0022006409d801b0306005200cc0030012003451988568023000c42b8c7d017200aa006c0090ee60034066800704f202c2006c003001218542dd800d0506160c008801f016a308c16a8b87059201aa008c00311e616ec2c186150506181c19d8003040223cc09480fc801b0034008800900ce008c00bc58d0e16033437e87b6802300340338009000603342f584e302f20c2c3e6858f0e161c24389886d1196272400b87b6801b0024001808f0012000c09a817903be12043e6800d0432004428d8401004100460048003002214ac06680a50f52019c2c787131392000c14c83ad130e0e9c0da843d02f500360338009000605e43e6858f0e120a1c4658329019900263ee800d0012000c2da8d8113160e8439687d7113a2fd404e858a801b000c128800d001222943e680330062083c05280470f521c443848713075a06044ed88651392157429589ef02ee14d413682c1086a12f2006c0190b7e003455b809d000622942c9870910ca009c4f7403593e2009e136888c80330034004809d003236d2006c00300660834006802680670024033814c804f000c13085bf031e3cd4477400d8012000c2df8251001a08341c8818f1a1a23bc51380451c02010c72e8abb004e0004011853d025e12043c3874500c2078c3598592801b16fc00680090006019c01a811101e6024c519803f185e163c3848865006500fe1748c7507d100360068d0d00ce00242c7870910ca1c4c4e48a710096015c01f404b801210d408884d117b6255c2f68986807f024c1f0807307c9003668680a5001a37742c9400d80121c244328003041a09842df8391031e289c700804304c6397455d8093000200ca004c00305ae1f7400680fb001200d603381468067262c4f8848104da04bc7108f108013002400684710006188403b80a2801b000c3108ca28013000c310846b1945000e0048033000600340668053007e1b3c03f843703e201f404a895f006a12e201fc6fd0199005e21b81f107a6120c5f4896100960afa001c009019a16e4019800d001217ac18580170006245a019c0370066005c0048773019a17ac006830b009e008c4f04033801216ec309803f0295005e0198009019a005c2dc807900fe00340298437078601d403e809513521bfc0b786cf0d8a018c60b8525083101e60148008802f005c019c2d90011005e00480cd001a1e643db86fb002d00a62dd861304d2066c30985bb019a095c0c785e5144a00cc61b8e01052200a2025c44506a900f63cb8b310f3500be46e8786802f25e43c340098fba002400680170e5616d45d28052802f002400b804b00fd006638488650141002603c802f0786005c3ee85b700f6025c21a80090146000c2c78773150624d43848bdb003200f4139813e814716fc12b85e28013025c5198371001100be00b85bf00f6025c08b81091a3e178c004c097086a01e4006852b0012006c0b18d1f001a063c0d78c31005e00e40e7809d0b21025e03c801700f6025c29a85e91a3e0d2c001858f0e12219400c87dd0ee61c2c43687cd07823c542da81671275025e03c800d0a56025c00440a194921f3200cc7dd0a7a133409185ee80131f7400483c10031025e00b81a480f300343db4059815a041c096403b83ba1e1a00bc7dd002e003401b8773009e1edc01b858f0e160f0462240098012008c01d87dd00a60f042da89a9015500ee3ee853d004605d2004c0370fba1e643db88a50ee616d4027858f0e221c2438989db10ca062c32d8bf900a227c4328826d0c82002404e8e2c80130c3409a80410e8a0d6c004803b00f1005e00b8036805f095c0c785bf012d005e017801702da1f740118058802f005c3ee4097979e06a41098f34802f00bc0118017001a025c2668142812f0c3429586c90a7a008c25a87b70b161c2c388870910da276c432855917f20ab4050402f84ae063c00b800d005e14d40b68435144a025c3ee80530b6a) (ReplayFast.packedGroup 6 0x2401380250052000c3ee800110821c24432852d003a016421a80f301d6262c240800b025e04b474684d909ae0fe41db402981e603ac05580a10132031c00280830242037c06883dd021a0dcc16f8195025e035403f402581e603ac04b80231882020c09080b4804703cc0758c4101b6137c09380f680372194074400b800236e438488651b02010a004c0090a5a002c000800f156e08b4385887f0e2e08f4389865b0dce033402d8443088202ac00d8299011a18bc05687450fae1e1c01c80a900ba203200dc52d00160004004800f156e08b4385887f0e2e033400b805a80130024296801b00120a64296858b01021c2c43f89c7002f110403740098fba005c005804b01d6002c00080f3002e07dc2c6870b0e12219429687d70fba368400489a6802f03ac005800100262adc2c68711107e0152005c00b004a0064000800f003a005a00fc52d0b160204385887f138e11442278068802702844fc400b8016033400f852d0002003c00e8db900b21c24220844311961d143eb805f09262082005c01f001600046dc870910ca1f5c00987dc8017025c061802300e6002a011c58b0e121f5c3ee88651b02269a00fc019013200140688d0d015602c406280c70a5a008c00f80c90015008e0758121021a04bc240858b0e121f5c62e87dc803f162c385887f0041006e00087dd1b42069c00f4013805e1e62002c0c501b9000600a80230036001400980010f6e00ec21f89ba804700a40118001012a027404f80a4800b00a400280ab01b20272014c013000214b401980610f2600a43c083c503ba00fa019c0290a5a001400080ab01b21fe40364029802600f400280ab01b2022a009c029013a006c06780130052001404784b500021e4c03d87570b1e0164385871110fe276c38b821d1ae100a60668001005200ec018c09b0b1d004e2c583c101021c2c384886d10fe21944658053017e011400940298046024c0668001013e00c405c826d006a162a011c02900460102014c029004700cc011800101161fe409b822c806700cc00280ab01b20106011803d8a5a01843db4033800a02ac06c80298f6e033c011858b0e1621fc022852d010221b405f8709119621941e080530027015c410400d887e1eda002c0050002006c00689b90e422274009400d801a35fa009c03b0b1d00360098005000200343fc809d0b1a1c2c43f801b0041004e0008005001a1fe404480bb0b1a1c2c43f80cd0fba03cc075804d0156006c0408a09047a10d41f48b1b01e207ac097400d800a006c0324005800200cc002802900261f7403c809d0b161c2c388870910fe276c432801b01022824060807d007a00343da403d8002244466e879304e60a8a019c033000202e4020804704da0a3401ac5f50e110016019808b01a6001405c8d0d04563102019c0350046162c38587090e261f3443f86c1119627240194035819a00d2009c28d0b06056c0098091081900d600087dd006a1edc3e6829b0f3100d60008049006a1fe42c78709007a1c4c4e488cb0e161b0443f87cd006710ec528817d00c626d424183c5016e198401983530c9100f6066803d0fb9012606580d3014e047c01ac01b0091001e01a800681c33cd40034087810e001a002c005000d037e149800681bb098c00340db8cc6001a06cc315000d035e17e800681a7058400340d19cba001a065c159000d020e0418006818f0a0400340c58722001a048c091000d030e7488006817b34fc00340b99a86001a05acc33000d02ce700800681632aec00340af83f2001a026c04d000d02b60d580068157063c00340a784a6001a051c255000d0286125800681330834003409783f6001a04ac1fd000d024e109800680cb001c000818f05b608f40324049800e00040c7804905b605fc042403d90ca00f45028da304e20462047c00701f203cc725404b8a1a162c385887f138e14342c5870910ca1c4441f889d0f6e113c3cc87d7009605aa045c1a3000d022600380eb009a03cc2008ea307ce046c09082e902ad019601d89888063001c109818f0a0605fc54a8129000a32a2000c0010029006607080068003001c0328001040a00c4023870b10fe271c003801900ca000410280311cb60a643db80470e1621fc0454001800e019472d800100620222000c007041e092c13b82b501ae042c4fc823101d63014000810e80cb0054003801900ca396c3db8299008e1c2c43f89c7011729cc228844f048d0226023870b10fe35fc4e34085847a020203dc07b0f25020612f858a807700ec3cc407f800e0da41b3809880fb01e40f9879880f707cc3ab40798ea61d6c14d8756805b0414016407780be0f1413f4075800e06340fd851b146a34fc06383311a822622039c46d009d01c61bb800680df110c034406d800e0ff46868c3f00d710d402c40698032091a033ce8d09b1013e0dc800680330664003c0370ee600640278006801312040044019806e1dcc0038067003200543eb800700ce020400787dc80c705f45ac80db11c1002643f86e71372002421a815c801b0c6c00640618ade052202dc56f017901662b789de80af15bc07140538ade062a025c56f06f901162b7822e808715bc73b403f8ade238a001c003011100ce2b784188057000c0384029800601ba013c0030a6500262b78528800f15bc0048023010a001a012c7d70102)) (q (ReplayFast.packedGroup 4 0x942968003014a053c28180970172343403880c304da08f405180c905e223543ee4005800602940a7850301560284062809901ae031c05880051a1a020c06480d100560c040ca8d5d067a05140c240098142000405580e10159000e00a8003019a14b400780010012007402c84411cc203046dc870911961d1402f83c5052e2082004c0190005001e05080ab013234340418c888007002c2c5870b10fe271c00680090016162c385887f138e29cc11e870910ca000c02880eb0016162c38488650532007c00387be800703d407580130b0a10d400080ab1afe004400d8bed000600b409582890399000e7468003025e005c26b83b706be0e2c19384e90689006e07580b2802f000c0334013814200042c280af0575002e00480010a5a002c009801b0532005c2c280228037004c005852d000207dc2c680591cc21c4438484430882276c46580690c5e24ec00d87650e9a01dc4b24023800202840578277046e223a00bcab700b2005c73040138a5a002400080130046009604d8840804714b400580ab0532031c1a5858b0e16020443f806f138d004e00080ab012e02f405c828b19d2034404280ac801700040058013156e1634384886500a200040058013156e1f742c6870910ca03ac003401381d614b400480010026008c0fb806a8017) (ReplayFast.packedGroup 2 0xdc00a8001013a000a000c005019a00043db843f003200244954001800602940028087029e033400080070a5a2104385887f137210d40278020800b053c00180a50a5a001400480750061002600081a6800b00143db8001029e02645fa838d0e1621fc4e3843f01d60022002c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464785 : (runProg 6 (evenMask 217) (s2464785,get4 s2464785 0) p2464785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h50 h53 h56 h58 h59 h64 h107 h114 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u93 := (R (R (R Z4083 u29 29) u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2464785 := ⟨⟨⟨⟨⟨(R u65 Z32 65),Z1406,Z2264,Z3254⟩,⟨Z556,Z1566,Z2382,Z3579⟩,⟨Z749,Z1775,Z2646,Z3839⟩,⟨Z1194,(R u7 Z1973 7),(R u121 Z3036 121),Z4066⟩⟩,⟨⟨(R u71 Z312 71),Z1422,Z2306,Z3306⟩,⟨Z579,Z1593,Z2410,Z3658⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1837,(R (R Z2695 u114 114) u120 120),Z3876⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2011,Z3098,Z4101⟩⟩,⟨⟨Z451,Z1494,Z2337,Z3353⟩,⟨(R u6 Z653 6),Z1634,Z2464,Z3735⟩,⟨Z985,Z1883,(R u56 Z2811 56),Z4023⟩,⟨Z1365,(R u57 (R u43 Z2067 43) 57),(R u121 Z3143 121),Z4132⟩⟩,⟨⟨(R u43 Z484 43),Z1520,Z2361,Z3446⟩,⟨(R u7 Z700 7),Z1693,(R (R (R Z2537 u81 81) u114 114) u117 117),Z3789⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),(R u57 Z2924 57),Z4045⟩,⟨Z1384,(R Z2164 u122 122),(R Z3205 u122 122),Z4156⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1410,Z2268,Z3260⟩,⟨Z563,(R u93 Z1571 93),(R u43 Z2387 43),Z3614⟩,⟨(R Z760 u8 8),(R (R Z1797 u67 67) u107 107),(R u56 Z2654 56),Z3858⟩,⟨(R (R Z1214 u72 72) u120 120),(R u7 Z1978 7),Z3052,Z4071⟩⟩,⟨⟨(R u65 Z399 65),(R u93 Z1457 93),Z2323,(R Z3314 u120 120)⟩,⟨(R u93 Z618 93),(R Z1609 u64 64),Z2418,Z3707⟩,⟨Z933,Z1846,(R u53 (R Z2721 u49 49) 53),Z3881⟩,⟨(R Z1317 u122 122),(R u56 Z2023 56),(R Z3102 u122 122),(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨Z459,(R (R Z1506 u22 22) u29 29),Z2342,Z3376⟩,⟨(R u70 Z668 70),Z1638,Z2468,Z3749⟩,⟨Z992,(R (R Z1903 u69 69) u117 117),(R u53 Z2820 53),Z4029⟩,⟨Z1372,(R u121 Z2098 121),Z3178,Z4138⟩⟩,⟨⟨Z506,Z1526,Z2366,Z3514⟩,⟨(R u71 Z717 71),Z1721,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3805⟩,⟨(R u71 Z1142 71),(R u70 Z1946 70),(R u121 Z2937 121),Z4050⟩,⟨Z1388,(R Z2168 u122 122),(R Z3210 u122 122),Z4167⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1414,(R Z2272 u107 107),Z3291⟩,⟨Z568,(R u93 Z1576 93),Z2392,Z3620⟩,⟨Z781,(R Z1820 u44 44),(R u56 Z2664 56),Z3862⟩,⟨(R u121 Z1252 121),(R u71 Z1994 71),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4090⟩⟩,⟨⟨(R u65 Z409 65),(R u93 (R Z1475 u85 85) 93),Z2327,Z3328⟩,⟨(R Z628 u69 69),Z1619,(R Z2433 u107 107),Z3715⟩,⟨(R (R Z948 u67 67) u81 81),Z1850,(R u56 Z2767 56),Z3885⟩,⟨(R Z1321 u122 122),Z2038,(R u57 (R u53 Z3110 53) 57),Z4112⟩⟩,⟨⟨(R Z468 u66 66),(R u93 Z1511 93),Z2348,Z3385⟩,⟨(R u70 Z676 70),(R u65 Z1675 65),Z2477,Z3760⟩,⟨Z998,(R u6 Z1914 6),(R (R Z2853 u117 117) u120 120),Z4033⟩,⟨Z1376,Z2117,(R Z3182 u64 64),Z4144⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1541,Z2371,Z3566⟩,⟨(R u71 Z726 71),(R (R Z1743 u66 66) u114 114),Z2625,Z3827⟩,⟨(R u71 Z1155 71),(R u70 Z1951 70),(R u121 Z2941 121),Z4055⟩,⟨Z1392,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z1392⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1418,Z2297,Z3297⟩,⟨Z575,Z1587,Z2396,Z3645⟩,⟨(R Z789 u72 72),Z1828,Z2682,Z3868⟩,⟨Z1269,(R u71 Z2002 71),Z3085,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨Z421,(R u93 (R Z1479 u85 85) 93),Z2331,Z3337⟩,⟨(R u6 Z644 6),Z1626,(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨(R (R Z974 u18 18) u19 19),(R u53 Z1866 53),Z2806,Z4017⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),(R (R Z2061 u72 72) u120 120),(R u57 (R u53 Z3122 53) 57),Z4117⟩⟩,⟨⟨(R Z473 u66 66),(R u93 Z1516 93),Z2357,Z3432⟩,⟨Z686,(R u65 Z1682 65),Z2485,Z3764⟩,⟨Z1003,(R u6 Z1923 6),(R (R u56 Z2880 56) u64 64),Z4039⟩,⟨Z1380,Z2154,Z3198,(R (R Z4150 u50 50) u114 114)⟩⟩,⟨⟨(R Z551 u44 44),(R u93 Z1562 93),Z2377,Z3574⟩,⟨(R u71 Z732 71),(R u43 Z1754 43),Z2642,Z3831⟩,⟨(R u56 Z1181 56),(R u7 Z1965 7),(R (R u121 Z2945 121) u122 122),Z4061⟩,⟨Z1402,Z2260,Z3243,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z1407,Z2265,Z3257⟩,⟨Z557,Z1567,(R u43 Z2383 43),Z3602⟩,⟨Z751,Z1778,Z2647,Z3840⟩,⟨Z1200,(R u7 Z1974 7),(R u121 Z3038 121),Z4068⟩⟩,⟨⟨(R u71 Z313 71),Z1426,Z2309,Z3309⟩,⟨Z580,Z1595,Z2411,Z3661⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1839,(R (R Z2696 u114 114) u120 120),Z3877⟩,⟨Z1298,Z2016,(R Z3099 u122 122),Z4102⟩⟩,⟨⟨Z453,Z1497,Z2339,Z3372⟩,⟨(R u70 Z661 70),Z1635,Z2465,Z3737⟩,⟨Z986,Z1889,(R u56 Z2814 56),Z4024⟩,⟨Z1369,(R u57 Z2070 57),(R u121 (R u93 Z3144 93) 121),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨(R u43 Z493 43),Z1522,Z2362,Z3472⟩,⟨(R u7 Z703 7),Z1704,Z2594,Z3791⟩,⟨(R u70 Z1102 70),(R u70 Z1940 70),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z4046⟩,⟨Z1385,Z2165,(R Z3206 u122 122),Z4157⟩⟩⟩,⟨⟨⟨Z187,Z1411,Z2269,Z3261⟩,⟨Z564,(R u93 Z1572 93),(R u43 Z2388 43),Z3616⟩,⟨Z771,(R (R Z1798 u67 67) u107 107),Z2655,Z3859⟩,⟨(R (R Z1215 u72 72) u120 120),(R u71 Z1988 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z402 65),(R u93 Z1458 93),Z2324,(R Z3315 u120 120)⟩,⟨Z619,(R Z1610 u64 64),Z2422,Z3708⟩,⟨Z942,Z1847,Z2753,Z3882⟩,⟨(R Z1318 u122 122),(R u56 Z2025 56),(R Z3104 u122 122),Z4107⟩⟩,⟨⟨Z460,(R u93 Z1508 93),Z2343,Z3380⟩,⟨(R u70 Z670 70),Z1639,Z2470,Z3756⟩,⟨Z993,Z1905,Z2823,Z4030⟩,⟨Z1373,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),Z4139⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1533,Z2367,Z3546⟩,⟨(R u71 Z720 71),Z1724,(R (R Z2619 u19 19) u59 59),Z3806⟩,⟨(R u71 Z1144 71),(R u70 Z1947 70),(R u121 Z2938 121),Z4051⟩,⟨Z1389,(R Z2169 u122 122),Z3211,Z1389⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),Z1415,(R Z2274 u107 107),Z3293⟩,⟨Z569,Z1578,(R u43 Z2393 43),Z3632⟩,⟨Z784,(R Z1824 u44 44),(R u56 Z2665 56),Z3863⟩,⟨(R u121 (R u93 Z1255 93) 121),(R u71 Z1997 71),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z411 65),(R u93 (R Z1476 u85 85) 93),Z2328,Z3331⟩,⟨(R u6 Z635 6),Z1621,(R Z2434 u107 107),Z3716⟩,⟨(R (R Z950 u67 67) u81 81),Z1851,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3886⟩,⟨Z1322,Z2042,(R u57 Z3111 57),Z4114⟩⟩,⟨⟨(R Z469 u66 66),(R u93 Z1512 93),Z2351,Z3386⟩,⟨(R u70 Z677 70),(R u65 Z1676 65),Z2482,Z3761⟩,⟨Z1000,(R u6 Z1915 6),(R (R Z2854 u117 117) u120 120),Z4035⟩,⟨Z1377,(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4145⟩⟩,⟨⟨Z527,Z1544,Z2372,Z3569⟩,⟨(R u71 Z727 71),(R (R Z1744 u66 66) u114 114),Z2630,Z3828⟩,⟨(R u71 Z1156 71),Z1952,(R u121 Z2942 121),(R (R Z4056 u50 50) u114 114)⟩,⟨Z1393,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3234 u59 59) u64 64),Z1393⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1419,Z2299,Z3300⟩,⟨Z576,Z1588,Z2398,Z3651⟩,⟨(R Z791 u72 72),Z1830,Z2683,Z3873⟩,⟨(R (R Z1290 u18 18) u25 25),(R u71 Z2003 71),Z3095,Z4096⟩⟩,⟨⟨Z437,(R u93 (R Z1480 u85 85) 93),Z2332,Z3339⟩,⟨(R u6 Z647 6),Z1627,(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨(R Z977 u18 18),(R (R Z1874 u5 5) u33 33),(R u56 (R u53 Z2807 53) 56),Z4019⟩,⟨Z1353,(R (R Z2062 u72 72) u120 120),(R u121 Z3132 121),Z4120⟩⟩,⟨⟨Z474,(R u93 Z1517 93),Z2358,Z3437⟩,⟨(R u7 Z691 7),(R u65 Z1684 65),Z2486,Z3784⟩,⟨(R u70 Z1095 70),(R u6 Z1924 6),(R (R u56 Z2881 56) u64 64),Z4040⟩,⟨Z1381,Z2156,Z3199,(R (R Z4151 u50 50) u114 114)⟩⟩,⟨⟨(R Z553 u44 44),(R u93 Z1563 93),Z2378,Z3575⟩,⟨Z735,(R u43 Z1763 43),Z2643,Z3833⟩,⟨(R (R (R Z1184 u8 8) u22 22) u23 23),(R u7 Z1967 7),(R u121 Z3026 121),Z4062⟩,⟨Z1403,Z2261,Z3245,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1408,Z2266,Z3258⟩,⟨Z560,Z1569,Z2384,Z3603⟩,⟨Z755,Z1784,(R u56 Z2652 56),Z3841⟩,⟨(R (R Z1212 u72 72) u120 120),(R u7 Z1976 7),(R u121 Z3040 121),Z4069⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1427,Z2315,(R Z3311 u120 120)⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1599,Z2412,Z3689⟩,⟨Z929,Z1841,(R (R Z2699 u114 114) u120 120),Z3878⟩,⟨Z1303,(R u56 Z2019 56),(R Z3100 u122 122),Z4104⟩⟩,⟨⟨Z454,Z1500,Z2340,Z3373⟩,⟨(R u70 Z664 70),Z1636,Z2466,Z3739⟩,⟨Z989,(R (R Z1901 u69 69) u117 117),(R u53 Z2817 53),(R (R Z4025 u50 50) u114 114)⟩,⟨Z1370,(R u57 (R u43 Z2076 43) 57),(R u121 (R u93 Z3150 93) 121),Z4134⟩⟩,⟨⟨Z501,Z1523,Z2363,Z3510⟩,⟨(R u7 Z706 7),(R (R (R Z1716 u2 2) u33 33) u50 50),(R (R Z2615 u49 49) u59 59),Z3792⟩,⟨(R u70 Z1103 70),(R u70 Z1941 70),(R u121 Z2935 121),Z4047⟩,⟨Z1386,(R Z2166 u122 122),(R Z3207 u122 122),Z4165⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1412,(R Z2270 u107 107),Z3262⟩,⟨Z565,(R u93 Z1573 93),(R u43 Z2389 43),Z3618⟩,⟨Z775,Z1799,Z2656,Z3860⟩,⟨(R u121 Z1246 121),(R u71 Z1991 71),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z403 65),(R u93 Z1460 93),Z2325,(R Z3316 u120 120)⟩,⟨(R u93 Z622 93),(R Z1612 u64 64),Z2424,Z3710⟩,⟨(R (R Z945 u67 67) u81 81),Z1848,(R u56 (R u53 Z2755 53) 56),Z3883⟩,⟨(R Z1319 u122 122),(R u56 Z2028 56),Z3105,Z4110⟩⟩,⟨⟨Z463,(R u93 Z1509 93),Z2345,Z3382⟩,⟨(R u70 Z673 70),(R u65 Z1670 65),Z2471,Z3758⟩,⟨Z995,(R u6 Z1909 6),Z2849,Z4031⟩,⟨Z1374,(R u121 Z2107 121),(R (R Z3180 u58 58) u64 64),(R (R Z4140 u50 50) u114 114)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1534,Z2368,Z3563⟩,⟨(R u71 Z721 71),Z1730,Z2621,Z3823⟩,⟨(R u71 Z1146 71),(R u70 Z1949 70),(R u121 Z2939 121),Z4052⟩,⟨Z1390,(R u43 Z2185 43),Z3231,Z1390⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1416,Z2276,Z3294⟩,⟨Z570,Z1579,(R u43 Z2394 43),Z3642⟩,⟨(R Z786 u72 72),(R Z1825 u44 44),(R u56 Z2666 56),Z3864⟩,⟨(R u121 Z1258 121),(R u71 Z1999 71),Z3083,Z4093⟩⟩,⟨⟨(R u65 Z412 65),(R u93 Z1477 93),Z2329,Z3333⟩,⟨(R u6 Z638 6),Z1623,Z2435,Z3718⟩,⟨Z951,Z1852,(R (R (R Z2801 u114 114) u117 117) u120 120),Z4015⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2048,(R u57 (R u53 Z3116 53) 57),Z4115⟩⟩,⟨⟨(R Z471 u66 66),(R u93 Z1513 93),Z2353,Z3388⟩,⟨(R u70 Z679 70),(R u65 Z1679 65),Z2483,Z3762⟩,⟨Z1001,(R u6 Z1918 6),(R (R Z2855 u117 117) u120 120),Z4036⟩,⟨Z1378,(R (R Z2140 u44 44) u58 58),Z3186,Z4146⟩⟩,⟨⟨Z528,Z1553,Z2374,Z3570⟩,⟨(R u71 Z729 71),(R (R Z1745 u66 66) u114 114),Z2633,Z3829⟩,⟨(R Z1158 u85 85),Z1958,(R u121 Z2943 121),Z4057⟩,⟨Z1394,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z1420,Z2304,Z3302⟩,⟨Z577,Z1589,(R u43 Z2399 43),Z3652⟩,⟨Z882,Z1833,Z2693,Z3874⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u71 Z2004 71),Z3096,Z4099⟩⟩,⟨⟨Z440,Z1481,Z2333,Z3341⟩,⟨(R u6 Z648 6),Z1628,(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨Z978,Z1879,(R u56 (R u53 Z2808 53) 56),Z4020⟩,⟨Z1354,(R (R Z2063 u72 72) u120 120),(R u121 Z3137 121),Z4121⟩⟩,⟨⟨Z480,Z1518,Z2359,Z3443⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),Z2487,Z3786⟩,⟨(R u70 Z1097 70),(R u6 Z1925 6),(R (R u56 Z2884 56) u64 64),(R (R Z4041 u50 50) u114 114)⟩,⟨Z1382,Z2158,Z3200,(R (R Z4152 u50 50) u114 114)⟩⟩,⟨⟨Z554,(R u93 Z1564 93),Z2379,Z3577⟩,⟨Z739,(R (R Z1769 u3 3) u33 33),Z2644,Z3835⟩,⟨Z1190,(R u7 Z1968 7),(R u121 Z3027 121),Z4064⟩,⟨Z1404,Z2262,Z3246,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1409,Z2267,Z3259⟩,⟨Z562,Z1570,Z2385,Z3613⟩,⟨Z758,(R (R Z1794 u67 67) u107 107),(R u56 Z2653 56),Z3854⟩,⟨(R (R Z1213 u72 72) u120 120),(R u7 Z1977 7),(R Z3050 u107 107),(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z396 65),(R u93 Z1455 93),Z2317,(R Z3312 u120 120)⟩,⟨(R u93 Z616 93),Z1601,Z2416,Z3696⟩,⟨Z931,Z1842,(R u53 Z2703 53),Z3880⟩,⟨Z1312,Z2022,(R Z3101 u122 122),Z4105⟩⟩,⟨⟨Z457,(R (R Z1502 u22 22) u29 29),Z2341,Z3375⟩,⟨(R u70 Z667 70),Z1637,Z2467,Z3746⟩,⟨Z990,(R (R Z1902 u69 69) u117 117),(R u53 Z2818 53),Z4026⟩,⟨Z1371,(R u121 Z2096 121),Z3158,Z4137⟩⟩,⟨⟨Z503,Z1525,Z2365,Z3512⟩,⟨(R u71 Z714 71),Z1720,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3803⟩,⟨(R Z1105 u85 85),(R u70 Z1944 70),(R u121 Z2936 121),Z4048⟩,⟨Z1387,(R Z2167 u122 122),(R Z3209 u122 122),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1413,(R Z2271 u107 107),Z3263⟩,⟨Z566,(R u93 Z1575 93),Z2390,Z3619⟩,⟨Z777,Z1812,Z2657,Z3861⟩,⟨(R u121 (R u93 Z1249 93) 121),(R u71 Z1993 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z405 65),(R u93 Z1466 93),Z2326,Z3320⟩,⟨(R u93 Z625 93),(R Z1613 u64 64),(R Z2430 u107 107),Z3713⟩,⟨(R (R Z947 u67 67) u81 81),Z1849,(R u56 (R u53 Z2756 53) 56),Z3884⟩,⟨(R Z1320 u122 122),(R Z2033 u8 8),(R u57 Z3106 57),Z4111⟩⟩,⟨⟨Z466,(R u93 Z1510 93),Z2346,Z3384⟩,⟨(R u70 Z674 70),(R u65 Z1673 65),Z2473,Z3759⟩,⟨Z996,(R u6 Z1912 6),Z2850,Z4032⟩,⟨Z1375,(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64),Z4141⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1540,Z2369,Z3564⟩,⟨(R u71 Z723 71),(R (R Z1742 u66 66) u114 114),Z2624,Z3826⟩,⟨(R u71 Z1153 71),(R u70 Z1950 70),(R u121 Z2940 121),Z4054⟩,⟨Z1391,(R u43 Z2188 43),(R (R Z3232 u59 59) u64 64),Z1391⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1417,Z2278,Z3296⟩,⟨Z574,Z1585,(R u43 Z2395 43),Z3644⟩,⟨(R Z787 u72 72),Z1826,Z2681,Z3866⟩,⟨(R u121 (R u93 Z1261 93) 121),(R u71 Z2000 71),Z3084,Z4094⟩⟩,⟨⟨Z417,(R u93 (R Z1478 u85 85) 93),Z2330,Z3335⟩,⟨(R u6 Z641 6),Z1625,(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨(R (R Z973 u18 18) u19 19),(R u53 Z1860 53),(R (R (R Z2802 u114 114) u117 117) u120 120),Z4016⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2060 u72 72) u120 120),(R u57 Z3117 57),(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨(R Z472 u66 66),(R u93 Z1514 93),Z2356,Z3390⟩,⟨Z682,(R u65 Z1681 65),Z2484,Z3763⟩,⟨Z1002,(R u6 Z1920 6),(R (R Z2856 u117 117) u120 120),Z4037⟩,⟨Z1379,(R (R Z2141 u44 44) u58 58),Z3192,(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨(R Z550 u44 44),(R u93 Z1561 93),Z2376,Z3572⟩,⟨(R u71 Z730 71),Z1746,Z2641,Z3830⟩,⟨Z1163,(R u7 Z1962 7),(R u121 Z2944 121),Z4060⟩,⟨Z1395,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z3237 u59 59),Z1395⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1421,Z2305,Z3303⟩,⟨Z578,Z1590,(R u43 Z2401 43),Z3654⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1836,(R (R Z2694 u114 114) u120 120),Z3875⟩,⟨(R (R Z1292 u25 25) u58 58),Z2005,Z3097,Z4100⟩⟩,⟨⟨Z450,Z1493,Z2335,Z3351⟩,⟨(R u6 Z650 6),Z1633,Z2463,Z3733⟩,⟨Z981,Z1880,(R u56 (R u53 Z2809 53) 56),Z4021⟩,⟨Z1360,Z2064,(R u121 (R u93 Z3138 93) 121),Z4122⟩⟩,⟨⟨(R u43 Z481 43),Z1519,Z2360,Z3445⟩,⟨(R u7 Z695 7),Z1687,(R u121 Z2528 121),Z3787⟩,⟨(R u70 Z1099 70),(R u70 Z1935 70),(R (R u56 Z2885 56) u64 64),Z4042⟩,⟨Z1383,Z2161,Z3204,Z4155⟩⟩,⟨⟨Z555,Z1565,Z2381,Z3578⟩,⟨Z745,Z1773,Z2645,Z3837⟩,⟨Z1191,(R u7 Z1971 7),(R u121 Z3029 121),Z4065⟩,⟨Z1405,Z2263,Z3247,Z1405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464785 ok2464785)
