import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6913040425) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 3293473) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 92369177608216) (lf 12685107373) (lf 12685107373)) (lf 1531270608053633044)) (node (node (lf 918828892453732484) (lf 69826438324271) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 3162451) (lf 101716705222823) (lf 101716705222823)) (node (lf 6644342851) (lf 126458065109076) (lf 6644342851) (lf 6644342851)) (lf 9150593986187843141784)) (node (node (lf 117110136283283) (lf 140754200477912) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 3473779) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 9298167940976408625308)) (node (node (lf 120409073885339) (lf 2105599) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577257623) (lf 17046683653) (lf 16577257623) (lf 16577257623)) (lf 8707854109071898132676) (lf 9445746397716005191840))) (node (node (node (lf 1335443) (lf 59930565173291) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 3244331) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (lf 1761367)) (node (node (lf 1695879) (lf 140203773485263) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 3391835) (lf 96218878664867) (lf 96218878664867)) (node (lf 8338874188302428700867) (lf 128657491050586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 121510733439131)) (node (node (lf 118207768879251) (lf 68727731888189) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 3441021) (lf 3959857203) (lf 3959857203)) (lf 972891882211819716) (lf 105784551419033653416149022)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (node (lf 16711622837) (lf 14228185172) (lf 16711622837) (lf 16711622837)) (lf 13893198023) (lf 15772459235))) (node (node (node (lf 581639) (lf 1062978719843958954) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 3391803) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 123157382692916) (lf 17114325179) (lf 17114325179)) (lf 122609976533143)) (node (node (lf 1812111379) (lf 130857723101360) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 3309923) (lf 7315234859) (lf 7315234859)) (node (lf 117111747289283) (lf 136354877866086) (lf 117111747289283) (lf 117111747289283)) (lf 68725718605853)) (node (node (lf 10330428900450345598984) (lf 2089087) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638579237) (lf 139269) (lf 31339638579237) (lf 31339638579237)) (lf 129206509478091) (lf 140202699579551)) (node (node (lf 2214846491) (lf 3244301) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 17046683655) (lf 1531963) (lf 1531963)) (lf 14027432137) (lf 7315693637))) (node (node (node (lf 630801) (lf 130307900350669) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 3342661) (lf 127004935774371) (lf 127004935774371)) (node (lf 17248526521) (lf 138550948364346) (lf 17248526521) (lf 17248526521)) (lf 136903762043081)) (node (node (lf 7748434236364146507923) (lf 1728691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 3359083) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 139103053766869)) (node (node (lf 7969714099905612644488) (lf 1153061708849987774) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447573) (lf 14362001413) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 123710025212121)) (node (node (lf 14966579355) (lf 3227927) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 14630469649) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698586323) (lf 6913024071)))) (node (node (node (node (lf 286727) (lf 8121000009) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3506467) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665309) (lf 116558433779736) (lf 103916399665309) (lf 103916399665309)) (lf 119311307530389)) (node (node (lf 253959) (lf 16040943847) (lf 253959) (lf 253959)) (node (lf 792726454291169416) (lf 3375445) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5570650179) (lf 139652204838996) (lf 5570650179) (lf 5570650179)) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 140754200232120) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 3375481) (lf 26941189365801) (lf 26941189365801)) (lf 44535120453701) (lf 53332690034719)) (node (node (lf 120409073868947) (lf 17249050849) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986675349635222) (lf 1187975) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6376005711) (lf 1859683))) (node (node (node (lf 1089541) (lf 58830516477995) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 3178801) (lf 29139809902627) (lf 29139809902627)) (node (lf 1432213954964602910) (lf 123156577386536) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 1540282755446358086)) (node (node (lf 927837191354318982) (lf 9372022478413690945710) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3195229) (lf 129204227498147) (lf 129204227498147)) (node (lf 46734412128323) (lf 125359358771296) (lf 46734412128323) (lf 46734412128323)) (lf 999920078253801626)) (node (node (lf 10671546515) (lf 14020102025499227553852) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 3359103) (lf 3959840787) (lf 3959840787)) (lf 972891882211819656) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 14630838362) (lf 12416524441) (lf 12416524441)) (lf 16040714439) (lf 15504007363))) (node (node (node (lf 1630343) (lf 59930565189709) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 3277117) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 136351522422836) (lf 17114325151) (lf 17114325151)) (lf 8191327264458147414166)) (node (node (lf 3422740499) (lf 1007715) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 3457381) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 138554169589866) (lf 125907840344261) (lf 125907840344261)) (lf 68725987057741)) (node (node (lf 119307280507029) (lf 14093889002893577404478) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 10200743941) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 9371954918371161129118)) (node (node (lf 2080595991) (lf 3162383) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 11274616849) (lf 33539064487963) (lf 33539064487963)) (lf 1728595) (lf 13134568224772871192612))) (node (node (node (lf 630813) (lf 16980484325) (lf 630813) (lf 630813)) (node (lf 11745419427) (lf 3342663) (lf 11745419427) (lf 11745419427)) (node (lf 12416589985) (lf 119860189937736) (lf 12416589985) (lf 12416589985)) (lf 136904298930389)) (node (node (lf 46732801122323) (lf 16712130775) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 3178861) (lf 7449468971) (lf 7449468971)) (lf 98531217785703672605851654) (lf 123709890928845)) (node (node (lf 7969822190145161560200) (lf 70927023841401) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 15033171973) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3424537) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855786745484361882) (lf 15301640209) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430134467) (lf 131407143526599)))) (node (node (node (node (lf 548899) (lf 1621361843396968520) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3227941) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685058221) (lf 125354526933016) (lf 12685058221) (lf 12685058221)) (lf 121510599237781)) (node (node (lf 647199) (lf 17114718439) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 3490133) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 126458199326806) (lf 13624713411) (lf 13624713411)) (lf 104576584825608357357961290)) (node (node (lf 7822230220957683957892) (lf 8389615675) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 3473785) (lf 11879702697) (lf 11879702697)) (lf 12101424440460528091144) (lf 69825498701903)) (node (node (lf 1286173) (lf 2105593) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 11275395112) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 6778806307))) (node (node (node (lf 565253) (lf 109412288176133265261412394) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3473717) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 136350717116456) (lf 17114325179) (lf 17114325179)) (lf 12617996332616565440534)) (node (node (lf 401425) (lf 17248936145) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 3342687) (lf 129205167055019) (lf 129205167055019)) (node (lf 55531042054213) (lf 138553498501216) (lf 55531042054213) (lf 55531042054213)) (lf 53332555817045)) (node (node (lf 1253401) (lf 141304224653533) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 3473791) (lf 12148170899) (lf 12148170899)) (lf 58829040083011) (lf 140202833862863)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 15301927012) (lf 12416622745) (lf 12416622745)) (lf 53331750412361) (lf 8634112179769926238370))) (node (node (node (lf 79791760533807327459983364) (lf 68726792429645) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 3277119) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819308721) (lf 116560715481146) (lf 12819308721) (lf 12819308721)) (lf 9076798001593970114710)) (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 3408231) (lf 15906218155) (lf 15906218155)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 105180088500219139439820828)) (node (node (lf 119309428007063) (lf 141304358953183) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 12080021509) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 53332690051105)) (node (node (lf 6375596055) (lf 3293455) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665754) (lf 12482723857) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5704933395) (lf 130307497435301))) (node (node (node (lf 1417361) (lf 16980484269) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 3195211) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153025970829459616) (lf 128656283091016) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 136903762026649)) (node (node (lf 46732801187861) (lf 2089207) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 3211631) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 1729453183866994808) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308711) (lf 15435874309) (lf 12819308711) (lf 12819308711)) (lf 14832738507) (lf 123709890961617)) (node (node (lf 10625473221738958618640) (lf 3195163) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860085) (lf 15704342545) (lf 68723570860085) (lf 68723570860085)) (lf 8043744303020015894674) (lf 1108016365720846534)))) (node (node (node (node (lf 1597573) (lf 61030211084387) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 3424553) (lf 15235063971) (lf 15235063971)) (node (lf 16980091037) (lf 138548666662936) (lf 16980091037) (lf 16980091037)) (lf 990910679573217428)) (node (node (lf 1433745) (lf 17114718383) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3424599) (lf 58827831894059) (lf 58827831894059)) (node (lf 14161600707) (lf 139652339056726) (lf 14161600707) (lf 14161600707)) (lf 104576584825607806998102042)) (node (node (lf 47830836387863) (lf 8255266907) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686313) (lf 3219847) (lf 11879686313) (lf 11879686313)) (lf 114912455614601) (lf 69825364451407)) (node (node (lf 6241361947) (lf 3195139) (lf 6241361947) (lf 6241361947)) (node (lf 1405189058262794264) (lf 12483354682) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14027448523) (lf 7181459523))) (node (node (node (lf 1613957) (lf 131407411765419) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3211577) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 109963242962996) (lf 17114325167) (lf 17114325167)) (lf 122610110881943)) (node (node (lf 1450129) (lf 17248919729) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 3490145) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681115943859833552900) (lf 136354743648356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 51133398294605)) (node (node (lf 31338296188949) (lf 140754468700348) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550824099) (lf 57349) (lf 12550824099) (lf 12550824099)) (lf 12175256455500821782594) (lf 122610245099679)) (node (node (lf 14832345237) (lf 3227913) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 16643981319) (lf 12416524441) (lf 12416524441)) (lf 123709085573321) (lf 6778806309))) (node (node (node (lf 7379382255801213173892) (lf 16980484331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846892702916925472774) (lf 3424579) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17248542897) (lf 125356808634426) (lf 17248542897) (lf 17248542897)) (lf 119311441764505)) (node (node (lf 10403111059) (lf 2023635) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 3211625) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 123709890977997)) (node (node (lf 119307280490633) (lf 140204310388959) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 13422362629) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448843) (lf 12987084341976450695200)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 14227767313) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627) (lf 1062975421309026468))) (node (node (node (lf 1679493) (lf 1957999) (lf 1679493) (lf 1679493)) (node (lf 3825541157) (lf 3178833) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (lf 136903761928345)) (node (node (lf 99516071190675) (lf 2039929) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 3482023) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 8265136760400524181660)) (node (node (lf 102815008792731) (lf 17249067261) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819259543) (lf 16643981317) (lf 12819259543) (lf 12819259543)) (lf 15906513101) (lf 123709622460577)) (node (node (lf 123705863954585) (lf 3178785) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 16912449553) (lf 68723570810909) (lf 68723570810909)) (lf 46734814781461) (lf 1108016365720617126))))) (node (node (node (node (node (lf 286725) (lf 8121016393) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 3359011) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12685107357) (lf 98966247473176) (lf 12685107357) (lf 12685107357)) (lf 12544200348022960848916)) (node (node (lf 253969) (lf 69826438291535) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 3227987) (lf 97318121808009) (lf 97318121808009)) (node (lf 5033746499) (lf 128657088397396) (lf 5033746499) (lf 5033746499)) (lf 9150593986187708924056)) (node (node (lf 99516339658901) (lf 140754200477880) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 3506547) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 1826911)) (node (node (lf 102815008776339) (lf 17249067233) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096216887446) (lf 17046741118) (lf 855785096216887446) (lf 855785096216887446)) (lf 1695823) (lf 9445746397716005126304))) (node (node (node (lf 1597587) (lf 59930564976683) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 3260715) (lf 15235113123) (lf 15235113123)) (node (lf 69823216705583) (lf 116559507521576) (lf 69823216705583) (lf 69823216705583)) (lf 52232641470535)) (node (node (lf 1433759) (lf 140203773485231) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3440987) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 136354072559706) (lf 1613893) (lf 1613893)) (lf 121510733373595)) (node (node (lf 10671562903) (lf 70926889492573) (lf 10671562903) (lf 10671562903)) (node (lf 3557187619) (lf 3473789) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 123710025195735)) (node (node (lf 6241361941) (lf 3293443) (lf 6241361941) (lf 6241361941)) (node (lf 1515689) (lf 14362001415) (lf 1515689) (lf 1515689)) (lf 14966972619) (lf 15369789635))) (node (node (node (lf 1122439) (lf 1071985919098699946) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3440955) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 125356405981236) (lf 140200551866543) (lf 140200551866543)) (lf 135804653068439)) (node (node (lf 3422724115) (lf 1153052362329948336) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 3375461) (lf 7315267629) (lf 7315267629)) (node (lf 125907840311491) (lf 138553901154406) (lf 125907840311491) (lf 125907840311491)) (lf 53332555767885)) (node (node (lf 10330428900450345582600) (lf 70927023595583) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638579221) (lf 1187845) (lf 31339638579221) (lf 31339638579221)) (lf 120410282221763) (lf 9371954918371161194702)) (node (node (lf 2214846487) (lf 3260685) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399027) (lf 17046757502) (lf 34638710399027) (lf 34638710399027)) (lf 15101206733) (lf 7315693605))) (node (node (node (lf 237573) (lf 130307900350637) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 3162439) (lf 11745435815) (lf 11745435815)) (node (lf 12685025441) (lf 139650460008506) (lf 12685025441) (lf 12685025441)) (lf 119311441666201)) (node (node (lf 1220629) (lf 135255098540210) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 3391851) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 121510733455517)) (node (node (lf 7969822190145161576596) (lf 1153061708313116862) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 14362386518) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 123710025212113)) (node (node (lf 12819095703) (lf 3277079) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 14630920282) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916739) (lf 7449927751)))) (node (node (node (node (lf 548871) (lf 8120999977) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 3522851) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 117657945423896) (lf 139100906021045) (lf 139100906021045)) (lf 121510330785989)) (node (node (lf 385031) (lf 17114718443) (lf 385031) (lf 385031)) (node (lf 828755251310133384) (lf 3391829) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6644392003) (lf 119861129461846) (lf 6644392003) (lf 6644392003)) (lf 51133398278219)) (node (node (lf 6641530511650192507012) (lf 8523849851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369121227842879504) (lf 3408249) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 4899528773) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 2105597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974287171734) (lf 10200743943) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 7449747535) (lf 6913040483))) (node (node (node (lf 73733) (lf 109412288176133265261609034) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3375413) (lf 55528088969251) (lf 55528088969251)) (node (lf 1564859) (lf 125355600674856) (lf 1564859) (lf 1564859)) (lf 1540282755446358038)) (node (node (lf 1187857) (lf 17248936173) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3277149) (lf 129205167038635) (lf 129205167038635)) (node (lf 55531042021443) (lf 126458870415456) (lf 55531042021443) (lf 55531042021443)) (lf 990912328639266970)) (node (node (lf 14429642899) (lf 14020102025499227422780) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 3383707) (lf 1482931) (lf 1482931)) (lf 972891882211803272) (lf 123710025162959)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 15033171975) (lf 16711622825) (lf 16711622825)) (lf 16040845519) (lf 15504007331))) (node (node (node (lf 1122313) (lf 59930565189677) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 3162431) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819341489) (lf 138550545711156) (lf 12819341489) (lf 12819341489)) (lf 9076798002144061571222)) (node (node (lf 5570224147) (lf 1007699) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 3506533) (lf 11879686315) (lf 11879686315)) (node (lf 125908377215173) (lf 139653681234026) (lf 125908377215173) (lf 125908377215173)) (lf 68725987057693)) (node (node (lf 88520954929289) (lf 14093889002893577273406) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538930286629) (lf 10201636888) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 9371954918370892693662)) (node (node (lf 4228112411) (lf 3211535) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 11275477032) (lf 34638576115755) (lf 34638576115755)) (lf 5839167571) (lf 130307497681093))) (node (node (node (lf 630829) (lf 15906676941) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 3424585) (lf 127005338427555) (lf 127005338427555)) (node (lf 17248493745) (lf 123158724870216) (lf 17248493745) (lf 17248493745)) (lf 123709622493337)) (node (node (lf 29139004497941) (lf 2040055) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 3309933) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 139103322218709)) (node (node (lf 1269787) (lf 70927023841377) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 15033475168) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 123710025179297)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 15302008932) (lf 1548349) (lf 1548349)) (lf 14430134419) (lf 131407143526567)))) (node (node (node (node (lf 9518817198302440767492) (lf 1621351947657871400) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3309861) (lf 11208532131) (lf 11208532131)) (node (lf 12685058205) (lf 126454038577176) (lf 12685058205) (lf 12685058205)) (lf 119311307415701)) (node (node (lf 647215) (lf 16040911055) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 3539285) (lf 58827026571307) (lf 58827026571307)) (node (lf 14161584323) (lf 128657222615126) (lf 14161584323) (lf 14161584323)) (lf 104576584825608357357961242)) (node (node (lf 7822230220957885309060) (lf 8523833451) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 3506553) (lf 11879702697) (lf 11879702697)) (lf 114912455614661) (lf 69825498701855)) (node (node (lf 2214830107) (lf 2105569) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 12080021511) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 7181492323))) (node (node (node (lf 1122437) (lf 109412288167125515646877738) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3506485) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564847) (lf 138549740404776) (lf 1564847) (lf 1564847)) (lf 119311441748167)) (node (node (lf 663569) (lf 17248936113) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 3375457) (lf 129205167022243) (lf 129205167022243)) (node (lf 55531042086981) (lf 139653010145376) (lf 55531042086981) (lf 55531042086981)) (lf 53332555817037)) (node (node (lf 18143619768341) (lf 139104127525053) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532083) (lf 3506559) (lf 1532083) (lf 1532083)) (lf 58829979623499) (lf 140202833862815)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 15435874311) (lf 16711622837) (lf 16711622837)) (lf 53331750395977) (lf 1876069))) (node (node (node (lf 79791760605864921497911300) (lf 68726792429613) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 3309887) (lf 1368103) (lf 1368103)) (node (lf 12819308705) (lf 117660227125306) (lf 12819308705) (lf 12819308705)) (lf 123709622509781)) (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 3424615) (lf 11879686309) (lf 11879686309)) (lf 8412670170696942895236) (lf 105181121531399715726917660)) (node (node (lf 101715631349909) (lf 141304358887647) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782372) (lf 12080685108) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 53332689952801)) (node (node (lf 6375858207) (lf 3326223) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550600218) (lf 12483436602) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107619411) (lf 129757741859012))) (node (node (node (lf 1679505) (lf 139104127590605) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 3244363) (lf 1384489) (lf 1384489)) (node (lf 1153025970829394080) (lf 136352864600136) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 136904298930377)) (node (node (lf 83417800140907063963435012) (lf 16577781975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 3285391) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 141304359002361) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416508055) (lf 15436128358) (lf 12416508055) (lf 12416508055)) (lf 15906480331) (lf 141302345474265)) (node (node (lf 10625756950164884652048) (lf 3244315) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 68723570860077) (lf 15704662122) (lf 68723570860077) (lf 68723570860077)) (lf 1744981) (lf 1108016365720846502)))) (node (node (node (node (lf 1204359) (lf 61030211084363) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3457321) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 139648178307096) (lf 139100905971885) (lf 139100905971885)) (lf 972894631594852500)) (node (node (lf 1695889) (lf 140203773485287) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3473751) (lf 58827831861283) (lf 58827831861283)) (node (lf 15235342531) (lf 123159932829786) (lf 15235342531) (lf 15235342531)) (lf 122610379350227)) (node (node (lf 10256524826167014998022) (lf 8255266875) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450157) (lf 3375485) (lf 1450157) (lf 1450157)) (lf 119310502125705) (lf 69825364451359)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (node (lf 1515701) (lf 13422362631) (lf 1515701) (lf 1515701)) (lf 14027448519) (lf 7181459491))) (node (node (node (lf 73735) (lf 1071986469458690250) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 3227961) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (lf 135804250415303)) (node (node (lf 1712273) (lf 15906513073) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3514795) (lf 1417261) (lf 1417261)) (node (lf 112713432342723) (lf 138553766936676) (lf 112713432342723) (lf 112713432342723)) (lf 68725718605909)) (node (node (lf 10330320810210796666888) (lf 1153060608667254972) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550824083) (lf 1105925) (lf 12550824083) (lf 12550824083)) (lf 12175328513094859710530) (lf 140202699612367)) (node (node (lf 14832607389) (lf 3326217) (lf 14832607389) (lf 14832607389)) (node (lf 16711622825) (lf 16644104312) (lf 16711622825) (lf 16711622825)) (lf 14027448521) (lf 59930162520133))) (node (node (node (lf 7379454313395251101828) (lf 15906726093) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10847144907794660253702) (lf 3178821) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248542881) (lf 126456320278586) (lf 17248542881) (lf 17248542881)) (lf 123709622509769)) (node (node (lf 14161207443) (lf 2023603) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 3228009) (lf 15906218149) (lf 15906218149)) (lf 43435608825923) (lf 139103322218715)) (node (node (lf 119309428007061) (lf 140203773386943) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 13422862408) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 106390194929471084095471648)) (node (node (lf 14966595743) (lf 3277077) (lf 14966595743) (lf 14966595743)) (node (lf 103916399648923) (lf 14228267092) (lf 103916399648923) (lf 103916399648923)) (lf 6107586579) (lf 129757741613220))) (node (node (node (lf 1417373) (lf 69826438324327) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 3211601) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4765294659) (lf 119860995244116) (lf 4765294659) (lf 4765294659)) (lf 9150593986187843240136)) (node (node (lf 117108257235091) (lf 8658034745) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 3359091) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 9298167940976811344028)) (node (node (lf 120407194837147) (lf 17249067257) (lf 120407194837147) (lf 120407194837147)) (node (lf 12013854871) (lf 16644087928) (lf 12013854871) (lf 12013854871)) (lf 14832738501) (lf 141302345441441)) (node (node (lf 15100813471) (lf 3211553) (lf 15100813471) (lf 15100813471)) (node (lf 11658617006051033448476) (lf 16912621692) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 51132995510293) (lf 9076870067985174806694))))) (node (node (node (node (node (lf 548869) (lf 8121016361) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 3391779) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 102264782405656) (lf 16980091067) (lf 16980091067)) (lf 1531274456545656852)) (node (node (lf 385041) (lf 69826438291503) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 3277139) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5570617411) (lf 136353669906516) (lf 5570617411) (lf 5570617411)) (lf 1794139)) (node (node (lf 117108525703317) (lf 1153058410315055288) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 3539315) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 53332690034775)) (node (node (lf 120407194820755) (lf 17249050873) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974287270054) (lf 139271) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 5436465227) (lf 9445746397715736690848))) (node (node (node (lf 1597603) (lf 61030076801099) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 3309867) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 117659019165736) (lf 69823216705567) (lf 69823216705567)) (lf 47834326425623)) (node (node (lf 1695903) (lf 140203773452495) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3490139) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734143692867) (lf 138553095848026) (lf 46734143692867) (lf 46734143692867)) (lf 999920078253867210)) (node (node (lf 118208171548823) (lf 68726792364093) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 3506557) (lf 3557187603) (lf 3557187603)) (lf 936859236700815496) (lf 123710025195727)) (node (node (lf 6241624093) (lf 3326211) (lf 6241624093) (lf 6241624093)) (node (lf 1515673) (lf 14362402902) (lf 1515673) (lf 1515673)) (lf 16040714443) (lf 15369789603))) (node (node (node (lf 1237127) (lf 1941613) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 3522875) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 126455917625396) (lf 140200551866527) (lf 140200551866527)) (lf 135804116066455)) (node (node (lf 5570207763) (lf 140753461969072) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 3391845) (lf 7315234853) (lf 7315234853)) (node (lf 125908377182403) (lf 139653412798566) (lf 125908377182403) (lf 125908377182403)) (lf 68725987057749)) (node (node (lf 88520954929301) (lf 69826438225983) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 1089553) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 8265145767599913156766)) (node (node (lf 4228128799) (lf 3293453) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399019) (lf 10200743953) (lf 34638710399019) (lf 34638710399019)) (lf 15101206729) (lf 6778560549))) (node (node (node (lf 368645) (lf 139104127639757) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 3211591) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248526513) (lf 116561655005256) (lf 17248526513) (lf 17248526513)) (lf 136903762043033)) (node (node (lf 29138736029715) (lf 17114800375) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 3441003) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 139103053766861)) (node (node (lf 7969822186296669536392) (lf 1148553160883421374) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 14630469637) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315529805) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3293463) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 15033171985) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916691) (lf 61029808365639)))) (node (node (node (node (lf 286739) (lf 6778593321) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3178789) (lf 6644097059) (lf 6644097059)) (node (lf 139100906021037) (lf 119856968712216) (lf 139100906021037) (lf 139100906021037)) (lf 121510330785941)) (node (node (lf 647175) (lf 16040943823) (lf 647175) (lf 647175)) (node (lf 828759099802173576) (lf 3424597) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 97322144410151951708749891) (lf 123159664394326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 51133398278171)) (node (node (lf 7822122132367603810436) (lf 8389615723) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 3424633) (lf 11879702701) (lf 11879702701)) (lf 5436416071) (lf 69825498701911)) (node (node (lf 981871590655615122) (lf 17249050849) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1107989973884518550) (lf 10201653272) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 5302214727) (lf 7181475939))) (node (node (node (lf 172037) (lf 109412288176133265261609002) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3391797) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 126455112319016) (lf 12819325103) (lf 12819325103)) (lf 1540278906820018198)) (node (node (lf 139273) (lf 16040960209) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 3342685) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734412161093) (lf 128657893703776) (lf 46734412161093) (lf 46734412161093)) (lf 999919527894007962)) (node (node (lf 14429708439) (lf 14020088513050138345532) (lf 14429708439) (lf 14429708439)) (node (lf 12550840499) (lf 3408255) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 140202833862871)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 16711622809) (lf 15033491552) (lf 16711622809) (lf 16711622809)) (lf 8781650092566125297862) (lf 15772442819))) (node (node (node (lf 40134926082057) (lf 68726792478797) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 3211583) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819341473) (lf 139650057355316) (lf 12819341473) (lf 12819341473)) (lf 9076770979996205891734)) (node (node (lf 3422773267) (lf 1007667) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 3539301) (lf 11611234469) (lf 11611234469)) (node (lf 125908377247941) (lf 138555109113976) (lf 125908377247941) (lf 125908377247941)) (lf 68725718556749)) (node (node (lf 119307817394327) (lf 14093889002892771967038) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538930286613) (lf 11274616837) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 9371950412022486253726)) (node (node (lf 6375596059) (lf 3244303) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 12080021521) (lf 34638576115739) (lf 34638576115739)) (lf 6107603027) (lf 130307497681061))) (node (node (node (lf 9887797121271134814212) (lf 15906676909) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503515811) (lf 3457353) (lf 15503515811) (lf 15503515811)) (node (lf 855787295642878112) (lf 125357748158536) (lf 855787295642878112) (lf 855787295642878112)) (lf 136903762026697)) (node (node (lf 46731190542357) (lf 17114783975) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 3342701) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 123709890928797)) (node (node (lf 50031738724379) (lf 70927023808609) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 15301640197) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3522841) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 15435874321) (lf 33539064504365) (lf 33539064504365)) (lf 14698569923) (lf 127008828350631)))) (node (node (node (node (lf 1204357) (lf 1621361843262521384) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3227943) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 128653061865496) (lf 16980091061) (lf 16980091061)) (lf 121510330671253)) (node (node (lf 9961593105864873607174) (lf 16040911023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 3359063) (lf 58827831877675) (lf 58827831877675)) (node (lf 15235326147) (lf 136353804124246) (lf 15235326147) (lf 15235326147)) (lf 104576584825608357357895706)) (node (node (lf 1237015) (lf 8523833435) (lf 1237015) (lf 1237015)) (node (lf 1450159) (lf 3539321) (lf 1450159) (lf 1450159)) (lf 119310502125765) (lf 69825364451415)) (node (node (lf 1946378261) (lf 3162371) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 12080701492) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 6913024067))) (node (node (node (lf 1220741) (lf 109412288176132714901618730) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3522869) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564831) (lf 139649252048936) (lf 1564831) (lf 1564831)) (lf 119311441748119)) (node (node (lf 1187977) (lf 16040730801) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 3408225) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 97926090784102505085681668) (lf 126459138850916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725987057755)) (node (node (lf 31337759301653) (lf 140754468831452) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466531) (lf 3539327) (lf 1466531) (lf 1466531)) (lf 58829979639883) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3178761) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 15436144742) (lf 101716973658265) (lf 101716973658265)) (lf 12396576851988690042896) (lf 7315693667))) (node (node (node (lf 110512261243017) (lf 13429720636300764741676) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 3350935) (lf 56627600613411) (lf 56627600613411)) (node (lf 17248542905) (lf 119859250413626) (lf 17248542905) (lf 17248542905)) (lf 119311441764553)) (node (node (lf 12013707411) (lf 1666398938913718322) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 3457383) (lf 12685025453) (lf 12685025453)) (lf 8412670172895966150788) (lf 105181121517887267174711324)) (node (node (lf 119307817394325) (lf 141304358887615) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782356) (lf 12482723845) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 12987084341976450695248)) (node (node (lf 10805829787) (lf 3178773) (lf 10805829787) (lf 10805829787)) (node (lf 94905178115550791936065562) (lf 13422362641) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839151171) (lf 129757741858980))) (node (node (node (lf 1286277) (lf 139104127590573) (lf 1286277) (lf 1286277)) (node (lf 2751782949) (lf 3260747) (lf 2751782949) (lf 2751782949)) (node (lf 1153025970560958624) (lf 138551887888456) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 123709622395033)) (node (node (lf 83418980732527781374738436) (lf 2023655) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 3309935) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 17249067261) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16577405079) (lf 15704342533) (lf 16577405079) (lf 16577405079)) (lf 14027432133) (lf 123709890961569)) (node (node (lf 10805829789) (lf 3277083) (lf 10805829789) (lf 10805829789)) (node (lf 68723570860061) (lf 16643981329) (lf 68723570860061) (lf 68723570860061)) (lf 51132995625029) (lf 1071983720075411622)))) (node (node (node (node (lf 1335431) (lf 61030211084331) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 3162411) (lf 12013854883) (lf 12013854883)) (node (lf 139100905971869) (lf 98967321215016) (lf 139100905971869) (lf 139100905971869)) (lf 990909030104334484)) (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3490135) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14161633475) (lf 125358956118106) (lf 14161633475) (lf 14161633475)) (lf 122610379350219)) (node (node (lf 10256777031044682629126) (lf 8255135803) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450153) (lf 3391869) (lf 1450153) (lf 1450153)) (lf 119311039013061) (lf 69825364418639)) (node (node (lf 4093911069) (lf 3227907) (lf 4093911069) (lf 4093911069)) (node (lf 12416622761) (lf 13422878792) (lf 12416622761) (lf 12416622761)) (lf 14966989007) (lf 106993846205060452603936802))) (node (node (node (lf 188423) (lf 1071986469458690218) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 3277113) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 117659824472116) (lf 12819325103) (lf 12819325103)) (lf 119311441649815)) (node (node (lf 1204243) (lf 140753462198480) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 3228003) (lf 3020251173) (lf 3020251173)) (node (lf 117111478853827) (lf 139653278580836) (lf 117111478853827) (lf 117111478853827)) (lf 51133398294557)) (node (node (lf 10330428900450345598996) (lf 139104060407996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 1089543) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 3178765) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622809) (lf 16912449543) (lf 16711622809) (lf 16711622809)) (lf 15101206735) (lf 59930162520101))) (node (node (node (lf 237585) (lf 15906726061) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 3195205) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685090993) (lf 128655343566906) (lf 12685090993) (lf 12685090993)) (lf 136904298930391)) (node (node (lf 12013756563) (lf 1859795) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 3260777) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 123709890977949)) (node (node (lf 119309428072601) (lf 1153061708850118878) (lf 119309428072601) (lf 119309428072601)) (node (lf 103915996995749) (lf 14227767301) (lf 103915996995749) (lf 103915996995749)) (lf 6241755211) (lf 12987084341976450596896)) (node (node (lf 10671579287) (lf 3162391) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 14362001425) (lf 103916399583387) (lf 103916399583387)) (lf 102157552558725185994768402) (lf 1892455))) (node (node (node (lf 1679517) (lf 61030076833839) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3244369) (lf 97318121824421) (lf 97318121824421)) (node (lf 5033730115) (lf 123159530176596) (lf 5033730115) (lf 5033730115)) (lf 9150593986187843240088)) (node (node (lf 99516339626131) (lf 206716776947768) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 3391859) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 9298167940976811278492)) (node (node (lf 102814874558611) (lf 17249067257) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819161239) (lf 16912449541) (lf 12819161239) (lf 12819161239)) (lf 15906480325) (lf 9445746397716005191888)) (node (node (lf 10805813401) (lf 3244321) (lf 10805813401) (lf 10805813401)) (node (lf 11658900734477227884572) (lf 17046683665) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1531274456545771588) (lf 8121016421))))) (node (node (node (node (node (lf 155655) (lf 6912811049) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3457315) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 109961363914776) (lf 103916399665325) (lf 103916399665325)) (lf 119311307530437)) (node (node (lf 647185) (lf 13503516619794991923246) (lf 647185) (lf 647185)) (node (lf 828759099802173604) (lf 3342675) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6644359235) (lf 138552693194836) (lf 6644359235) (lf 6644359235)) (lf 52233044189259)) (node (node (lf 117110136316053) (lf 136905708208312) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 3252619) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 69825498701915)) (node (node (lf 120409073901723) (lf 17249050873) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287270038) (lf 1187847) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 5436465223) (lf 9445746396616225063072))) (node (node (node (lf 873787397950718084) (lf 61030076801067) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3522861) (lf 1351717) (lf 1351717)) (node (lf 1432179320012783646) (lf 119858042454056) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 52232641372183)) (node (node (lf 1695919) (lf 140203773452463) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3178845) (lf 102815948431523) (lf 102815948431523)) (node (lf 55530236715075) (lf 139652607492186) (lf 55530236715075) (lf 55530236715075)) (lf 999920078253867162)) (node (node (lf 14429659287) (lf 14020102025499227553884) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 3539325) (lf 3959840803) (lf 3959840803)) (lf 972888033719779464) (lf 140202833862875)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2039993) (lf 14630469639) (lf 2039993) (lf 2039993)) (lf 14966972615) (lf 15772475619))) (node (node (node (lf 1368199) (lf 68726792478821) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 3195197) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 128654940913716) (lf 17114325167) (lf 17114325167)) (lf 9076798002144061571270)) (node (node (lf 1812127763) (lf 140753327751344) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 3424613) (lf 7315365933) (lf 7315365933)) (node (lf 117111747322053) (lf 136355146301546) (lf 117111747322053) (lf 117111747322053)) (lf 53332555767837)) (node (node (lf 84122774184073) (lf 14093889002893577404510) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 1187973) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 9371954918371161194654)) (node (node (lf 6375612447) (lf 3326221) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399003) (lf 10201735192) (lf 34638710399003) (lf 34638710399003)) (lf 8265082710607389065360) (lf 59930162274341))) (node (node (node (lf 368669) (lf 139104127639725) (lf 368669) (lf 368669)) (node (lf 15503532199) (lf 3227975) (lf 15503532199) (lf 15503532199)) (node (lf 17248526497) (lf 117661166649416) (lf 17248526497) (lf 17248526497)) (lf 123709622493385)) (node (node (lf 46730922074131) (lf 16712130791) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 3457387) (lf 4228243499) (lf 4228243499)) (lf 98530627489893313900199942) (lf 139103053766813)) (node (node (lf 7969822190145161576584) (lf 2105473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571348) (lf 14630821978) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755205) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3408153) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 15033573472) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698602707) (lf 13208364209366475784230)))) (node (node (node (node (lf 548883) (lf 8120770601) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3195173) (lf 6644129827) (lf 6644129827)) (node (lf 139100906021021) (lf 123155503644696) (lf 139100906021021) (lf 139100906021021)) (lf 121510599237829)) (node (node (lf 385055) (lf 16040943791) (lf 385055) (lf 385055)) (node (lf 828759099802157192) (lf 3473749) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13356277955) (lf 125358687682646) (lf 13356277955) (lf 13356277955)) (lf 52232909905995)) (node (node (lf 7822230218758660702340) (lf 8389615707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 3449251) (lf 11879702701) (lf 11879702701)) (lf 5436416069) (lf 53332690001951)) (node (node (lf 981886983952629915) (lf 17249018081) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 11274616839) (lf 1515577) (lf 1515577)) (lf 6375989323) (lf 6778806339))) (node (node (node (lf 303109) (lf 109411845445267746617638954) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3424565) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 128654135607336) (lf 12819325087) (lf 12819325087)) (lf 1540282755446259734)) (node (node (lf 270353) (lf 16040960177) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 3318163) (lf 129204361715875) (lf 129204361715875)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 14020102025498287898684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 3441023) (lf 12148170915) (lf 12148170915)) (lf 58829174317131) (lf 123710025162911)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 15301640199) (lf 12416622761) (lf 12416622761)) (lf 1712209) (lf 15772442787))) (node (node (node (lf 79790579942186610048679940) (lf 68726792478765) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 3244351) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248542909) (lf 109963645616186) (lf 17248542909) (lf 17248542909)) (lf 9076798002144061472918)) (node (node (lf 5570256915) (lf 811091) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 3359079) (lf 12684992683) (lf 12684992683)) (node (lf 7822338331541218279556) (lf 139654620758136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68725718556701)) (node (node (lf 119307280507017) (lf 14093884496544365527102) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638464533) (lf 11275378728) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 1843297)) (node (node (lf 4228112407) (lf 3260687) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 12080783412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704933443) (lf 125909316706469))) (node (node (node (lf 1286289) (lf 16980484301) (lf 1286289) (lf 1286289)) (node (lf 15503581351) (lf 3162443) (lf 15503581351) (lf 15503581351)) (node (lf 1153025970829459632) (lf 126457259802696) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 119311307448473)) (node (node (lf 46732801155093) (lf 17114783959) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 3162479) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 70926889590881) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416606375) (lf 15301910628) (lf 12416606375) (lf 12416606375)) (lf 13758980293) (lf 141302345490593)) (node (node (lf 53328528777241) (lf 3162395) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504349) (lf 15436226662) (lf 33539064504349) (lf 33539064504349)) (lf 14698569875) (lf 131407143297191)))) (node (node (node (node (lf 1335429) (lf 1925227) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 3309863) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 136349643374616) (lf 16980091053) (lf 16980091053)) (lf 990910679573217476)) (node (node (lf 1302673) (lf 17114718415) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 3408215) (lf 58827026554915) (lf 58827026554915)) (node (lf 13624729795) (lf 138552827412566) (lf 13624729795) (lf 13624729795)) (lf 104576584816600607743361050)) (node (node (lf 47830433718291) (lf 8523833403) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 3187075) (lf 11879686313) (lf 11879686313)) (lf 119311039013063) (lf 52232909938719)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 12482723847) (lf 66524279021593) (lf 66524279021593)) (lf 7449862223) (lf 6913024035))) (node (node (node (lf 1351813) (lf 131407546245323) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 3178809) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 102266661453876) (lf 2089151) (lf 2089151)) (lf 122610110881991)) (node (node (lf 1319057) (lf 17248919761) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 3440993) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 97926681079912863791333380) (lf 128658162139236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332555816989)) (node (node (lf 31338296188951) (lf 140754468831420) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466515) (lf 3211649) (lf 1466515) (lf 1466515)) (lf 58829979607107) (lf 140202699612375)) (node (node (lf 12684861589) (lf 3211529) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 15704342535) (lf 136901614280873) (lf 136901614280873)) (lf 114912858317001) (lf 6778806341))) (node (node (node (lf 6198790635083801870468) (lf 15906726117) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 3547567) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819243169) (lf 123157785346106) (lf 12819243169) (lf 12819243169)) (lf 136903762043093)) (node (node (lf 14161191059) (lf 2023651) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 3178857) (lf 15906250925) (lf 15906250925)) (lf 8412670172896167501956) (lf 123709890978005)) (node (node (lf 101715094446217) (lf 141304358756543) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 12483338298) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 12986944728738600452128)) (node (node (lf 10805829783) (lf 3195157) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124557991190806554) (lf 13422960712) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5839151123) (lf 125909249589412))) (node (node (node (lf 1417349) (lf 9298226494919463764140) (lf 1417349) (lf 1417349)) (node (lf 2751782921) (lf 3342667) (lf 2751782921) (lf 2751782921)) (node (lf 1153024871049330848) (lf 139651399532616) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 136904298930329)) (node (node (lf 86321931657363) (lf 2023639) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 3342703) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 9298167940976811344076)) (node (node (lf 87421711769747) (lf 141304359002337) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819259559) (lf 15704563818) (lf 12819259559) (lf 12819259559)) (lf 14832771277) (lf 123709890896033)) (node (node (lf 10805829785) (lf 3440925) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810925) (lf 16644186232) (lf 68723570810925) (lf 68723570810925)) (lf 51132995624981) (lf 1108012517094375590)))) (node (node (node (node (lf 1597575) (lf 59930565173323) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 3195179) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 102265856147496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 990910679573102740)) (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3359067) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15235375299) (lf 126458467762266) (lf 15235375299) (lf 15235375299)) (lf 122610379350171)) (node (node (lf 10268893331) (lf 2072701) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 3416479) (lf 1466419) (lf 1466419)) (lf 114912455598217) (lf 69825364418591)) (node (node (lf 6241394717) (lf 3260675) (lf 6241394717) (lf 6241394717)) (node (lf 12416622745) (lf 14227767303) (lf 12416622745) (lf 12416622745)) (lf 16040730831) (lf 15504023779))) (node (node (node (lf 319495) (lf 1071986469458493610) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 3359035) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 119858847760436) (lf 12819325087) (lf 12819325087)) (lf 122609976631447)) (node (node (lf 1543675923) (lf 140753462198448) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 3260771) (lf 4094009387) (lf 4094009387)) (node (lf 125907571876035) (lf 128658296356966) (lf 125907571876035) (lf 125907571876035)) (lf 68725718605901)) (node (node (lf 10330428896601853558792) (lf 1153060608667254972) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286643) (lf 1106053) (lf 33538930286643) (lf 33538930286643)) (lf 120410416455883) (lf 140202699579599)) (node (node (lf 1302559) (lf 3195149) (lf 1302559) (lf 1302559)) (node (lf 136901614182553) (lf 16912539772) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937) (lf 55531981545509))) (node (node (node (lf 368657) (lf 139104127639781) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 3227973) (lf 11342766243) (lf 11342766243)) (node (lf 12685090977) (lf 136351925076026) (lf 12685090977) (lf 12685090977)) (lf 123709622509721)) (node (node (lf 14161240211) (lf 1859763) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 3309929) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 121510733455565)) (node (node (lf 6789122479188201341064) (lf 1153061708850118846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 14228168788) (lf 103915996995733) (lf 103915996995733)) (lf 7315497035) (lf 12987084341976316379168)) (node (node (lf 12819095707) (lf 3211543) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 14362484822) (lf 105015911276699) (lf 105015911276699)) (lf 14430150867) (lf 7449927779))) (node (node (node (lf 1679533) (lf 69826438324303) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 3342673) (lf 92919941079177) (lf 92919941079177)) (node (lf 5570601027) (lf 125358553464916) (lf 5570601027) (lf 5570601027)) (lf 9150562459341049888920)) (node (node (lf 117108525670547) (lf 141303956054201) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 3424627) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 9298154428528259072156)) (node (node (lf 120407060603027) (lf 17249067233) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454247) (lf 16912523388) (lf 16577454247) (lf 16577454247)) (lf 15906611405) (lf 8302034753247350751392)) (node (node (lf 15100813469) (lf 3277089) (lf 15100813469) (lf 15100813469)) (node (lf 12685107381) (lf 17046839422) (lf 12685107381) (lf 12685107381)) (lf 1531274456545771540) (lf 6913040457))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x369e5a180291b4e104c3fe8b6d048e354a74cc8691d2f132c3e94e9590de231a749cb430052200c3fe8da716b22db42088413089616ec0408e9190d6231a747c42b07c53a360ff8e8b90de33ca723ce471d132e04739c8f1086e377a723c9671ce6235c47a8b711c8e2a2466bce1f16ba200c66b8b589c8f26cc594894b0e1a391a672cce5145d3a1e6728a8c9d0b23ac4814e2188563882741c2670fe53a061998e7f88820f8a73ec70d129539ee2d488c49cf314445ac4e779bbe2d4273ac4f70fe139ce6df82671bbe2dc4738c44f1b4f200c3fe8da69cdf259c47e4e6d928e39ae6d48ab29cd300bc016802b02860d6c733ce5113cd371e4af8dc712c1399647b89049cc70bfc0544e6193562ada72fca91125626bc5924e5d8d6a1d6272dc8ef1b89396639689609b8b2d0c59d8dc49caf25b4388875d1cab162c4a34e5387662412728cb1f1459393e391864a9c9b2c7c5624e4b9626392655d89ea9ab323a46ac4e4793262da266bc7fd100a2db466b8b4c9c8b132c3eb4e4390f61f9a720c6e91c7f131c30b4e3d93562c324f7cb1713dd38ee4a58597129138e604a8175139638be58c89f09b8b257c4b087410e7e3712687cd0f086e10ac5c0891716a9343e5a18b3b1c722df4487891112162d945aa8b8106660fa44788e2f12c20e3417c8d0e9c732d0c59d8e0916aa245c48d891d17022dd45b288f112f2257c4b088a31a1d38de4758dcc9c6b23ac6ca4e3396f238c647583a71af138be19988f1070e38b623083e29c572d0c59d802f005a0d5c5158a2d136626a457d8b0b11fa25b45c088f112be258444588911132343c5ba8b7116ca1e4c2e988d49a9726345a18b3b086610d40548029082a0cac1cd847706ca0e24169821304fa093413888690b7a352c45e4e298c5216544a34e27882a0e6c2384e25874637d2711c27b1699388619983869c3f00c40168e169a772d0c0148d3a9c3b23ac6f34e1b8e6234b270cc4cd0101385e2e586009c2b18045ae4e13935a286a708c8d514562cac57d4e0f92c2257c39887331b89383639a854d0d59382e5a18b3b11de10c421c843b16aa02a4488891b0e7e2df45ba89791a022572704c4051c0f0ccc1f14e058982185a701c875010137764778ddc9c031b143024dff8776240a6d3cb591b4e2db26fec89112bd37ee27e86509bf31bcc49a4df7863a11b26fac31d08e937ce5858df1963e2c726f7c9a9163a24aa6f6cda9145537ae32b89049adf00c40168d6e9bd30eac474897d1205379e1d989029bcb177c3264de38cc224026f0c96d0e0e252a6efc32b07360e1a6eec5df0ca61cb43254ddb900a2d326ecc7390ca128d65a08b3911fa2c244d98b29129625242cb8a349baf091c1b24dd5863a11da6e5c5e11b95374e4d48dd1961623f26e7c54f0d5937364c389029b971b5c3534a35910a02524d8c9b114693726448895c9b8f1d046e2c8990151370e43488c69b83105c0404dbf86560e741c44dbd935e2a426ddc6011b732b2457c8a8e9b6f0d5c6daca911b672aec5194db1963e2a2a6d7c3b7120d36b648b8b809b572c246d4cb2b1651369e59d8029048e0d9446f8331065e1f5c25f80269b4b0c741434da38d6a24aa6d0c31d051934ee49c83e7126e1bc42bf8d3a9b3f10d41c64d9d9292366e59489b3161223f26cccb3b0052365e19b8335004d28565838a149b2b261c6c9c3a7120536461e78a3f936628fa6c6c3331b1a0e326c7c869126d36365a18b3b087e10f40544d8b86423626017802d06ad361e1d389049b0b2d646c1c4f71ad93606265852a9aff217c49b4d7d95322c3c5974d7b876635e64c889029aef13dc3fb4d75939a299e5838a669ae71e4c46a4d718736359a6b7c5cd0c0135b62ef86550c9935ae434893e9ad322444624d299a5228b26b3c41508ed359619588eb07420e22511caf31445358e19083f106a535865958ace9abf040430c4d5d882202026adc9190b9a235269bc5711a6d35662ef86570c95355e23e855b0a7212dc6aaca6f162e296a6a9c7d70faa15f443680809aa31f5c3ea857d099d35062d48d409a9f229c2d480a89a9b0acc4214d4b8606224c0544d499112210a6a3c969129135163c688471055350e5958ae09a830c0c0544d3f8f56009a69ec78d106934ee16880809a7321bc49a4d378ae624d269ac8e107b61a9a699c445088602a2698c97512c134be3d288e29a5b25d4695c89712b934a658f8b0a9a4f303c0778c4095ab2be456a4ce999d2004a692c0e30bfd348e4ba895e9a430f8c0f386a69a3f06243534d1d885e0f8a68dc9ad1591346625885fc9a2f18ac2ff8d0d9a1a2a5268ac57f1075344e42c883a9a230f8c46d895e9a1f1cf439d80a89a1b26cc5444cf7802608d467b4d0b8dca0202684c3390676009a683c83d10860b742b980809a0b25d449b4d0392ea24d2680c8a3114202a267fc9cb133701b44cd89be99fb26540094cfb8f5a1ebc0134cf9802633de0368995162e26f267acb17132933ce438808090cf21bc040486590ce21940404cf1865a0ffc1f14cef91be236c66d4ced8b4e19043a54ceb89ee191a674c09513322c644e54ce793960252672c9ab1641338e24a8491107533862f485eb004d337e13087f699bb049c3264cdb84ce1fda66cc1070c35335e2658cd5848e1f5a669c03501a606ac0c580970101) (ReplayFast.packedGroup 6 0x1fc26f2c6591bc939c644888bc9cb71cac3be4cf3836a15fc6794e47863a11ba715c4bf0fad388e2e285289c3f231c17b88bc9c2b090c18b828e9c1f097c1c44e0b91c20e1a536caf914d937b639584f30c9d376e44987f09ba7374c5164dbf908a1f4a6d3c8910fe536365ba884716d936166d88b0a9a770b640404acb95221f244d78aca9a1f387c5b04d0193662a543144b3b924e2ce66d48b1a959f2de456788eb00c62d241de8902959f26445bc4a479bda251a51acd7d0c5124ee5878a9890cf3434314475396562a521fec9911209018e08a8b43005204c47188b790ea6018c1c78397072a2d345a8832b1ce62e041fe8d0f122e242c48a891316aa2df45b28b75081606040c4836710ca361408643fd871e369c5a18b3b1b7e377c1318267084210d40548b711c8e3a4a031c7531c622de408a8b43167600bc0168063119a0ff45c088f110ce2d441ab8a2d13522c2c47e89671a1e10dc4b0895f03c216ac68080a916ea0c0448d8d8d16a9219e74483fd919a2324017802d122e242c48a891316aa2df45b28b7507fa2d441ab8a2d13522c2c49d88fc87fb00c40178867081623f458589a915162b1470f8b5d0dc224f4422885f0f922db2031c7531c622de4017802d07fa236c4788b81148e2d44031896712da25a45b48b7d1c162d7470f8a8f152226b44d78ac914660d5c1ad8d8b11a20fac69d40639c622de45238b510ea604641fe88f516e223c45c08063168200bc016802b11fa2c245858b13136626a44d78acf165228b44f583571b16050c4688b3903e627e44cb89c9149628d421382eb05de1f9c313894696732d0459c870d1cfa251c751888519af025421389cf15e62942523ce3107fa23c45c08b79148e219e4b3896d12d22da44338b7c948f38c43a983fd11ea2dc446b8b7919ae23f250dc2470fa90ff63a98e3116f2046408a8b4316760ff45c08437143623f44b38a471c1e2da2523c967086e377c5a88e2b063e257c1c388910746376c5b84a1b886e377c5a8802f005a00ac5858b11162626a44d689af145a286c4f5835706b6050c18f83eb03d60e1c1c683a304a62d3413d8307130211ca1fec06500c62d04017802d005638544b3896d12d22da45be886716a2382c5ae8e1f15162a444d489af13ce28cc0a1835b1b1607cc1fe89fb1632291a705cb7d1c162da270ac02f005a00ac01488fd16162c4c4d489af145a2a2c4f58e1f02862d7470a8b5106ae362c18f8b551c4210ac1d1838d169a2014405880f16e22db45ac826d0f3e132c3eb87d305b6092a70ac8fd162226b450d8b0913662ca40318b41005e00ac59c832b1bbe0e6c21083891296252473e82530e3a07cc4fc899713923b0404a8b7105c6099c7114e0b90ce2d44018802f005a1bac49c893507d62114434885906b62db45ba8a310f1a3aaa433cb430052219c37786f101023716438841b126d219e5a18029127224d420e841b10cd36b63d088e28ea738c45bc811516c21d4c6e2838f072a2d4447b8e211bbe2d547058dac9b8b1d4c5b08e3116f2045470a8e5b1702382c73888fd12ce3712738cb610ea604547188b791cb62e047058e15119a00bc0168b0b135228b41ab8e769cb7385446688cb006200bc016891512762d9447e85e7161626a45168a8b06ae18045a88e5b16b938564658031005a23cc4778b7117021ff448b890b122a244c49d8b6d16aa2df45b28b7511fa217c2028b0b127a26a43708a8b1c2924ee4b3891712162454489896d16aa2df45b28b7516d2101442c86db1275396e59d8029122e24544898b5516ca2dd419688e319f604040c480e09b0b1b8449e475396c238c45bc81150ea60e547388b81086e36144b38e5a9b0b374c6c24e71822a38c45bc8b610ea60e540318b41005a00ac0008b391b0a26a44f38b0b028623f40e1896d1d89361647b8031005e00b45168a8b1b160d5c5aa88d31c4218041d18b5d1b0a2d323a9ce3116f204545a88b6111ee377c5a18b3b086a10cc054832b07360e243a98397169a099c5b88e711d253af63d08d4b90ae1f523a9ce3116f204545a88b6111ee377c21b8b81005a00ac3a9896712d225b475e8b7d16d2050c0f58d4a8ea738c45bc811516a22d8447b8ddf086e2e042108063168200b40158001167223f45848b0b16222c4c4d989a9135a26bc5948a8b14da27ac4a5814303a21d4c762c11d03e63b0e4ee8b1713f13616402880f1b0939562c48e549d830cac51a8421070e0e746ed4ebf875e37d26eac3af1ba93af6018802d13ce27ac4d489af15162c4c47e896912da2df45b484151d7a2d7430286af12713af65a180290bbe194c3758619127e04247454e798b5e14426c2cd8516e13806018802d1c0137de19683ff06c92ac61d78df68ea700c4016802b0e061d4c3a887070c0a2d945ae85e70c96194432a84d91cf1274e55889a7812a269c4e94ebb871e240a75cc3f107a13ade1d38e849a772d545a18031005e00a469d8937127206bc422857f01021f2443a8b6c9d6b174c38286929d6723ac6c34eb191be20f2757c65d1cc9393e2f38e4e9d5b2a2c58f8ab49d5726b456487c89d53234c3004ea791d2364a752c48f0a053a8e44189469d4306241f44e9f90d6020274ec41512713a6e42b88c09ccb0e9c7324a19961e28626d3c8d711ea2dc41c78da699af2c2c4d48a8b19ad)) (q (ReplayFast.packedGroup 6 0x1b6c49c4f93817602dc04d80970d0a3e4c30886530e9a1e0a7c9c68517fe038c7be8bf70f6602ec05b80b50136025c039806f168e2f6c08685cd0046202426a8bd70cb62f7c3a687150f061abc2ff8a8913662a547c8c62909b214927bec65d1efa2f7a7c7c6110df13e2e05c80b51f162b144d48b0b0ffa23f45f783971f1b3c145e54f8b91f23dac0988f7717e61e3405d80b50136025c03987c90ffa20242518bef17ae3d94292867d0e9613c430886090aa61a927b5cbf3108e2fec4c58f6a9eff154c3564f6b945a21145f98847126e2fea516cf6b17ee0fac09880e31eee1ecc0378b471efe2f3c089839506b628b44d48b0b0ffa20245f78bd71ec6199c5ff8be712da23f27bfc36306c202e405a880b051e2f2a7b5c13101c63ddc5f9878d013601cc0378b471efe2f7c32b8f6917b6043401180d701a6154c7c587c9159226b454786010c0a17343578f6a9f172fcc7c4c0bb017221144238bfb1f0f26144634f858f62238a7bfc3eb1efe04c44c286210f6602ec05a809b171201cc0378b471f0a2f5c3368113021a0d84011890309aa239c28285249f0b20343ff8bcb17de3e064738dfe9eff038c7bb8bf30f1a1ecc05d80b900e601c45fd8877121a211c7be8be71efe2f6c3368bd71f022c6c4d98b290ffe2fbc46088c71ec621e44b38bff1f071c344a34f81921a02ec05c899712ce231a7bfc5cb0d8a3dec2ff4f7d8ce619a45eb8bdb0b9612c46ddcdbb0f913dee743892c9eef3ddc5fb8f7b07760ecc5e58233179d3dee7bb8bf713223a127bcc80b17953dde113880b17960e8c7bac0b9016a0a3a7b9c38f11f93dc62ea8cfc9edf262449a4f6d86560da27b5c6ab17c53d564c4893e9e4f262c49f4e37921a265e4238928932b198c257c80917ad08ae7aa8bcb0456202c5fb44a78b9e174467c440b865e0cc401343a180de2d1c1b2836d06620432115cf55179608cc5e78afd1516089c11583a108162f7c33084a688172fcc2058bdb0cda129e4068bd688171e342e58f6b0c02038c1b4435f817602e479242319ec62fba115cf55179608cc5e7822b04622bf4545822717e61e345c38b43015601bc5a38f6917be0d7c5eb866d0ce619e45ed8be7178e12cc25585cb081617fc363806d137a265c4ca8013017a04347b583a106d1102e5c38b430156039c0768cf886bf3da43e384a31eaa2f2c1198bcf045608c458e8afd044e12c425784a717b60ecc3348be717be1ecc04d809700e601c40378e370b92174c7938be310ee1b844c289390c3a102c1af810103161aac78585530e96127c47288e29c6f1ecc5f9878d00e601c47b78e3710ed3c9e5c38b430156232c2eb85d300262f8c4ca8997137a01b47938bfb0dc23db2793c0b9016e1b2c493892d12ce3c9a7b7c66917ce19c45f9809717123dac1b483650c2204041f5812f1eda2fec486892912d639cc5ff4f6d930a24d27b5c31f065a235448d8bd29ed3198432b8bd709622f6a7b3c8790fe1266658c89989ecb02ec05a8f5f89ee149267fccff01293d561138f551ebe2fba7b1c0bb017201cc03888911ad23d8643b88c09ebf02e405a826705113d565458f549ebb20d4416855f0a713d6e1db828e9eb302e405b8f1c9eaf03ac1aa4f55844e02e405a87fd0ffe1f141478bf717ae0edc33686610cf22f3c5ed8bdf178e385e0778e169ea710dc4af4f5186422f4a6b4c0bb017225d46b44f4f9122230a7a6c9bd00d93d2e05d80b9118d3d2638187829e8f1f143004f378e061c1c79b4f45817202dc1c78f43885611b27a0c39511f93cfe45488c09e7b10c42394f3b8b963ce607785fe9e6f1a945f14f358c521804799c4d91e63128c2924f2f97ae200c6b48bee99fb265c67e4f2d88420fac2394f2b89c218a2794c38f1e4f0fac23b4f239e462c4a792c845118d3b8e05c8ee29e4736f42ff4f2196423c7e4d58b0d11f93c7621b84749e3702e405b8927125a25a41f583f117fe11cc2188bd29e3303bc1aa4f178a4a2f5a706c5e71c193c5604a888713a22abc57a4f13819e05d2788c29505361a4c348816d02e214dc2998cf894df2c5c5374f0f892215bc26a4f0d84260dcc1b44f0b8bc21a9a6fcc98b1e1237044378df89e1324e449b86f51d153c1e3c5878d198222246634e918b863a42782c3a31e07099c1464dc188323702780c5790aea1f4a77fc5e70bbe1bfa77ec89504d61fca77dc3a307093bd677a8ef98dde21cc49a4ef59c063bd277bc1ff0de21e0277ac935126e1bc46e04ef39a6e15426edc4ff1bb53bc62bf80810de221da777c57b099d3bb647985e909fa1fc43288895112604b40544eeb8af61352774c89511893b9e05b80bb17be2f9c32e87849dcb0114024865117493b8e0388073017621dc4634ee192ce240c4748b6317be3264645896b1db2325a76bced310e621d476b4edf9dba3b6405c80bb17ae231c406886917d53b7601b803916b6201c4068b7316de3b6e3cf87d69db33b4c438886f1daf342c0408ed5883224e2769c935126e105c6854ed1872201340a14ecf9d9e31bc4068c2c9d9f1ffc4008c209d9b1c1c65145178c96145c3284ecb83ae078c2394d0b8dce342a764c5a50b322312347c92d163626cc5708afb10561a3c46a4ec7912e16ec4624ec5886e2582760c3b90402059a755c6750f093a4e20a83669d1313d43f84e779122) (ReplayFast.packedGroup 6 0x3e9605d80b510123e927eac8f70456195c1fec3a707f93f4e2158bd29fa31d644958fcf9be22ad27ddc22b0136025c37086eb0e913ee619983e09f5b10844af4f89824e3792770c0730e6e01bc39686fd12ea23bc7a9873700de01cc39686fd12ea02ec05c80b71f590eb649988c6845701cc03783ad04561cb439b86f884573ee41d6870300e601bc7dd8be70df208ac42c8edf817602e47e4422b97e608ac3428bff0c42259c4b68bf711d23b8448083bb0cc23b7c5e5422b97fe244c1158f69928e21e4498c0bb0172231449888c0959702ec05c8985118908ae05d80b916522cb44d989a915862c245658bf7130a3f043c688e9102e3e24480822b1ed21f22565c0b9016a23f41c78fcb15962faa7e6cf0317953f2e05d80b910d23f264c588c69f8f21e44a34d759aea02527e2c661120d3efe077835695a72c3c5694fbb97fe0eb43918be3122a2f6c2e687650ec23ee43818fbb1f7e2f3a7e1c0bb017202dc463893310d211dc5f583b91ef13f066e18bea9f7f1abc05d80b9016e3efc5e380ef0bfe2a244d98b29118e2314499887908e610844a74fbf816e02d47dec127074a059a7ddc7651f7235c605c80b71ae13ee61d6807300de1c0439186fe9f6b21a43ea4faf80e22d1c10b824a875b0eb47d74fa78042008c3d84fa3952e2c7c57e4f6b8b96138425886291a1a17f24d6c0bb016a026c5c48073168e141426a8524876f25cc400890317963dac1df83b7135a2f1c0778bce9a7f2e245a387a91a7d0eb63b083ac9f430cac3cf88e29ea32314463889110d226be7db8bee875b3ebc7d18bdb17be3e845fb83ad0e061abc05c80b700e601bc7d38bc71f6a3ee43938fb10dfe3eec5e780ef158a2a444d78437146611cc1f584051ea20d527ddc0bb017202dc20a847312b623127dcc0b9016a026c04b8bff0e9a1b6c5fd896911fa0e3c1ca8397179e2f2c7c5828f17de091c7dbc7fd17d53ed605c80b7161626a45458b1d158a03bc5e7839b1ce611d423b8bff08560fac20a8bd317f624444b4892a9f5f3e8c04d809700e601bc3a58faf0e013ece56280ef1ce62f3a7d8c0b9016e0e3c78e4faf817602e405b88c51f5b231c4ad8fa9926611ca7d3c5cb017602dc05a816702c20ee40718bcb158a2a244d98a950c5213644078f9c9f47026c04b807300de1d943a589790e0139867308b0c9f43026c04b807300de3acc3b2874b12e61c0268bc357146626bc5488ac490cf219c56243ad97b61c0c357809b012e01cc03783ad0e961c0468b8bf71f1f25cc729c8e51b0d345e5ef81150b9602ec05b80b51f4218ac0718a951f1e26cc5e78a8901de17f45e384a31a2e05a21d6c11517b62f7c2e587030d5e02ec05b80b50eca394c5e783ad17ee18ac7d08a9501c603bc4d98bc7151205a42fe84a31a2f14ac5eb880f07722f2a1d6cbdb0d5e1c0c3b28e53179e04545ef85cb075a2f1c0778d16875b02dc05a806f168e047c1d6811102d1394e7d18f8f1ca62fda7c7c11517be172c3158a9513662a242fe84a31f1e0cc47d38fa917ae12c45f58369048e3eae4078bca9f5302ec05a852a9f4f02ec05a839d1796203c7d2c52b17ad3e3e05b80b5012e2e247c7812e9f4704545ef80e31f41394e4758e529f43172c68b4f9f8ea62c227cec52917ad3e6e4048bea9f1f0e7c0b44f6b817602e4445885911853d8e43c88c09b27239c6c94f3587d60d4a799c6af0f052b262e585fc935b26b447287b312f63d8c4818bef10020eae1d58bca935b3dac3398be717fe1c343368bdb0b963ddc5f9878d017602d47c48f3515122a3c4d989ad152a2b243148f330f913cd63368bdb0ce62f9c310809b012e1d2c2e580bb017202d404c807300de2b1430086af0d8a1ac42518bfb17c614944c288c5127222a427885530d4a1aa420285ef031526ae2e580bb016a2ca459789b313562a2454c8f349efb3ccc3144f6b97ae26563ff880d17de2f2c308c3bb06bf239c6bc42319eee2fcc3c680e304622f1c3088bfb132a2f6c7b586650cf22f7c5eb85cb0962180454789ad15921f244c2835e9ed72fdc1188bc702b602e405a8acb90161ff45e58f0317dd26f64c588c28c231e3448688470c222f6c4cac6710cde12bc5fb46118c222fdc4ca8be70cea12ba4cac96f0d8a249c59089ab151a2b144ca8bde8c233df44de867917ce2f7c5eb86c509622b2c56242319eee1ecc05d80b900e601c47b5861110ee08c45fb8db99322231a570c3b712052b162e585fe937b3df45f386571ed22f6c3e486c51b71265e0f6875c84632fec03980710f6621dc11889671dc508c65f9823117fe24343c68b43017602e4055880b0ffa2f2c5f788c110f23e2c47e8b09161626cc4d48ae116522b1458e8d45105a251c3e48997124e11f42ad82bf0d0e163c0d2806d0a7229bc4de4f8b817202d4516c38f1e0508c63d987fd046118467c589750f6604c45168f8b00de2d1c49c861102260434010802301ae0cc47c78f9391e2238a7c7cf630f613e2e5f98f771ed6262c3c68131145a3e4c7c58f8f12713e6613687fa9f2f09b43fb4f95817602d44068f169f1f01cc0378f8e9f172fcc3c68f77026228b47b5898b1f26038c04d809700e601bc5a389390d5e18445ed810d0046035c06985530d5a1d2c7c58bf71ed21f246dccdb90c093e2e5f38bff12da3e2a7c9cf9317c6))) (q (q (ReplayFast.packedGroup 6 0x365c6974f7f804603647bf5023a04a408c5f750258ffa200c5f58bd70caa401a811c22b112226046b85021922625227f6c09700de3fb280dc3a308ed365e5a38b891b2d403e04b806f06663fb619b818a9f970cac4714fc1968e2e2420588e29f3b0ee42364d69963e40221d6c22b017602dc0378073075a35a437c8fc10dfd394e4798fec9ad33f2c5f58e5317ee0eb41158b4700e6406c6b48bdf11e625cc27e84f709a23e92594c975165135a67298bf7201e1bac5f38be30e0a174c80d8fcb17d60eb405d80b5126235a443c8bff122a25b44a38b2f161e2a6431484d910123e7280fc0bb016a2e2404d85290a5612f4282501b9ca62fdc5f78fcb1f6d405e6d589469ca70eb480b901b1ca62ffa80dc3ad202e40744a0901aa03b239c480501ba02e403c80cc0bb0172231c04c809b10b222a44985017930a403a80ac161178d403e11583ad00de01cc80750079006401a809c8791291404621083849f970eb47e5807300de08ac807c0bb016e1bf44c98784a01b1e7c805c8f50fe1402658e8926a00f400c5eb5005848e2f3a801c0bb016a3602800c4d90c513fd60b48bc69fbf36142fe4fc391de191a7e0c9890f093e1e43480bb01723e1a6e1c8a912ea231a4b9c5df0c8d0eb6115806f00e625cc3a78773075a2f7c77386530cb62fdc37f8bd71012370c5f54f2f8f3e33526d9ca911b660d526e4c4a30bf9370e05d80b91b8535c6477895c9acf21a405d80b9118526564ca8bea875b0eb45fb89730ee63ada545c0b9016e0ecc6b349ab804200942f843ad97c625cc3b9806f00e60eb438a8bff13563d4437f49f187d624da4e6c9cd012926ae5f183ad0e2a2ffc4b98773017602e4797493389c218b21d6c97317c6174c3b98b8701561abc6e48bff122a0eb449988fd16162c345848b1f161e2cac5458aa115fa2cbc54a86910d26251c4a586290c560bbc2ca81cf0906031c04a89cb163227c453889ab17b61bac7038bfa93572b142fe81950ab605cc29d83cd104a2352499c77312d22fec3758bdb1f8219d45e380bb017202dc4638931126621e42398421129e26ac0778d709f8323e43108fc30cfd0eb66e48bff12e61dcc05d80b9016e0e3c7e083ad08ed3f061c789730ee61abc5fd89691fbd3da608a815e9b9325cc3b980bb017201bc0398dc90dfe3cbe3338f2e9b931dcc7a84b2991da37224b9cbe300de01cc5f386f90dfa25cc337867117ae2fdc5948ff517fd2ca63388bf70cb22f7c3378bd7122a25b435785d30e0a3da45978b29161e2cac54c8ab31f5318a4286875492e708ac7d48bf712e636567e088e71b293f064988985017602e404c809b1152216446349738cda2f5c4b988e512ba02ec05c889117de1ffc7e04ff990d234127a8c0bb01723d427d4cfa91ff22ffa7fec8ef1fe13ea65e3860f17ce1abc383891512da3ff432a8bd71f522c3c5868f41179e02dc4c584151baa3eaa7d4c96d017602e405b8b2f128e252c43c842113163ea27fecbe70e0e23e45e38bdf0d02174c2839001161e2adc5978ffca00302ec05a8a991f213ff648a896d1cfa1c1c4a382ef0ba62e1c05587590eaa07b472a809513922c5c53c8ffd16162c7c55086910ab216d27ffc095139e2bcc4ff81f09ffb02e405b896d1cfa3d042108bcf082a3fee1cd846c9ae335c45e74fa99f52230a7fcc22b1fe53fde55b875e9f170e5c7c58bca9feb200c6b48bee9fe723c47f8c9791d893fbe478896095732aec55c4fed8bbe33aa7f3cfe717dd3fae01181891efd3fa62918bd69fcf1e7c5f54fe5919618aa7f1c9b30eb13f5642287d49e3b25f478e4fbb874e11d23b2c76517953d661f5892a9dc324441f8892a8ecb3c145f7422b9dc226041158fbb1dc21abc3b24f1b8882257a4d9c75315651d965fd80b9016e23c421b847508e60e3c1d383eb17ee257c44588fd17e62c2c4868dee84573eec5fd8ee10eca2f7c11587030d5e02e405b807100de259c7ea8bf712de2f9c36b876117c6174c4878f591e3626cc54a8a9f0d2605ac21b84730c5604547f0839b083d3f86478809900e20ccc4af83e911160e3410d82b69e3702ec05c8b1b1fc22f3c7928f1a9fc30ebc5e5880f13522f5a7edc89111162fbc3c98bf29fab259c7708f1d817202dc1d38f1c9f771d94115809b012e1b84375874499eb004c67a89f89dc31d94115809b012e1d2c36b874c9bd723a46f54e07921602ec05c8fda94a30cb41f149a9817602d4405852b09962faa4d0c10702d11d967708bff1f762fec485822b0bbe1c0c35780bb017202dc04d809917122d1c47b8fd517ee25a4703838f1fbe1d945f389a11256249c1f5884508da23042158bd307e22f3c195836711c6040469f8cfb1151268647b8bfb12162e1c05d80b9016e02ac5c4807300e201bc5a38b1b163a26cc4d48b29156a251c4a587550eb221e417784211caa0714460846d012a273c4d08a51084e0f0420f832b1bbe238c1c2812b043e33ec01387a310ed3f7e48580b9016e11d423b842107d6252c7eecb391255381e7038ee11f762fec7ea8bf717fe25a447e4fdb918e231442288791fb3249c7ebcb39128d381e7708fbb17f63f545fb8bff12d2242c38186af017602e405b809b012e2c2458589b313522ca458e8947129624ac493887908420fac42288c30eca1d24236869f07362f3c1f88e0717a5) (ReplayFast.packedGroup 6 0x42260ff89930b8a421e74f88c69fcb2c245958a95161a2c3c5978fe5128d42161d1833307fe375a841c5410a960204013840302fa0f8a840cbdb16be1c0c386871518fa31ec4c984710806100404085c30db21e0a83fcc8117b62d7c3fe8805100631fc6118c65063a11b420184011d3e41f6040907b89921f4a683c3e907c206b4683507987fe11b274fc86d1d3d298e58b8a62a0ef099c1c2507584da0e32839c6a505ba06b469b808087171e7c27a87f687070e2c46d83829d0723d4741507191fa3e7c317502396422adc365902312553e5e3d588f51f2d41be280859b0b522302836c43f1a8141ae17e82b6a0d3233447e8d2906a5419e37a86f30101417637786f101011c2e385875d0b0e18a282ac461089e0e12772c36906ca06dc0864dc7886a048c1c34d519aa234b601c87d6952315e42e3437186e22a4402280471aca2e52548c8e91a5a3c744bd8dc7088e2a426f4cafd11a9356e2588c6895233c744748d2d152134ce11d87d486e323a4696897b1e3a18841b887370bce25844ae8ee511322a4622480a886e325ec7f8837115222ec44348d5a952323a46968f1d12f6371c833905506e223a4696897b1fe23c74699905d1bd2195c33289391a0a1abc4348cb5193a32dc62c8c7f182217343c9832101de2a442ff506791d234b478e897b11222ca480e895f0e8218dc3fc8e63808e398a82ac859111641546824d5b9bd23412548ca911ab62aec58150659132110c4af437191d225ec6ff83709a5b1cfc6965063862622644624371a0ba25ec7f888e91d9e2244594895f0c6e240c1b887f8a0c3226482fc44712bd41764bd8e64a0b700d401c861aa0b331446278c550b9a34627f8c8e91bc537a66f490551132225c4488f1d1fe21d040548bb5173a201c5c84ff191d23fc2733ce6706a941564bd8f1d11d2257c6b8873f0e82415282bc5df0cae186282ac439082e106422580a9167e3a2c04089350aee230a829c405127141465dd80a8a09f078c328504d91ca23bc64a504b8e8241062248960893b1a9c354849d0aa540ee3c5878d197d272658b89c89ffb12442a94fa3806a06dc7454f8d91aa3e8c3144f7d806a00e430e4e0791223ff2577c98111892a361d58bef151a2faa54ccb1715dd2a365fb80b9016a202c7c6493187562fdc5f583db075a08ac05d80b50d5e1b6c3708be717b6172c7038bef207620245eb8b2912622ffc43c88890e1a2fcc4898947165e2c3c5468a991efa17f281dc96d206f2ca45ff4d9589b236527c7c0950236273c57989e29c0f0eac7db8bf69b730c841a94d95822a18b21fec44107190eae1d683ab0dc22f6c1fe8bef07b63e1c5f58d9511ca0edc6dc4d959b2a0eaa6dccf8f07570eb45fd903b0dae2f9c81b83ad20761b5c5f383db07fa2fbc3578db90cda2f5c5fd83ab17fe26443868e06875723944bd83aa9b7336e45ff88e512f624026dcc6af075a0f6c1fe903b0dae2f9c8208bef17f602ec05c8db91216211442b8bf310f62cec7c150418c4241045f5504997e6411e4868847124d3e0e4858f82a08b2114821c90b124d41065f787ff203e2f5a7f4c0bb016a13642708fe8a07f23945ff503d86560d9a81dc3fd045602ec05b806f00e61c044c787850ce62f5c5f787ff17d602ec05c80990136231c4628857115223941d5c903100e0eaa81cc3330719102e5a38b890815409e44487f09d3702ec05c88891d353ff64c0895c9eff19b48014d09961e2a32563c89b12b9261619988e287fb26446c943df961e2b1a1edc3ad04562f7c2f38ffd17ee23a41ed865107be238c1bd83fd0fee2fba1fecbdf1ffa2fdc81c83fd130a2faa1fec3fd1ffa3e1c5fb49858cc21ffc5eb43df97be08ac7fe8bf711d20eb42f383db0ca240e43308bd707be2fbc7bf8d090f4626127bfc22b075a2f7c2f38ffd17ee23a41ed8651168e2e240958cfa9a13179c474865107be2fbc3308bd7013601cc7bf9027130b1ffc5f543df813601cc69f87a71efd0f6e5ef8ffd17ee40e433083fd11d22e2404d83db093634221edcffd17ee0eb45ef88e90bce08ac471903b0d5a3fb41ef83db1ffa2fdc1fe80b9016e2614239503b97be0ff47fe8bf711d240e43308b890136125c684cd090a0540e65ef8ffd17ee23a46c38ffd17ee26141fe49e9961e27a2807d00f1b2e125c356503792d640d678e8bfe9dcf264480e43fd9ffa2fdc11583fd0e9e263c77343fd97be3ff45fb806f00e61c0432b88e907f929ae5878a6a9ffb2f7c11580b9016a01bc0398ffd206a1c048128bef1e0a2f2c4078bd71ca719547295035845602ec05c80b7016a264c3c2865b17ae40ce401880f0ec940c64c98476a05f3c844935023833a1d6280cc10106cd3ff65ef88f71ff934261d685e7045602640388b471712026c03984fd2032238c6848fed0d5a154c42c8889107a088415a4ffd875a2f7c2f3822b204619447fe84fd1b2e238c80cc7e912613ff67fe9018a0472f7c7fe812b204640bc80cc98b203140be1d685e71a7e13f4816cd9711c5408e5ef812b075a179c8118d3f0fee0dec471502397be049c47c83ad0db61b842f3822b0c8e1a0c09580bb016a2fbc3fe852517d612fc8134ffd84563ff4811502b91de3b12811d023045602ec05b897f0f0a35c432d889120532f5c4018beea04701bc03990230e01409e5a38b89004e)) (q (ReplayFast.packedGroup 6 0x2c645384a1f9632287a507cb19141d275e58c89d6940f2c5c5034a4b962e292a50ecb171439277658b89dc95032c3c540448d961e123254fcb1f1bd1274658f89d0953b2c7c5504a41963e290252ccb2b14b1271e59589c694af2cac54f42c994ae0b224e7ca57139d291652b8a4493db295c4f64a8795762a92542cabb153927de57c89f691ab2c1446a4a8396062352540caff11a9296657d88d4944f2c0446a479d957e1e72505cabd0f392826560879c8bbb2a142ee4a0795021772502ca870bb9280e54185dc891b296424642c9944e0b22108ca09042127de503821093a3281410849cf941608424e3ca030421069e4fb81a6812b274404a49c3939e0252036c9c700d927064e0806c934b270c0364013934a004a4d1c9a30025267e4cf8012933b26740094d4d8f5e3532347c90d0d1d3c4648d8f109ddb007c77650e591fa32ba679c0b719e541be024906e9fc311047f04feb8bde3faa76cc98b1db1438e336901e9e1b0cd47864e438f26390a870c8ed1bf941b6024906ca0eb0cd483a50df91ea437a83bc8f520ed371e1d28dc69f4323d47d04f5192ea3d4277ec7ab1df93bde4c68ef69a9f01246a7430b81620c2a6a4c7a71a9107c605781f083e702bc0f940f5805a03d211bc02f046d047601e811c823700f408d4259807e096212dc03f04b5139e02084e689d7010427544e9808213a225bc031096d355e0188d56896b00c425a44b9806212e2849c7ab19bd01460158050809f00ac02745b5816616d2029c02b00a503ce01680f29a8f242c6a34d45921a3512545c2cd2125261e4c38a8a952302ec5484ea580923a92777c0391ddd3bae01c8eea9b0723cc6c1450580921412280c0490a01140e024850289a700e4269405b8086016a2e3c0bb0b8d042e01a810a821f00d4087410d806a0432088c0350221015e021805680b3010c02c4203816e080a6a0c0491a8133b60f28cec825f011409744cf8072133a089c0350225094601b825084e3011c13844d580721352268c03909a1135e01c84d6849f00dc127424d806e0932125c0370495075605b81d4a12b00d484a4ffd8ade3ff2787c0391e1d437e199907693d710ac4f550dd80aa059a86dc4ff0ff535ce3c1877d040219fa57ecb1f15fa35ca86cc859126d435e2d5859d1189435645f859f118d434e2a687a7113a20ea868c0550a512b9e57c8ae6963b2c7447e50cf80aa05a2866c245051d376e4798dda9ceb23cc73a50cb9b363e0a517cb0f145d432647988e295c72c7c57150b1835211c24e5c8e512bd26fe48590b510fe02544e58b19137e42c4427884d00d9431e25f84a0a18b13243ed4b1d963a2c2a861c1e107c543062e98c78a17f170c3c150bd81ca04f2679c93719e624e285dc85b10ba020285cc1a3125527264e48094a16f0b4415b4e5991de396285ac6cb21670fe449550b19252249c1fc83f70d9201b2857c713129542b607583f906a942ae0d18354938b01b455789c4a1531c54853c5d30c51429635a8c7a8af322fc2bc88c4a14737c454b50a183fe11ca84fc90b125126664cc80129d633ac41f04a5f960e297a84ec3eb07c1426e53d8a5d9632297284cc405126d425e26c862ea12b034c0d58110a1270854127509180aa057a847c1eb08d9423610e821b07c1422e46f87a10f4a0adc1f0508989b21fc2843c90f0d6a249a841c0550a552c7658f8b1d1251420617c83e8a0ff21ec4a3500985660f82324c8d90c913f161f5822706a53b264748fc499c3094c1464b0d8bce238a4f5cbdb16be0ccc1d189eb11ae23d447b88eb11e2320463c8c85191242343fe880320fe0c7463f8c65210a420461d8ce118123d045868b0f156e42240f58bdb16be31f43ae85af03aa0f8c2018467210d07560ea81a90405338618e805503fa0a3c74f824520f927ae1d189eb1af232124f5c3a306660e141318e2117422f6c4f58c79025a02a46708967211a322439f896099c30e8c199838504ce320484189eb18f22e845ed83a306660e141318e21025a02a45af825f0256009c27c8127181233841338c810ffa0c742dd8c7f210a1e8c25f8c3b094214847a085a51d92152432d8b0b118226044c58c7b18fa2c7c4228c89190e245435a900893d70e8c199838504ce32044f59083900631924f5c9eb19120e8c199838504c638845d08bdb13020c7423a8ec703ae02a267dc5d318f527ae1d18333070a099c640825f04c638845d08bdb16be4234845887910f6320c18e90831876200c6328cfb13d63d0460449eb96be2f6c5d08333074638841c2826304be4234845887904ce320443d8c83063a420c61d862111f2045467d8c09152a31f433e839513d52a564c985c5118927ae5898abb13d62c245958a95161a2c3c55b8b0b163e2c74386862b0c5e232c26c908f03d605043ae804b0b5e14a2847cbdb16be11d4236898b07d6100c2008c871252020442285c1118133ee19983a31c420e14131825f063a420c08f80551b8e009c67d828f015213b468385bb0a4a0aac25f824ea1070ffc678846d07c203640ee81a9055633ec05490830102216c41d508d92ce25a4643831d080a11ba845c3a306660e141338c8104be098c710811517422f6c5af87fd10060c7463f8c65210a30ec8408fe51e82302408f80551b8e009c05484ed097e16ec292508197b62d7c386908118fa) (q (ReplayFast.packedGroup 6 0x44fa8a4c0b3046617341908a81150623545518dbd13621a4c3488ac51b7205b42ac80ef07da451e0f89145934a27fa8a1c6b10b9a0c846d88a9d153e35bc2fe8ac50d261a443c5878f0f221e3425884b301e203bc074816f228218a43a98ab30eaa1d642c28a7583e214ec53a89fea28301042c6913f89d2004c534513d97462f745b08321153e44a43c5838f192244de4738902a2530c846d88e51153e0d5c6dc878f0f2203c407483ed19fa3d34893c6c31fdf12cc2fe47b79fde1eda88fcc3f0e0a30f23dbd119227644743db8c8516f232bc6188bb91972328c62f8ccd192a312435885cd0642447c5978b2d166634245408a9d157244dc562511f98be0c84358823317ea2ee45fb8b7b16f2447c1c783a5182e345e0778d168f6f449489d911d22321edc1c783a511fa2c2c5848b131b62394454e87531b522ae44a58947084a108c89383211b1644a46148c2b18462f245c78c25184e174c8965129928e39446d8913d18fe2f645cf8c7b18f2302411985d30c520d5c54f859501ca1e3c894513da27a03bc1ab82331952323c64e86b1158944f65c58bc5181e44cc606513ba20a333a89cc3ed19f11ede88e87b7190a2de45bd8bf7195e30c45dc8bf51972328c62f8ccd192a312435885cd0642447c5978b2d166634245408a9d157217fc89bc78f0f221a4c3ac80c1032a03bc67e816f226b27e40f8511f8642173435882331296251c2128423223e0e448998ab7156a342449d8a81153a17fc314878f0f221a4c060859519d144ce2e686b10eaa1d6472a89c313fe07c40c9819b0d2617fc898cd091545447e4a59131156e2ad45178a9d223e36e2898c94b0846109419087550eb239540f58ce708e229c41f58dc11b72155c5158a5714b21a443c7878d0a751ede88e87b7224b307c4058c588f6f44948958c29186630ac6118c1d184a309c19085d30d6244bc3db8b2ea25f1ac45a78bcb128e21e48978ab70f6f342454087b70bf944be3aa87590b5e07ac45e847108323a2a896c6b116162c4c6d88a9d153e2ae42ff86930d221e3c3c8875501821614674512b8726202c621512591fa2c2c5848b131b62394454e87531b522ae44a58947084a108c89383211b1644946148c2b18462f245c78c25184e174c31486b10d2218ac54f85950bfa17fc23e80bf22531e446745127987631045c98bcd187e30f435885cd0c5217fc3ac86930c5616540cd80c10266339c4eb80f2a24b23f45848da91296108c212894716262ae43a98b0b153a0c844058c7f175e2fa46548c8f193a174c31486b1153e1a442ca8755091620942ac8ce714e214ea891c5d30c5544863ac8e570d8633fa88fc3c70d25447648b891518a9446688c911b19361c54646511b8e0e1c346455119996632643828ca6a22f186c247864ca22b32bc35a8ca2a2271cfc3a0801ea22316742d38528a21f0acc683510d8a3a2302885c1092213104c1b3510799661ad46535105997a202c61a510383b6080a880ce9f010213343ec50ff85fa0c0411250fd84d61fea87dccb91c6e331a87cc2b3217620f287bd0bb107543d6262801921e608ac3718e9f0fa543ce30c861d097a1a02878c5a70b461282877c049008a1932876c5a70a0943ae487890d194143a665686b51941439e66588471979424e0f0818aa0eb026c04b874aa01f08c45f54d2d806e34b27c1c0190f422e545e14747806e00d41b447438e8e02943a14ef5814202743a54eed9222242c6314e0983ca04ba6f4c7a90fe1334e05a805a978717843d084c50a9e187441d8b890d5621846694bbf99521ad464e4bad8d6a323259fcba9167e2eb44934bbb807213145d24bb58c3606e430b4b9584561b7c5ca4bb182560e1a5d6c92907e2310435a8c3e9753243c4888c54974b011402383829743012402387fa968f08545a34b9d8466358a5ccc5e10c3618642bd8b958d3a1b8c5c4808097230da41b382d904992cfe59f8c55121e249a5c6c54f09412e2641d82d110852d1e166824a967f315c35a8c54876f23941db4b2b8f523bb258fc98d1de92c664b58f82962f2384807402796c6009a581cb5f16052c065bf8b0095ff2dac57f4afb96f62bea57ccb8315f12bce5ad8af295bb2d4c56e4adb96962b6a560cb7315812afe5b78abe957b2d3c55e4abb96ae2aea557cb67155d2c3e47a9074960f10ac7044b0591ce424a054cb47015129565a38a54808700cc0214a8b806e2a2a02dc03300b5015e019805680b300cc02c4051815a0142027c0ad009d014e056805280a300ec028404f8076013a029c03b00a502a659f80a8803f007c054401d803a02a200dc01b0151009e5d2802696072e840134b01977e009a57fcbad004d2bee5dd802695f32f0c0134af3973a009a56ecb95004d2b6e5c6802695832ed40134abf9762009a55ecb91004d2aee5cc8026955f2ea40134a559712009a04fc09f004d027604e8026809301240134047808e009a021c043004d02860508026808b0114013406d94aa01b2009ca55002526ee52a89ba812b2abc04a49a3955e268a500caaf1401279655789e48f3b2bcc3ce49c395e6270a4d2caf31349267e579899e95532bcc56e4a7595e629d2505cb071415280e5838a02933b2c1c4ce4aa5960e2b6a51dcb07147528465838a1093c32c1c4f049d9960e27624dccb0713712a8658c8aa894e3) (ReplayFast.packedGroup 6 0xc6c2e388c697c745548bd8a9d1ca2233c3c487b3128e21e479a8393201a2d9c5f18acf11fa328458487930ea6327c844c62911ea4222806c3931b16252c2118425128e233c2f98a0b17562f945b58be7159e32b43cc879b104a21fc34c89cd02e22672505c3931b16252c2118425128e233c47e8b0916261d4c55c86290c56457402084870fca16548b589cd0452459450549f7864245544fb8c270ba63e3454f84d9165a251c3f18879201a30b24fbc32122aa45ec54f85d30baa175c5b28ba717c22d9c5f18ca3072623f45888b091b52252c4a38425084621e45678ca110f621fc64f89cd0f3e23d44ce87f304520a6c12989f6a2f72c2c59691731e6b251c43c8f3510f633048b4c8690f3e23d43dbc7d3117a1fc426584cd0b36171a014d1190e8645541e087b7005232ec6218cbd193a45a475b8cb8a2d3323c2e9832119522fa45d78b6f18562db45f585f322e62c2c5848b131ca22a7454f87531b522ae4314862b1296251c2ca8487039e108c4e6916b159e08a465b9165933a20948b440298e860f043db85f32232455475b8029194a32c46258ccd16fa325c6198cd10ba645cc1199164805300a464a880b184900a60148c1d10163122014d11922aa45ec014917d184e46164058ca2a30710948c0c42319fd45f619085d314b22c248be8ccf22e630d28bec3210ba62a7c5968a83150a2964584894b128e108443c917d18621ff447e8f8d0c5630b41c784d9022a23d43f8917f91be0e1a8bec3210ba6296458485f3046645cc5bc83210ba62a7c596894b15062a1c5428a5914562acc8be8f8ca2e70e4c47e4029a2f644648aa878d22ce00a45b38be3159e3282014c78d00522f2c5a79172a2cb2c2c5848b131ca22a743a98da9157218a4315916b129500a63c68f35072623f46d580289e6b2dec5fb8acf198d00a64a5842104661e3446783210be646048b28e51153a00a456780b701722fdc23983931e6900a64a5802916f60e4c47e8b0922fe2c4a8b2c94b084a251c3c6878b119e2a5c55a862922ba16548b251819296331c5ba839311fa2c2c5848b131ca22a748bfc753157218a48bed16b0c5545ee190915516d62f9c6148c9b195e174c1c988fd159e2c2c656878d153d45e60998758a2df23ac8b7517782e233e28bacb4f1bf145ce5678c2ea2e326644ef811aa2df19c46ad516d93b227028b5c1cf22ba010421189470b2a270c4e489db13fe45b4349875902da45aa8b6c3210d6e1acc7a683ed06b236e405f839101e945ae1e381f1072236e28b4c0c70d31459e5c18bff159e332a8b2c04108463c544a3516395ea221a6bac0410846251c2ca8d7509d1457605980af0eb9456e42c8934a2b323ac3f84acfa2a21bd437988651b8224da3dbc7b7084210dc56751539952323c3828c9ca29f2f8c00f801b003a2aba8a6c3930642172c35888fd16162c245898db1153e1d4c89ecab90c5244ee6b78754a2733b0c349512b896e004c530505993ba046a6b7c4870b0e17fc2fe80e90a1215848a64acfa23241648aa8acf2276252c5978b2d1a1224ec71e9139227a454c8ac85d30c5218ac6b78c23225632126b7ca9d1ade1ac42ff86910bfa02fc24184b1229d456664a912b1849454e65c912b1855453e8ac9157183a44fe1908a9ea27b309c651912ba25623f289ccc29195e44ac8725059a232315c6288c6316aa2e5c62c8c3718aa314c358911d1296456c2e68b2f1b622a7449d905915922b1434986910a0e12ac07880e922b92b3e88c9155159e2f6c6448b5f18fe308c5ae8c7b18f230ec643894b0ba60c845978b2d12762a0454e878b0f1e1e443c68c8322a21abc349869102e2454c3144acfa2aa44645678c8f193230946458c3d191a252c11985cd227a2cb26adc3bd12092b3e8aa85cb159e329c64d8c9d16ca2e9c5f08b67184e2f8c61f8ca5129608cc1908b2f165a44a46848a81071e0e443c68c0d194223ac8a889050d5e19e46ad85fc959f172c5678b6d175e32a46218cbd0d620c844a58b2f165a2ccc684893b15022a7455c85fd158a18a424386910eaa156c28480e9229d2b3e2e58acf189a30746208b5112961ac45978b2d1a1224ec54e85fd158a18a43158691096212ac05f9158959f23e489c894b19662b3c61a51398642172c5978b2d1a1224ec5408a9d1ade18a489c86b10d22163489f5139996230a411991388f6f3adc3db516191ca25828afca571a863c44416515d8c5218ac8ab81c9153e05cc191899d13e5456e6288c5718aa173488e86b117a22e5c54b8ab5165a18a431587550eb2252c4a3858703860bbc4d389c314fe27d48ad86931546342482c85fd0a0e12cc2da515b8386031c0c98172a2b3455c54f8327100245028abc78b0f2245028aac917123a329a8a9c80d2281454649a8939083221928a7c58d229b12dc52d8a6319fa1e5c274514b884644ca8a4c4231f1d450e19a8270a2732f945b48bab064236c47288a9f0f161e3c3c88cab11ce3aec19083571b7203c407483eb07da267449c89c10d5e3fba567c5cd06421ac48a18a97156a18a431587550eb2161c56781c322720e4476186931546342489f8a809d87070c0b6817103e23b0c08d51398166161c02082330b9a45243c78791227e2a245498a5713621a4c3488db902da05c42ac9138a27f1e443c7878b008217f456284b101d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3aec8c68ca09d772f845d38b6511d22ccc55c8b2f145e342419089010cca19846068c69072203bc1ab8355044e08a411783ef1d763d34896917b0c02327c2518edaa25b173c2e88cfc9d771b0c8cb4d93981a356e3328d5a9b0f23a44808661101a31a267acb2f1a1244b467a8d870b9a1ac479c8eb30cca30548c68c109b0f31fc8c68c8299eb23a46c386650cc23aec5978d09165a0c848d78b3315722a745178d891b2617343588a810d263ce43ac879b02da05c40b78b8b19ea07c26c9cc65100e364c640512d91d22cbc684912f225a0e3c1c889050cca19846048c071a3317343588d18a25b08cc4748b2d064244b45978a2f1b720fb41f7832106ae36244748b3315722cb446787910f1e4694332866122ba471c07791c2a38f45745ed8b5f173e320c6048c6522a20394357899d0eaa16cc4e051a58f16233c5978a2f06420d5c6c48b2d120a469407783bd178a470e5c59128a34b4074640512f91d22cb4190878d225b2a7c2e68d870cc22034632450f864230cc6118c270b9a1ac438391a51862143c4a38879225a30ac8c58c2f22f64684616512d8e0e252c2118425084217345c78b4d179244b47b9912e8a1f2cbc5998d091c7a2ae42ff85fd11fa3d043aa875901c6143c1c78c0103d6308433191c1824e058a8d2cc270e0e308c35885cd171e2d345e48321234a30bc8e08a8914ae36a452c86930d22252c4a3817102de122c21188790b22462c4e68c2b0f2226728e0c8e9238624141de91c0a38719948e0c5ff01de30028d2c32122f6364c616505b8bb626724fbc9f70052416c6158bcb1de630c440487fd184230b432a8e531b0646940f287a90f561d248e08abc99bb23dc66e505b93ee00a482d8cbb10163bcc666505ba3863bcc65c880d18e6177c32a905b238d47365f68bb319fd472e74591c98636230a8e3cbf71bf147164058c9ca38746fc32a880b100a26a465a8e531b0646940f287a90f561d2455f91c1a222048402b51bf901646de4078c6ca27714243aa49f7805244ec4fb8703236e30a465791bf1ca646a28dfccaf101e31aa8dec5df0cb246ee093864aa36f27dc381913b005246dc3838c27194646e47298805193d46e64078c68a36f27dc381913b0052333c61a91b31ca646d64028cc4a36730d48d8c80f18ed46be3cc91ad8bb22a7a5f1c1f10ebd095e12b825519d127de5f189f719a146a64028caa97c744ec0148be3186633348d491ab900a330a8d4c79f101e469463a51599cea40964078c7497c72f8c8ac902518622fdc5bd91a9100e31ca8d4c5df0996195430b86f320ce37048d3c875126d45d63599196a04b20148129174a32f16cc3aa5159a2b22cbc71e91a30f3e465c8d2ce531b0639d42d581e50e91465e3cf919717ee1e7c69688691bb61f4c8cc84cd118e370418d9067127d465e66988f30bbe23f47a0838f0726300432c81270c96059c6ed9196a34733048b98c2ca2b345544a3887922b24686479879f1cea1fc427f91992335467e3eb87d3233b0b6c125519b90d222f28cccf010b8d465e0ed8748a32b049c1c3514d87da08bc1a9514b94c6296a89dc0291de7195c73247b790be1edc83389348f6f21d43d0893705b20b3c3ec883d108213142d28ef28053455488c80290f661edc89d8c87194a32c46258bbd17f22df464b8c3319a2172c3588321227a252c21284231d6e33341c988fd16162c4c6d88ab90bfe03bc899513d8b962cbc5998d09127644f4540513b8f6644648aa8eb72276333c6598b81178230d464c8c89194e4534626513b9d6e44648aa913b18f232546128bdd1746322c61e8c8d0b9a1ac41c988fd16162c245898db1153a36a455c85ff0d26252c077816f229544ee75b911922aa463489d8c3b183a31046248c3f188e172c3589195165e2cb4599893b1c7a2a7455c862b11fa1a4c3ac83971d8546564a3887910f6464c622513ba2aa446475b918d0642465c2e9913b185232bc656839322f643948ca8caaa32f0c8463d8c27194632842e5839322f623f464f919596121e7c3a98da90c52251c8c7c4d910f2402a89dc3210f6645542e9913b231e45ec6178805198d44ee2e98b2f1666342449d8e3d15022ae43148041232a23f41c98c23169a44ea8cac041190a2de489d518f864245544a388792326463a680cd011611464e3cf88f510d222fc3f987d5063609b4125518f9982463c61683930d6221a445e88fd0b5e2c4c55c8754a2771ac489d518b8f42217c41d8935126e34dc8c5519194862a8c78883cea31f31ec6408c830ba645ea8c6c7a110be24d449b87d30af6462e0dd86f8a31335f44a3518781de45f635885fe8f6f3adc3db517b8f2621ec54f8b2d128d45ae1098f970fe645a62d48500a2b32dcc5f78df89e6b1e7c8ac47b78be600a43d9911922aa1edc6528cb11896333464b8c3319a2174c190839311fa2c2c5848e51153a2a7c6d48a0a8f6f1edc5f1cb53179e37e23dbc7b713ef2ffc5c18df88f6f44648aa87b7192a30941c98d9b17be2d8c4a38879159e324c43d916919211ede88c915513ee1e244678be30f6e2cbc49d862909b21f8461688f51f2e3cd23dbcb4f17961e244a38879159e30bc3c98c2d11ea21a43db4be3a23227dc5f18b2f1c7a45cc8b2cbf716f637e279acf350fe140362f184c509413cd643488930faa1f4c12584cb099a) (ReplayFast.packedGroup 6 0xfbc07883548dab2d3c36a4be397c6245c48d8cd122ce32225f1c0291d6e2f8c8c08cd0a38f076c23951a5803e006c0235181999a30cc64391810e061c34753cea7192d46861aa819507a146768c9879909d5464e416855f106946066438c33199a0e4c47e8b091b52251c43c8f23197620144078cc318ea1e7c47a84cb0fe644be3eb87d304264672894ce2f143e0a7c1ea80c102e9352e3cf8d4aa0e721e45bf887b20e6330c07f879f11ea1fcc3eb826d098a011a849c7a110c61f62839cbfb16fe21ec6618fc59d3e3df63cf87d49e47202c6664ea7900a203c6618e5318e92f8e5f18ea70dc224d4791880b10d217843708f7d17d63b62791c5e10dc23df45fb8ed8859310646e08d370afa1aac164861c9d4f1b842f08f7d0dab2f2c76c456396fa2fe43ac875d0ac601b455686d49ccb0ba471c4d93927224d483986a697c72d7c5ed8ed893ef219449b47098b463ff2164c0d3212500a601482c9183a312c7538c491016310c402880f188a30e43cf84f710d23e5c3ea893705b2092a184ca790b690b264fb82c9196230a475b8caf0726374c8aa8c7d1852326c1c985cd19660c243848be31ab73c8c47e4be399361c6c38c8c7d1852202c65483930b9a03a45f28b6917560c8447e8b0b161236c454f8da90bfa1e24251848109d632b442f8d7f1f8a1f62275c79b133213ac6734709a2aa31f464d8c29061245341c98be516d22eac65983210e120d541f7850e8e13455463e8c9b18520c248a6839317ca2da45d58cb301e2143e2e688fd16162c246d88a9d1b5217f434986911296251c0b7855b0b224602184cc29229a2f945b48bab19661abc35c86bd133645cc58483091b521c6438d915b19ce32b4275c42311022522184cbe5175632cc5848da91296251c8ad8425084632b443f8ce685930c844fb802922aa0b245c08bc117fa30d46688c89194e17343588309199e0e4c47e8b0b162636c47288a9d153e2ae479c85ff0bfa45343c480f101d2120427587090a1e32f46ad8db907d635fc665879b133e33f44ff8be31e99356e251822710d21f62287c233225113ae24086910eaa156c2c28f4d14de33f43cd853a8613322435885cd186a2ff45e08b81064223a42758cbd2386306c1c880ef06123ce4287822715122a4c3818a5913da1e24732866118ee013409f81150fae35442f48b35891e1942287c6b10b9a0c841848f39045208bc5448db114ae296455a86930d221d540b681710916156467c44eb91d20c841198b351ab6306a164c9f70052455428782c9072613ac38387130e2231ec5b28ba717c232944058c9d11fa2c2c5888b09162636c47288ae31c2636a455c912f19ce27344e489f91452364c8a6918b1e7217f42ff80f113362f8e2b08be2a3171b1c361899aa29b0e4c6dbc3212299364e4dc8c7b17c22e9c5b283930642233c2e785d1133a08a41ab8db901e203bc2fb83ed03e2266c3af85af0b661564028830b04f646348cd820b194221e441a44eb8a1e0e4c27588fd16162c245898da91572251c6c9880b193a329443c918b194221ec8d08c9e9b27252c211842522ba251c54e8db1064217343588cf522662a7c34885fd0bfe1d64005808d104a156c0788a7489d7143c1c98c8711fa2c246d4894709d62a3e4058c7e89d721e48c58c8310f6464c64042c9a2aa0b246438ca5199a1c1c4748a8f129633d42754a8f91d21ac42e68b2f1a123ce4275cd5b18310b26190862122aa0b246db87070e261c4463d8b65174e2f8465188e91b2632748978ce7139a272452e89e114ce470c606839101de46948e38b351e7208bc5448a8f1526296453689b106aa0fbc7a689010cc231a402684ad0b661444403848709d5471e077839106421d4436386c31e9a0fb4117835b145628cc52c8dbd1c9218047688481096d469638987070b9e17448d251c391d2356a8d2cba716ca266411483210c420e4407783571cca28cc3308e4918d2013408e813ea25f108c4a488791102462c6504de3845208bc2534d9391d21c1c19082331bc644bc59a8d92a25f378c47487070ea2364c1198be1174e2d94190839101de44a41ab89e714563b4452c8c690f16198480e8c9e9bc723a438383211bc6364c119839101de0d5c5198dbd0c0a12c47f88c689bc723a43a885f71b2608cc474839106ae28cc7248ed11bc631a26dbcdb71d6e328a75dcdb50c0936de8aa894710f2252c211842508420c8475b8c8516f62ee45fa85cd0d6233d447b8c17024e0e941c3838311c20cd419b80471b0e198c8998c73156e2ad46848a81153a17f434884b1104a32e48c58cc69b0f193432584fd09f21d24051827099eb1ac42e68321072203bc79c8a891526295c4d88693078e0d5259ac391061303bc6db8f3885932ccc55c8b2d153a2cbc6848321078233d46428b7917722fd465185cd0d621c1c5408f390d261a443c4816d02e205bc2968d8719720b24663918b10be24dc49a884103760b3c17e86f9056a15ec10a87d88593122c5968a9d166a3c443cd85330a6a207c4cc8cfd1e9a339c1f6822f06120b226c3c48b0f1a1e444cc801313f629dc0f8875b0ab2161429d4cf5965e33d43838c7b17c22e9c5b288e9145e27a468483211202240c3328661071e303463480ef06ae0d547688229045e0fbc3a88f390c0a44b42568f4c99eb33d463d8d87193a)) (q (ReplayFast.packedGroup 6 0xc8451f83cf05d20f445928ab9164228bc68486851c02484c8dd8bc9171e270c67389f502ea03c41ac85ff040e44828ddcd092426252c38887130e0625241748e7d145e1a1419091bb072247b45e28b8b2419483e0788358a3db484c34291ed0cca2f74906c9c319ce27d490b51eda3862e8a8ddcd092426252c389870312920ba473e8a2f064236e48b38db706aa08a4077920d241e19962f388e90cca46ea506c7110e261b147708b211c7a28bc684868506420fc48ec8bc9171e30c44e48ce711fa2834717921302ea47b403380f10f660d6490dc207046d476634291d8a4330c848b3835501d205d28ecc6c51dc22c845178d0906420fc470091d907262ee45fa8ce71c5e484c90bc17501e20d642ff921584524482909c5d101d217fa8ecc6c51dc22c846848e01164a2ae458d8da91c7a28bc19083f111fa36e48b38db706aa2ee45fa822901d24762903c3c100523bb475b92069c531c7471452118b2a18a251ac71d146a3a8a907cba317ba4762906cbc517164762903c423084a108448f83c1240e30a45e48b8f18621b147708b2116362c9471e8da9157223f47a0838f1802162c905c7030e1a30942f388f7024e0e1c328864b066a0cdc3318abd184213f44018c2ca40f108c2128685240e2eac5b48be5195e0e4c47e920987260c841f88b0b161237c47288a411dc224a48a68db922ce0d542b5822901d217dc7a689c1133a29644f78a1d0f3205d414f83d4a40f108c2128421123e0f043628ee116362c946d48ab923fa0e3c1c9839117722fd460b92050b171d644a3875503d6162c238847513920b544fc841f032207c2902cb7b08421c0c3868c950bce23dc093864b070e19443318335066e2e9463984fd2407201c66051fd8d8a3b845928ab9163636a45908e3d145e3424211842506420fc46dc91671b6e36241aa822901d223f45dc8bf523b30144254c71123b101464e484a919cd00a6014805123f90b263708935127217841648d92a40324e449b88751a1547f68fe8c4aa3ff2724673918b23fe44846ad51ff81da039c254cf4d095226628fecbcf16a63b628fdc2c107a947e63c8878f1331083638691ce80a300a4028820d196147963cf87a119562f8e43d8cac8617159c300420d97ce2dac76c405180522f8c1858c3319a201441068c18a243173c2e88998841b448410651e3818e04728ebc4a30fad45263d087d4a24303bc1c8891716fa2fe45de83210d0a0f047a08b0b16122c4c728880b1b522ae48b38db706aa0d5c65d83eb0452479c8f28421084a108c43c894523c64484751887f03d6330c66484730f3e23d418d831510ae20f43f9886584360ad2183c42522910146619805107260832028c68518660144106ceb71999014647e8b0b1ca204c45be8bf9177a3b4c6dc8b7d17f223f45858e511b6e245c5de81311da60b8c2118425161236a45898ab922ce476c3888ce7231627247a689b523c60e942108b111c2636c419083eb10ca2a7c237820d060e09ec2fe84ad00a13b4e47e8b0b1ca236dc8b38b1315722c246d489170452479c8f28425084625148ed48658b96325c46788fd161639446db916716262ae45848da90262245c5be8bf9177a0c841718421084a108c1e291db0e220e9409391e30706094c4e3430b97c600a418589171236332c5ff8b8323ae2194769430b861647ca8fbc5cb193138461ab878d1c2147d66d98ac4a3e72ffc5c18ed88dab0cd419b8af886170c2c36a51ef91ea049c8ce51ed98560e5460087030e1a30942f388f7024e192c331880918410c2e1858eb7072647ca8f4c8f70bce28a413686510e6a46928cec66309ee1932514c26d09fe4692185ceb706421a1436a91e923e623f45858b1116122c4c7288ae31c2636a455c8d8922ce36dc6dc835707d603a4077880b23da47bc171842508460f148ed87110e1a25148f189c919ce00444da89f914523d348c581f1233a1d7c2d98051061609ec129825723ee47d464751f79afe2ddc8fb51f591ee47d28fbced707b624e28faccb7196a31b43d38d76a3b7476c0f8912085c70c8447e8b0b1ca20d5c07780e91b6e459c6c48b1315722c246d48b111c2629044a4894b0e261c4417191e31392339c4da89f914523d34717918b03e205d43af83d70b66082c028830b04f50b8e17182e905da09ec1eb8175101e27cc4dc8050a3e72fdc5bd8ed8a3e30ba467f51e986421a140178233045208bc8f488fd16162c245898db11ca236a455c916723da47bc8f291e7128a1094211912123b607c407791e31caa3a8c43f87550d86378c4e28a09953e18042408a08a3c723f45858db123c547be59e8b871dae2eba8f3c8fd161236a44a587110e2625245858e5122ce29046d88229005e0c848f38a411b6208bc1148233005e0c84361918b1bc627146738a9f110222141748a0909020f3c1a88600a3db2d140558ed717d1479e8f091e70b9e17f48f5c481153d479e4cf899d13ea27340ba91e6a3d32dec5fb8ed71971479e17483d6a3cb23f45858e5122ce2c246d48db1128e252438987110846478e4e489cd19ce3d348c584a9133a47862e880e91ab512a62e784a90bf9477e47b91baa3bb128c3ec51db93f227ec4e4918b23b339543aa51d78dce3b528eac6792039474e2e78799150147463d782a91079473e2e5862aa303172c54051678642) (ReplayFast.packedGroup 6 0x2ee45bc8c851bcb09e43378c731bca275c4cd9231045e0d626f2c9fb19ce07c42d8c5b10eb909e61c9923501c609e41ac4bc391ee049c1c38de507060cd419b8617091e011a154c3c11dda0fc449488451dc21b2435790b5190a486449d8a2f182e49045fa8bb917ee2dec5bc8423084a10841908879137e331c9218c95178632e415487a10cde20f441d8cd305222d1c2a683d50fb205ac3098f0b0e9607940fb815e978708cc42983591336269467389db0b2a03d405f862e855332142f08bf716f632e491a87a11786041407d8617107a2bec26682a90101490e56f88f7024e1ce439a83870706237c19a883d05f2469290ccc17248217845fa8bb917ee2de4211842508421a1419083f10782290c5908b2f204646ec7708929128e486435786c9108a21e44df899b198e0b0442983d5197205ac0ba87a117863c2c35580bd107a168c57d821b055e0e0c091801ca4831c0c3868adf192948fe75b8530a47b3acc91dc6570ce2302a91cc7110952395436491470eb948de410829ea46700b40158063027d478e2a385c6a17b108c21283210e221c343a889c319ce39a44fa89e313360b041ea817523c642f25ddcb9f22de2e2a298cbbb164238f429888fd17e914c65dd8b21145e2c9455c8b1b1b5228fc5918ae71c7a24ec5358530a37b132c3ed4adf91ee46f2298c3f106420d5447e85310d9642b40cd8c170eb220461d292048a6323f464283f11b7208a45ce832106aa36dc6c486850a621abc36492328a632ee4211842506420fc42548095139a339c56f899b225221342988755128e16cc43d88108a632ee4381870d128a325447b91bd182e03944ce87990a6220aa5ddcee1216a1abc364922f177628bc535893b1c7a48ca91acc850bc21862919d22f064236246db89a513b60fc41aa80e313362e74211842511fa32145dc8cb90bc2339c38886190c3a128c2658c730b6248c4072804d2452136c2885231990a03d460b80c5017e19643158c94a45f0c841f88bf517b2202c2f08be911fa2c2c728835501c6187426591a3901e2f525ddc3211776468c016802b00c63624911ca331c9204fa8d1cbbb165e290c77086c907e224a485a8423084a1a1419091a3007a002401d8bb911fa2c2c5898e511c9236dc90f8141138a0f543a88a25128e207414f51a3965e0fc449488451dc21b2485a8423084a1a149128a2b13622c5447e92230e1a2c6443c89bf198e468c4298cb9245b1e8441e8b470fa9488e342922513622c545158b2f14860fc449488451dc21b2435790b5084610941e088fd190a2dec64a85e111ee48b44a38879137e331c8d182bb10a632e43d08bc311c620f419a8337013e0ad28d1cb2f128e21e452188450846109434283211336269467389f51d46468c3d3883d05220f540ba9223019e2962916c423084a0c841f887030e22339c4cd82c107aa05ac7855225965e290c77086c9216a108c212832107e236e46db921f0452266c4e283d519ce2894388829f137e251a5ddcee10d9242d49128bbb182e2e2c5a48d99884610946cc522586421c34916922516f2374c6c4522d808200f48388bb8a44b3b8436483f1125242d43429224a457132c30b52299b7236dc913c22919f148963868a430846109419092192376266c6db82c114560f543a981751e27175c063862a97773b8436490b5084610945dd8c9516c22e8c6ccc8fd161639446db899b19ce1c448dd4bbb9dc21abc21085e71b323c4c5dc8b9f10160e9432c88f7024e2ebc1c38335066e2eec30b4d9996f22d744058659074a23dc0938b6d070e36647c1c4c50c2d3c4e3428f131f05488e4e28aeb0f6a215290fc3211b6e0d544d280c113ea05d27c1c425084642d490c85e7165e290c1f88929108a3b8436484210d0a0c841e088f7024e487c4a391bb10f226fc4cd8db70582214c51589b107aa296458a81750f1223f405e8c8516f6331c65c8659237a0e9441e8f8321de086c1c14f139dc21b241f88929216a3c4a910c00d00221772789ca43084610941909219243e46ec4cd82c11e260f528ddcb2f156e27ec8dd8ce6a43f23dc21184250e061c448de8ce7190a266c90ecdd3229948665978ab713ea27bc4e189f90e2246ee72a81f10eb935be342832100520fc41e08eed237632cc5c08bc117fa30d43628ee116422c6c5928d09127628fc55c920707260e446678c1b238632642e58ac9158a484c540848101e235bc1e883cf041e26744f981750e1e07043ac4d6f9ade074c906c1c50eb135be56280f11592120490985cb0642483417383d502ea27cc4f789e1133a27e408d879103e218b46b7875ea41b10a45298a01012a07c438552078d8a3b845908e3d145e342419083f107823bb447e8db906aa2e74667822701de32f460d91c31932172c5648a8109461e243eb51bb80520f0477692072376483290bc32107e2220444282e9195a32ac1e787a7148629145178b271b722e7449482271faa32a2906ceb723c947b619083f1138627244fa91ed1dc224a436686cf1e9a36466db82c11b2228aa8f6c32116422c6c5178a3f24320f428f2cc2906420fc46578393101632a48728b0b161237c45208da912520f3c4a48845103a0a4443c91e5107a32b28ddc32107e21b147708b1b147e36a41e883cf1292252c1748a0d0d8a3b8458d8da912961c44389894907e2))) (q (q (ReplayFast.packedGroup 6 0x496e2ac8754a4b347f463d8c8524771ad49204d6f8b22122c674400b9ade002c61a8c892476490e1c983912486333a929c1c9018e05d2921d16f183549067908ee0a47735bc0058029191230d42f08e3924733adc667521791d6238a71ccf211dc21abc6e983f11912202c65e832106aa038c30e84cb2361002e6b78685078200a4776800b185231f491c923b1b232f945b48bab06420fc46c88b21163628bc51f8da906aa0f444a4894b1c7606540609217039a38e26c8c32107e23b84494856b1b222aac0cc81a307a20d545178a42a47331f491c923b87260e44657916f181d48e62128deb1ccb3adc6574aab8da226945554deb9e420fc44058be516d20c8477089291e3e290c38581a30f3b374c1aa470b8ad60c841f886d1154e2ab455589ef00da36dc160884f14560f540ba800d001e033c402879d14b1002e6b78685064200a41f883c11dda1c2c0058c2317922d347328deb12962cbc5968a2f1be2290477090b512520f441e786c9058227044ec8a1124863bce1ca8ef2a3e3007455e4ef3858247c407a8359040e3bca8f8c00d01820d64779c7c3046d37ae1c7870d184a3acc6f58c309d670e5491c8c009ccb2d345e4832107e24684732894b165e2cb45178df1148236e41aa8ee107a20f3c15e820701821b244e089c5134a284451289f5046e05d471b808f053d39968d08b8f17920c841f887130e223acc5908b1b145e28fc6d4835507a20f3c4a480c11cc93ace3868c250e221c4c8d08b8f169a2f241f88ee112521b245dd88fd1de630c25ddc32116162c247288a411b5236e41e78949058a47c2005c32107e20f04776925d00160e3c1c983911cce252c5978b2d166628bc49d8a4115720f441e78df10d0a0c841f883c11dda3b8485a89290d5e1b24160923d17763acc338923b22ba2d2492d523d8d0a2de45dc8bf5182e27044d289d913ea487c92c8c94a43f2fdc5bd85e115be493439c873508664142734c01d15f5399e386923d1ab3490460b400ba4ba1a1419083f1234248bc0e08b21163628bc51f8da91b1236e46db835507a20f3c73e8949129608a406082e90e2605d44f989f513b2288c07a829f104e2a04501800b24aa3bcc5ee41c1a3420c841f88ee112521b246c88d5912962cbc5968b3313d228bc5208ab91b120d541e880c122ba266c0e089c09ab33b843a8870d0e061abc19083f11cd2487c0568bdd15be415c6ac8bc501c604547338140a43f3b843a8870d0e261c0c1f889291b221b248d0832124a62694003803d00762e8c4fa8adf02ea2e2c1e8814113d2290a8d0c32107e246820e0d21f14f627640e0522f8d0a0c841f8922f16422c6c4f48a2f147e36a46c48db91b6e0d541e883cf1cfa25244a5822901820ba4389817513e627d44ec89e1144603d408e829f104e2a04501800b24aa02bc0568140a45f1a1419083f11dc224a435786c91b2248bc92f894b165e2cb459989e9145e290455c8d8906aa0f444cd89a50182487c53d89db038302440e481c101ea1d740a0804d0b69497e77083f10e061c343a8925f1cd339a45b08adf1691497e6f2925311fa2ee292eceb7249d496e7a689a5138227bc4ed92599e2603d40ba8359039208a4317862b090a26728d0d0b516422c6c5178a3f2341495e85a8ce521594956388871306420fc49298b21163628bc51f8da906aa0f441e7894901ca3992929c7110e260c841f88ee112521b246c8899b138a339c575925312922cbc5968a2f1482487c1e8525386420fc444082e9079e21545218a2f173936461908d90a4a345b407a524f97b22d743428c85072623f46f2c32107e22c2c5848df11ca229046d48ee1216a0f444a586c90e26487a385cd6f078200a47768de50e16490e75b8c30a32f2c9455c8758a0b31b248cb470b8d0a42f41c783951846300491c85e1171e2d3c5e48423084a108448f83c1017e2c8458d8b25127636a455c89470b161abc36486cb249a3094183c3071cae16540f8862f0c5227e42eb9058860f108c21289c3134e27fc53f81f10eba16d4286862f0c52032c18340bf9846300491c85e1171e2d3c5a68bc906420fc477090b512521abc3649243128e2cbc5998a2f12762ae49268c250e16275c4cd82c5017d1c2e4ef89fb19ce07c4385524d8cb22f0a921c845216a300491c8b8f169e2d345e58bc910f226fc6179243184a46ec4cd8853245a30aa8ddc9df2376339c49d924b8b2a492631786290196046a91cc7030e1a2b7c61250bd971e2d345e48423084a0c841f8923911fa2c2c5848b131be239445208da91c923b8485a89291b720d5436482c501ca42f44d28f4d138a251c4fa8a1d15d626fc0ba885507aa08b414f5239971e2d345e483f111fa2c2c5848b131be239446d48ab91dc242d44948db90d920b1491c4de59d6e379205fc35901ea02fc2eb862aa473266c91c8ce68e171d7438585870bae046c31752478636231a922c87b198148fe4a38ea310f2330447a87a7117e1fcc41e82f3063609b415a4de580520f047768d6f247e0e4c6428391182e49045fa8bb916f20e3c211842508420c841f8891f243228bc49d82a916362c946d48ab90b161abc36486cb1bc90aa61e08eed071e0e4c1c88c85243224ec5178c172482108c212832107e23b8485a86af0d92491455a8ab3148236a41548946a48b0e441c98c1717ea) (ReplayFast.packedGroup 6 0x251c43c894b0842310448f85831cae3a8c2ca887f03d6311462387a722660fac4948845107a0b3c20f81b7035a3c2c5cc874b0146079458782b497331e9c47a8bcf16a61ce4733826f0ff618dc5cc51338f4e2f3c5a98473062a0c6c7339133187a18bc08a8b0f056a20f46a490bb0a9e05ec04e80ff037944ce2f08739025a1a947858b0f0a9e061404e458b9296108c212892b124e1d5425483f30aca33fa1e9cc1d072e23f45858a411be21a145e68b9316a21c0c38987110e1a30f42c586c90d9644cc4a4920719ce38bc4cd83f312520b041e783d3065205d2903c885188a203c7298c38a2672f345c98b5108463a16673899b07e63994494458b983a0e5c47e8b0b1be23a122c2cc49038230ec2f08bcd1726310460e891f0782300c8998b25157216144a58421084a108c1d2858b1016203c357916f988630e4337922aa267300c0e08c3b0bc22f345c98b5116a6310489986af0d921b2c2c2894b128e1084212842310f20e949268c3d2376266c1f98929108a214c4278c43245a311a899cc49038230ec83ecc1d1d0b249c732c84514eb202c402880f1886311492e8c388b0b1c0c3868adf187907066208c1d038230fc73285cd0e0e1b145e68b9316a23a1453a8b2f165a2ccc6848df1153a2ae449586930d220fd40b8816f079216145404e858b9a1c1c362839711fa356c58580ed1be2143c1f9892a94eb1c1c4a58423084a2f345c98c0322660e9455a8df11d09070673281c1071e31043628bcd16a230741cb8c0322de481c5978b2d1666342449d8df1157224ac4938805101e0fcc1fa8c45187241f461e870d0b9629d2903cc03188239f44a58c3d0e06179c47b81270c96198c8f1c80f1871470e2b685c6a2df300c3628bcd1726247c1e08421084a108c7428b1b164a36a455c858b100a203c3868c45187230f483ec5e723dd3a162108c030d8a24ac49383eb108a11c423781fd179e2d4c4058805101e310c6228c390f3e0c6c83e4e67979e006c00f801d15b9070660e81c11ccb3adc6244a75959218ac3ac8569134a24164ff81c303e1070662086c5179a2e4c5a888fd16162c245898db11be236a455c892b124e12a41f583f307ea21140e08e7d1292252c61e88790e2624144428881188a311c3d3883b117a376c73a91e2920b339c04a899b15ea21344028886838321143628bcd17262d441e08421084a108c673899b10a221342b285691886311c3af85fd0f4207ac8908473040a0c6c18a82b5107a22244028c44801700a400581c1186a24146449243220e3b845908e3d11fa48e2482d1071dc22c9455c8b1b14ae2c846848ca717822e04659832107823bb490385cd07260e445408ccf1836470c348869302da05c40b7858589161d643aa81f10b0a27e453a879b19f9070600583c100523bb448f81c1071e39946148bc9171e309c35a870724c23b84210842508462c8458d8b251a1224ec6d48ab91cce308c7428c3111d645bc60089050cae1d64612813722453a166148c270e0e2e3c5e4838f072a162a733c707071e173479c858a9ccb070400583c100523bb41c983911cca3a1464d8caf181e45bc8e18c7d12961aec7334e8587823bb49308ca3181a49548e190a524bd399e59c8ee09ccb07041c98e6503820e3c7428e66a4ab45bc6064e6783820e3c1c983910052002c92a8e670846109421083c11dda247c88a8bb917ea3b8458d8b251b522ae42c54d878bbe23dc0938383070e0cd419b8d8717494956211842508420f04776891f1ade42947708b2116362c9452b8da915724954383894724d22f645cf858aa4d31c1c68484250642173454086910d261644412848b02da29d62fe87590eaa158453a5255974e2f84606858b2387470c88c50a58d8a42926b7c423084a0c846428ca3222a2ee45fa85cd0e0e3b845908b1b164a2a0452b8da915721a4434989470b222094245816d134e270c53b89ff0a7607c42ac875a8383002c190802907e20f0477681c118522f245a68b8f184e1ad438392611dc210942118b2116362c94517893b1c7a295c6d48ab91b720d544a388fd186223ac1d38d6f184645bc4828c010cae1d646128133224535be2e680e915021a441048d6e8383002c01481c124a9499e54092638f121f52344cb0b161229046d483d10d12252a92aceb7226b326c1e08caf101632a489a925513622c9c59f8845100a203c6558c6b24bb1e7c74b525587e232bc4058ca9193644d46dc8227100a203c6558c6b23db132c76d513598fa1aec7708b211c7a43920e0c00b078200a4776913524c22d945f08de511fa328c9308be1174e2d948d091ed0be64974606925512962cb46f881c0a4bb498492e8b1b1b5239f48e18c8aa4bb49842f981c0a26b3adc92e419ba2ba12a43ac89c9033644d292ec423084a108419083f1123e0f046e986b51dc22c8458d8b25145e38f452b8da9157236246dc8db706aa08a447e8bb917ea497492bd25701ca498a932c5df0c35498e38384a90eaa339c4cd89990ab21764348525d97ea2ee43838c17244b0e942c54f1f824e23dc1c34dd399463c845f08ba716ca374c78f9224a3db0c841f8925d24c22d945d38be118f61b147708b1b147e36a41e78949129638ec174871323d9498635a870724bf3b8459c894a9d9b1b147708b21163638f46d488fd1d9a252a92eceb724b1)) (q (ReplayFast.packedGroup 6 0x30641d28a0b15be325c35985629417306448b8c3316fe252c2108d871832245c5fd8b7f128e21e44a584210be61a142f08563192e23dc093924d174a0e1c371869d1986237c87b887b1991158e1c98bf9177a245c4a58423084a251c47e81c116162c245898e510ea62ae467a856303e227e44ee924b13911d460468c33141200a42f98b950ea232944078a0b1d4e325a3a8c75118660e4c7a08b0b1ca23d5c2f98b1315720704342856316121d4c48b894b128e46ac1c98e5117f62df45bf8bf9177a21e448b832111ea3b4c664887f10162e6465d879f0fe213643178133228a392a769c8f50bc21e9c4718337066a2e842a786a50dc643da5cac08d186628245ca87431d4f32948d583931e822c2c7288f5716262ae40e08b7d17f22ef448b894710f2252c7538cc910fe202c5cc8cbb13361e7c73a917518e93a9e48b894710f21e9c8ac4b95811a30cc48b8a09128e2e5439c8735235623dc5fd8b7f10f2202c65d879f0fe609b413791a499db13f46f44b95811a30cc7a08b0b1ca204c448b8a09128e00a419091ab0bc20e4c5fd8b7f10f223d45ca8cc91d4e202c65d879f21ea1fcc3f8826d04de169c77a8ced234a0cdc0f080e09d4f038c1ab8227046641cc65d4b9591ea17845bf87a7172a238c19b83351602153c8798e0b0d55361e6c387429b3307843554d878cb2361a359c393122e252c211842522e62c2c5898e3d1ca22ae467a8d990d661d642548ffe9ccb045409f4e4b822e26642ea8a9f090e18a26bac2690709282e7a08b1315724574584875316162a747288917129610944a383210ba62a7c3148a0b0f1e1f946ba4e0b8356034c085408b811623f267ac9171296108c212832107de0b8c0cd83549413002c035870d0e0600a404687519d4e30ca2d9c9dd02390f4e56f8bdc85c70c841e94029801600a44c58cb0811b262c005406591ee049c70591de8053002c01480651cca16cc1718917129633d48998ca30d8e1b0c046408b96262ae48ae40658e0e262c6524029801600a40328e6501160b8c36386c300d602360778391122e252c2118425128e0c847a081c116162c4c6d88e511572362c1ab915d046608a476989c5011a3a8c43f8de31411022e04582e287a70fbc855408b8d8e01ac48b894b084610941c981c122e62c2c5898e511572362c8ae83d280cb1abc48b83210e061c4c388870d00ca2f245a68b8f1862308c61285e70d4a1a9c0b590950ea230041ca8f4101de2c2c7288a4106aa0fb48c58b99011625223a8c70d184a2d3c5e587031fed022e1eb83d1057e0ba48c58ce680cb019417183910ea203bc04580ad17ea050c725917281171a14045406580ca0b8a7fbc5e711ee049c3258ff70ca1019638687030d5e45bc0328bc517ba179c47b81270c96198c8d1516f96f62fdc60b8c950bce23dc09386a50d4e192c32890951fef198c24b85a119a6140c09383a502be116c5d240658e1a1c4438186af0d0a0e4c0e09173161639446c5918b00ca10845cc8b3d17162e8c1d285e711ee049c35283870ca20cd419b8497009100a600580291fee39941719133922e252c2118425226601aa8a2c22906ad44ce1c880ef2266245c7a08ed316262ae42544ff79cca3fdc1714f5786420fbc7ab4ff787221a14077913301173fdc03580ef07221c44389891706423d047698b0b011639448f38356a26702cc05780ad0ebe050c4f48ab69fef108c388871300d63b4e077839106423d040e08b0b162636c47288e491b160d5c11491ff007a00ec09f4029801600a4732c98b18652c5e21083a5241500a600580290b670b8c58b8bf50b66457258bcb1700d52e9647a85e7024e0e1c1c18b0f066e09bc5d291e909fa376258bc9171296108c21283930382069c8b98b0b1626394455c8d8b07a70f4c8ed4029801600a4171c98b190d00a6005802905c602cc0578bf50ebe16ce7309172805300a42d980b3015e3fda408c5e723bd0b8e342806b00cb0e4c8b98b0b1ca2362c1e98393122e3b4c17140298b66019401445b39c7a45cc4088c1680cb1c340d38c1700ca32520d3c39311fa34a48b3406591ee179c07883ef08421c0c093864b0cc6334c1d288f70bce049c3288191070e0cd419b811102be07ac0d3816b0d5a125c4c58b0080532adc01481c11772305c1d2806483830e4c90e406580ca0e4c035c98b199901960358065122e366490240298e1a00a44c58c96805300a4018802d16f218141c98db51b1500a601483a5038100a601483d393162ef2014c42308421c443898703173227244cd89f903e21d7c2d980290383262c60c402991ee179c09383870c9619443318b1718ea2d6c76c400b878200a4776800b189a0f4c75b81c1187630741e08c4922662cb46f88e64a26731246208c3f0e0e1ad448f83c112961094211913316422c9471e8ab91d0a252c2108bcd172631049128c02a26731241e08e659cca2cfa83ec3f312520b041e74b99884a108c67345858eb21d540f8856522890f4e75b800b00520f047768c4d038230ec60e8c4907a62cbc5968e3d1be216143578b9918063a161cb88fc973331242f08c1d1016203c8b74585a0fa31221e9c00b189200a41e08eed189a070461d8bcd17262d446208c1d0b0a0e5c47e8b0b16122c4c71e8df10ea62ae41e9894b20461094211858b0d5e1b247428c4d1dda) (q (ReplayFast.packedGroup 6 0x47965b789f7196d45463cd899c93ef454437889f6a3bb1cbc39591a4a3b7128c0718600a3b303bc76851bb816e02ec1ed87829c0721cc70151a1981244d610083a508e142ae8558ca116ee3b5a855d0ab0f42217c01b80390fb108ae1159134a32f00d401c8b5f0dd6187a115c0b7017608ac3c351758dd645be2ef8618a2b3080432f8fbc93ef45444fb841720b944d605b80bb0f0944ce3758938a20f010401e862ca1eb01b453f50f38d321a440b8816d0d7233e285ec32107de483a855cd7f211f106458f4ff787d611c27e7c79f1ce933ae33386d70bc248aa2c2c65b19d5002e00589910b093ed636583f5125535d619a8d74897312e452f89c094eb24ec68491cf02662b12459c4a3159116167da808d189a310400585850e061c1c3868c3f187a179c7fb8c488b0b22cc6248917183a252c5978b2d166638f46f88ab9101e30e46248bcd16a2310460e8805188a3f3c4558895112629d47338c3b037e1b1447e892b124e0e5c1f983f50b093f3e60e8c49100a31144058c430f3e2d4c47e839711ea300c3f987f104da09bc27884f5008e3f3c73348b39892310445987030e0e1c3461f8c3d0bce3fda839c2c512513fde47b8bcf183a203c4028c39188a13dc5958f970ca204ac56e48b39892307440788b318713f3e19b8dc695ef108c2128917134e460c57b83f3110e213c49448b38842312448b8c41183a3f3c43c88ab1166251c53a8b2f165a2ccc61d8e3d1be22ae436288fd12561d641c783eb211d3f3e60e8c49100a311447a880b18861e7c2108917179a2e4c5a88b5318821fcc3f8826d04de13c427a8ba11cce0cdc0948387071e23f45858b09162638f46f88da91572408c2c586c51876132c8cf4fc5823618aa7dac08d0016262c6254e39892215bc268408d801600a471c808c9f133f3c3ad4f199f9e1d7a71cce3918693bd68cb8ee09c7338e44c88cce9c730e4c9208cb30726379464491070bc238e2779c9b913813b4e1ab8605044e4772766c5cd0bf93ace3cc899c811b00a40468cd09d4f137450749dd93ba33f426e92489bd7132c6e9c5df0caa185a6ccc5e10dc21862107c20f246d33966728ee09b230e4478c4d6f99ca0d525ddc5df0bc2446258bc4cb0c35283e2ea8628941b3a9430d4531805a00bc1ac43078b9618a213cc66119d5066e52b8ab28053002c4c88028832716842a940679b321a92014c9170052019c6188caf060e0e3c1c88193190a066c6518d6f24c1066e65786c51dc22c9455c8b1b1b5228fc5908a2f1a120fc448b83210336252c4a483d1079e38ec38982e923b1066e60b8bf517722de46578917064210942119205033612a41ac85ff242a2e620c9c067186200a41838391195e0fc46ac8279222a3b845908b1b164a28bc51f8da903250aa642b87d284f3019c6188029060e32bc1c88d590be60e3c1f88917064209e45978b2d145e24ec6f88a411dc242d435786c9055241f491e83d08553019c0148c31060e09e45968df1195e17cc154427980ce30c40148307195e0e446ac83f104f23b845908b1b164a28bc51f81939572245c4a58423084a251c5fa8bb917ee2dec190819b09521d641ac8b991392089c114822f0466287c4fc8cb903e206440c983d5053e21ec7e28cc084f3019c0148c31060e0e4460b838f0d5e487c64a8caf0d961b2448b8d591296108c21289470be62fd45dc8b7907e20c8490c91bb145e24ec4eb899b045e0d649188278860f32bc61883f1122e0c845068531190a3b343628ee1163628fc6d483d1079e2524183894a941b2fd45dc8b79195e30c41f8891706423b4c65191150e0e4984770842508462c8458d8b25145e295c6d48ab91ac60d546db822924ae066a05fc9991731019e014891700ce2eac5b48be518520e4c89a8685017e31f487291e5084a108c90440bf8be60e4c48b86851b2210946f5406780520fc448b832117760e4c1ca8bc9171e300405f8c230d8a3b845908b1b164a28bc51f8da91572019c3838c27162e25241e883cf060f0ba450640bf97760e541c98b8f179200a41f88eb3017e309c35a8ee116422c6c5928a2f147e36a450740bf8be60e4c5a68bc9072a0e3c1f8891706420c1c5978b2d145e37c45208ee1216a24a436480bf20fa0f441e789c113b2284477940bf8be6245c2108425084602fa183c3931d660e545c78bc9071e0fc41838ee116422c6c5928a2f147e283e55c8067922e252c2118425064212a43aa875903362e644e48359141e27e453c81f100ce01a40c985b507aa202490d4307922e252c21184250842251c2f085f318022e3c5a78bc90d5e1b24365924d184a02fc5908b2512762ae41834bbb9b3600a46e98bbb2476309a5ddcb8f169a2f2448b8685217a252c71d871311fa245c8d083f1161637c477089290d922eea6e9c0291bca245c6e9853124c2493c63d4de58d8a4902298c91724b247f42984dd38052245c75387071da6374c47e8b6517c23792769c5f3122e14c48d085f3122e14c49174ea78be6245c4a585312476374a6c3c7d919eb2d1c4204ba58bde0cdc4714b9591ee3e22505c79f1f6901ae35b806a9413331c3c68cb8805300a45978e3d011a30cc8b98ccc8ea338f48b940298052023465846b3866a1ebc4714563866a34ba035c16d0d2500a6005806b141200a42f9808d177a2fe45be8c330ea2) (ReplayFast.packedGroup 6 0x186465188d90bca1c5457d8629040a084c26c87f716792d164d88b1522e6480c536c04d146639241c88ed1027e07ac08a8473161e0c6c1254625859226c45938ee10d5e172430c86170946038c16489b1164e3b843578b15146639245188a6d07221094005874f0832189431080ca8b6716f472d40cb809a0e44768813f033e07cc06585b313f11896026839122e63b4409f8c9503d6189473c8786883323f463943c5932608ac2e285290f0e231c45e83c50b5207ec18a831b003a092a185c00b132608ac098805707220b241f88421122e0c846b1853106aa089c11480e301ca0c2c4ee84190ea22d1430c86af1dc2499c5904b4591ba1f5259ec7150c52010427084dd09be2fb405f4751932608ac74f86ed0ea1277664284eb901e319220cc5c9132608ac30c86ed0dd23a7c91c80808617264c11584250842245c2e28d810a522f645cf83c5108a215c74f8751061624a464186dd03fe1abc5908b1b18f61e145408a571b521c0c3cc8691128e164427543c59efa231c45e87d5062a16a43d088a886172e7c5ec89930456108448b884510ae3a7c3a8892919061b740ff8b1b18f61e146d485d90e0626644a3887f17310b260058051131e3ada028c32100160c2c1e283eb00a22ef45fc8b7d199a0e4c8b98b0b161239443a9835306aa08a40719025190e34a40748c190cea197c10083a519a631d464b815f0b9604548e7862d0e3a137405f405187d6245c19080510832459464282c913ba32e258fcd9114562c7c2e5880d192a196c6394b1f94b23c1c45e49dd97ee2dec4c48ed913ee328c66385cd0f1a29645158d91182e143e33a880d18e50b265fb8b7b163d069e26687d280a326241f5842506420e4c8b981c110162c2c5848e510ea636241a9835504520b240d380ef01d201445d78b6f17d22fac60884171b8219d432f820120ba155c2e18c6d191e1e0c7a6870313b90146164886907260c841f59173161639441aa80e9034e0d4c1148d891b6207044c48423084a245c20b89350d5e1b6c1d6905d167a2d145b3850f0e320142164c3eb07260c848b98b0b1ca20d4c1148d89161236a43a9880b1312245c1e08d6718fe2ebc5b78be917d6194c33582c9191e304464e8bc31c96251a6b3d2310dd61bbc36d83ad16be37025bfc09b013222a46b343c5884a108448b83210e9e38445de8bf916fa3334920839322e607045858b09162636c47288ae31b5239247ab9025190e03bc694880b06ae0f1465d822916fe3b4c917822723c948be422885724aa3322812c667204938462108917064248bc92f8e111909497e4c486670dd631cc49f886924b3203465c525590fe251c2c78830a45f202c210922f0eea1b6c1d6898908e60c6c82e8d8f16dd48ee18d905c978731fc64e8653148f1c54647430b8842245c190800b17860c2c5bd8bf7199a262470883eb1b821bbc2e1886f0efa1e1c38184630402230c60b8879148e3642708c989226a305c077839117ee2dec76c89f71946331c2e68d8f197208cc708430b88420c841e0839306160fac694923b17f630644c9805b84020e9423a82d5083e06ec0db878702d2171402d523b86420e4c1f58d29101649544c4822b16de304420b923b0402417492bc5c30f0d49564c4822b06420e4c1f58d2924621bbc91dcdc1006600d45a5923784020e940b4523190d23dba185c39308420c84185880b1a5249044c48d8f078f44d4608430b8726109421083210e9e0fbc1f6880b078e2ef45be8cbb248203bc8b98b0b16122c4c6d88e511b5239241ab822916fe1abc1854ed3a3062e642b391210c012dfe07791e11e76356c89092308617108492080ef06420d5c114822713262fec5bf89170ea23df4661830b128e1c0c3be87810b8a07ac7688c7486172df45fc8bbd064221ec4418cc923062e643d0912106163b4a8f2c8050faa1e7c661475193261d4474f43c790160f1a3a8c1ff246d0f1e4c4822b078e0fb41f7891724761c0c6c78b6d175e2dbc5f491e51db23bdc7458c9d127e173438c86af230614cc34b87511545363e4c48d8ea49f0c6c239523ba2e626241e38421122e2c2c54e89390d5e1b6c9258c9d10d248ea925c5cd0d2548ee5b3923a97872f0c5bd8bf7199a37e4642524381a2042a847c5c30ef92f0e210800b10162f0c6438bdb16be31fc434908f2477262449f905d24730c6c2398777118d2f0e210800b078248ec8cb8b7f132648e460c8201074a11d416a841f0dda04143c387811786274c0b185bd02461d3291cc80b19762fec0989238a32f26248cb822b1bf148ee210923b2266490660c923d932644d291dc131101644cc5fd8cbb2473015c8128d818b8a3602725c9170ba618ac3148e4b0b2a2e62899c989226548de23988bb0f0d48c64ef89fb023a07cc09e522f931224e2694c0ef1e8234a41aa522d840e0af414f5225841208da5e1c5df1785487e2e5921d8c563e7c47e521b81de04fa90ccaab0e32460a90ac91714862cbc1e7881d1291483e5858df11dc2245c1f889290ad639441c982e31482202c212842323061c64904870aa38308048e0520b884610941c98917038245cc0d392090d76143a7e2c5cb01d23f12903cb1b14ae1a428e0c3a523812bde26f8af6a40b18048ffcdbd150547f63c68a80a3d308043c051e78b96308a4e9c5e10dae1862390c9d30e41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c3a8871514b218a43cb8af7128d136e2b586d115562a9c16089ef24a60f5220cc19f03e627e44fd89c915421c7426f90a70da10b0e48b83f112523b841c883211ac60d547ab822701ca136a0abc3f10846109448b832122e62c2c6f88e511dc214c40ab82c3168a1aec33a880f17aa2e6c90442c38586106433584ea88331c2c161c6750cce30220abc91707e245cc5858df1125221141908e510a622c246d481c107261d3c69481570b8a199c45e8bd9173e21e4907894680b70b0c00583c10592247c06589930456108420c805b14d9106616182c90016396c20c42c380160f04164891f0196264c115842105862d9c02d8c1696cf0b0c00583c10592247c06589930842392c669880f16ce301a725c3931c95359e100816896cf0e94100847502d20b5459ec1b7083d0f1e16a83c58376107a161c00b0592264c11583f108461094190874f02620e4402b83c51a5203bc6c88bb917ea28ac51989b10ea639245938ee105861abc35d86cf18e6328c76881eb03e61e044fc87030e46272464a84df060d0f1600582c90196264c115813100ae0e441f88321078a32146c08c73078e2c8458d8a2f1276358c1aa82270452038c0728b3c8e331c647514b3d93a6328c5bd8b790ea232542ef86190dda3a7c6b347519b52245c2e9871514b22cf44a386290f12463a1e3c993045604c402b8c851b02245c3a888f7078d1d4648b83f11252211477086af0782247c4c9822b0262015c6428d8118e6108490189931efa0b64125841f00422c3c0d98e090f010f1600582c90e9e0f140ab43c78bbe0fc448f83c11dc224a435788450c32185c0db810b083e034416c864b0c9a3df43958ea4878b002c4c9822b0262015c1c88f2105870fc448b800b1dc224a435788450789032e16483f1122e0c8400582c3078e1d441c88d291b22032c65c89b10c4a264c58fcb270b8a24a44228b1e8ea310845b38423084a108448b9173168a19d43a84b45961637c477086bb06420fc4728853117162f1490440cb8be60fc42128421122e0c843a78131072234a40778d91145628cc4d889931b7a39245938ee112521b344228e110cfe31cc3108b4501963b4e3008e7989461f6a708cda913262fd45dc87b3122e141c2e2865b192a22f42e588790c0229644a38481096e1c7452e8b98878f0b0c16484210016384472d83c710162d9a1e3c993078d396e1f8891706420f041c88d291b222de45dc8bf5197228ac4d88625132636a459385c51dc224a487d86af0d9a1b3c42288530efa460c381923e9c2310840058e111cb62d9e4c98b669cb710840058e5b0ea3203c4c987509cb70e4c1648e4b9e42002c4c9822b0b8a0fc448b8ee112521abc42287870402015c1e24e11858617cc16483f10842245c190800b02620e4469480ef1b222fdc51989b100ae264c7248b271dc224a435786bb108a328c1e28c731da22d140f584730f0e1e0418a85bd0b861ca400f830b899e1f6a161c2c900160c2c161882694db305c4eec80b1821209e54786670c490b0e2108993058646845b3866b0cce1c2e4078c0685871ecc1f88425122e0c843a78391058632145ec8b9f16ba45cc0e0920f16162c244ee8df11ca229043a98da90cb63b844948f571ac6251c63c870b0452392a161c39113260fc448b874f0cce194c0ab8c73192a01344138a311362384c593892914da08bc42782c3198e201c13d87a11982094c47a8bc391121fca536c9b1164e3b8448b83f1125215ac4228a2b1b522fd45dc8b790f661084190880719823df453680eb15562f0c2e98a58904f0e441f883211eae358c1aa82270452038c0728e111dc22c6c6b38bf716f63a7c37688269c230c841f8835501c6358c1148227122e1d3c35784db12522c6c4138d679efa480a413cda9147e2fd45dc8bf716f62de44c98421122e215c74f8cc703fe11cc0de88bb02d61e0c1ea8703128e21fc4138b9914b217544cc44db9b6e2fd45dc8b79122e21142b58f7d155648a48c18cc10ba6136c51a415787220fc448b832122e607045858b091be239446d48ee1125214c47ab8d63108a15ac1138f7d101e245c5ea8b9b18de460c90c8ea2828f132c915861f11b223840ab8147070d0c2e005899308420c2c20c83c710162d9a20cc00b0592108454784190c4b46fc92c8c728833106431286af16423b82547ca8f190918961c88a2f1c7a2e7447e8cb8883317144c9822b07e2245c3be87870e0607fc0fd8419145626c46d48b27128e24a443c8845117910663818625072204c41f8891706422e741aa80e313a6187c30c84bd11ba17242ef85e50e9a382455f85ab0b462c3c87b8cb522f632da185c00b1326108418591a108321d444078b67a26a305a3a8d135180d189601a80390c3d10662e289930456360401980570ea20804463878706361bb437480808617002c4c9822b0262015c1858b5f1b023b72185c391061626c458a841911fa321220cc00b132608ac098805705920c2c4d88b271dc21abc48b83f1125221141e28b1514560e44190862514b210645b385df0c32038c3c4891707e226c45938929108a10845a287d4978715ac48b89c524322bac4a3881910a92d9e48b83f113622c9c4948ee113622c548b98c95072228cc72492331456245c1908a590f1221143578753132610843ea87d3098a2d1407180e513a6) (ReplayFast.packedGroup 6 0x5400c92531a5a2e0c0468387022a049c5b192bf041a2abc93c8b02858710dc16152bf8ba64afa961c385071210d409752c1a58235e45bd52c196b62dcc4048b6ea04321ec81052bf8e2a18aa95ec5bd11794aee0f59090a26734b4220895f070a25841809132a57304542108386a567245438a894aa547174c382862a811b2e0c2158b57122e2dac00b801500322b74959808ca45f005c91792a2a56f16ac05452418d8a2b225a5c017002a00641c7924116f61d1c56e92b7157a0e445a58b7316de4a1c4068b5aa56f0e3c79147479a5a1d1a95acb7310162dba959cd811a5a01d400c8017002a108421b842b08662e0c0c580a9129639f44a48707004e2abc47b81271c1a0e245bb826710f62b02937c267051549061c7924124dd4ac62e5862c9acf19d46b352af8d4a16ac41d52ad838a071c4a552ab81de4a42954c3a5254f049c7104e4f824e197c72752a585fe09c25b9cb731c622dea951c30104e14a86486892a96e7006400b801525362dcc55e529f93023d4a01bcd2d006a00dc94ec39b06d14906696838f0726490294dc3a31e4516263af85890b6933e62528cf8a5331cc44ae529783d63d2294ac90d15f944ce3989132a5271aec487892aa2db45b407952918b9a1aec2ff528f931e4072932c65924c94a3615883e8a51727045088236a45f22949175227845e489a26fc71d09be18a2944c13d03d61e026d9c0ef1b663cea943c3bd0cf224264c88908a50b35bc4945283912a0be43f9528190fe27225b9c039006e20145b9527f931624da7cfc8fd1f3e18b293eca8311aa36f44d886010f8a0d5a03ccb5f002a006400b8aaf0b9a03bc03a80790df248ec5448a9314b226c493dc7b906ad49e601c80350dc249de2f0861ca4eb1c1c48a894b0d261084939c16b07c549c63df8a9e9c8f262c7234d67806a00cc6b3526f9e462d3a936c47d0a7149ae6f9925ea4d30c54239502592f223bc81252678b9a499a906c8d912b92926387920c87f7269452483fa96e73b6c5b9526781de136a92fc96f11f9496652c8b08a4ab10141f052539a5a00d401b841506d549063a38b52a47f0ffc1f050af922e1094857523b8032005c00a86af0db62abc2e685fea47306940d08ac4a463198c325522f914e02a2911c3f116394866131843307054826158883c9a5b237c01c80372412006400b80151c622bec8fd83a31a59483e4058afaa41737c43dd8926a4131f5c5b745fb8bf60d5a901c3a323f7202c55e51e5911239d23ddcdb1153e1eec2fe51cb86ae46fe3e38604a34316d40f7875ea32f1ff4560518f8ba61a426fec4371bf9461e1bc815ea253224c3f94f23806600dc7914d2d8032005c00a8e3115f6237c01980371a5a2dbc4059128a2df079c0f083e4a2cb226444b91338e6602a2894cf23169d3b4644c8ed0a1f71e3c3c88cfca04f27b40a1502592be1d0439f843901513c8e18e828e9def488c1ab4edd922e2d5a1bbc3770ff53b4644b80a89d1b16943564e5b85de33fa725c4b3095633e270cca59163538460f587589b6b168c3554d81806a00cc0fb812302bd3576329916e90c7218c43080809a77041c1b34cf780fa01ec43b4b678932166c2824b4589c613946744b27883610740404b1f926e24d43ea81bb1a752bde2e691869543172c0778db30c012a3e247850494db0f8c16783e8904f0b94105829c8ea323441a9470b88820f82312c55b096915665f3801d00362bfa298c22d19ed143e3d3902689d70fdc429892889bb1e441918a9e89b70fc435d848d86aa36d42ff42c9876237da161c9831cb10706072832506a9055e30c861b03763862065d10b1ab902fe4c98391122e0c842e280bf019603bc0ab823306ae28ac51989b11b5236f458a894b0e061df435791730bfe33342e686db1945055e4c9822b197232ec5b79173161236a44a589490e0621e43be8ef723964172065ca8f0b8a264c1c8891702ae07040658993045632ec5b786eb127e3a343c341c187d636e411991971975055e51589b11b522c544a591730e063334375877c819744cc79140bf8b8a264c1158d810a56128c01c84c9017e333464380ef22e62c2c5848db11b5218144a586af0e061df205fc99310d2370449f923b118d016e164800b0196264c02d80bf02ae32e40e0850f14d907060ab8cb907e2245c1908391104e2e744d88b1f0c49055e3a7880b22e607045b68baf17d2483c9058826817f0f0448f89930842245c190815716f62fdc05f8c170cea197c3358201074a334c642847505aa0c5420f81bb036e057c08a8123023e0b0c58d8ee10d76328c20c85bd0e4a35ca20cc01d003e0112161cc85192a172c63989930ea62964315862d0f121c0c26c84e11ae6330445a900a817f2fd45bc83f1084a245c190874f072202fc0778d91145628cc4d88a3f1b7a39245938ee112521aec36686cf108a3844639804d1da204fc0f989f913f627bc4cd925323f502fe1c88bf517722de41f88423084a245c190874f190a199c3298c73192a01341618b21163628bc535893b147e36a46b18db706aa3d5c11480e301ca1d4465185e10dae187425180bf0a2239545cc9183225226642ac85d50f32123205fc4dd09be02fa161c04d07222fd45dc8b7907e2108c212891706423b84494856b058628ac5198a3f0ea636a472484191da2050407580e509b6)) (q (ReplayFast.packedGroup 6 0xe249528386a4e3008c086525385662102907c36906ca06dc907524d865a0d9491dc40708120202917c32f0f4a0da41b287d50fae06dc2be920f85ba0202901c70d12da251c314859509d148065438b32a3f71e943ec51f98afe06ec040505b8bb2416a8eec1a903194696449872b0b59465e54e89150d22492c4a58591039603040ca82ef1386273467389f5133a47e40b98327153d45d68ba86f11d6e354c2068936a2eb24e449a840f1aa545962e286670ef9457e13287f294970fc41fb842714963d3282fc979114e417a89ac91922bd44ce4c5910f863a231a880c6d71ab943e62e289930f0d43de0368aed10a936d62f08db51e1543be06d8e0895b72f1c00e801f00362b6a85dc8e111b24b0a5b3c52b16ce149a087c0d7021d419e1b480d71d15417605c80b50511360611a8d80941f11ec50740cb8132025c04d85c90bc218a4382914e802b00540654b27802a2c9a812c01523b9106600a84189c0700547014863802a218a567c015159d2c7e00a8b1e82af00540ab4d93802a364a7b7c01524013d4e00a924c945300545144f23802a4692784c01522011ede00a87b69de3005487c4ee5802a443a04fc015013d3b6600a90f6813b005404e4045802a0112050c0150141011e00a80469daf00548774049802a01225d0c015174133ce00a8cf29da300548334e9f802a3a7a75bc01520b9341e00a8d069d5f005485d4e8b802a3b926fcc0151e11370600a8ef09aa700547454d2d802a37e2685c0151dad2e0e00a8dc096f7005476c4b77802a342a5b9c0151aa5020600a808096df06ec0d783e496d715f42684b5f89a218725adc9150e2a251a5a7c66f02152b762b7855093ef005452a8df893971bac7b745f1859a0ad2298c1b108e5071e0da8202815306bc0c64037802a00da03cc70d0ea901de25984ab0a6101d62e2852480a3046431581c7027900e63159297027900de4c689f6806b0e8c21590de806708b41918356803310dc00bc3a30705005600b801500323abc57d8b7316de465c01a896700663adc5bd403391ea272c03a8b8300a200dc01a8b7316de34b401c80330032005c00a896d16d6171492985250a562b7427a86670cea2d7c56d85cb072a03bc03b889511121fbc0548b77086a1e34489838d24fa07741908b07157501de00b8015003201d45c1803512da2dac0288b7316de2a5418e91fa80eb00d44b388f11bfa01d401b88f1006a259c7f9843700ed01d601b88f11396188401a89671a5a006400b801516d601e457d8075074a0e8c7f984371c12257c1c6889904e101e603c803711e201444e58621006a259c5b98d2d0032005c00a888b1da224043d884490cda238c698873d0be101e6478803512ce3d4a028cb5b16e62dbc00c8017002a01444048afa80ef45944af4075806e00d44b680791705014600b801500322dcc5b78051101a2af2028c8eb006a259c6ff4037802a005c00c8b01006a2dcc5b78037170625a44b58b7b16d60e9c7918abd101a2bcc3398908806f005400b801916e62dbc01b8eaf15f6480c0288b6b086e23c44e58621006a259c696807700ea00541c39133083e11c489a81d7025d014621b88f1002a005c00c8b01006a259c696896f16f60e9c791838500a20e1a4e5c03512ce006400b8015004e2d3c5b59025160225bc4b58b7b17060e9c21b91751da2272a812c0150032005c0138b4f16d600d47578afb12da2e0c7f987411da24092757c03512ce3ada5a7ceaf25362d3a8bac8f71a5a10d409683869d5f006400a801716e62dbc907803512ce3aba672cce51ac53b763d3889f2411373644d895e9b0313ac1fb90689acf07740974d0d83ba06325b1c8ad0f0500d65b98b6f006a006400b8015074e0e8c8fd8afa96af08d41ad4b5389c22d2e2e987050c512abe28186508e8f04b41c640bf87f203ac1ad40358032005400b803511ea2b045b98b6f11d61ff457d408d8e3a3a8a01acd2d006a2e0c21b8387070a3c8c4c0805192be25840f2922e806b3c8c00c8017002a2af49608019002e005401a9287256a2bea01ac03525822dcc5b78019002e005456d80511576388408a920f0032005c00a874712122b7433686730cc22d7c5b58b630d8a08346868f3a80a300d49608b4b0032005c00a805116f61d1c4848add0cda19cc330832107e22d7c5b58b630d8a36ca028c03516e62dbc5a588fd161639445ce874716a500d69608b4b16e62dbc0198019002e0054580925315ba01e45c18dcd15f623f45858b091ca236a43a9808d15b600d45ab83211e462af4005823300a202fc1ab866701de2d7a01ac019002e00546e68afb169601e45c188fd161236a43a9808d16263924585842b1c422c1c20281dd006a07544c5847080f334b421b8ff3155e07941c340358032005400b8adb1ca236c45b98b6f24a62b749608b4b006a199c32d8b5f16c604bc2e580ef1c4218045ab8321122e49c41ab4035931a006400a801715b6494c56e92c1169634b401a8d6700f20e1c08a812f22ea2d7c077923b251101e64c68017002a00649298add16e62dbc215843316ae02a419089170b721df437586db00f1359e3818d67084210ac76e894a9acf34b401c8033002a0e1c1c2812f0c821cac29180a90eda0bcc23a408da58236045578d6701192abe69684371fe625e41c2895f06024ada046cb6b002e) (ReplayFast.packedGroup 6 0x1da24d7c8dd11ae198c0908aae92032c645ff47eb9ca237c41fc835b20d242e23b4cbeb0f9a2fdc05d80b9016a01c43fe880b17de2f2c3d58ee311821fac1468289075e093a31bc7cd17ee247c04b809b00e6240479f863717d626bc77188091e962f5c3b4874b0caa2dac7b249af8f9a2fdc4808637135d3e563fe8bee9ec3237c46b83a3070d18de3e68bf7017602e404c809b0f3e1e845f788a910062f5c31b88c09e7f1f345fb8f3f17ae200c4048fe69e7f3cdc48080bb0172026404d8f6117d61e7c31b8f3e9ec33cdc48f807100e61ecc43b8f4f8f9a2fdc05d80b9016a1ff446085290fd22fba79ec6911036251a79bc7a717de1e8478ecbeb1bcf1f343fe8bf692031f345fb891f12023b8c5f78de717ae3edc31bc0bb016a1e8c3e585250a5618dc8764ee380e201cc3d3879f10ed379e3e6880317ed2dfe87a85b495c329ec2da4acb8132025c04d86c50d762f9c393914e935b04e43ac4901817602e44608953118d1f3605d80b5013624044d68beb0f3e1e843d187cd17ae198428285250f962b2a47fc7030e0a4b0a3e6c9ad17d61e7c3d08acb0f9a2fbc48080bb017202d457088c511fe0a3c4038bca95c326b45f5879f0f42026404d8f1d11512b2e05d80b90132026c46088c712f622a24d6c7b3120201cc4d6866d17ae2b0c3ff8acb17dd26b63d98901017602d40398b6b15962fbc3ff8bd70cc226b2565c7b31202235c05c80b50f4e1eac56587eb0fd23e545e58ae111fe0a32565c0bb017201c40398acb1ec126b64d6849b0a4924064c8890096d7125426a4b5f91ba3cda566c1890d55240646b89009587125426843b7817202dc79e437192ce379c5fd8ac317ee0eac49a885912ce379c5fd8ac317ee0eac49a88dd11ae3e1c5668bff1202403c1b88bdb0cda2dac30e437196be2fbc1b88bdf1f0e0edc5f54b6b892a2daa5afc89115952b366f38bfb15862fdc7c38beb12ce0eac46b8073159a1ea43d5901d1596403c3f587e916be13545708f9517952b860388ae1049e41725afc8dd0cda2d7a566c967128202ec05c8099013622a4462465d8cba08aa561cde717f6259c7718ac30f3e1e845bf4ac39dc62ffc4b68be7256e379c5fd89670f12026404b809b17d624c449c89351d3a0fac20288451cce2f4c7bb89171e9e2b3456189b117be36e432f8395178d3d3e3c480bb017202d43e487fd1012128c4628bef17ae1fa403a4ac386422b0c5668a591362172c6dc8bdb072a19ac5e34ee39bce3d445fd4de792ce02ec05c807100e6247c6f38bff1dc61e9c3cf88771e9d3b8e5f78de717fe259c7718fd317ed40564018bd6a0172f7c39691ba9fa702e405b843708ea0e8c7ddc80517953b8e81a8de7923e259c3c480bb017202dc04c80970136242c4b4896b17ee2f9c1d5822b0f0619a432e86730e062f6c5ef8bd70b96379c7338ee317de13847c68fd31f753b8e3d3879f1dc53f4e1908fd29bcf235c6f34fcd817202d413383a905193e6e19191449ef3252c6dfc4211bbd36667bc8bd725922fbc6cc879f1f3536667bc8bd71f363de495b92c917de36fc08a8fcd11fa2c246d487531b322fec485901525a2251c43c900b17b6172c844500ba0164b362f18f82a017188404d8501201540566cc8bfb12164adc9648bef1b7e04547e688fd161236a45858df1017602e43578927108a4054965cf63128d40566cc8bfb256e242c9648bef1b7e04547e688fd16122c2c6f886af124e21141d687530e1a189c5f386d717b64b347d5c4a30fa536664348f79256e4b245f78dbf022a3f3447e8b091b522c2c7288db10c42026404b809b0fa61f5425182271f56399c80a8bdb098a14046cc80e30c2a0d6c1f5893c9b33026404b809b1b32453c1d689150e2a18644a388d91ecd405605b80b50b96180407180ef20293eae5eb8a1b1f553f3605b80b5259536fe7bc8bd725922fbc95b80b9016a3f3496b92cf17b6172c9648bef256e026404b809b16163f946d88df10e2a1c34968914f17ce1abc54686db0bfa1e7c5fd84a3121636fa96bcf7917ae4b2496b8beea5a7128c6dfcdbf124d4b3e95b80bb01724b6435783ad0dae1b845f38bfb0e1a242c9678b0b1fca37c443c92d3124d4b667bc8bd725922fbc95b92d1259e3f9496bc87925ad1fe646b87f8a5af20244078beb17964b563cf8e82a59f3de45eb92c917de4adc05c80b51f9b23f4407838f1f993fd647a88e29ef34b247fa8a8d25a22fac5f792b7017602d403985290a56136424784d5259e23f45848da90ea618a431788cb022a252c21088f51b2e0e341338f78a5a7211446052d1817602dc381870d0efe2f9a967c0b9016e02d404c809701360e3c7c58bc702ce05a4068810714aa09b4733828d07262f2a7fad2c917de4adc05d80b7016a400c294852b17b6136425185cb259a2a5c5428db11626180447e80e3071e3e2c7fa52cd8b964b245f792b7017602dc05a86290c5a1c0c386811517ce1dfc35785fd1b622c2c47e92cb871e059c7c58bc6a5931884963c7dd017602d404d8803151e2f5a962c99304554b0e352914ea583041c30c4a8f8a522a3c2954fe989463fa295bc96712da08ac5f35079817202dc83c486190c2130c41d85a909414ad6215929b035633c294dc39b06cd4a5e18e88be9b9b23b46e6528992562c846848e3d150217fc1a188fca4f3))) (q (q (ReplayFast.packedGroup 6 0x242c05c80b711fa0e3c23a8a950842404a69ac6af017602e45858df11e4a410a68fc21b07d12dae08c871f0c552d7e1d190768b2f165c90849958ea636a4714465d8bde347a227cbdf089e2fdc4c7865c92632cbc5968d091be24b4c2fe47699d0e4a42227cbc7089e2fac3b487fd1f162fba227cbc70be6113c1d0876993261da23e6c2310d4e238c1968fec8ed30f6c5ef837117f62e1c05d80b70156026404b8b43013608ac3c1900b0cb61c0c3918bff17ae453c4b4890b0d76173447e8d5b16162c240768db11be22a746d485fd2526249c9258691128e252c25682c70396164472d444f889e0f6c5ef837117f602ec05c80b70132025c04d83eb13261e0c80587030e462ffc8a7896912164a4c58d8da925951d9647b88e2889f2f1c1ed8bdf06e22fec2f982310132025c04d88450eca0fac3b4844f0f9a243c4858911229e2ffc5e987230bce34d447788e28f9b259c4228371163a2fea227cbc7071e0e541cb8bcf1796091c22788f706562ec4745476986e22fec05c80b520162ffc4b4890b1eca2c723b2c84507b62f7c1b88bfb0be602ec05b8099012e026c1d089930f06402c3918bff229e25a448586bb205d037606e8fed067229521d0cbc7071e0e541cb8bcf1796091c1d0437193120dc21d6c54f0d490dc61b88beb075a18de5fb80b9016a1ff4405876486e321a41b844af8926238a1d6c22b0ce62f5c7c3899486e324d436d83ac846308c43b48beb0f9a2fdc0398b6b1f4a01cc04d8f1d17de1e9c3d485530c6e2fec3b48931095e2f9c1b8870316be40da257cf1d17de1da45f5807304622dac3e68bf70c6e2fec05d80b9016a20245eb85250fd2262446243719e6e2f1c3b48f1d17de1e9c8078f5f1a7e2fac3e68bf711ba235c1b8919d095d0dc63e68bf70ed23c745f787a7201e3cdc5e38f5f06e223f4584875300e608c45b58bdb017602d45ef867b0b963e4269fcf1d17de34fc1188bdb0f9a2fdc1b881150242487c5ef4f5f9e3a2fbc82e8d3e9e9f049c0af4f379e3a2fbc039876904622dac3e680bb016a04c433e8f5f0d053c763b48f1c9e2f0da40688e8a9d530e5469480ef1d513b8e0f687589bcf126c2814dc389361412561c0f902bd2a364c58e9c8463370c5ef876917d61f345fb807304622b0c54680bb016a14a427b8f949b872a343e68bf70c6e2fec6cc8dc2951b01cc3b482311586128c3e68bf717d618dc5fd83710f12199c32a866f17ce2f7c5e38f3717e63ddc3fe8bef1f1623f45858b091c9a36a43e48845151a370e7a88bfe951b0dc405d80b90e1a244c96542318c6e2fec3b4893111ba18745f5861704621f345fb87a71f291da63cf87a10c6e2fec05d80b90132026c4348dc3118118de3e68bf7017602d404d86370d5e0f6c3108a8d17de379c5ed87690f4614147718b211a122b2425188031e2d3b8e3b4863700e61e845f9890d00de247c5468de70e021abc1b880bb0172249c4228993118d2a363ee879f1519379e3e68bf717de405431b83db0c42026c5f78de717d61e8c28289af817602d426585248c6f26bc3e68bf7123e2374039863717b6185c7db8beb15861ff45f78ee31e9d3ede3e68bf70f3e2abe8038bee8c6f2abc4d786370f9a2fdc46e88d71f6e1e7c3d187a517de2954068864b258d3ede4d785f30f9a2fdc0398fba955f26bc3e68bf711be237403986191f6e2f1c557838f072a0e5c5e78bcb06d2091c7ddcbeb16d63e92557cfb7178e18dc05b80bb135e1dfc5f388dd0c322f6c36287cd17ee0dc404c8097013601cc7dd8bdf0b9623f45858db10bfa3f4c7f487a1155e154c9614fe9935e128c3e68bf71f4a2faa7e9c4a3017602d43d1849b17d6148c2588bd69f771f345fb83711ba2235c31b89af11ba191c24d864b1f6e2f1c05b80bb0efe2f9c30c8bdb0d8a0dc404c8097013636c46f88fbb14aa0364353914f121e173455789270bfa1f045f54fbb86e23eea7dbc637016e02ec4d7877f17ce237430c8bdb0d8a1f345fb837111ae02d40b48161071e045408f8d3f17de23f45858df11f6e2f7c323849b14aa3eee3d287af20922faa7dbc7cd17ee0dc447e8b0b1b62172c7cf8fe9159126be31b88dd0132025c04d80730ed21e843d187a50aa62954352914f135e2f7c7dd8bc71fa62f6c07d8fb70c393f4e5e385d30f461e9452a80bd0f422fcc48687cd17ee1e7c5f7837101562d0c35d8fd320ba23f46ad8b0b1b6237c494a8ac92526249c2b49239068e213c8b6505d816e02d41c78fe7823e057a7e9c6bb0f9a2fdc1b887890132025c04d80e301f24a446ad8e6715124a2419f8a589f771da43e68bf7017202d47b280970132026c46e863700e61da43d087a30aa61a948a789af17be174c3e68bf70f3e2fbc3d28a5500e20adc5f9837111be23f45578b0b17b64a547db861d01a60404733832117a610ac1f44fb78f9a2fdc3cf8bef099640524d7c0970132026c46e863700e61da43d087a30aa61a948a78bf3121a1f345fb879f0f4a295403882b706e2237c46b89af178e3edc47e8aaf16162f6c6f886530caa2f9c28186b50ca224ac06880d907d618741f387cf17a60dac7708e669f6f1f345fb80b9016a3d961c78395072e2f3c5e58f3f848e0a3a557c5cd0d761f345fb879f17de0dc446f88fd1ab62c2c07180ef1be22f3c94983eb06d6091c7dd4769923e) (ReplayFast.packedGroup 6 0x399c1df8bc71e8218441ca8b0b161237c47288da9210e453c577810b1c16035466a8929145a0fac5e98f1d07c61c0c210843112962ffa66ac06f021603544858e7f17fd2bbe04b8099013608ac5f3896f077e2f1c1ed8e671e822c2c6f89087229e178431b8beb0c2223e4118861d0c32132c3408aef122226145e94aef84562f9c1df8bc70136026404b83db1cce25bc7a08b0b1be2032c4948a2d07d63d0c5e94aaf8e223a8a1dfc0cb077218dc5f583bf01962abc11d8a5501f602dc05a8fe6955f032c1dc8f7501950f6e1df80cb0c6e2fac123840b07b626be08383b506d10f6e31b8beb07b6037455743db84562f9c1df840b0c6e2fac065824712de23e411883db0996181c309868106d20dac1c783eb163a242c85c8fc087b718dc5f580cb048e08c43eb43bf819618dc5f5823100de008c26285e3077e18841ed86170c3a196466a810a877f18dc5f584c5019608c466a863717d613142f183bf0c3a185c01180dd17de01bc085866f202926a61f58f4517a50efe31b8beb098a03740658231077e1f5c80f866f178e4014308c22b17ce25bc3088e9b16411846357822b17ce25bc8218ee1125e403c5ff43bfa052037606e88ed046239dc06e83bf0fde02ec05c8aee877f23b41188da681bb03745ff83bf0b923f4c2ef89ae877f2ffc485822b17ce25ac0658099012e026c1df89a91cce36bc5e98a2d0c223f345908bf7178e3a6e71e8f409b5f0ccc1df49a98c6e2fac20584c51e5d0efe5ff80cb077e2f4c4d48e9a960b091c7ad4a2d87e224a24d4c0cb017202d4516890b04562f9c4b580cb0c6e2fac58e922307d62f3c1238671875e0d921dfc22b17fe037406589a91f162f7c1df8bf71b323f3434043bf8c6e2fac04d83ab077e18742628a550a022c121dfc63717d601bc1df86710c263cbc08543bf91ce01bc7738daf077e042a7c5c231219126a611890c917fe08ac06e8099012e026c5ef874b0fd626a48a785d3135d3a6e3088bf6921319c41df8908935f08ac5f38bdf0e1a2f5c485896b124e2c84592893b15723ea24d4c63717d6026c0398e9b1fd51fae1158be70132025c04d86af0d6a3c748a740dd819618dc5f5822b17ce08c40558099012e2d0c04d8f7f2006132c4d784f717ee19bc3eb8f2f09b213c45ef896f178e089c11d8e671f1629547a085e516162c246f88e510fd636a43a98d6317a60cec8768bff12161c348218b191cfa2c7431786c905de073c52540cb8c6e2fac1158be70462026404b809b00e62f2c8718bef1c622fdc4b7880f17ae26a44d784f71d3619bc26c84f117be2fcc5e38553121a3a145858b091be21d4c49380cb0d5e1ad48a786a50d5641d406e90ed91da238a871c63717d620144038bf71efe2f5a85cc8ef17fd3b9e47389068c6f3b9c31b50a3842a0932844c66f0c3141e6159883ca0bb097c1c25049804204427e9c22b17ce026404b809b0d8a1ad47e98bdaa06f0ffc1db50359116260478d4e7f92222f4c466809b0132025c73380e31c160d541f58e7ea01f2f4c1f5900e9dcf3b9c81a502d804240b2819c9791d3923fe5ef85cb09b208ac5f38099012e026c5ef85050c52126424b88fea05b084c74550138bd617a452a500f93020eda805c4371df53e064768da69e4f10147934f43817202dc1d18f429dcf3b9c31b4677873619da773c99120163b9c5eb8f81101a2f2a805cee717ae1ffc5f74fed8046042a773cfed17b63b9c4c88ff121c53b9e7f68bdb0cda3b9a7f6cfed1c6a2fea7f6cfed04562f9c3628991074e242c1158be712d602e405b847508ee10841f590079fba25227f6c0bb017221e44c888c49fd31b148214fe18e1a172c36286292146410a7edc56b0aca1d7a2d8c7110b613f4e2f0914e9f77084c1264fb7965e24ec8e74fb38bde17b452a4fa5817202d4147821305193e56147828d0426093a7c8c09700de3e4401082b303153e4604c807114aa062415a4f87892e140a7bbc2310c0e13148164f658e06366c4a3498591ee26127afc5d30e2a3caa78ec1891e1508ae4c9822a86e300840c5422b86e22f6c11586690cce3c745fb4f3791e237f2794c94b1e4b073c3154677885641e21b8c371258a19dc5fb86751e3b2f5c762c0b9016a40ca69fc6cf125534d636684ad0bf92b2e05b80b500de05a40b380d10221113e1c3914307050dc669a837117f638c45fb896917fe259c714837117f634d47188bf712d22ffc05c85f312ce08ac22786210cfe2a544458bf3121a02ec46388451fb621e42e58b87016e02ac04c80971686026c38187271596256c8a7847307d624b45908b1b1276295c89a862b24962f4c08a816b1fc134d669a8bff132634fc7628bf71f6223f2762cd35206934fe4c98d3517fe34fc3818e289cb7482c25b4e2991e23b1269fcb090ea62c2c6d88d3517fe264c22785cb178e02ec05b862b022a34fc3c186af1f6534fe6d88d3517fe2f1c227837117f62b2c7d94d3593260dc45fd80bb017202dc4858d350f061c0c69f894710f2231269fc44f017602dc4c98d350f061c0c11585cb165e342449d8e3d0c5618a426c8e310b962f1c31085f3017602d45fb867f11fa04d479886009a6b0dc45fd890b132602e405b86af07562fdc69a8b2f165a38f46f888fd1e5224aa69ac99307560dc45fd8d350be6264c115844f0c4219fc5fb837117f6)) (q (ReplayFast.packedGroup 6 0x2fbc5eb863717d608c474b43b3817602e44748fc8815739446d8809b0132025c1d58e6704562f9c5c380ab1686180430288d30d861b1c6f18356875718dc5f583ab048236ba1d5c3ab17de2f5c31b8beb14aa12fc58643ab87562fdc1d9840b17960e5c5e3838f016e02d408f8ac288170ecc1c7863717d602e405a8f3e87570ecc1c7863717d62fbc5eb822b17ce08c41d58ec917be261c5fd80cb1d36211454487d50ea6090432b863717d62fbc5eb8f7f17b60ecc1c78ec917be172c30880bb016a02643198629239e136408a85250a5212fc33c840b1cfe2c12319c63717d62fbc5eb8f7f17b60ecc1c78ec917be172c1158be70462239c4818967130e25f433b8bfb239e2ffc77686c5022a24c47bc43b38c6e2fac5f78bd704562f9c11886331efe261c1d98bdb17f63b245ef8e9b0b962a246d487530f9a18a46b284d911ce1fc4481887912fa24026b2c63717d62fbc5eb863307663b245ef898717f63a6c54487531efe2f6c3e691cf022a08c406588450faa09043088099160b09c46b247cd8c6e2fac5f78bd70c6608c44c38bfb019621143ea824107663b245ef83ab04562f9c32bc70d207e1f3231dc39b086e0e12319cbf717de2f5c31b8beb04562f9c3198bdf0cae2ffc4b68d99161a132c25f8bdb0c7619f420585cb14aa0ec447e82411b0a3aea32bcbf70c6e2fac1188b050c662f7c32b903317f63a6c6c283da8caf18dc5f58bef17ae132c115806f00e63d44380463b97ee2f6c5ef822b17ce02dc05a896d1b3223f433e8b09076203e43a9865702bd18ce31b8beb17de2f5c1188633097e102c3b2863717d608c431d463397de2f5c11880bb016a18ca31dd0130482365a319c52b0a4a18ec31984ef1f813a6e065884517de2f5c31b8beb04621f4c74d84cb17b53aee31b8beb04621f5c8ed83689d3718dc5f5822b17ce08c406586c5108a3eac5644daf8c6e36bc5f54e7f804209047454e778672238a5f7c8e917de26447a54daf8462365e47487d49b2b105493f4d698e0e1ad43aa4cd591d23b7c5fd4bf39b622b225f7cec517ed2f3e10987f6961b18dc5f58231160b23a43e947cd84562f9c04c809701361c0c382914f1f661f32577c8f1066611041c249a9a0d224aa4a8c62f1afa39f2497c32b11ee049c1cf8388921323dc09383a5089d042e010810a91d318dc5f5884510d223a2483c32b1d163c5c010927891d3032c5fd48b38046062a3f5c6630a550de610987d681bb25bc362926b2085032e7188bf704562f9c4b780cb17b60de436280dd17fe260481b8bd31222249c5908e3d1f620f6a06ec22b17ce38c45fb896f01962f6c06e8bdf0d8a02ec05a90431fc2366459084d90cf634244598524874324c458c40dd86f203745fb88e91af503761bc80dd01962f6c1158be70d8a18dc5f58231017602d44b787eb1642342471e83db120e038c30284a31d8a2f5c29587d70cc60d8c1d04907871e18dc5f580b7016a0da41238bcb072e3d3c5e347eb81ba032c5ed822b17ce1b141188099012e026c1de908717fe453c4778b0c87b708ac92f8be686f30de471883da8caf045410643db871e026c04c80971cce032c5ed822b17ce1b1405d80b7016a2fdc1ca8bc715960f6c5908d0912763b145eb866317be172c5628ac901c6128c0af8d950a490f6e1158be712de032c5ed86c51dc226a4497437986f20efe7188bf6877b25ac82143798136026404b8e6704562f9c4b7837917a60ede488922286f3032c5ed822b17ce25bc362902f04562f9c4b780dd01962f6c362807300de247c380863717d6026404b809b12162434487925f17fe2fcc8a78b0b1be224bc1f58431076e0f8c1f082b31f223ecc2a78dad12a21a9206ec0dd0136026404b837917ee0cac73383bd178e032c1158be712de247c038806f0782244420f9223017202dc05a806f071e0cdc2368111230d0ef61de832b179d0ef60658bdb04562f9c4b786c5072a03bc47e8d5b1616232c6b4437b92220fc49424379866e0de446d8d7a86f30dec1158be701962f6c362863717d608c404c80970136399c7d78379178e03bc3eb84a31d760dec5e58379178e032c5ed809b0132025c733831f07b636421bcc0cb123e01bc08880b9016e02d403883bd02be0de4199841f08d90dee46d80cb17b608ac5f386c500de02e405b80b50132025c04d86111cce04441df83bb1bfe0a3c1468967044e249c5908a2f0cae0dec5e34657863e03bc1ac83db87e203721bdc37b02bd0efe48880dd86662f4a065c63717d6026404b806f0136032c1df8bf70756184448480dd12162434487891117fe2fcc8a78bd311ca17846d683390676295408584c50c3903761158be70c6e2fac1df8bf71efe2f5c065809b0132025c3088e67075603745f783db20ae2f7c27089070c3a13145778bff20ea25ac38683bb1b2e3e9452a88eb0cae045431787eb152d2bbe31b8beb077e2fdc1d583db0196241c30e861911ca3dda483c5e30bca29541dd8fa487b70efc5fb80cb1212026c04c809701960efc5fb86111cce01bc08580231b2e0f6a32bc22b17ce2ffc4b5809b0132025c06583bf17ee184473389070cae2f7c83a8387084239f459687eb9be2249c51687eb17a5184631b8beb017202d458243db877e2fdc118806f067a042c2f29216877f08ac5f38099012e01bc04d896f07b6) (q (ReplayFast.packedGroup 6 0x4142722c5df21da32442f285e3004e23741098261184a202c4078c8f1c8a319a85cd0b911f943b62ef85e50bc6009c46e8803100a1ff46338c25191e438e11d8e44a1730e3c2ef85e50bc6009c47088d9217230f41c98c2504be430a85cc38f0bbe17942f1802711c2236485c90c388560e1285cc38f042637da855c5df12d234b464b4f15929238ec78a4da38d0a2ea46d150a5a14a30ac4028cb4a14b1ff483ec80b185941d665d906d901630ca037c06f23f141a6037920ea0af01bc926505180de45d281fc06f245d00de0378036802b01bc00a4b2780de2c9a812c06f2049380e0378e02a06f01bc855486380de218a567c06f159d2c7e0378b1e82af01bc0ab4d9380de364a7b7c06f1edd28a60378a289e1301bc78447b780de1eda778c06f1de13b960378ee49db301bc76c401d80de007200dc06f0035007e037801ea05301bc8894ed180de3b4274fc06f1d3d407e037906c9d6f01bc75b4d0780de341a757c06f1d5d3e8e0378fa2965701bc5954df980de37e26e0c06f1b81354e0378d529a5b01bc6964d0b80de342a5c1c06f17052dee0378b7a96ef01bc5bb4d4f80de353a5b9c06f16e5015e037805680b301bc02c4d4180de3502040c06f0101405616383fa81530f9c1f081df0151404e2e5925911f9403e44984f50df54036037809b0036007c00e80490df5401603786e30dbe02027e4c39f1f91400e16c824e9fff0ea48ca4feb85b60daa734c06f003e39a27f4c06f0e761cf48284afb80de2bec3a0873f00353f9e3818705209a258257dc06f0e821cfc00e911315f53f66037824714361f5c2be920e9faf235c46c8f769fa7366c9594fcd80de48ea7e4c06f002a34ea7e2c2dd05b60db27e0c6c5208d2af63d487ab15792d8e4558b629f6b25ac7f44fb380de007c8f84fb180de2c9c434907a978f01bc47a83890fee2f1c3f94faf83ce430a7d4c07f049d3e9603786e90dda02027c8cf8b19a2243c6534f8b921624546524f87908220ec17e82b4957701bc00e801b003e2aea7bfc06f10d241ec58f4f7780de132c91587d30fae2ed42bf82db01013dd62d084970aa13d6e012854b056d3d4e037854701021b740bd86a69ea304ac1c64f4f847643fa7a5c023025d3d16453896497cf07745f34f438f0222dc3bf4f3f89fe16f48d24f318d76410a797c7fd18893c8e27986469e3b0c641464ee790f6311a76fc31d21ad3b2610087849d8b28747a64ebb863611da74dc06f117e22f418d85c31d6e2e0c49f4b7f8d8a1c347b585cb12162cbc5968b331a1224ec6f88ab915922b143149043125601e425981a109ca214c5bf4e638b32470a727c90b1fb137960058c369bc701bc3b681ff1d5e230a6d7c2631df5366653a87589b2f09841454d8584de1fca6b3ca9f165a253a6b2c90d1fae411a694c2d907c133566d48a571296251c34882ef0b223c525ffc5710aa52fee382875497ef172c5f7ce19124d2fae03d870097cf03640c5441980de006c20c4bdfa14a31f435d8c9a97b715ec3804bd784c60e125e9c44717a5228639f88a112b92f4e451895e960301bc00e801f00362c025e5c5270a5215d426a4bc783c635025d8c055051d2e1e02a828c968b0c0404d4b43825a192a04dc06f01352c36423888b19252c1603787412226007400d8047008a0e32516c91d1609016e19e805a89b7173426d4861872a34a23fcc96b145900a619e80288feb1eb44304637866e18da37dc7f90fe91bde37b807d0df52c162e690f294970fe45254acb81de3f1202dc27300b51a2648b868880ef00bc03b4ac380822d1226dc32109b52b06488907c94ab00bc6f14a2d92224982014c941005127b6489917a84af00fc12b48618a7a21824d4c32124cd051e3378146930f02bc7ff490392de3792480c5e3222d23fe5b891cc91d324447da41a790d6069a432c5df1ea501ae48e806a8f9b120c8a0448b8916455a38cc919235d1c2e4888a2c8cef22548af4657922a1c62322c7ab21f918de47b8bb08c671ebc929462591ee393a308c3a3243117c623e862488170ccc385420f8582083a1edc7a320190efe17c8864876716847c343ab842a17c2118c4a30a4108ae293859b0a55032e037801d0036007c56040bb9d1202da05cc0d91acd02de037801b003e00745d040b59862099c66040ab80de398a04dc01d1e4502666438cd1041a325a039c24b0fb101c64f68a9280df0efc0378bdb11d2102a037c071179633541158be70d8a02ac5858df100de01ca04bc2271cf101ce04d8099012e0eac733822b17ce25bc7708bd3017202d41d18f43051e0fac11389a880df08ac5f386c50136026404b83ab1cce25bc0558b0b1be23b845e98b090ea636c4039806f0be6247c3808bef17ae02ec05c80b5071e0e547a2828d178e0fac1338acb1256198c46588ff1e6217f2055c0cb108a08ac5f386c512de17cc31b8bef17ae026c04c80970756399c5c380bb01722d0c1ed838f072a2f1c565866317be172c46388c1130221e45ff8b1912161c34597913d1a120d0c2ff407187662fec1158be7019621142058bdb0d8a25bc04d8099012e0eac733839304e62fbc5eb863717d608c405d80b7016a01c403787d50fa63ebc12584a3004204443088b0b1b6202ac74d85fd01de2f7c2e48bc70cc614a40b0864511c5184604d8099012e0eac8b98e668817) (ReplayFast.packedGroup 6 0x1e7c66d52898f561fec44988950039367e0968d9ea41f13fc21a8433241d4a1627e87faa5030e8c327526784ce0e8c92c52619b0604ac8bd5259978e2d7a929c2f5118549360d88202a47714b4250522f83ce16ac18192238036007c57c52198b56079c181801ca42f04ac2f58650a42310d4055832b073610cc20c8388a41f00748ee489f913e227420c520d9126225420c51f9942227028a2c891228947c6195839d20ed477627e84ff003601228edc26d0f56007445290daa39b0cac1ce864ea38709bc5148650a377225c5a251af8826080a8d2c1b902194676195839d17ad461e04084cd0c2d45ee3d587a900893a2e745810d00f609328bacdf1210d45b63f9826f017545a621b9144a2bf166c280515784820da28a2c98112c5450e45288a7083145066698166a05340a42f48650a22713cc32450ff888225927a9c7291ea543f618988c0a1db39b43ad50bb8b963e3285cc83f1076088c15a50ab91024a0284ec3a51c41423e21d895e9fab25b40144e45a0ca257c44b84189c77040c1b3464f84ce23d41c446498c92193a6f6c675065623dc4978127232a371c6f680aa8d2f1aec34b4da7882610440404d0d8b9a1ac46ad4bad97120efa586c91b1232315238dd0bb04be011a207cdf9081e24dc49a86f3164d006613388f5086e006477d812311be33bc6a78e828c1b08ec3eb46098dda3aba303c23906c9103e4378b2687b31fcc8b487f681531334013c2410fb100562078b0b1be2177c1ec8c99215634b464b80a918a623e42f285e3004e178464588e111ba181c10d8213002a097c612805b187a0e6c1b2910b07d6104487f8f09191d00562ef85e50bc6009c2f08c8b0152314c6968c9707b23264855840f161236a43038213123a23846f0894b0d1232343818c3d13260e6c1b28369002a1824306908e8c0f103c5848da90bbe0f6464c90ab1a5a325c2f08c8b0152314c48e88f90bca178c01388e111b2181c2108433086a37844a5801d191a1c0c2de89930d1230f41cd90bb0cd63b22344cb0b1be20fc419086891dc1181e5858df119320e1477d839b184a30f41f883211dc2016c344440f8bbe0f6464c90ab11fa177c47088dd071e103c8768e45178e3242207c5df071e17942f1802711c223641c2838704be30941c98397187a302c0838f0c87b3177c46c88dd21da39146d38c90855f0abc00e41a9914e257a054c0a90bbe42ac64c89670bca178c01388d90352427464b41a992ce41944b78c8d0862257c4b088970e660072054c5df0bc2322c5ee8ba316c2237485c8b0b161237c454e8da90152323c5d68c99122a06a41f5840f08420f644a48e3b129634b443c871b192e24a449588450ad61b0441e8c93109e220467f440fa1722c2c54e8b091b52177c0548c8f175a32640d483eb0bc2322c48a8df10bca178c01388e111ba181c20781ad192e3f541f446078bbe02a464785e10bca178c01388e111b2181c1f4818d03ba2c34109838c961b23745b9460791ba2c320d4c5df193217942f180270bc2238446c88dd0352181c1f08b0d842a0a9c784460799162454210894910f22c341f381df031906a62ef85e11916326448a85e50bc6009c47088d911ba01ec30384211292252c43c870317763e9458683e703be06a468690f5885a0072686c5bd13261e0a586c2b30436324c81090f48c0f177c2f08c8b122a17942f1802711c2236446e83e107c6423415682b3042a06bc0bc81a9192600745868c971a1a323430385ab21f92c364348b0c8c0f16f430350fd8e06169c4a387fb10f63242303c8dd0efe181c3eb4d0d91c2172435a9274975b177c0548c8f21722c2c54e85e50bc6009c2f08c8b11c223642e48d0d2282444c040843107c20f8c15682b302d606bc0bc8c9321fa007448c8c97112e25943818731175a1a4a8a0c43107d6177c0548c8f1a1a42e45858df10bca178c01385e11916238446e9141081e06b464b83e9121e3f5649482151fa945060138e9f0102445e11f87d49a1b177c2f285e3004e178447088d911ba01f403f8f0904260854220838d1a1a0fa2889c07b054e0f841f38445031943ce201840101012c3646e87d9099a182c49e840f081a020215fc53319fd02a62ef8b0d19321784645891521e642e45848da916162b8c6f88bdd17462d842f288e111ba34b464b90ff07d602a41f383e103be10840c691dd129238ec4a5819110f21c0c5dd871b2226324c3c68847208e220435f8687139220cc15f8f4ca227177c46e883d1e86199c4048c66a1ff245471b89291926211441e88890ffa3242586c5df161a325c4ba909da1fa37e42068ed0961b43cc85c8b0b1be2177c2f285e3004e1784645890f11c243fc44b8899161a00744948445213943fe64588e111b2237487f8c93107a216c6a688450aa2168c843920d12fe323287fce37108e0fac84383e707c232340ef844312fe4a6400e50f3a1722c2c5718df10bbe17942f180270bc2322c46c8291055a0acc64989190f1a43cc64c90ff192e211c843882d191a21e44bf895f12ba1114398801ca1ff177c8798c990bca178c01382a71da243f64ba9052a1e7177c2f285e3004e0acc649821b21722c246d48b0b15c6236446e90f310f221ec87ac7f3192143ce4a085df0bca178c01382b319261e342f08c8b12320a444168947108e2eec64b90519312))))) (q (q (q (ReplayFast.packedGroup 6 0x50061d88e3a9cd3006c73453ff88420e32904c88f24114d6e36c935aa7fb197c7644d299a52092a9fdc54d111a20ea9fcce0b07d149a62169268a7ef10ac1c153f18c2e18740838680a42f23dc90b93f0a7eb29b480249c784520c8c12a89c6a7e7152400f4beb80fe2faa9f8c8d727d21942528ca5107ce0bec15b53ef932a23fa9f6c84f19fd114e2de8452a7d70b641f253e98f461e9402253e78bda007c0c386aca49f493c04053e58eee11ca671c88b19c54f8e02480450c914f2e18d93ca859f0b3c42053e1a1e60f929efc8f71f954f761959314a7b71a7c802833314d94f6619688e2a76f4edc65653d787c20bc423753d5854602020d4c8ed03514f4e18e83a308d94f461318304a79f172c79553cd8b3a16ac46153cba1e60b7a957c5ed00ce4abc9c5801ea0130ce480453c983fe43e29e3c6ab07ba21029ddc33927754f16616887b185d4f0e2e589eca6d322644c09368a6fb0114023937ca783169c2d587fa84d709ac00e53bf932635ca9dec2a701014eee15983e8a7730cb41ff9314a76f1b1464153b5830e4ece39486a8a65b4cb400e53b18bc24de430c53af84de0e129d6d38f24f13ff62f0937925d63ff4052818aa7574e3464053a98c8a325a9c6d38d19854e9e776892aa74b440c71453a3824610624fbc8f513ee238a8cac32b11ee465448346719b4e19c280bc703202d036606c80449bb3179c6ec53a198c2315c3628c50844b0b3c1125305a60a333a8fbd1f719114abe2a692aea73f01140238016a73b315c3868c52a7370cac3385399839605d214fc3d507a20b9c14f537f92224dfa9cbc88b12c54e566c48b50a16306b4858539392de2c029c8cc8118f23cac6324531836e14c25d0d15d17c9191664686c518f102de05b864517414e3e0688044a71b1b14655538b90760bf44205389992e321c6258e17183106160c2809ca5b70cdc96d496591da25929c3c24306c94e163858c40a70707ec87c5381a636002a9bfc3f107a94df61c783829daf19340688ed6a6f71ebc157883ca6ef05ec0c2937701014de6352936f0d554dde8e8809ca6eb222c94fc8f1253d4dce64b8cc31e5631d29b8c387070a01141348418a6df07840c54fc79b523f1a9b6c26f07194dae47b864ca6d30c54461536791e6191a9b2c3331fe94d8e1558840a69b0cb49a6536198be3b84624535f91e23f2a9aec00b18c54d6e36e8080a6b3321c2e58c96a6af236c19783311dad4d566428c5f198e32546608c490b962b243c9832123fd4d4e0dc81bb06d511561ce8f6c88a7114c22a8784a6430cac9905351873e3db299fc32b267d4d3e6d38366a4a70c0c92949bd863626f29a6cfcd06d5077e0ef809d0bde1a9a566c5ef15994d2e2b78491099d4d268e48080a68f369c1b5534598be312419083d0a68748cc5a44d8b9b162d529a0c65326793b9e7738c44a67f0e6c5c8533d91ee192c4b9933b883204ac27c8048a6731e3462e5337891e140299accc910f6330a999c32b1d254cc62f685ef01414cbe997891712263172997cc631236332a0c5c0d303154cb61568224a6534c24994532b9dda245c6305329a6323342993c99311854c960149124a6470cd49908109047a02020c5c1ab03154c6e9878ccf2636334275cc3211d713e4e3d283351f254c866d3931f87360d9298ecc530b96314298dc96f19654bfe97f8c7ea633242c4898cc8a61f4c5c9878ccca62f25a44b68cb0a62b0ec469d531393261df2922d245198d4c4665b887b19694c3e4b58caea61b334464b870d19614c069808c8ea61732ac3868c90a07740ec65b879319694c1e9838c98a613242c4868ccaa60f32cc9208c88a60b32543868caea607097c11253018e1a32a297fc6c519514bf62ba84cea5f723cc32652f98102151c76c52f783c607741f452f580fa01fc20f4ec993263b221d6c5ed0759488e00e9222a4af264c92b52f38aea15ec3c352f186224bbe2198474a5db2ddc20b86e70db62c1c215818708de11cc1d28202a5d717846da8ffd0d551e7630e80e30f394ba637085e11ede24d442f8e03035a06dc6da86ab1ffa1872973cac90bfa17346454e3b8102369c71d4d978472365a972c57b1b4d3aae2e28eaaa5c7199c58252e1865229624b2c89b12c94b7e46f8368a5bb08ec6a852c784860db2214c09514a610a28edc10724c945de3cf87f2a28705b48bb502989ee1bea7a2c7411e89103e4ba840e9e8b1cfc04d4dfd8f3e02ea4fbc337066a27da582c79f1eed255e0f0833307d23ebc16782b692ab25543a3c7410e7e37f44ab89530e8e2c1446f80b68e8f1d0439f8f4504de1d1c46f8335256e1fea3a3c26f071a1d1c32086449e8b0cdc00d826f1ea125567a28955112235c27a2c021242e3d14223844923b93d1690b833712ca1fbc7a8495592aa25947a29143161e4adc328902911c2011c1c64955888e11244aa91db23ba403405087a9258e0df43fd52db866a027272cc1270cbe192472c8d710892350296cc9811c514b5e4f78172a5a3049c1d283829a47226469152cf8caa3c8a965c4f119dd4b161d492c4a5930c4414252c7803e13e481451d7a3ae1802962c4492587048c1c152b789fa01228a1c12d22851d1e3a3838d1ea2450c8bd928500891d1e224874682c30ea46698160a03f13fc80f843d087e4032917d219245d4a665a287f699b7) (ReplayFast.packedGroup 6 0x3ff20efc1e703bd4cb619c932c9bc324546f04ded873e37b20b0c16102c51a5e48786969ad325ac6b44bfb8d622fea74dc9931d350dee190837aa31b1edc8c652c98cd64b22556c5df155941063999040850b0c5c14253af91ea4eba4e3c797138d485e46e9216937b21c44de537f86424dfa75cc9111d71161647985849f331eac7cc52cf8bbe4b3a8e0c65f238139663968e58a01723c48054d9f91ee367a7a7c7a51e9d3ffe47b8ffe9ea323dc7a84d7791e635da7cdc3931f354ad619592b4a06f263481b4a2984de28a2778c7af1de1517e4c5945ea8632604a4f423f8f4a08fa999c55b28614cae1cd933299b723d466d5157865e455a7adc0a71eb549b62ad926ca0bf23b482f41a78f3e069a917c9412655256e4ad922ea1df18fc8774add89222b72037c2dd00dd53c619086c5122238647704bb187722ec2387c5cb1e721d543af870f03e153be42f9148a9db1c3483f53fb90ae4feaa75c0c1053d53663e994d90fa952ce3d094b2a9d3231c86a85c6a9cf0d54a72d463145552cea598869163d538e14d8f5c9ee3175c7b8503f848240fa118c4d9046153862bd87d2a2e33b847438f3a99eb45c467a54df89c6390a67ac7a110ae1f4c3ea934b19e9537643687d2a2e31e8442b87d30faa4d2c122823b1f0d074627085cb145e24ec5408359279e18b43ca879701d207448b854db84823542a6cd34b29af4e2c1d58840a9ab13642d78520a9a728ac7df54d185b20202a67c8791631043617b88a881a7034c0d5810c9a4b0c7c4698d2506cd53362bf8577118d52f662d94bd1985532e20981b9290153264038c2a9edf3dbca598b26a98f47fc2fe4fc585b63f14a61d4c306c953161068c24a987035408654c1963624b2a51d4a3183139fe1978e7e957f006c55f54bf87222a82a5eccc5195625ac00554bb950a2a0aa5cc213008d479e8f38c24a6e30cac9089370a96f3b9c62654b598e221ec63b548ba62232f2a3ecc8310f632226c9c2d305b211ca57fc96712c6527ca3e948b003a006c00f8aff12de39a2370c5e10dc2364aa59c8730dca24d2a58cc9712de3232a57cc6112de315aa56ccab12de330aa4ec5c30db235ca16fc24505bd460621c949c97ef1b145fb4875a302325211fc875047e1f62a55c5a50aa511561238454a95306b4040504193064102a53c17b0d512e262a68b88a91b23c4a468960a69f0ebc9a74d158a8e3452a45c4392915529647792cea947321c64b8f3b18955286478949912bd37e64ba8df8a93f226421c8962a93b1124734465d8bde19729fdc7a127f5526e23a84710636107aa0bc911282d3f261958fc8a93323c422484471a5639a2a31c91b28c5525e21c8d22a92b226494f549387262e72a48c43128fd2afe00e801f157d4fd634f93f4a91f4edc66450ff91e243faa46c89929171124580548983fe1e0aa43c43928fd52161dc847497a723c45e9548393021c9c71452af8f5a153c957540780f6501aa40c8db06cd51fe478895ea8fb10ec39e8962971b17b45c6547b82420112a3cd37924ed26ee4dd8a60a8ef30dc1ca8c04a27f245c89f54758cde185a9abc8d30bfd42262f09088a59304144e9471b8bce1c6a556c66323b62ab425e9356955b476c96092e52629097612e92c88da701b455686d28e3717b42f7871a836306c40d98366a8e7094c08a93f787464fdaa38c0c501e951be6f893a6a8db0ffc747546b931624fc23b81fd1aa54b0633792c0a8d302041219320a5c344b49708cfca8cf0ce41f354658b3a16028e3c1e7238d0bee17d83e2a8c70c8452c4de3862a223c6f14fa3885611ca6fcc6e11bf2456c49a8d531f4606b49759276a5e30e8c97854619c1649daa2fc871082e24fa2acc01f0ab15176879842d08e5516e010810c850b0ebc1218284a0ff244c83f539f91ee0e8c31bd05d0c6e4e7aa2ccc5706423102a2bc0b3015e1d7aa2ac42117060e8c723505d866a4172953c8f7254d50de879943686930d243005439a89e50e2a29c31d075e264c6d3846ea8a31b244289042894f18142fe80f1094d513e42983f3213d19c603f8243065a19c2a26c4eb1e99512e3d793fb26f70074447937aa893264c6ea54478772080423b54458f5a153c5c45443932607ec6ea54418a8e50fe0dc8080a5db2ddc18d92ec9dcb1ebc19c8ee48cbb0cec32e499780da266c53f8ce70b6a265aa1ec8f725513ece00d8fb2a87717042c0543991d2460aa1bc3e307c20604a1951a194f2468209ec115027950d61cd832b11ee13cc27792110c6e4dc25c6c7ad171950ce15580809a7f0fe469f50a3859a428a91cc6cf247224aa989c65b0b8a4c4aa18c58f24d9464e8c9848309ce14e4311ca7114c9164e2c98623090a139aa17c993285b0804755542b8b8a196c3be5429904e20d2a13c6d722c9500e199842b280550969088386a847316c43d8c5ca843040493b541f84922ddc49e541d95ce2cc266cc66f19b1506e08f804499b3178466c54078bc20424a03541983e6050aa0bc3f106420f3aa0ac393072e300aa09c71f129d504620082d107c1503e8798e8f86663a3aa06d0051e1534ae39d8d2aa81731d42708c96a813225c46150f5887e43d259dcb3b1291501e802861ca80b17b435386a50302150c040465d8312197453683e30d5a40149ad81bb0ae21c02a01c29107c14fae5a393eb0495)) (q (ReplayFast.packedGroup 6 0x2244806898103514e169c28c56914b23b43d488a49f3b07dc7ce552b998e32e44238cccaa5320244058c20a6db09948bb516184ca1bea695c44726d925f639d873d003d25ee00d801f0085239607d861a835310e40d443bba2c225f44728d2b12f60eec20c952311ca10dc1d3844ea2c325f439e843b22c1549e280951284f3239c13c5525aa22125ca894e8b9d162e42a91c8912019229645284fb0fe1548613786faa83b507441a551f8146027419d90369dfb3bf400e4fdd92163f744a344d78af6135aa8ec2cb056d546e2d385ab0fe140de81b83e885e70bdc17987f2aa330aac42e883caa2f544c0558d410fe54fce02380490fed4a6605380a50bda4fcc35240b7a53202daa8acc7f191e32f49808306aa271fdc5a287f0aa2316942d087f0aa1f43cc23854b5a96a31baa86c79310593a8619d8ea0a9933b3ca648c6caa17428474f54c9a99232d2803c90b200d542616d824eaa0f00948cf520990ae1e84904430d861a5172a82c7a10556218c420550381721a9aa80d4dd0fa615cc0404b3b92162cea32eccf5030e19749dd809c99eb028c0528cf4a9ff09241b554fd88622582a7dc0ef06b1507e18a8433283d51f6a3e8c8096eb2dd45db8bf119fd35e65b68baf17d233fa1ddc3bb1af153e61898263051939de3d28e7685f70bec1f34def87d637baa7bc847188d53d60968418a91f24ac84f948f108e4bfaa50ce9f0fa52ffe3568bff0d4d2f5e199843d17ad52763ae8e6b20fd52663738b771c0609143ea4e0f824e383aa0fc47508de06cc1014d6f9ade24aa8ffd1ff1e714f9e2c98e42a663153499886aa9f6f3edc83f53558be21f22433c5cb10cd41ee435907aa51701ec1248b7295f32b3457c5057865a3f3482b83670492040c04043fd8136106419983fca06f29b415b49bb80a626ec25b4fa7888a25827acc1ef0eb1387e7d38ba499eb153c9f34acb9296251c21088791dc92916488891719a1285e3f1862893f31b146d88df125a64902451c981114634ac7f491811489228e4c089f8855321a43ea8fb1283d09663d082a883a336c46f88a9f1eb23492063c0c71c6232146608c5f03a21ca43928e6904b21e2c3c98cb9198e09d64c9831510ae223c45f42598e4e333c48b8321192a330443a8ae516422dec3938ccf0e521c947348703199a0fc42e5913f152e4f3c6398321122e29645158b2d15a20b845dc8bf516f2264c18a85c5152a231c43c888f108a253c663892d105a109436686cf052a0a6c4e289c12306285c4f084e515961f9c1ac827504b107467188c5f1982325464280c719ea1e2c3c98cc71146333c5bd8793198e1e2c65c8caf17722de4666930f10ae0742451ccb91fd2228c4c0831510ae22fa67ace31195e317c6428c950b96031c67a8ccf16f632bc666930f29e133d65bd8fe9192a172c66694f112ce2264a504b03931e2bfe2e28e1e9523231454888be95e73a1c493497b91ca25ea28fc01b003e147a4bdc44712f6291644c895e8e1f006c00f801d15e5147e00e8b02857b17542718f8c818f38c4660870f018e1e2c65c8793198e1e24642833d1326215c28f8a331b7a0af464a8c171f56385a28fccc71972215c4c98c5f0d0a40dc66683f10642321419e82bd182e03bc6c8835506b230c41c78227063a1f6c14788c70a3e0162063c70f1c62526465c8d8f1c62031c6664943862e09145d840c79c62321462f8321192a172c4888a5914562a241f8949919721c3c19e8993018e215c4a1809781de385c04b83589287305c15ed42d19e9031e38789931c62321462f8321192a172c4888a9f152e2a045978ae511aa291452c8a2b16362a24a4c8cb919822ee45fa8b79198e2bfc667887b29ea4d5415e8c17040250b43c18c73293a16f427093cf09be18b44a1871f1d72505c0b580c705360a6435489cd0aa611e44ce42bd87e2244419080ef1e7636441ac89230d9a1b3c41682bd05364a2a9aac70f132638c46428c95067a1abc36e935b1e763a7c18d8c1721aa22fc10088a926aa0c0c251847305b21f6aa7ac3f1122224a469f9021011a213c426918295ff1c3c4c98e3115fd52663878e3118be2deca4c54f395ce289aa4cc3211982333448883f1190a32542e58a5914562a244c987ff18e650b460b80ef1c2e1f141ac54398cea07e43c052b589920202868c6750b8a434257fc8f113f352644b0470f9c62321462f8cc1192a4ad45bd878b19721e4c66393fb10ae32bc5dc8b79199a074498d888b15fd074636283f10f2e1e543c588c90642172c495917116422c946848ab92482527c90984a319fa1f6c4fc8a5b044e1c3c2b081d1096d4ad67188c8518be4ad45bd94389d2b170474a549f81e21b1c2ff543992ce38a498d52e981e217fa95accaf192a172ca788b7b1999162e4b5858aa32f17348cb49bf910226fa4aac8f312a93f563a78fd492af079c4ab46978b9a1a5a7ccc8f51f31228647788a09ea30cdc7a8440988124ad23dbd2e90f6d3be64c48dc51d6e3a726c7c98d1b1e3be45c1458ba2ba162a8cbc02d232d265e8ae899699ab245466a53d792d650e28c8c919232126fe4b589be96ff25ac5bf4fe192d63f8202dc94100b528d62728a34a6e30e6c9b85341885a4f5a528c32d14a14cf62ef933ca387177c9a04de391ee470a4abc0a312ad1dbe3b78de2a79701fc9e54ffd8c2a) (ReplayFast.packedGroup 6 0x2ec4294821309da011a760c055222201541dc814521ba07dc12e8ec10e8a5584ab1425d8472097400e556380aa0ee40a2816501f2011c49755618c22007a3a2c74501aa1d2aaafc243062e2ec2aabc57f0df1554e1dc810308cf07f48674285850a02020a4c5cd0b96322a0a2c12302920ee402a81452aa6550c20c84ed023e119a0a2c1490772015407c8103028a557c9c795570a4e13b4a7c8418aabf00942335557a71e12ec6d38081062e555aaaec26506220a32aadc4f52ab316dc29255518a4a05362be88c0829305341dc8055063a2ec4aab8da70472052408f8045097601542e095510a49555e146837d08d9555605380a306220a34055846caaa70ee402a90cf0a52149c0fe8575258f369c9638080aaa30e041dc8055063a0a341958dc7023e098c20c84ed08cf011411c825f05150e061dc80551b42119c02a83b90702057a233c3b911b60da413e9481269e01540fb846704c6026c2db954f0a4a16a42bc554f8afa231aaa6c79f0fa5167e2cf85ab0f09552e2e68ca680ef01dc300554998be0dec62450c98f3e4322a42c4210402521225cd53d0971551e14e8832876b1e7c1da8fd911b6544a4acc9591909551616b82dd08e554d612487d4aa6723b4563552382ea0a7aa41c24516e50356a4180d4a9fb213442789c0a92b23c4a7e542191ae1f52a03c1f729094ec618e8bb0a72f0a6c1e75393a96232529bcc899290d4dc621890e0a6bf125c28052c5950a18b25ffc18717fd4ac643688c0a463225c87f51518f3e1fc287ec4a30c093fae6618ee118893fa609292309bcf379c75287d29f5705d410383d49ccf26049cb40d581aa4b6270fc9c10f3245426fcccfd133a3d344f9829507da353e0ba83d49a57046c3164cd999561ff46544b4f8f562e42580c2cd056d2b6e12383b506c925f6195897c959b23b466d826715764b146a74abb84ce45da4bec1232a6925ee020803d25622e8a4accc73096232e239ecc4f1012316239dc7a11f55147e5b9824501010ff648d878d1f190356718873d0e76525400e897d0036156406a851f1fd22dec58083fd11e22aec9b884371cce4df448148e5807a3e3a393c6c50b962c2c5848b131c7a36c43a98ab920462b1418391cf220e1d543ac85870e4d228e0e18f8e8f6311bc23a90f31b4e0b7439bc1b3083d1c9e0e18133130d1c3e655880318d514c6a968c6f093f202465a4447a66e467a1ddccab18fa31ac9e78c8c81ab1c3c06a872712fe509a06ad37501aa259c1dd8e28888732a44b78cba828305045e243bb9bf20eec06a873b0e7a4a7c4ac88990885054e239815308dd110e9c988a281ab035496c430585a62302168c5bb11810a863fe8f411821057615b840a81ab057439d873d003603541509005061e1c3c265889911e2111c70f826f0df60c1428982d111810a8606a87090e1e131c39d873d02ba006c44c92eb054205fc040830f1302231428e93b081ab057406a84430662508408090051fd62b6a221c15d01aa1cec39e801b1132110c37190051d3e0c3c4c088be88871c3c44c802300421784150927701fe4de474f85530fb601fc2e090fd0495035639d873d02ba006c44c870f0bc203543719005061e260421c88bf00de11cc472910281ab057439d873d003649dc06880d511e234ac70f42a180461c3c56685530b8215cc9b4415d8e7a1cec38783bb0886132c25e815d1fd2026c00e8abf00921ff424f80ca82bb1c3c22184bd02ba226404f82a10e1e12f404f87370bc24b04298444382ba1cf439d870f280e110c4be809b003a01244bd849f0a4a170404095330f612b6e12487da8f6317843d8935e893f224437d444382ba501c39e870f19b2080c2219005061e260421c841108e5110e0ae92770e1e336439b8e090bc2110c9bc935f0356127c04f444388860cb44788387071a0d8417c83e082bb1cf439d870f077605742658adb1fd22afc3fe952301952b6e387815d097a226404f8adb0543401418782a1088e09a41824adb91320574384870f098e132c6fc8981062a10e4462895f117e147446d887728224ec2298ce09035723c42238269066a0e320aec73d0e761c0c38783bb0bc205747f4897d0ab20074733804912f6149c292866f0b5e170456d85531e822c4c55c87550d5e1aac5a781ab24ed057644c85e10a621b8c802830f130210e445f806f08de11cc881815d02a6186aaa1c3a900aa53e2298c70f169e49dc4c08315087214c29e8c31327a1550602a8a8e9fd701bc7f548e58cde2392a9fc245050d51d63cf94dca1bb0ee486e54618bc251d4a3051fb848247eaa97c291105d20c6a978c5a905f20bc4184d558be23554936553d8ace15843aa553b99921e3465d553989e212829bbc0570a492d3e2f08617169e49da178c2f107550eb61d686a50d4e151c0bd8eaf26ed424e1249092a8c31784a3086a6aa6f3dc454f42bd8f2a0af2567c979159d4e669cc83d487fb23c41fe5535873e0e1a8f4c66b23d154ce124886d0fb5433618b90cc9ec716bc7b1470f8e1e4b6288bc7a5222d54b63fe880318d91c3e393873d0e760eeca9a952d0e4e1cf439d95330e1d4e4e9c98558aa6b39a4a99c89913020c54548470f8196200c387553186320a3c16d88c0aa5f31141f88cc28f631cf439d897d003a1ec2417c8c9105d54b6a968e0791da381aa96c73d0e76))) (q (q (ReplayFast.packedGroup 6 0xcc474980fd1aa517be2f785ed01394e1e328864b09ee1a0a937d11d128d413e0f3904e9fb31e7c7ec409f865602842be857f24de0ebc04f826104723692937c1010bca187204fc09f065602842be8573075e02743d485e32a7256ac083836300b249ba95bc8f5242247c204fc32b075e0d9c1b2810104724adc04ec09d013d4ade1d7832b06ca08e41b381011a7602842be857f0ae61ea42f195390942185c02c84fb256e557400d8d7b28861a02050c3af2216369c9c3409f8142027c00d55ab875e0d9c9a7806f0afa1872ad4cf21210d569e0bd86aaab4b3e943c355a390b6170c45e55a1a1e610bc239559f840219d486e559d91ea099c5e1559b8be6247c659956d260e34245908ee12b3338c498d5597990a1aec6515413912a504aacac7830f02171433f5593a04a1942a09c89300354f065cc941319cd40d632986469a9326345c18470975b1e9c449898111da54cc81a85a327822eb46a45325a64a4d725e1c7a7178556466668fdd199d563e39f874109ee458400d4495892a009403f857d1f0d56361cf8f1e9e7b2c246d48b0b153a3cf296dc5cd17dd35f69598d7d257d4b0680292c0a4a308b4006803306a606849284d419332448423d8600957723cc55d8f4f04ce336c6a081e3071213f496d558b903e1a42a3cd00528f156264a382ef1295561e35d8421039611c434983eb150e2c949494df5877237d27d9c171053d39a63d0885f163f24d43e98abf8af62c7a224c449003512be4af85ab12c1032e2be8616816f12bc3e9404987b212643fb401d91224a7a00dce311cd255f406580431f66202c55f88f52afa032c3cf801d003e006c02480b6ab0b213c1fb909eab071b344269042ab0354f42fe557f880a436281cc42b2071388e3338e22aafb010c7d98e31100a39a257ec91915f9361e42f87a11b0d55ee25489870eb1026e18e8a9480870c7400f801d0036010c04d957987460a328c4d2bf0e2a4622abbcd0915ed55d621b8382aae719cc71150d993164362ab8c5d50f322a7a6afc1e5025e43bc6af556f8cb613dc3244f838cd63e0aab6cc890d8a3342ab5c32b1fb1048609281211dfa0112ab4c8f30c820794a895197922a465c4a353f380ae14aa7a8c8d3072a0d527a7ccdb09fa099c479879f22522aec7a893f3066a2c3c7a794f4935b173435888fd135a17fa93fc41510d249fa9f1c5a90a51396e00a8618859f01bc0dd87ad0af61244167808095f3178c262861d00de1f62576c59d25311a5e9578af8896303549ba8ca081e72f8406a8bfc818737c46d8890f0b9a4a4c49385fd058e06842b48f4d134a01b44ed8a6115da12c406180f3068e4f8ca5c8a9e8187003c0618e5a896336c42e685fd0ad2243c54e84b1094a21549f180f30186030454f881f0d2d4f8e6d885fd0ad2484c9f18cfcaacf439c06a9558aacb01ec37e4bf397e62a5a745d00f08312e466468c970d6a322a068cb9101a23a2aab1cc8d0b9631f2ab0c70d1cfa35f4183555f8e2a0c1a8fbd1f701aa33ee67d814918f1439e8738cd0aab33274652884719413ba6948860118ea12c465d4cfb829233ea179c2f31dd135ee4738d7aaaa74a44038c0710285402e131900aaaa3244c48a8ca0a70f4e1c040554f849202026bbc2671aed3d66113835a8d6f1adc7ac551597be329465886b1190d444e3959112881b24dc49a840d1d6d52e687d879910a94f8e26e832310aa1e6c54f44cf8a2a133c28086131ab94ad6a8885529b2f07943a24bcb934e29a42e591cf0c523e3c00784e896f7250c95a4679851a0a2c18b824e876b1e7c7418cdb086a35020aac4f1097e14920a6c055028b0c747824047877201540a293e3008e55746cb955f01020c746d08bb1029a026c0fb815f01f22f2c27894b8829b1704aad88930299011e0aa80468623237c47084a082ab10549f183b50cde19d41dc831d16f6354ca3591330aee1be2023c3b902aa038c02383310cf20d9a023c3b902aa038c02a83110472011c6d043818976545400f4047828a0ee40aa80e3212207dc9f192c700aa011c25d8381015654562769558870305140aa80e30702377a33cc15501c60e040a283b9212211346ef4311828a0ee4848836d08c62ec212ec31d170d05561da86630cde19d433c814504ba13640aa84551ce60c4464a93b199221ff46474311862232146668caf260a1b14433431186224eae63f8ec18ffa3202188ccd90b960c4454b8db10bfe4eac3628e158ffa32ea188d515060e1ff43868cc482ab0ed412e83b900aa03e40aa8e15276208e41b1804909da007c6d0827d0621097612e80f927c60ee402a831d051a2ec41098bca84bb4f8c760825d028a0ee402a92c721220c742db83810a4a377c22d954ea7c705141dc810303fa4242760c14500aa0ee40fb815f063a2ec41b18311886a3e7212ec3b900aa097407c801b258e0c441468b450b82554270ac14500aa0ee40af83112aaa0d8c5d8425d80aa0ee412e8bcb8772015470a80810772015418e85c1170e149425d8046876b05141dc805502ca554c86e80f903ee3b04ab1825d27c65584ab295612ac6051486e81f700aa0ee40b28107076a557400f8bcaaacb2a3c29385751c2a0202ab0c14521ba01541dc816501f2558c0fb825d2ac201229f1c64909de4f8aab1c14500aa0ee40b280f90772015418e85bb051a) (ReplayFast.packedGroup 6 0x101461988a30bc213043a5909f16362c946d48ab916321d7443c85af246215cc74f86a500ce42943a288f5157a169c3f852319182119445e474b908a1d2c2a3856f0a8630bc04e8847185648be3d287d28e9721142f080d50d4a1aac033874b0b3a16ac1ee8581107e133475dcc2f108e30aa260cc1d072a1cc461480d5186a002c60f842b071e30041998f1f184a0fac2028c331146178448590f30aae1004350870d169a2f245c78a01165e2cb449d8df1213e42d44228ebb1e9a26944ff81f1037e070c3158f71040a4df42a19405098251943a54ebb87d6035461a909f108a242cac284eb185e30ac2a387a1278d2806485870d163239f4ac492ad084e294c4f28a01012a07c42ca902312764922451c90b184a1c345e48b8f1846479c362892b16422c6c4518b248d431cc461480d5186a30740058c1f08560e3c1ca8c0106663c7c612870d17922e3c3578ebb1866242c35083eb21e624ac36f8b2116362c9461191e71147342449d8da9132a2ae490991cf2b12228c3ac46a18e6203540058c1f066610ac7c78e8f07c21a845a3922f0af61f6c8528abd26c948be3988c1d01aa002c60f842b06660f845a38e8f03023e3c75d8c330d5e30a461a838f072a300478f8c250e1a1c04040943706360a9c617846d26fa07ac3ac8ab5156637c46d4904729da30ac616879f23fb13143ec4f8f8afe01bcae14ebb93164bb26bed009255e4df26a4c97911e23fcc6e38d39a41a257a398cc1d072a0e3c47d89931802080482587311a7219ac7d2831b08ee11d40378435003616f49e687849a7330041008731082e30cc357904b184634e400d85bd1a9204540938c251afa01fc03d831b0dfe11dc23a80d507d601bc2108c351d7647226bec41718664d6c6138d7d08e20fac0dd9293083e2c8449d92bf239e30d438192309afb108421b8d7d1869105e20b8eb69a933004100904b1a72006c2de87310d5e30746198d4908e211dc210843708560c6c61a8c1f245e4d6c7708c27163636a4959894b184a1c0c9fe4d4998663004100904b1a72006c2de87310d5e0fac0378d49084210dc2258c35264e3aee43c90069a9306ec1f58c331802080460e8bc9171e11d416a935b083e309c199909d0b9a243c9498f1f11e22c6c6128c351b523aec38a9587256534e66008731040230745e48b8f037e10d40918d3908e211d461983eb03760b5420f935b066642746138f1f11e2309475d8c348e6308048258c1d1a921cc400d8435024611c423a838305aa3e3c33a866b19a6057c0db841f02224274010914191ea09c27c7c20121f2450275dc7150ba6242c35d929316422c6c684893b1b52265490991cf2b123e3a398cc3304022d345e485bd29b61e1c3c18c210cbe19ac38187250e6230948f38c23184e30d47c886bb1d762a8c5908b2f0d261a444959043256656242af81cb14953aee684893b0bfa142caaf4d498402412c69c801b0b7a1e1c3c1865f0cd61c9439885ab23ce309c61a89151d7635244378e9a9d771c0c210842b25de252c60f886910b22cbc1908c2b23fa30ba20bc4171d754bbe49f844b279934e610084351a921bbc69c504b862a4bba820c8f11c524104825555792ce30a44b7896d186630d47f9843711e24de4a98d29f1122225c6cb844ea9b7080433a8786a7d31bac7aa4ff58f4e3fd249cc9392aae24da825c731003522864508bd32096006a87ed0fd0a49447e61e911f0e1a03546265201a4021a4a198c0250f4a536a05bc11f27d202dc04e432f865e0cc404e549d912e006a97ec103073e0d9a07ec0fd0139144e28992fc9cf71cc473d52c581a60d9a906c5ab0e8945ee383949c9b0f553c1b24d379a6e15ec6c34e7b8e66006a19dc33b01393696280915f1cf51b566d286d52bb20e8c127428ba58a2a0a127c26720ee193c0f18bc7241a45ec3d586fb0256047caed915f00b254c4127828aabb7099c37d900f00360c4ca7c82870a32542446055d99b4a1b54133839d239a47c40f18bc7241a45ec37d811f1b424adc27a80589b4b099c3d48da5073a0cac5e391f09b4b23d413387a90fee13c43f99413004a3692961c3a925853696133831d074619e421a8da500b2575e8018f9c87b300943d583d8aa0f38c466742f1917a22fc2de8add05e220fa894d1290fee0f6499b9506abab2234447801a9ea73d4c03355d38bd64322ae8c1d903ae0e32ae7c4350035573646e95cb907a169442050db913a436a2f5c5eb0bd20272ae4c3a31c414a3621e928cab8f33bc3274dff91d637fa3a0c741003557164b587071c9d570e1f19411035e020207fc0ff0139570687983e28ed31da479855bf8f3e3b6c3ea857d20d156f60d8820299f3173494885fd1a6a03b40738cf89b9f17b46e754678566519aaddc88508462522903c6b5240e421aa44c993291146b63ca91acaafb10ec21c957cab7317942f1809d11ba438aadbc4f12b6b12f429055b38f5213f49b3d3670e564bee97d956926cd461e7d29186ab631f543e98249099a0202ad7c1090dda1862ad6c2db049956aea8d9512a0cf2384833555d924e3342a9ccc6b0e0e31daa35cba912513dee94886bb1ef5510e21783e09d273a4c20a83af063a262c6a98dd5036a51aa8d2cccf192a46246514e93875e3a4c4c58415075e469474e857f258e06d46ea51a59316027c8d28e9c9d27)) (q (ReplayFast.packedGroup 6 0x45fe46b917eac2f07ec586561590da3a5ab09cbc70709584695681f2855f0abc095560f863a4a5c46089931cc5583635790f8aa8b08044c98df48f7f0c6caa288c68bf71efc2fd560bab723dda359c7a70d654a3e0f1812e8cd319a4947501d8cda4072b04c2130495581e095812d1df95816ab58455207e3f8e3d1809c96a71ad43828fe316a54cbe6278b5318a525de10083a508e911264bb8448923b4cbc48e51af84ce23d419b838ca13712dc84d85b49d7f0c744c084371ce6580c75f81d7235d580e21b9601874611baaffc31d0b8a026c463885910d221c46a98dc1291207fc2d591c708e60c0c02155fd9d2221a45c18f7d127e091475b556f8e5e0494ab7444991e21122afdc6cf01da356aafcc26d008957de47e8b0b1be21b3419d8569208557d695681f0abe71c4c95687589dc71c4c77155f1876a2d7a061cdb101864a42997c0d5265d57be19280e906ad57b673d8960a68b1ea43d5938e839b07340e99344abd719547bb55e9a30e445c07d55bb808a05dc07054b98cbe477a6fcc5090bf901c603885fe9237246c6fc458b9216162a79ec9131e79001600294b8a91f4c64a4749518e1a254234bc0d50d2d564e2f59592ab6723e402d5141804a4502ac6c9172b75383e19a8e0eaa3f060ca8f4ed78bd63b5a97ec32b25f952962f495b2a583178496052cb8bbe5292946c33325191796195958c866f4b2c08041118bc60cda080c33502210276080809c82fb05f404e417782ee02720c1c183013904ae095809c81ef03dc04e40fb81f6027207cc0f9013906260c4809c81bf037c04e40d781ae027219bc5e50139044619b809c81b7036c04e40bd817a0272011c02302210636011818c804300840c6412f804204baaf3cc09181a4a4c60c55e5984e1aec611504184760a1a5e9c98317a64102af1c1050dda132c30f55e1994a32c43828c96abbf0ce46d655dd81c64a42aedc12d089d2e96ab68cb28d6723d45d286b3013957663628f388c6f23dc31b4f53a6b63d4a0bfc17f0139571681f80fd06cd29165228eed18c151e62f0854f098a51e2680c5cb1a0223f2ae1c1b508e548669dd92191a9953fe2e589949fbf1854a7f90048677172c7ef88fc86730ce419d55ab840219d43bf489d8036227405d51138cb6444aa61c07b00fe0ebc12194c3258d561e2bf847108de06d416b80809d2710547498936aaeb40cc2bf8936aabf235c46f8389043e49e2aabc0b724f11c9e58487271b5256227bcc9171ef155460ce81a50eb14d460839350aa971ad4ae24cff82de33faa98cb2d129551960478091110d517e4b5870d0d8a49045448db11a1236a455a8b211296562482c892b1492292aa0fd20f086a1fdcad5837d1bc54da60f3951697c732ac5f18cb2a033237c80c9368a823504c37d54058b7614a213cc2791ce94f1e339928ea6fb11dc23781d9038d4da63d487ab01394bee97d80d51c6a4ca297dce3525bb43ac96e8cc8a5df0f9c17d82b6a5db55446658919194d35c639f88971ae14b7648c8ca4a2831e9496e513981c61152898c70720fd0afe29a82bea0630c845414f45a2621a42704c387070a382401082708eeb1dd420b4ea18dde2e0a70dccf308ed35f600d8123086a113a6afc07f00f61be4a2f4b6f814a028c45444499c362dbc9bc84489a47307c1908c1c81c3038404e4b6f9a4639ec6984b0d887611ca110c1af16de0f8c11082b68253318c1908c4c808b04a4022491d961a317448e8ca095db552c6444a47948e327255fc45d29992af655f893484f3198427b82790b564bea500c2012061228e051941e8e630cac21b88f1070a1cc473d8963228a225c5a2827103f6084c23a9321120e22d437487828e6323c421b8e7306560c54a18904b1aea11bc396876d0ed606cc3b393691abe3a7cad68f168d434de482044c1862a10e423a411f871e30741ca8c010e6230a408f955712de25b409388f7186630d4aba8ff3292e3d1208fc731183a0e54600838f0982309c08f8c1f0016260421b86a1184a4de44aa89088d4323c421b8c290c421a846198ff31a4654c2350c5d30e0a247435a8ef51dc22c8458d893b14ae44e4951411f8982309c3988c29183a0e54600838f17922e3c1e0833308563c7c61287050ba6047c92a8c330d6a1a8454b8ab5165a4a8c3ac811514020e1c4788c348d43243c6f88a9d12561a4c1f5816b07c9047e215838f183a0e546008333023e1a8447a93af1b8e0e1400d941304da4df43a5c4fb1bd11a861c78c1d072a3004199842b023e3c7c61284c1184e30b445186a10566086c3a546a1885613043988c1d072a30041c786a126f9228e17c82b10e970e0c5778c2f022a30d448c887b23111a866168c2706663c7c612827107062bbc08a8123186a1d0c401801b122a30842dd84ed231221e443d85ad0a9630ba08fc021023e1a82260c731183a0e54600838f01aa002c60f833308561304010811f1d421a861c1838705f24502260c73101aa002c60f842b071e0ccc35084c11d1e0f840c08187168e228c6be8abd275e1d2c18d82a70036504c9be8aed11812af66168333214a200c3ed9421184212fc1c2908d0139228e215833328223abc74f8c2b0e961ff4616474b91ea4ebc1c2826d056d130635087311852035461a8c1d0016307c215838f072a30041998f1f184a1c341f5840321e6) (q (ReplayFast.packedGroup 6 0x48542e2899303f6079445e8783118e451443c831b21ce4c249ad896923125562288c115250e247cb168d97228a439c89b896b20e10f16ae7810111ea26441d385112bf20e1216ac1150cc24a1c48f866505a223d44228f97148e048c0eb81e303ca011402b87a91bd21fdc43c889106e6439c16a962d226e25ac7f288fd2c490b56ab985c51c4601d44c984bb08e25654463962105aa43cc1e24a479f2e199447a8845123e504c3f886fb1bd2237c9a2826f06e60df406c8b4f003640dca7b961b12ce264c718929f264a54aa330c8f509ee3e5c330812d19bd198648f8845148e199427b8f970bd647bc02b962305a223d46c1865126d6320c381865b0cc258b4a95896f0d8a497c5858b131b622ae46ef875529ee16bc07790fc948f13dc7cb85eb11ea413ca0986fb0156586c2dd84591181199642283a30a33099c807833720ee193c0f1801b28260bd4a7c91610a32230224ec969123e141c24e88fd05a2099c332897d886a4b0a332c91f05a20e3c3bf449d92d223e447a928712162c2c5848df11b5225244a384210e06291c980871d093a19944c981fb185637d41d182670eff01646d0449d8666061c53690371b964d6c58793b5093a048c0eb856d0cfe1dfa332c421196e21344278be916da2ebc4b488f9128231644c981fb23060fd402d93a729ee1abc1cd942512fa56540ee8f0a8a2f2604a0441b1886e179475f408d81424d3c0dc8700809f18441d1831d01aa247c4228e312a5658cc46089930cca1c6c02788f70e7a145c32880590b36140c14785c7284a00947d4404fac5a588c2d7891f21ce25a430883a3250e013c89b962b0b8216ecae7801b037e02347a094f70656369c0508ab1298606c4040408d923e439c4b4930916122c4c71e8da90ea62ae481195890eaa559c2b588472422023465f4665908a0c7406a86111c6258cc4c988c1123e54ac1d18665009e58ac5d88b870b76097cae7801b008e575a027d2872c5a247c873804f16322024988466591ee3884332873d8e721cd400d46658c4a58b447b85e7123e2114408866515be194433188c12a56320c2cd873d2c4e53dc81d891f0e9e38c4a95962f07e20c8442286c510c253c477090a52c4617242e585cd164a4a1caac8ab9063a23dc09386112c6a23042d787550e06145c24fd62b2a5a127ab1ac0d5115216a439a8650ac6722fc86a88a8ac6332d44238cbea21f443c852562981de01c2b03c81b0d2139c65f48cb7109a2db4427891f2c5e23f471e890d2c5a408c7a68b1315722c243a98da9108a559cb14960721ce16bc4c08e70a2a71c348a980d521cd559e65b884d109e24345f48b6d123e408c0368f4d14fe581c2da85871caa2d2cab3560797d22ebc65b891f0eaa1d7435a81ed2ab2035487390ab16314af618d8fa4a42b264ca0992bd0a21248e75d891f05a24a1c2e58cb7109a213c4868be916da2ebc4d483f1064255646c88db301aa28ac51789230d9e439c4cd8995173248523f6c4fd11e6483c080838d0fda238a86fc43b228941667cb85ea99bf504c535cced025528564c9872b0e5e1446a09801b062a22fa25cc4fd09fe23ccb0341f1875207c2108c8f311ba337c2f5412189fa13fc479812083e3049cae3864f09fa0402027d62d12d22cbc4048b6d04221b2c89b8b3315722e8465b94fd1372213c49d8ea70d8a12e4283891f2a5a32d45d78b2d15c629ac35a856b2c520b44139838f108a0c744828131009e07c40df9413118216bc28884d90b63099c37d41f1909e26944ff806d14ee3d34753890b215607c43ae85b10a1a484431488cf1ee20a5c7ae490580b23c0a108d62912d244dcb16890b04222cbc5968b33127637c455c880912562e8482c87550eb214345b682c72aa218bc4d281371209084648f962905a225a489b962d121621144a3887904221d542d7825b863a2302108c90b2c5a25a489b89472c62252c2109589123e58a4168838f0a0e2adc55a8ab9127637c4404892b2a5a32dc5d78b6d17d232d440e8819042223a486f8c5884232134163891f05a209cc485921129fa3d348c183fb1e5228547b8834b067e096c108562992d244dcb16890b11fa2c245898e3d1b522ae481190592c6612a4b14562dac5a32a2b19d13712d223f42b5890b161236a44a386cb2c5258c643f8809196d58a6485896911fa2c246d4958912962c4c55c875324224ab40e7875d0a1a18ba908d211196e214c5ba5211909e211c6bc51378c421c34b1a42d1871e387489b832b2c6223d46e3941305a2377c9d7838500361d2e136874b28350b46b188e1d2c523aec718952b226e0cac47a8dc72826211490882d12c3658cab1ad62d26010b46b148e312a5644dcb1888f5242238741958dc72826211422c82d11d7658ce407962aac6338c4852952aac5f110c4b7962d908e32b2a64c67521f13ca638f8f28a50f324c4238c8ea26f58a475d838f29ee0e4ca958991226e58a470e8ebb29ee0e4ca9592872991320e641884718fd58ae638884718d958a671890752a55573e21995cea84b0caca12562791ee48442f24e1d9c3a588c75d83972c4b38c4a9554f7a9ee310a70ecc3318320e5ca9583911896264470e5623982a211c60856219326369c238846f03fe587e18d8080ac3b39ec4b1561b8b7622f29b8c98126e15866b0c81dd0041586606c81dd0319) (ReplayFast.packedGroup 6 0x32dc5d78be9291603b45858b1116122c4c5718ad51b522ae4557907f20421c1c38982032c46199417582e71c86464c41a46239eba188c27346658cca48444e486cb2341080e16890a5009e0ddc94341ef81f60592076c2d1214a013c9438b871ce223dc1d188fd06ee0a84a7b80ed2b9e50948ce94f481db53dcb118e710ffa32dc4278be905a2429418e8805009e4a1c3a09309123e439c283849f2c5a2e1c6c68665108a029405385830b7623042d585a5259e320c97f8203116207bc0768a7b1a1227a494893570bfe1814aac91d30b9226ecb1a8115027529ee5c38e71123e2c84597948f20420fac2108ab09163127c73887fd25fe320c65b884f17d22ebc3a09309123e439c283962d170e363433294fd1e9a297c53d813903da27245818b21165e22c2581cd0926ae18148e984b694f7141c3328d8d1ce21ff465b884f17d2266c53d85b51e9a127c97f874105a2522c5d79309123e439cb168b8721da1d7c3898ab5156627246f88da91163523cac69014840707ac0ea81c704061aa40c8955913362b848bd4377874623dc33180551c1e550c7de85eb03ee477c888801a809f127c48f874121ce44dcb168507170e39c41688d8d0cca42943fe831d196e2fa4a45884f20fe248c599838f1572013c1f589252aa201e43ac899b03d629ec23685b50b06573a027c91f05a22e1c24f90a51ce21ff43a090e72c5a44dc65b907f165a37c418e862126122114495948f0d5e1ad4aac85e1009e23045b7920d06ee22a42d286a486ef550ca818610809f363473887fd196e213c3328be9093e58b43a09309123e439c89b8b8720fe2cb46f8892b0d96266c7a686b52ab20b44852948b12462cbc5998ab9148224ec1c78baf108a16bc2dd85c10eba07ac58188b1009e573c9e9811521e618ac317837711a63dc42728b99272d2c0e18e92972c660c0c23a4741893e58b45c38e7105a240ec6c68665108a247c06a898125ba556435a8741250e1c140e188fd214a443c1c7831d0b5e16ec3aa957d156a37bc23741c38e0a1ad40e1474193020b44422910f11de1d044c08e710b7655f44b04741893e58b448f80d52ab21ad496e8981170e39c442287410b5e1674abe8dcb250e2c0c1e44dcb8e0618843a2875503b62adc55a8e3d1be223f4495838f1fed1d064c08dca83872c2c5848b131be21d4c55c892b058e070a1e4c73f0e81070e54e85d30c5655443ac9457153e1a4c0e180c91e9a0f2496b46a193261a82785c993063a388e2e288c6893f0b4471185c5093d3aee36090b29ce30b44b184e239326372e1688845221d36762de95ce96070c545814cdf9f4a47a25c3c91f1c6254ac4b490e72c5e259c3504b03913222fa28bc5bd0a2d29ae4bf90651cf625723fdc1fb132622d42e195a08fdb1ccc86f446b918216ec00d437798ba211c62c42d5837e4852168c91f108a0b4428382d506ee19cc75d8e3108d519ce741831d0b621ea4837466590a2213465b46618b4e168435244b98d76219a1bbc66106ee13f408088f50cca28a425c838c8ccb0ddc330812d161e17ac3f64661a41e0dda288cf9911ea04ac1be87a90ff5127617a801a878b1cac1d3c72f00350dde16a8f9911ea29ac16a8f990bd60b4447a8845123e19441d395cf0b3a0ddc9408ebb101e54ac4c888bc86ef23d446f8376874f23d416a891f05a20f1494083871d760e9c235c80f2a550f1647a88df0fe10b5648f8e312a560b5494382d1078a040427e880f101233bc61543c585a2247c718952b28260b54943812d2502203c75d42d59c62247c44890e70c42504c44a889310f20b44a95880909390b4647a88452c561994330928705aa0f1405288932c363a242dd88c10a22485448f952b12ce0b44b1688fd161236a4235898121cd11ae4b3890b1cfa1084235917e8a230f14449962b108a2644b0d43c5ac560f14718891f09e223d46f4889121ce21e43d495130cc24a1c33282d12a561444b1189230ce658b2491c969219519ce48f84f111ea37a444890e712d21984943866505a2171433a85212b6e128c641833b0d5e4e0a288c91f09e223d46f4889121ce54ac4b48661250e21e416a866505a204c447e805716162c246d88da91632351cb16842100ea388c2518c831c2e377ca7b43c5ac560f1428894132a42006a288c6650a22015cb118661123e3aec33994f7160638c4a958b871c46320c405892318b12e1e330891f0cca0b4475d962f1e822c2c7288b87108e2e7462e4b87ac5a4a1c48f91531ce12c0e7cb8a47887e547a4c7c96911fa36ac5ad467387360b5447a94248cd3504c05586fa878b58ac1e28511874a040416a88f52b9e0e1a1e2c4d92c561984943891f0cca0b4475d9623078a58b4718952b2c5e23f45848b131c7a36a43a98ab91696556406a90e7226e202cab343c58cca015c0808845123e17141e285112a562c0c339898f0cd2006c29581db25e61352288c7030b8a136416a8661250e247c33282d111ea211428888bd12ce25fc47e90e726122c246d48753129618a421085d3071a5564137872900350f162e2866500ae040448f8845078a54ac28887ef932622f2288c2d5123e199416888f510f222443f790e726120e344b484211b390f162e28673131e19a42958eeb0ef90b5616a84f109ea136408a8661250e247c33282d1108a573c1e2952b0a22))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x356c68084a301c6136425080e084b703540b08d1d19a2333c22d8cb3263623f45858df10d5e24ac1f5825b19121854199895b94a248249fd9223087e4daa30ad31b26ba0cac1cd903f06ce038c30a88d70f3e1e8c9d6425b81aa3474668845b26361abc0b08ccf06ba23f45858df112560fac802825b26ba0cac4ad425b86ba401488b86df04b6503c3d181889d1b20144078c7724ba33121aecd1d01aa4c6c6598ccf19a20584357926b06b9116e06a8c3508b6333a5bbc18907cd256e1248fdf0fb523ae0b086af01aa4d6c36c8993063621b445f88c721aa1ddc47e8b0b1be244dc3fd945d00350d7606a835c8c2b32cc6688ccf2636497c6ad8b0b119636c46f892d30c09166602c90cc88b703549ad8993063621b446385c523610d7642288572652249a12dd0050dc65374436840116e6131488b82cd03120ce41f3418ba00a1b8ca41416184b6062c1ae8161037216641c78615209242545bb895b1d1a573a12dc161037203541ae8c4d166a235c4758ccf0c2a116c08980230fa62dec777418b82c206e41ae838f0c2a41245bb95cf06ba18541c78161037241245bb859904b6062a30ac0d506ba313459a81610372401430a82451d3e1f6a5bbc1130046506c08083868b33178482485ee84b703541ae8c4d166a05840dc859d1d3e096a0c5c161014a10ac0c580d506ba313459a81b90d5a15c42cc8081062e4ac20b0c0d52a0e058406a835d189a0e5460d845b11ba237c3d187a5283603840bf8e9e88b703541ae8c4d072a306c59a8857199615fc037838f293221b49ad90051912334447c8cb326361c0418e81b508da10ac1da8c63198a200c3c98c7729e20ddc8fb416181aa0d746268b3508b61f541228b771c62333c0b087d288b70354a8387a50f46237c46e88d701aa0d74626838f072a306c05b80e1070e0e240bf845b0fb634740b0445b81aa0d746268b35071e091413e827f0102057c22d94cc966b38c461a8393199d0d761c780d521ce455c8f982471c6230d46678397166a40f460d806f06ba15ec3e988d70f3e555a8f9d2df06da01bc3ea50e781aa541c0dc80d521ce09041248247010230d42bf857b072e306c96b87d2a1cf06e41c790e706ca237c5b950e780de4b943ed503d9b4e2cd61c7903c8c1f1854307815682c315ec1c780d5072a0e4c60d8c35166a32242659005098a185430786e30dae091418b8101050e21b45b9821f29d25084a0d838708b6058259ac0d5166a4d6c1228943062e0a1c63b82671006331259ac5f30af6128c06a8cd10e020c740dd81b508da573c2158c632b36179c47b812706ee1cd459a8eee9a3b03548f94a5181aa4ca47188d1d189a3344667896f2ada332c1e08b810d0a03cc6d88df1124e24ac42290e7109a405406a8c890342181425187db0fa6090412487a30312294268ec0d519a238c4667896f19124a6458592f31a394a664b791731e8230d460d842b006a0c741f08cc50ffa200c65e8c772a862ec44a1823b056d347606a8cd11c62333c4b7956d191236c46f8892b1a3a387e1a393569a3b03547188ccf19123344665896f2ada37c4493884f17021a14079884d1e9a03b44228db124261d3c5e08e1f23ee44b41028d1d05f610b40c0818907c21e8c151808109861f4a68ec2051a3a1cf400d842b07c60f840c482b717d64a6268ec1871a39387e6d885fd153e15a470f536b9f5e19726b6c8f71ad94c964799386a3b70cac98f4523822219548ed8dd30c362ed402b809d010213bc29152f39b6237c469f88cb293d4b5e3d180f8a5970c9c52c528784ce0a1a908c5ef037606dcad3854f01c1468647a93af27460e1a8c9c0fb0c3544de89b8c62a0b30b640db80808cc323dc1d18611070e1cf4ae786610ca109e613c84f720b12ce659c8f30a31316fc8bdc4c90a5545e656484a30eaa5354183485f8f4253bc42f94d70fa62b7426484bf014e0eac86551538672238a291c5770a4544de7708c4ca21f211449650fd83f65682865c83d108216942a850b387c241de21f843d003541ce08c811719d1239e52e84b68cdb239c336917697e72fcc183466d8cda2c14265811104263b6a838c79f14353fde46f87ab0f5202745a7426b91ba17ac3f887f309fe09aa7f4d58f1ca53f9626c90a89fc7573c9d7801a9f7b222441e4fa98f6644143fe959d1989348669082fb0d4e1aac2d1801a9a43061c690475187ee41cc3a8441b91c2185a1b4c12705a22b7c308872b003506a64768983035257b20abc3690492055c30d8367098a0cba1b4c36908360db257cc0f5001a53aa20dc8df15f20cba11fced1083608fa37ac7a51fc508fe37a8ed11c06092411f836b11be47f4197423f9da2092437a8e030c2a1f6411f8fe290e71c148bc92a280e701fc43980729f4f380c49f4f859cf63e9c00d4ed78fae1f6c3d287a31d3e21b4201817d25dd39c67f6810b1dad37be36089c08aeb02047d2877d0aea185a6e5c8991cf5363606f8f8499f32574a438e7a990707ec00d4b878d7633e25a1cc0d01de31ea581c7a9025529ee9f188a88e2f174c38b81190c55030e35d80c2937723bc1e492cb1fd2006a458d4291c851d0607c941b02c9199627795b4893f1cac96742d191ee1cbc5a142038b5222a2076c91f2c4a013e738952d093e58b45c38e7105a240ec48f85070e82439c984804f0ffa) (ReplayFast.packedGroup 6 0x23ec4b786b5125a2114076888b170a14b42a5895f1fce463c826454b86420fc44888a4111162e1406a8e3108424604a0b8d710a9615041488a5111ae432a5c2c83f10760a4446b8fad079d23ee7188bad1ca20fc46578b85046a23ec6dc4b859be20fc44888b85125a1afc3608b69175603541b48ae3064227049ba90e90f1a2a7c345905b053620ca5c2c7b31709338e8a183d4975b1ecc6f8870b170b4dd407648a1914229425a0c5d32529288e16291f9144529464ae895f0842079ca0b87450522168c41f4a21899a53a244dd51b26d12156148821b20220f3a3ddc08f02e91ace362896b1dc10d7e1c7835e8c4b37243e94517908e214442983691482394448883f1064244fc26e878f0f7a450c14f90bd1d8913463d38fbc86d323e472883f106421344071835506d2259c4b4896f17fa1eec5f243699ca20fc419084d101c60d541ca8bc500c20174042808700be020c1b48d7906b208b4113838f29262f243128bd9170a2d045208df112221c2c4958e37108a03b43de86af153e0c7428b8be10d1a416c510829e8a2f4abc07d825f050d1346030805d010a021c02f808306d235e43128bd91be224441f8832109a22114385892d12ce25a44b786af17fa03cc5f28d5d17ba174c54f87890f161e345f68bf1175a23b43f695171b991346728806100ba0214043805f01060da46bc9493179237c448883f106420f0428b8be108322f942688395178a47045ee85d3153e1e2c3c68bed2b3a2fc2268c3c107e237c428b8be108322f94728806100ba0214043805f01060da46bc9493179218945ec89110642358c3598a9f0b92174c5ee86531aba186c357857b125a3b84076896917fa3c2c67184d08d671e2c3de878d17da1c2c5f8896712d22ff444d92968a2f018402e8085010e017c04183691af218945ec8df112220fc434280f312d21c2c49580ed0d5e4abc2f08087010a020c030805d00be1acc280c7fd11fd0da63128bd9010e0214041806100ba017c7288df112220fc419083c106d22f8407985e112d21c2c49588450d5e21540148a510c3a14042658d6317aa089c28b87d48a03178430e84c5010e0214041806100ba017c1ca8bc521122f5408095f10a0129460718359044e1f543ed87a11ff921566f8891107e20da4079896912561abc38588450c4a2f645f085e110aa0e545e2866b1f064b24af489d290ab18945ec836917c233ac5ea8df101e625a43858845010e0214041806100ba017c52885178f3e140640188fe86d337c41f883c108320da45f2441992de368a1b4c5010ba62f743128bd90ca617247288df107e20c8442a836901c6357430d86af1f4a132c770831b12d22ff46ee872d11de145ca1889730832437c75243698ca617241aa8f5107262f141b48bc890ab194c422886d1d3e1c2c7d281ff12d23d0c3968bfc8a0318945ec8087010a020c030805d00be39446f8891107e20c8454f878910aa1c2c496896712d225bc3578bfd17ca1eec6b18355044e038c4ad8d5d0faa215c74f8b7503fe1e4c5f688ed11221fc476d848f0a02457ca8d878290ab24441908a9f0f12211442a86b517ca29441c9839517922f1418e899312ee2ba686a95ce94a339446b182270fa92156422891106422a7c3d98b85010e021404180611682017402f8a411ca237c41f88ee112ce25a44b78bfd17ca1eec6b1822704123df447f91ad15fa21545748a1d1f6633f23ddc393072a2f245e2831d086e25da312cdf112220fc41908625125a3b847188bf512d203cc2e687bb17d238c45fa8911064237c43128ee112d203cc2e68a9f0f120fc449688450fa6128c52846258c4a23e67188bf48c4b1aec0798be10d8a2f941f8832112d221845e288f90b9618945ee48f991f20c841f886bb01e625a46f8870b108a1abc7288db112222a7c68e80e906b2089c3de8ed317d134764888321153e37c407989690e162f84042808300ba290468e89f3144205d4107937e9a3b24441908a9f179221145c28b411a3a26743cd879709ba2fc45f68be9255e0404af84d1d88f21e3c3ca810117d257c45f64a238f7a489247ccdf10d7603cc4b4870b11f20214041805d1482394448883f106420e4c02d8355282e3ae407485f702ea2a7c4fa8a23041d29466f88db11dc217f44b485cd01e5256e26586670c36187c46e86af221e1f62499c39107e20c846b182271b2207045ce8f5724522e7c5d7880f100a2e6c8f68bb291d703545d3447f88fe47aa274c5690ace24b2245c31513260804500847500de494a240c4810d220c1c2ad848b0b1a12dc8a584e88e7717ac8f7469b897e1f4a22dc32b125e4a9478f435d8a0e24cc6698f6884b70cac94d418b897a3fb430d41619c62062c9ad825b10da0c640b0896721aa231c1d195cf0eee11d20b0c25b03164d6c122886d0fb6128c06a86d71912333c68e8cd102c21abc47e8b0b1b62181489c88ea8317096c68e80d5199e05843578cb326360d7422d9005031609143cf87db198a132c30ac80318ed116e06a8cd124be2c2c6f8845b226e4e9c12383eb2735116e6f88db101aa3224668833308b624ac1f5895a88b7035466888cb26121cec2fe425b9a3a03546678cd102c21abc22d931b11fa2c2c6d8825b11963bb498483330f4248249fd9223087e061c32e93bb0e061a6c34e93db0e7a365c6448c99260e)) (q (ReplayFast.packedGroup 6 0x83e022801a818b082c728832107e20d646f889111256068c357870b0ad621140718db90f3a38c41b48a41078217242fb80c5041e0aec42782c115820f540e5816b0d1a05d44f989ef13b22a9c07a86d102620e541c8874f198e32146518c310f4251e491a91491d2e040447186a704761a0432180e0841f03142fb85c90f66068c357856b108a038c016838f134a43dc4ed881701ea04c41ca8391190a30c418e861d0c32131426684cb02020164af894f9051e58cc122823b1326020488a868102fe04ac070420b9ca20c841f883591be2244449581a30d5e1c2c2b5884501c600b46dc879d1c620da452080ed102e083c2fb80c50f7603d41ca813507222ee46678cb9190a30c4275959d138a3304512804307a24dfc14f91830022082c441899f0d0a44546ae91a4933f220c7a688cf1556281c55784e5165e2b4c3f34043934a27d464285c90d5e05ac3468aab02ea328c3a781bf255e1a9c6da944b0e8a010c09586108f7737c448883f112561c2c2b5879d06d2290419089d513b627bc4d284eb05822b0465e83d5084a1a340ba420f9ca20c841f883591be2244449581a30e1615ac0168db91c620da454f820f072a03945dc8cb921f65132107c91106422a7c6f8870b01da205c72883f106b224ac0d1856b005a36e43ce8e3106d2290419e87bb19722ebc65e90f707260b04560811f2b3a0f5465a80c10f2e1e544cf89a313ea276c512820f15f34a4c07a47bb9be224441f8892b03461c2c2b5802d06d2290419084eb09ba26944e289f513b6289457c829f0d761eea42ac8dd11b22384088823b10aa4c0a5c2c74f15551eee6f889111a7e0fc4495870b14820c842fb80e9153e05d40e587ba841f108c212820f1a9d1eeea0b8eb90f76083a47dcdf112220fc449586c10e1615ac1b48a41064223ec5c24bada45a505a5c2ca23153d2d06476936d2c392b761b48df112220fc4385892b0d822b74a7e4afb9d662a7a499cdf10e1617cc42783f11c6e244449586af0ad61d3c1b48e51064236246b1835505c62aac07194fd0e321864508866b15ba00245c58933046d2b762b58369148224441f88321137623ec54f49bb92221e6c4278bac92c711bc97a87b092c350c444b8c8316c52286476897f12c652242de95169047330439b8cc7153e215c3c58cb88f3b1a840a547379682328a34ccbb916f233a22edc8f119f115663f692148a97235c4b0414b81aa38c45208e5112220fc419088a10f3a259c2a58caf19521cdc2ac814b195a1e844458b85107a0a441e7842115ba399a0a5c5591ca20fc41908e310a9632bc0a58c2907260d540718d63045236dc3ce891f114232a439b8b6917560354528896706d22a745208df112221c6434c892d109a2eb48a18a9f07a24dfc2e485cd0ba6176c210882318fa4e4c913869501d61c0c7be8c0f2862258c32c92651376225c7528fc28d332da45d5836914820c8435f86c113823df447d9295195515662a5814b185239447188caf0726358c1148db7114232a45b48bab01aa1e74528891f06d22a745208df112220fc4190884510ae3a7c49690e903221afc38c89c1228623ec1e8937f252a2a7c21094ad105245143818698829710dc48f8e310f3a0c74450854b19523944657873712ce0fc4190833d02960d542ac886b07461ec239fc4cb2b7218722acc31d252e43542e388990ab231f4a038d2682970c744b3838f072a0a3c23a8c0f029607f47b08b728e6f259c1f8891f067a0f041138db907260e5408f8c0f063a091421b96030e6e37d22a5ce3101aa1e745288967114237c448883f1067a25bc35a8cb9125a21142a5873f198e1e84445883d252e2d1a39fcdf107e2244471880d50f3a294435a892d12de259c190884d109e347471880d50f3a29444b383210b061cfc2108afa8e7f38c45bc8bb906d22904a0b8eb9053205b467f454b9be20fc44888e3101aa1e7452886b5125a2114450896f19722de45dc896706d22904190854b198e213468e85830e7e1084a0b8eb9053205b40b793ec8e7f225c4b1873f1efa2d0664a8b41198134768c08afba1c22bec6608d1d12c12bee8708cc11ae2226457d8b41192935c68708cc112be34765a0904c8a9737c41f889111c6203543ce8a510d6a24b442288a112de32e44b387a10a96222c733883b15bb168c56e87d88b8f0c743ed90d5118e133426585c699c74a546604bbf863a2b361d1828e94a3328c4b78c9a8f3b228406a8e3106d239446f8891107e2247c190870b125621142b586af2a2a2efc88a898114a22d9464d90b5159a53f442789d914223d346718d6306aa089c7be8c9f252a038c2f985c90f3a0314265861901ea31a409886810c42281c0088807046d338e06a833d07260e5408f8c0d063a10dc94b90d5280e22648a74acd896229464c080d51c6237c448883f1125644544508bbf123e5454357870b108a2904190833d0782368c671838f07260e5408f8c0f159a10dc478886519562e442e9929521d2222c5284ce387e20f046f88da316d22eac488892b0d821c2c2b5884506d2290472883211ac6089c16289c111f6498c54f4bad94821c644108ce291f71a3482d820726fd22864c080d50f6637c471888fb1946326c4b7870b01da222c4228a4128fe1084a0b8291107a235c45048fb8f662a745208df112220fc41908bad12ce) (ReplayFast.packedGroup 6 0x3041628845005e089c3ce836914820c8488a8caf0d6642d464289c5144a08bc6188a23063a2a7c1d1828f050e016412f91bd197254ac1168e37255e0a7c05e8042893f0e8c943422f867a09cc9c040c7818238c41b4891107e20c84063849f0c86305c6f88227046632e47288d91190a0e441aa80e312b631cc0e090ad15c608bc2ab8517125a1abc35f855d1aba328c91a9277098a133c75e8cc70aa61a2474f87cb100e33047cb88f502fe4ecca9346898faa3df43c48cc110f620aa28bc845109a145a117cc85046632e41178bb90e9e00bc1138df1244e1a246518aab220224b464a957121ed1a268d687191982352c66346439c62127c063891f067a0f04618899307461dfa28bd149198d127e063874f1ca237c448883f1123e0f044b4892b06fa127c171837e893f264c19e838f0efe047a1bfc91106420da4060802f1be20fc4495870b0ad6288c54f85c9058a2714512874f148239441aa85f715560bc43468009173e24cc14f437d818237c44b4870b058a24441f8892b0ad600bc1b48a411ca20c84a4995b307263ae41aa82e321ee190c2fb885485e303046f8870b058a24441f8892b0ad600bc1b488fb1bdd031e2de80a513261d3c06082271c6237c448883f10782031c4b4870b1256211435790d5117a0c7418d888d0b5616942d480ed29120dfc3ed8081098613246b982f10d5250842f3837101b21942178c0c11be225a438582c512220fc4495856b005e0da4728891f0642579caf2839510c23d04ad990ad0d122aaa063c5bd132603041138e311ca237c448883f1123e0c8419e83c1182e0bc464280ef1b220d54618838f063a0a3c14388c700b2099c4228963125a0df4acb9113018d0bc671880c112220c841e085bd1326089c19e82f1186208cc65c837f0e4a16ac3958ca3117a32542e98a9f10461e2447a951a86ff16f44c989d721aa1f6c18d84cd1f4a522404042f18b7a264c48f831d07460a3c46390d7050e231402c896304ce0dfc446849f284e1cdc66340c18f3a38c472883f1123e0c8419e83c11b720d641c780c112ce4c6c17885170da2305c0778391190a30c418e877f21aa435c2de89d790da3a7c7d294888da3145c3ce8e3106420fc47288db906b2038c06082f1123e4c6c4b3802d071e0da410086d113aa470482581230036275c4ecc911192a32142e58a9f0b7a2ee46f88db113460c6c4f98c731a6a27646b986af26b624b46518845137622f44468cc693b316f439285ab2b2e27624f9c5bd285a536c2d586af13b3443c45e49d78b7a19ac91b8ec919a6169c2658520933f00b436685f715f6270228bc3211c621e741f88e511b720d6407180c105e232e448f931b12ce0e3c4cf8c310722305c100904b13aa048c28b801a93ab057c0b1867519a5145e718879d1ca20c841f8835901c6247c060931b122236e41788cb9133e30c41c88c172382333c5dc8967005a0e3c6f88db10b7a268c18d89d50d5e4d6c7d2892d1946321467d851693ab0804a6d87870f0619ac3928c8512b233ecacb85fc934708040628a00933f1e74718832112220fc47288db906b20304178891f26361d3c4b3802d071e0da45208df11c9a0cf41e0831d0da2305c07780eb0efe16f486a88c5108a258c4468f07125a1f242108cc7153e13a4a0b8eb9052a21563468aaa8eff0c74ae7847512c607ec785801b0e370164a7c46d19c621e74060831d07e239446dc891f2636259c1c7820a85e3247c98d8967071e0cf41c9839512d2047c60d831d041755140d1c2011402573c062c5bd21aa231486b806f16c50306728832107e20d640168db906d229046f889110e1624ac2b581a304161ecc06282f1134a43dc4fa89db0da20e5454f8821079e0f540e580c115f205d2368c3211c6203141b48df112220fc4495870b0ad639441ac802d04161ecc0d182f121ee338c3ee88451b720e3c3688c1701de0e446428c31016a49743bf46d182621e747188ccf1be224441f8892b0e1615ac728832106b200b40d1836905e2266c51c820b0f6643dc0628db90732190e6f8870b1c6229044888321153e016c410941685e3394419083f106b237c4488892b03461c2c6dc879d1c6229041608ac107aa072c06082f10d7653ec0ba89f31476190c3688cce8c87394419083f106b237c4488892b0346290438582c107aa030456081cb05e21aec0ba8e2f29f61b142f9884f0576031410588451b720e3c3ce8369123e0cf41c9811f0c86303c60a95e727f61c6c13a8f530035190e21095450d8a17cc21086af1222247c6599515195a2eac957959d173204049c68fff146a1912178ce5106420fc41ac8911148237c438582c107aa03040b58ac10396108442780c5041624ac0d1884501c636e41c7891f067a0f043218393072a2a7c08f80f50f1227544f781750d0a368c1788c092a8a54523ddc99312ed0bc61e088550faa1f4c11d84c502020384a0d8045181e3054aea899305e1190e728832107e20d644888a411be21c2c16083d501822b0449581a31b721e747188ccf190a190c07a89d714721b4602d83988c8737c43858845041638c44278cc70f423a5c1908a4115821e7466784231ca20fc41ac891105820f54060816b039603140718db9071e0da4098839100b230c45df959d10aa08ec3e994f91982131454f87970f2a040434c80e10b06))) (q (q (ReplayFast.packedGroup 6 0x151c6d392af065e4a6a1eacc351c6246d466743d18f4254d2178cda704b505860b082f0878f1e9c8f243a78b121d621bfc1fb0eee5754993437d87622802178ccbd1c623ea466742d585560f9a021ce31199e0a7c117816127f64824957804324460ce42a3842f286d0a7e7188ccf10ae08be7d48cbc818f0ebc6fb40c1908a3c2a047c66711b23902044c0811f4a38fa021c6330d2d00261da9544800b24441f8891f06420cf46f88e511c621e7406082270086333c0048c35166a4e04a498355197a038c0028f5722ce306c644866b12b6334c91b40059ca20fc4190879d0086002459a835501c638c46678c35292632f40608229229a0cf448f9381178200bc11383691be236c448880050112270482d8a9f018e24b435d808e818f26ec87b40898d0a13a435f892d108a02246448aed0bf902267468c34800b39441f883210f3a010c0048b3506aa038c7188ccf186a524c65e833d123e4e0406082271be224440028089125a1b34047cc8912b646c2044c84d1d7a332a002c79d008639447188ccf001230d4a498cbd194e0fc41908b3506aa038c0608229229a0cf448f9381178200bc11383691be224447a68089125a21140028c8913a6194c3ea8c990f1254da002c02f138a2bac7a68229225a03a454f8005244d0226060802f1ca21e747188043199e002461a914d06d226944fa89c5144a3d34a498cbd067a247c9c0874f07e20c8459a835504522f045208911155644b40748a9f244e267c3ca8ccb053e331442b82d502e90026063808f04e61e747188043199e03040178369148237c448883f1123e0c841e08cb326361064385892b058a15ac4d28a2313ea2a7c0448009001a081c9cc40c78f3a010c18e8e31199e264c063879d0086264c18e822f18360b8e1dc820a845f0c844888e310f3a03040218e5107e20d546f88227199e08bc0cac31d02620652117c0e3063a3c2c04d8845176224b460d86af01de32244ad8667197a4e0ca098198834732f40ccc7fd1989065602c8acc819f3c2c037866721f1023e3ce80431c622904728891107e2247c190808f12ce4c6c18e80cf06aa3d5c0ca8c1b290a0f42067c79d008638c4047831d123e4c6c4b38ccf018f0e3c1ca820b1835023e3ce80431c62333c5208e511be224441f88321125623a40cc82e319660f441ca84212a8a306a044cdf112220fc449580c11482505c75c82070d1a0022021c79d1c62247c021800700b6259c98d80891c6208046188df507720c740d1408980860e941f889111be2010c718800700b6259c48f879d263609cc060820120960224017836906420cf41e0808f19a6031c2de89a313b20c6c33595a4818f080482595cf00361eec238812306362cf40af408f8402247c33a89f321f2573c3dd83c708e102268ac8cd3285a27cc1d3405b9c62001c5dc8043018200bc1b48a411be224441f8870b12560b142b5808900b6505c103808f04e608cc87b8821018200bc6f8870b12220fc4495856b058a0da47a6879d1c62247c190833d15ba2a7c9c0912d1709023e6f8870b12220fc4495856b01820b140178369138238c45dc8321144623ec0048a9e80b703040178df10e1624441f8892b0ad60b141b48043000e02244d28a3d13b638c40988e510642016c511839906aa2a7c2fb9470811338c45208e5112220fc448f8321067a0f040c886cb03320b8c65783d1071e264c10084212935001e02180c1044e29047288df112220fc4190833d12d224ac00386cb03320b8c1be83d1023e108418e87bb1762127c38740079be225a4385891107e224ac2b580c1058a00bc1b48a41064226944e089c513ea284451280c7005209cc5118a9f000e0bc4004800d040e0f3c1ea842502e900260608df10e160b1448883f1125615ac1b4802f138a28944e08a11134a27d45208321046e38dc14f80cf02ea023c0e58bac800f24441e08007011200245d58237083238dca9140c7818200bc6f889690e1624441f8892b0ad60b141b489a513ea3d340218a4106420cf43a7899304020df4511837f153e047c6fa8421282e3ae410380cf0d1a2aac0ba80892259010e7188df107e2247c1e080c7261e010c0148273099e08bc6d18bab05e108be6f8891107e238c448f930f125654542f9802904e61c2c2b580c1058a00bc1b48a411ca20c846068c9b072a42b40e08f41134a27041178b0913ea284471b8660899f031c718891f261e010c0148df112220fc4495870b108a03041138db10d0a133c3d987db0946190c28b91bd00b22efa28bce31123e4c3c01482731be21c2c48883f1125615ac06082c5005e0da45208e51064231f46048517216a0e540e08f4129fa26945848a1113ea19866d48237215e3eaa267c685008637c448883f11c62247c063930f12561c2c0608db101da205c26792ff0f8e145c321c6c51d52303a28bce5107e230241ca81c1045d133e2f085f31be238c448f80c7261e1c2c422891107e224ac35780ed255e205c02180290d0a0c742b580c1058a00bc113836906420e8c080828704be02f41178b8b181e304485a822d0f7a27044ce8a9f0baa302c0958660845f37c4385891107e224ac2b580c1058a00bc1b48a411ca20c841ca90ad134a271455590f713ea28947a0822d053e2c240ba8da9215d010e6f88e31123e031c987870b12220fc4495856b0d5e) (ReplayFast.packedGroup 6 0x391c23b8435249916260588bc90adb011c5ea858900fa15b22c4c0b11792011c5ea8da725fa15b60588bc91012200c5f48bed1d3e41c220dc41b178a0e545e684e981622f2404380850106018402e805f063a264c274851711fe1ff45f482471d224c8228bc893256d13a60588bc9063a026c5ea805910063c145f644d1930610dc805961c899f0cdcaf8441b871e02c45e4820b863a264c10543d5935e08e408843ad90122f521d0c101097a106a1afc33321850c161958415263d0a961cd8731054a38a2058ce3117ea020c042805f010e017403080b1100a23fa152ce7b0402412a0a0c115028108be478832b0c75085e05680af17b2173435896288163017c0438061010a01740418e3117ea133c1178e3117ea02c446f8273101e2f5415282170553467c25f8100854b08bc5e680b107aa3b6c5fc84bf06722f4426883691615094625e8616845f0cac058c05f00c2020c042808700ba02c46bc825100be01840418085010e01740588d79015a02bc1af880d17aa4f1c5f282a513ce26448ea901d178a2f640a180ef045d0a966d889911c6a2fe47f891d5203a2f745e28bd90b965764117427997c21c1c5fe422f9af62f32058c8f9234623d411783ad054a09e45fa879f00be021c030808500ba020c5ba87f10fee21e4a098891112a084c5fe8913060a2f740588e9902224b8c98782a881630a94139822f075a09e43cf87f70fe221e4a098895042622445fe805f010e0184042805d01062dd4489830517ba094c4498bf5074202c44b384e917f207ec21a8e2704f7364c12540b197b2089c058871517c217bc47140b1816202b44a38b2f143224ec71e827b239e45cc1c78115284a2f321d0cbe512da1c347368ba0860b2fd405780b3025a37642f595930e7635b49c38be117ca2f6438186b112da43b213cc79f25f64f1c71a85151e6a2f945fc8bd9074209e45ee42a591ea13dc5ee84f1075a1e7c1178273054a2fd497d93c71c6a35ec5f28bf90a2a2f641d087f3225e084c3e88513060a092a1d0c6c50b961e7c43c889117fa25ac1d04515a03a19b4455925c854b1e7c1528e9917f2190c152925d1d3e1e7c26584f717ba13c426c83ad04e60aa45fe80f31f02174c109919f01fa044430e8661035e3e7c08a80e085530aa4333866f17ca2f14386915d072e398447e42a98f3e3a645fc8b050bc204445f0824104262f348bb839310f2263a152c22f09e213d43cf83ad20f6154c27b8bdd09b209cc5ec851717f221a43e984a30a2614541548bcd072615b404082d305b2231c682896713122ff41528d008adb13dc5ee84f509b201ec1258efd04263e045fe856d1a020cec38187150d5e529c5f0456d80f625b45f281ff1d6e43e2154c8690fa6128c83d824904823ec4154808101fa34145f0866117fa1c546808bf312ce1abc49f451789ee2f742e5879f075a41ec27884d9044e02c4056856d179a0924120808101fa198428b8b111612384c6d4875304f618b412981150b1119861c791088b1313dc5ee84f10f3e45dc7c0887928262ff40bb896916b603842f78be08adb13dc5ee85cb09b21e7c1d68227016202b41c984d116222c247098da90ea609ec3168253022a45dc7c0887917fa4ffc6a343ad9c622fd440583ad17d113464058be9072615b48d143ad80be021c030808500ba020c1178b751c622fd41d68bcd072613445fc890d0f3e2dcc7be8edb108a203c5ea84cb17b215b45858df106d22f442c4864392de13a45f245899252249c1f586af0d761b145f08be503021714a4483e31a421c9446c93688adb1e7c28bd25f17ca23f4274c5c512ce25a45fe88ed11221fb417980ba89a338c45fa83d580be021c030808500ba020c50584ce875b0eb46bd8bf4875b017c0438061010a017404184cf075a2fe494e80e3015a02bc3cf83d52b7e0e3c47e8b131c922dcc0a1810317890f563cf896712d225bc5fe8be511da22445b987ed0fe21f5c9a981091142123c28982f31cf50eb694e80e3015a02bc1ea83ad12ce10541b283b1178a050c4f38db110162fa43cf8f6f17c213445ec85cd23ad1346084823f1f4d0eb61ea929d00be021c030808500ba020c1d684cf901635e21eac38f082a0d921d6c79f01c602b405788fd162639240a18bc50206380c3ea42a58e1a2f92117c22f054a2fd2117c22f0f4e202c4078be917aa215c195907b2a9a3df41e88da7010212fc12080fd25350a966bd822e84a3202c5fa422f845e021c042808300c2017402f8d4b1af2202c47c422f8f4e09cc5a3822f04a20b6c7de429f90ae1342117c273168e09643e884d083bf262c3d3888910b220ec45e856d170643620b0c4bd0c35010e7188ccf00861e84117404383be0a7c7188ccf008634cc117404380860a7c7188ccf1f52452465e4043853e010ca6b8547054a077c7188ccf02c2091411741618bde010c6318c4d000a2c2c1f88129053e0584957808102fe0eb41ea8c1b0202506c07043d59c623d0466743ad9c62333c07f80f71912218460d42a583be0a7c7188ccf2b3a286c0d141df853e38c466783d50f4e222441e81df168e1f5488241df87aa1e9c14f88891076151c41e90d302c24abc6d384cf0636474415285ef0036077c1d681db1ff5133e1ea87a7053e222441e8161255e38c466792f9099e03f488282150fa9133e44487a71076)) (q (ReplayFast.packedGroup 6 0x2e9c2af8bc1100a2e3c4c0849d10ae2edc3c9886b0ba62a5c57e831f0c622e4c47886e08c63091c1d79068893b12745de87fd175e20145c788031736157c5e086d1174e18c45cf8e97237a1e2446b824717261b842e991068dc312745de855f178200fc0208a971536001456a8b970fce21e478d46318c4225ec35d8a971b622b2425187db048e2e4c79d800517162e5c94b831d0862018444b9407168912763fe8baf100a2e3c4018b9b0abe2f04310803f008225d443489351efe1e2446b8589173e25ec54d8ad50fce21e44ae919b12be22fc847859d093916268de82451da1157e3688ba70ba600fc01e80410e2a18c454b8a9b1b6237c456a8e43176e38c45dc8803100a1ff45cd8b8f175e1e8442b8a1b1d2e2e4c5cf855f177a262c2c4455f922a174c01e804112d21aec7cf9291069a24aa0cbc009121e25ac35a908712561a4434982c70abe065c87b46d19c622ee43688bab01aa2f044b68041007a1c343178a8516261ff45d7803f15362b547218bb710ae1e849fd8803100a2e6c5c78a1b172623f47a0838f1716015418e95cf177e550c00d81f702463e74848907b20b11b467188bb901aa2f04310803f0082200c5cd86d1173e25ec40287fd15362e3c5d78ad51c862edc42b8f0a8da338c45dc8ceb0d2f1ff45d7468d8f4a1e8c8c946898656099c8f8839d239a2f1c9a283668c87447c62045b985660aac0c181790a8a02020efc85913161a240ef86430b7224da344c98b1c6a39a465c46439c6a190c639466d900230c2321ce350ffe33022dccb831316216471a85c10b1232e40ef8cc1100244cc61845898f423dfa2b6cee107e22c8451794fa8a031c5425c44e98fae123c6a8441b8d9a3fba015c00900563bcc0294009801223e21d6cb0b161237c46d4909f1e5a351a1b4c8791eca2d8a161c86917064fa212ec655099656e45da421791ba17ac0d8c2130fa905062de90d70ef903ce37492568093237402440b38b8a418c73d809b1e160c7444b801b03f6585c0378782816325fc5359065112e3e12057d5b9245502b6123836511be38ac197408b800a3742043cf0b2bfe02164378b828107101446d90531f1e24da030c3b904b9017e0be808080130eb45e681b101622f240568bdd00122f94336805f12ce25bc4b68bf917fa03cc18e8d2d0836085c5e2405f8362022a02ec8691a050026041808500be021c02e806101622f242748009015e133c47f83a30a022fe418e89931d223c2c2c487b0815f02c45e483a317aa01644018bed04ce3682004c4e901622f240578bd5100600245f640af84020e8c33a959f00aa433c4a18123231202040db81b92aaa006c2dc91112b5502b61618be511ee02c45e483a3075a2f340d880ad015e02cc5fc896f06d223f45e88b131c424a9c724814081670b0c5f281b10ada23f40598b128adb0b0c5f288f712da2ff4a4b83c91fe50da60d8896f06d23742161c083010a017c043805d00c213a40588bc907462aec47f83ad179a06c42b68bf90b12190c19982c317a22ff4003c00712d23742321c0b1179223dc82e85eb070e0e14095812d04c6409400d84f90c8e196c4018bd48b1313a41d68bcd01622f24210842b086e573c5e88bfd000e25a45969021063a264c86a885717e115b66c784e88a0313a40588bc910062f544348f0a89d3021c042808300c2017402f8d7909d202c45e488090ffa2f5419b8bec89d3017c0308083010a021c02e8d7901622f243fe880917da2f541338b5f201e573a13cc5a72b9d02ce55c80af0166262c13c8bc50b121d7213ccab91c920eb45e681b1015a02bc05981430eba03bc3818bd91fe61b8413c43ad81622f242b680b1179206c405680af178a13a45f283ad17d2115407181431c922c4c92f927f17f10eb61d68087010a020c030805d00be14040588bc904ce23d48f891cd03c6403c321466d8e0a1c34079466189e63c5c32382390bd5190e0588bc90036573c8ce463b9226252a20dce2911e210dca4b895f280e0f4e1e4920c8363106c0d88bcd072a2f141e98bf9131602c45e4831d071e021c042808300c2017402f863b17aa0154aa18f0311fe1ff45f4864310d2231cb1985c11706580a321d4b3231918ee4c580b117920c74283880910062fa45f6886922661e7c78094e88b13021c042808300c2017402f87031fe62ff4386870717ba2f844088d0b0cc60eb46bc43d383622f341ca8bc508362f941c7896f0b122ff448586430e1a0f4c5ee8bd9254e1b145e883f10c75190e20d8be503622f344b7858917fa02bc059875d1216106c5f2896f072a2f141c780b11792021c042808300c2017402f8ab7156a2acc49d80071b522f444a58947006a4a9c21388ff17ba294c4f287e324910f4e381870d07a518ee4b780af01663c64495458981622f2418e80af016625044c08e292c0603cc38183eb0d6a243c7c4892a836316244a080f31302035420d8be501622f2404380850106018402e805f03620cac75f88f1086e39cc6e38d4923e239145fc88ff12de2ea435a86428b1302c45e4831d071e162431d8bed04ce4adc781900f00b118ee5fe80b117920e3c20d85890c762fe4485832b17ca25b404380850106018402e805f0c861b145ec96050ffa35e2321c41b17ca0e3c0588bc928ae2ad46f887fd12562fa41f58dd68c770c7499584151316) (q (ReplayFast.packedGroup 6 0x286601d8f70942300ec89549f380764b824f2c00900764f5a369c0090da50fee00483fa932f00ec4cb4721801200ec3904429801200ec21444a7801200ec25349d9801200ec78a49d7807600248a149d38076002485549cd80122dfa4e4c0092029271601d800919a9270e01d80092269270601d905a937f002452549bb8076002451649b380122b0a4d7c03b2241269e01d912c934b00248c549a3807600245cc499f8076002452a499d801200ec8c1499b80122aaa4c3c03b130d162e01d858a802700ec0094999807626624c8c009007646424bdc03b1339258e01d8cfc92b700ec0048ce692ab00ec00489cc9267002401d89c8922300ec00489a691f700ec00489c2812b00ec004809491f300244d248eb80122712036c00900d9229600489c0914300244cd485580123d32411c03b2279095e00482569023002401d89be8faf00ec0048f108f7b575476c479d9e5226cc524473789c2219a393c3ff288519e6a9491b71855130633a9376893b0e249478384891749c49c7403f8402198c01f90f8883326042604211865e03e41b34161975224aa067c03b2b12408cabd40418cde010498a405b8cea0804b06404f92da242c3934041865e23840838160807f1714764848b078900f610094c8807700ec02d804f071e12747188bb9007e2ecc01e8b8b072e2e3c04f8518807b016c195803b093a38c45dc879d177a00f40208aad0cde041c9dc9351262a2e8c1f582d91b4e4b042638ba70c3e174c374862d17562a5c6f8841880b7013c1c7849d1c622ee401f8bb317260e4c1ca8b8f1716015419b84cf04ce2d7c1088678809f016c067849d0fae2e8c3ce8bbd1c622ee401f8bb3078e013a067c03b007e2ecc24e805b1746394c38187d7175e13dc7188bb90f3a2ef40678bab12de1cdc5848da9161637c48438ba701aa1cf45e0890b128e21e48b0880b171d016e0678bab0e6e016c58440cf8e6e2c243a9849d007600fc5d9803d0082199c06787d7160a172431640cf819e1ef45c747378e6e2e3c4088bab019f127401d8667007e2ecc18e89930b8a026ca0981fb019e20868e38784902338c45dc879d24be2ef239bc49d1c622ee43ce8bbd007600fc5d9880b175e1e7c74b96151d3e1cdc92f8baa8e6f127401d86671f4a4f2224ec49d171e0c7401f8bb30e6e00fc5d98e3117722e6c4048baf093a05345c7449d893a2e6a02dc75300b51fde19795c48fdb53a449f831b1da11f5e7188bb9007600545d1803f17661e7caf547bd975e38c44058bb88f3b34b401d449d9c62203c5dc42118f562f1a09fc4f7074635dcae38f97160500ee24e8e31177204fc5c5803b171e00fc5d9879d175e08447a0880917262e6c154c267201e4ada108c03f176600ec5c7879d04222eac5d7849d173e2c2c5848df10ea60aa44bd8b9b09ee0f1c5db8fc1177a262c18e849f074614647cb8e932a111e7624e803b171e2e7c01f8bb30f3a2c243a9897b07462aea3cec03f17661e7c7188bb9027e2e2c01d8b8f1e8223f45c9838f2ad5084624e8e31177204fc5c5803b171e00fc5d98baf04223d045c988091736145c04d421180762e3c5cf803f17662c243a982a912f62e6c108809b0e5e504a24ece31177204fc01d8b8f093a2f0401f8bb312ce25a44b68bbd17560c74043873780b23c12370c31d2bf90aa67188809177104fe01d8b8f1c622ee409f8b9b10122ebc01f8bb3029b1e7c1338e83076a4b0ca09413f807e2ecc01d814d171d00ee7188bb9101e2e6c4058baf0e6e00fc5d9879f093a2f045cf82a9171641ec01d88fd12ce25a44b68bbd175621a45c185c5127e231c18d8eb6807700fc5d9879f20f600ec01e8b131c9204fc37080e305e22e4a154c03f176609cc7188bb9101e2e6c4058baf0e321e7c3bf833505511dfe47a8dc7282645b238cc79f0e311cde01f8bb30f3e38c45dc839707262e2c5c98719865641ec94594008dc300ec01e921a893b12745d1803f12aa2eca108c4f70422161224ec621173e38c45dc897b150a2c4c24e88fd12ce00fc79b8bb2893b38c45dc803f176612741958b9307260e545c780191715127621b838f007e2ecc4768e3117722d7c1c38385171e09b41cb8b8b23422294a0d41a9886e06a2152c9830549016e01e80410c5e4a8c38688eb178100fe24e8ba3007e016c7f88b9b100e37fc5c7403f9772016c24e8ba3007e2f047148697a6f20f2201fc6e1093a2e8c01f87190bd61a5c398c8f70752383a38cc03f093a2e8c3318cdd09de13cc0808805171e573c7ff403f807e1a5e4028b8e807f2e2c34b8b93007e016c4b4896d177a2eac04386e0807f0e5401f803b007a01043fe8f41175e2c445898ad51c92390c09f8bb701de1e8442b8b9f1d2e1b864018b9a8d2f1a5c123c247273602b61d78247063a0a3c81f8da7082621ac5b987db0f464b7c26480f900b1016e02d8b9313222ee440188050ffa2e6c5c78baf048e0ebc0568da710d64312368c7a31f95157e32a8b1680b7016c4c08bc080b726445dc849d1746016c1ca839317162e3c40183771735016e4c88bb912ce12745d1803f00821ff45d7899313162eac5de890b0da22c2c5888b0900b62b546d48b971c860ccc5db88f70abe36b2368c9911cde2ee2318c4c50201157e2f585e715961c1c5d3449d9c621b445d385d3220e2ee43fe8baf0da2) (ReplayFast.packedGroup 6 0x574459f852b074a015a59fc38f0cce4e0498d95cf2b42318459f91151892339462f4b3f91fa2c7458583eb1be20f8459f4e478f3e23d4b0984cb28ea3b6c133826d2c1204447d04e4591ea1e7c27b85eb025a04ac25f95250941390626581111c7f090476d4e378f4a438a5e0c111178138d65898ab91bd612a456040cf9c7a37ac0674dd58dea1f620ecc31d08de375494b81d9282538be5858a9d1be2246435a90872b16070a715c8451d2d38a647691769a730c9408b80e51ded162e4858ab716422cbc8118755124e24ac2c585651391338e3378ce297bb23c469c8e28932324644c84afd9d3e47224c8ca81132124864ab8d1f0719003e64285cd15f90006007800117b9082610486bf0d762d74450420996ca31ec36688a080ef0c744c98c7b08560e8caa2846f181a2d0c1f590f303820d6c03b8e911939081e07783951ca236c42ff82070d9a18041a28a9f0bf6082425b880f046d081e466892106a906565718e5118f638c465180ef101232741ca88cb119e234c2e785d11ea242b41ab83f7040e36c40ca4207844e2d9425184ad0fb62294036884510ae25ec53b8ca1040e20b4419859124d906567288e3119460e5463d80ef16ca180430288d30b9e174436686cf06ae29546138e5101de38c4651839506ae089c2838194850b16f42e1899328a6369c6ea81d903fe02ac1424e279d5e575445e4e038cb6380a709c201073e0ffc215899308e1380e47b84f71f2e52942f5812b0c9933e64bf8315115e587246dc8db19f137fe78595450cfd2f1618d95a0967b1e9446f8b4704962cf45e24df58996199c2e280af0a56091402b40af8996199c2e28fa5015e4fca0f7c1ef2a86006a35cc5330d721a426f7c7310bd537ae5898ab9161236a4af94ddd8736170c2de95cf2c4126f64de8eb69bb30c74a2348b988da22e423849ad95462a746848e3d156a26b26ebc993063a542c94b4dcd985a41fc6174dc9955e21fc65f4dc3848a46f26dcc6c9109a0ef26dbd589158136d606894249b4754449af4da18f561ea407c8b4e9b1306e43c341f983f2048c0b34d7b803616f439593fc9aef008ca3d4d7394ae492a5eecbdd096d35c63d0885729b1353e3838da914ae252cac48aaf0d26072c5604d4981de00ea6a0cda914ae49d2694c3f5133928ee54b893b1b622cbc56485ff095628ea576cb2f15da2cca68ec18307c50c2672a830888ab115493c4d0b842609c2222c0a3088a40da2f4c7a30bd223bc9ec44918f4612443e94d0390d6538250fca1f12b533fe0d6961899fb03a40788aea87a321741e84cf59cc620fa675c43b280d33a68aa911d18c5119e082846699cf0e8c19b826724b1338e2658e970d1b237434644678772119a2dbc5c10a5513d627a9404897b048c86e41ef80aa0ea42db8081045612f478e825f283607ba2dbc4c70b6e14aa66bcc2719ab38c48c24ccfa64e16f42e190fd0035320e4b5945095db342449d8aec97ff13644a84bcb8f4a1e7c5e54bfd968e34a23e5c7a30f4a237474f87cb01fe05f430e806f07c50c46188833897f30cb491f4bf5814e028c3a2441d837210741b342c38f3e3a641614bf18f3e45ac3ea46b7953a2a5a0cdc06b03361ada5f6cb831ea91fb673a8e531b06224cab442c390d2262c0d38b8305861fb25f4c299052a0afa5f2cf4b01392f86109849c97bb01b4530449d866a12725ecc101025649e2293c4cb0a4e14ac2cd8dc316ce3dda5d7cbaf0a752f5653788548b1337ac12e8e030b112f46088861c979b177c9ef4bcb8f46506caaf4bc9a0f60202184c93306112f1603f95649783027430c4bbd814e028ca934bb989fe50425dbc61d099a369a1eac8e107a92ece6a9893f1da20c6c9be4baf94e2256a5d6c8f50222177c136804887b313f41ed426191b2044413083d8975704041b980e0975301ec95882d316e51fce47a87f2974f177c083839f0cb2055a5d1ccb10d0a325caf093731696224426c91509743553c9904b9f873a5812013c8dd004e04425cdcddb2826361400d4b99899a16025cbc7af10812e4e3d187a501f12e1e1998b8700352e3e2ce88c0971708e4063499b834a266a085cb8b0216178467a854f0f5a019c80282ab26c60b748b74b8b821600940c380a306662e1e21f9036970b3c841b0455385564f821b0c0ed124d042e0c3810b281a0ce42178a6c8217042c19c85e103ce07949fa8b7500cd042e2f08339014a2ffc0f393f500ce154c03e818707d2547c10d8faf0bc2061c975861d03ca079c08583610705042e2f0818725d6185c30e81e503ce042c0ad838296ff259c829931a96ef333471b8cb896eb061c1f18a6d0a8e4eec908808096c739dcaef951e967b1e8c3d28b76966b17bc0c486aa962f208c4a54b05909e213442a4b03995e3254982870501aa328a57dc06b057d0b2612082c895f325e4218808295db2ae48bc40cf92d62adc06746f38de63b445c191a695d7258c42a4add9266215234cd0f308dd00260048698959b002487b40c38012451a01dc03b0012030a561c03b001241ca15fc00900760afa560c03b0012335a55dc00928bd2ab601d8d40955700249284aa7801200ec9e04a55801200ec9134a4b807600245c34a3b807600248cb4a39807600245e54a2d807600247254077801200ec03b491b801200ec48d4a23801253f2472c00911c9))))) (q (q (q (ReplayFast.packedGroup 6 0x667188ca3050a30fc17a801907260e546528c27181a573c4c6831d0b7a4c9c0428dd885eb0a1461f8e31194610e4653843b194a25a417a85bd20ee1dd60458c5485eb264c17a88c488770bd44c68d9d118910e617a843b0872006c4c185bd11890bd617a8e3119460c742e28459a372309a17ac44b05ea11642108285187e38c4651831d184e1dd43818e7b194e10ac62a8ce919aa32746b58ca512d20014a984d6b937a35aa3bac31d184e115c22884591c62328c1428c3f0f0a1e0c3ba8ca522d2329c4b49173161600142158c54850b37741cd89931c62328c1428c27101e20144058c69193e32743cf88f520f60bcc6fe8e65886a5882142ce3119460c741428517193e091c7294dd59c62328c4078805101631a464f838b1939337618e83af08dd15e642888a0850b264c7188ca3118a15e454a8da718d20df44078059050a309a5f0c0d31d1d187e2f58e3119460e6c73f91c48bef38c465182a911fa38f448f8b65193654542c541619c62328c61391b91c62328c154854511fa2c2c6f88be10bee187c1f583ff02c12f862e48cfb2c4e198c2798cdc8c3f38c465182a90a8a31ec47e8b0b1b6217dc2ff80e304b517de2a2891f0d5e00f4a8a45458a8a30342fb8e648a8b38c46518c27237238c465182a90c3e294447e8b0b1be20e6c1958be106ca37dc7b6932107d6131ca358161108a1abc6e98e85013a375442280ed0a8a50ea742c8451c62328c1cd81311d1a127446b88f51d093a4e7298c9e9d1b21147188ca304da087c742cc9f0fb2394a5f0ce3119460aa430f8a5111fa2c2c6f8813107363a1412d83eb1b4e0ffc0b084c70d5e18746e988d917c20442742c39b0656442c73286f520f62e82730c39b0656573c23695bd03ae028ca12838311ea342a30fc39b0656442c613861f06ca3a145d08e609d0b3a143748e311946381412091c48c3f0e6c613861f00ae369c7428e8d18d2131c2df852a9d1b38c44078ca29d0b38c46518667237126867b68e050c32084c46c849c8c3f10447d28da70402041c33589a10c3e131c6694e6f865602843748ddd0082264c92b877d03f639bc2268e0520ba097c47b812f070538160888e05178139be19580a1063a11bc1b295cf04724f3408880ca8083080433580f31342369ca24804119a539b61238c269cd3334c8ac4d2b901231a2154ce3119460aa46138d2b238939966138e619c6247146514d2b9c62328c1548c27072e303400c85f7984e38c42fb8ca2936f116c47b81272c4e179490785eb21e21942154c0190552091c64e42a9803238c465188090ffa31a41548c9e897b29fc1d3420b83aa4f4a00cce31194630fc1c98395184e3034105801888cf24344db420b841607be3378467097a19bc0f744bd83ee12f2105ce31194631a45ef820b193d2f7e7188ca3133f200c634420b9012053464e40199c62328c1ca8c0d0726309c00c8e31194607c464f880306ee31a200ccc7b1c62328c1ca8c0d0726309c6458cfb0416326c528899f193e00d462a800529e22cb43c480191d06533c653420b9c62328c1ca8c0d0726309c1c7820a97a70c74500499f99f6322c63d8e3119460e4c613891f19362944a8a899f19424b743c9892116422cbc49594ed07d6329c18e89812c05267e48f8817133e26de2588f90933f38c45288c9b1946322c4cf8d0924821ff425182591939267e40b8b21165e24ac1a6833f158a2a2452c87df09622c6465349219a122a041a18ac48e3338c46518c271d0a303472a8393187e17de407880518d21c6464f42f79c62328c46388bd05ee224464f8805063a309a17bc8c7117a0bdc2d5801b03b6079c3818879194e3f741f58e3119463dcc23843fb83420fea23fc7a12c1511a667f83e086bb11044788333112e48346cb81e112410826231846906d9081e48f90eb17a63e420cacb0b000a315448f8f911c62328c65389691be234fc2f983eb068a0d44215835d17be1b3410489b7032a48f4606419596ca247c7c88e311946329c4b48b0b1be234fc4528a5f11d6284c1a88345162639246d881950c0211fc1034195800a31542f98cfb133e065447b8c2700a63994ae4435d9616001462a891f1f2238c46518ca712d237c469f8e511b6217cc5b2904323c217dc2ff8605239623dc2e78569255222946068a5f032a12da03bc0771616001462a8e511b6217ccaf7835d124a17dc47b92a916864d5c1ab45f7923e3e447188ca3194e25a45858df11a7e36c45848b651916052497395f7158a22941a38a5908fe1e5c4bd435d961639447188ca32bde01dc48f8f91194e25a46f88d3f16121d4c6d485f316ca24ac1ad835317be1b3410480e30bee03bc5a1832313be470467e8c8b09c63ca469540779616001462a891f1f2238c46518ca712d237c469f8b090ea639446d885f307ee427c49582c50d5e2f7c1ad80e30bee2d0c8e08077007a08041d28c8b06ba31a272ace3111fa328a729c7fd1939392e4b488fd1612242c4ca95f715b9057e1dc80f702bd2cfe27b85eb0ca10e2e47a879f167e0e2c19b88e29bfb504c6fe4e478e0644648029460967f1e7c2658b3f1c830cac19a919e967f23d43cf838b11c51456a09917687172364adc84cb28ea3b6c720960922ee0e2c5a385e102222384113879f1d2e211472388691112069c28a8f811dfa22ac45688af25ba) (ReplayFast.packedGroup 6 0x562471a43519c6200645288ace832b23bc4c0801909624a7ca4a881706b901de48f846706a238c465180191936058461f8a510552497c5858db10d8a37c420785f316ca249c49583f70a8a33ec477819500ed0d467188ca30552006464d925f16262ae45858df11b621b14528891f02c230fc2fb8927125615a430292e706a223bc03bce3119460aa400c8c9b24be058403b8c3e8bef232c7c892dd0bfa10c473387032a7915166d88a9f0bfe1e5c3ca8cfc881f233470f892a86d70ffc196836b06ce0ebc12641619686052c65388f519aa32942078bbb19420cf400c8e312b3a309c2a281610bee1c0c88c83c71772187c3418bc10c8d2eee2078bbb19ab2d0c20a8e3119461a24613880b24fe32725ddcb431c62328c00c8bbb1916205c19e8c9b194a4b7415488fd161236a40a58ca7223239f42fb842123e21512207ce311946006464d896712da29446538ca5082a40cc20795750df206e49954bd5909e0fcc58e48ef91de26045ea906107912f564c0902a978f34b463d4bbb97722eec5a18bc1873623dc27f84fd04da09bc8ee804528492eee5a18bb911ee38c46518f9704ce09bc2f58c27101e202c6348c9d1bfa39148278dde97730cac47b8b411b3e573c5dc8b439c62328c64f87fd100a39b464e4b4187360cac1c24a15884238c4651838d002e377c1998c27187e56cc62a49618bd60accae647b792da53b2042c2ef01090cd619a84370f6d0cd63db8421142a0cd464f87af1c62328c6538961056634b46528acf161236a46a38879107a215c7294acf855239524b0c335193e285462a8961193a38c43fe8ca28f6f0cd464f8e3119461edc7294a158032326c7188ca312da29446538acf19491ede00c8e31142a259c52887b7194928563d7802512c2315480493bb035a218c10384cd04b125864b089f79a5a32924b0ce3119460aa46e887af000a30fc12088570fb21334990494d835a008219ac14b0032326c7188ca3194e25b44b08421066a32947c882a911fa2c246d48d47129621e488c920f1f310cd64b084211c62328c00c8c9b194e25b43d7833511fa2c246d48753004a27dc2e48015177618a44a684d910f23e6219ac38f066a09b45e34961994e1ebc01288f5066a2c3c1368115070a0e3c5a08ca5142a315477282b312c12d067188ca30032326c653896d13ee172400a8bbb243928561c78e311946006464d896d11fa2c2c002839b187d11160f084448297052c3a3d37118a9052e7188ca3003228546528a51055223f4585814b187e0cac7188019142a329452882a911da381c3a38c8b0e06328c21b8ddf16be04542a2921f18f5285621b897921c1260e44890fe92c34bdc44f48db839e074c8e748ad9bde52e23f7c3ab1ef91dd6096865084a304441288bc08de30ccc85984d199fe0fa21b4ce3119461ff44048c9f205231a217bce311946202c3fe8c270b62327a142c3a506664682103d4332195006600c8993050a22b43788ca509a21abc10382f70f05081e00c82071b96329a103c019050a1bc465284d10d5e081c1548e31194625a417b83688de322b4457899310de354c5c186f103fe11cc3c18719860616e60f385ab0035134600c8285115e264c7188ca309a225a46538899112e39ec00d896100de585a268c20705520a144228e31205e328a17bc285003238c465181ff03f63a7ca098e92850b264c00c8285187e38c465184d118d23c2c61383930b72329438c86af100a375464f8c7b1122329c4b4877505ee50b45a18d5a85ef38c465185b9194a00642688c691e16309c4028c9f1122329c4b487190d5e081c2e2899310f21c0c4a38dab05ed1dd62e48cfb142a161238cc4d118d217144c994db181a16e465282071e16309c00c8879050a30fc7188ca3100a327c4489413194e07ec4b48783202e3d022dcce31194613446348f0b184e202c2dc44d19c62328c268880919391b864c990bf17d913464c980191c62328c1428c3f101e200c6138c9f063a22443709413118e329c65287fb12d20aa43ba4149863a3a4200cc7ef0292328442b80188293052400c443b8b8a22f200cc01909a21fbc6eb8c27132638c465188bd0b8a46e20a4c01909a21fbc6eb8c270876329410382a9132638c46518285187e2d944228e9f032207fc2398cf9194e25a440788051baa31a464f8c7b0f3e39d40a48c8b0e3257dc58e8b0b16120fdc6f88ae31b521d4ca7f88551142410c79489d312b6251c4a4808585ce02123f7cc9d1c62328c404880b18d2026c61344d19c62328c26885c518d2202464e8285187e10ec65284d10b8643cc62a8005161617146348993003238c46518803101e327c6139545181a3d044b48b41194d13461f5843b194a0aa44c980191c62328c1428c3f0fde21142688c9d1d3e100c62a83b712d2329c67c88c489a310ec65282070552264c7188ca319aa309c58e8969194e236c268443b887616e66c78c9c8877006421d89930b72260c74d876d117611ca4c1c5b9132600647188ca3137a24fc6a981ff08e60c74417c80b184d16e65c185c310de48c221dc99308762e0c37785c310de1e0c23188c28877264c21d8e9b1aa622ec850443b932626f449f94891aa5017e15882ab0b72006c2a08f5b00bd10e615882ab037e006c2a08f5b00be503a17acf9b134d0216416882f0f3215742c78bd50a71)) (q (ReplayFast.packedGroup 6 0x58461f8065194a38c400c8a5119460aa403b8c9f029623f4585800518aa2c246d48df119362d9440b814f194e3e4485a81950872427c1fb88eb15ea0cd40e389bf13b1071e03b8c9f0296058461f8065194a38c400c8a5119460aa447e8b0b000a31540a7820710ae071c64e43358e2651944a34207803238c40328ca514a2328c1548077193e052c47e8b0b1be2058461f800518aa053c6538439213e0fac2189515066a22243d3883b040e20f221cc01900ca10c4a8a833502c230fc6528e3114a2328c1548077193e052c47e8b0b000a31540a788890f4e54647c88df1108a20ec21c84eb193a0e2c73184b08873058461f8065194a38c400c8a5119460aa403b8c9f029623f4585800518aa053c7c88ca70f4e2224422883b161236a42189515066a20f421c8c9b032a37c485a881716ca23ac5668a5308b217de21389d888b3058461f8065194a38c400c8a5119460aa403b8c9f029623f4585800518aa053c0e3cf91194e2c246d49589038e4462218c077193e052c0b08c3f00ca3294718801914a2328c15488fd1616001462a814f111237c47c887a7124e24ac42283eb06d320ec41e82b3040f017c747419580ee327c0a58161187e01946528e310032294465182a911fa2c2c0028c55029e22247c887a716262ae46f88c9b0aae1b2449388450aca20ec3aa8f75223223cc3f8414f886225920a5ce31003201946528a51055201dc64f8161187e328c0a7814b194d053e0ca814f03ce38c400c8065194a294403b8c9f02c230fc4a08743040e31547a78028840f00644a0874300ca3e2c0a781bf0e0638c46528a5102c230fc64d8b65040e328456782f796162c246f88da91022251a103c19500ee327c3cf814f03ce07840b088572776081c44483c710764d2cb0793eb0fb5065664e814f03ca079c7188077193e328c4058809184e46bc634414f803201dc64f814f032a1d2427f85ab06d20bdc64e4369803206543a485ab029e01dc64f84ff11e645420cac077193e053c4798e3119460f24453819526da3f3c22c419580ee327c0a783c9114e38c46518c9d1016309c1328368829f38c400c8065194a29441548077193e328c0b08c3f0e86052e47e8b0b000a1d1a032c077193e006464d8e31194601944b6814b194d019603b8c9f00ca053c64585f70c3e079c7a780650bee187c03b8c9f029e322c0ca81610032002c62a840522de2d1c505461f80ee327c032814f1916065447980190e9213fc2d591508bef01dc64f8065029e322c0ca8e311946006464e898b0bee1d2476f882e8bef262c03281e703b6389466b41c7878e34aa0cad05f0791053e00c8077193e0194310814b0e8501960ca8077193e38c46518161187e006464d8b29194e0194645814f0726309c01a8267223a071c2fb83b52b9e32748078d2a8bef099c5af801719de04545ff41c7838e2cbc49d8077193e099c47a8421142a2d7c08a909719dd071e03b8c9f006a447400c8c9b24de39f443c842116be237c741414f80ca322c03b8c9f1652329c0ca8e311946058461f8019193623f45848da90ea6053c46688d3064239f4ac48f29132a2b020a7cbc71c62328c03b8c9f11fa2c246d488f500ca322c5948ca7032a340426c814f19424bb480989470f1a21e48a88c9c829f01dc64f8b2902c200643d3959d11122164689800b1f3220f462a805f160d01967188ca302c201dc64f8b29194e065400c8065184e002c62a842b066649545a38a0b238901967188ca300ee327c2fb88fd161236a44798035074604fc133911d1296071c2108a1500b2053c032419580ee327c00c8c9b1c62328c3818b29194e44642fb896d032917de03b8c9f11e6058461f8e3119460e3c1c98395184e303413381271c1e4b442f5920f0ca1071e03b8145193d0656696816100ee327c3818019165244640ca81c70c3e32747a7800b0bee315230fce31194601dc64f880b184e04fc69541c7a5da38c4651816100ee327c47e8b091b52329c00c8421129221e4ae784ff085616c40058c54832b1c0c03b8c9f0032065488c89792a6506563818077193e058461f801911e6187c653819518aa071c014461f92f22b1a0e3c8f30f4e099c86d95cf16be005c080812d113e4a120cac077193e006464d911b080a10ac19990090bd63fd203bc1c7085601dc6528195038e00642fbcd5f1316101449c905321b233cc9348220881f262c202843115f234c44af920d238e22bc84c41c79c62328c7298e311946006464d81c712da329c401840f18d1071e5ef81c7081f01dc65289791c62328c4028c2710d20c746828e951705071e0ca8077194a058462a87dd0032002c0e38c6910be262c434831d1abe4a5cb198e9506062e0c04095c3127d0d464bc86f300b9071e7188803194506564fb807782c230fc00c8e3114a201dc62a800516162b3a03bce311946394c0ca8e310032294403b8c7b038e0d445848da91946103c4cf454585d62b02103c3350f42215c12c84c5099a0ce4103817d2b8112c63ea88c1063a092a233c83b1cc62302207cca70032132c12c8dd31942446483f41c79c6200645288acf00ee31ec7188ca300320654357840f14a2247c7c88b0b1be224ac1f591190e0610ac56f88f7100a309c9e995c903ae071a207c91f032a3e4465383c11c6200645288c9b06a22c246d4894b06bb) (ReplayFast.packedGroup 6 0x35422086f315de07941e481508087110419988f101aa010c16790ff02160c44156821b07920e345778151874a04ba085c441066623c40a8838d0216420481b410b866611044788151071a0e1c167949102160be423083e0821723c4199844102a20b3c87f80430036169c2ce815d07c206b48a88e9f0215057616790ff0086006c2ce85a711e20ccc2208151216e4544085415188820ccc06a815d1c620454167949112ce43fc3818043199a110419980d5014e1bc417c82a315de0e3c2a992ef01b2586403e81af0aaa16e464b8f4b243e05449668c868b7338c466680d500321cb42f48641024e32c462583db1832321c0778d0c8aa723c419982cf2922035422080a70de20be482a42cf8086110419982cf0aa616e481b82fd07d116e606a961900f606b4835840a8aa7110419988f123760e32167c04308820ccc06a82cf06230f844a683e8859f010c17e949c85030c9422c40438882035405280a3008607940ee86f121fe52345c3889f044622ac3ea404388820ccc478838d008643fc4ab81e11a3d010e71888f1066611041c68ccd0086547c12f8b0f235630ca021c0a50666009422289812919007e00f92dd01aa4ca200fc01f1f22222c02141598672347202fc83d00be20ea085c387071a09c414088c080cf03dc0704043803e4a7c7c84023a546325a00fc0d5148a007c011833903120acc3d780431086341c2a690f4808703545228159003d008e06a8a45003e061c01195d52889008e2f6854f0f5a0354522801f030e060404080230d4a575468a402381aa291400f81810d3e3abc957401f81aa291401180431b9e153c00f40439c6203540118067121617b42a786ab26b64c6c02140239c6203545228339059e008c1f183e728ce0aac2f78d2126b64c6c2a983110215154e2f781e703c61ab4a2080e08047035452282cf0046242c71880d521e6010c2a3931b1a9a1b6459a4023859e035452290f30a8e353401142cf81aa291419c82cf0a9a20e483b83e8859f035452282cf0d5a1aa42f782b3172e01bca3342cf9c6203545228339059e16ac90c85ef166a1abc9ad900526361c641f482b10e7a365c070869d0623242c02142cf855629b41f3830305ba210446e85b90d59007ea2285ab0f5a0aac9b182dd07ca45bc181801e82b3061caea410b81aa2914033833902163bc40c48022821729140dd81af05f6042c00d406781aa29143d6854f00ce009401140678302061c3de402381aa291401181590aa6019a0acc5ef26621aac83b85470a9e0ce4a1b4067990e0354522806702b2042c83b41599c620354522833913b223346668cf107c6312c1f5886128363062033c0d5148a1eb42a78dcf142a079483b82cf003d008e06a8a450cba0c442a981590372019c011832d13b1154e80287430dbe154a188c65d0bde0354522833913b2038403390050e8629b2033ce3101c61abc06a8a451196333464389f70bfe356c7068db120ee2c2c678806682b317bc06a8a4506220354522833302b10b3e158938b0afe4f820acc0d5148a197450a90771b9e27640ac83e905621cf20acce310cba17bc64b8c8701aa29144658ccd01c21eb42a78dcf0e06285483b83e319e20b3c0ac84a1150a136458980671a01285606a810a93ef035434e49d99c620354522931b26b6042c83b8a6c8d3b38c46438ccd192e038c5628db1161629144658d5b28da019e7188ccd189645cc033811e8cbb17bc06a8a450d56151c2a7833921e63482188c33901c105662f787030d3a18a426c8b8d06220382085ce311f22334498c8ccd27f641d4668931900cf38c466888c9148a3e4403395d513b2006c666959d19864fec70a40679c6256746618333199a028c21f810b030e197464383e3277629b4381872903ca1cf42f7931716ea484464b80671d5e02042bd857702b23404183838f15360e0c8bf8ad504a620ec43c87e682b338c42f784d928162e34290852501c2056433e49d9856210f49e849bf9132006a2edc8910bb5267e7188b7918be331c0b8816d08b1149e337852692f302440ba482f89c2174c7c641198ba620bc540811915ca257a4b2c0d50031257e4168be9105524e646f8da084d309a41e248a78f5a3e1a44fc2151601217e50f829c90b345d459640cb8afe032a417c5d3297618aa3a3c56f0c391d0e2f090772662153436f90050d5a43cc155871907ce237c5c4415da06e586403d81ad02b91bce10d84d12119187e3cf93648a670ccc7fa44b19c62317a22cc5370a662baa22ac32b071240b493c443991422b82218c7af20f10aa647a8333130a3fd43d587a92a3e04ac6f1838c82b7049c19988f323be194427e901f1e3e0e34587815b1756060c5144207873e0cac59392fd1b0d071e3d2879f11ae2e4ca0d839f08a90586473895a829f004c502414baa7a12d203bc7a323f90196192897a803301dc64f814b0032381c653401980ca32940a790eb1942058461f8e310032294465182a900ee327c0a588fd1616001462a8b091b5225040e388812b12351c88c842111e600d4613880b193a1e7c5cd8b2b025a2c3ca8f41c78032326c7188065194a294465182a900ee327c47e8b0b1be2058461f814f21d642d45b28ca11b7256140368a7f1142001462a8b1315722c246d4819501221c4c956875d006a16d44078c26832b0bdc388895a829f))) (q (q (ReplayFast.packedGroup 6 0xf14456490f8e2a243a0e1c96f038526de01289b680070c8c001404f8e1a013a2fdc8d10bf52c062e68ee8844301ec1104abb80f62ca202fc43100bd1ae648c86b89357237c58041c78f46071a207c8ef081d1d3603d95048d0b1a143a646fd8d0a1bf23a4c6850e911bfe34286fe8df31a1437c40218d0a00820c6c68503191bde34286f68d571a144d545558d0a15522a8c6850aa1063e342818e80331aac00c46a78d4e00620c2c185003106260c4801882ff05fc00c45498a92006236fc6df00311b8e37180188dcf1b9c00c46a38d4600620bdc17b003106060c08018830f061c00c45438a860062372c6e500311ce639c80188e531ca400c47258e4a0062391c72300311b7636e80188db71b6c00c46d98db2006236bc6d7003115362a680188e6b1cd400c453f8a7e00622a7c54f0031151e2a380188bdf17bc00c45e78bce00622f0c5e100312aae48f801f216928ee48f801f1255246e190891a83bb1b240ee490f8ba628ea0e1c90f0385257e48c895e936f0e7c4db43ad92d20eb2485c90b1575000e0018aaa96ef1e7c89441d9875e07625bac02517e1232612c8ed68ea323243a84b65921e481a4f2cc8313c921d6197887496c70fcc694490d921a2f525afc43717b91f2e1d78e6e8bc7237c3e5456d864215b20c5c5e303152d3e1d28d7c968723d4a0f4aa792d257da110c1bb0441245e48b8aa6849f04041274b35803e5572594c2dd1f892c9eacc935c80cf17ac03342cb859638ca044c667011115862b0909a8d73173435c4b0391ee2f62561c02d19f9295647a8b9a945b0404add445b873e116a260c4c10a41018e0318ac2913b1e9c44e498d8d423afa017c02f14a9105e4c68416806300c45164b018f3e2d3a508c03114212be61e291c28c1f10cc6d741c7865e071a207d051081d0a16ae7828480830ec402042618bbe0982305c60b0c1d1c9e19687268093236402440b3930202ca57ac5df2bd52bbe19990b28ccb19543324aeb87365092570c8932c3509ae46c826a959f1e7c7fb4ac780de561a54dc66f2bc5021e4c6808694ff23d46c2456f91263a2224ac56f092929ae1d792c68c1b1e94306430d80fe0c322afc5df0abd294e4488e2894a323cc676470f8e1e18fa221c44307912916a3b84b0943f52bc2584a15a95a0f4a504d4b109a127de83a85be93b34414a834513891e144a08fc11f0c81256602a867503f2256224dd41309352566133805512b1260e9ba80428d4b1a9400c46a98d5200624acc3370c9e53e474546ad8d5a00624abc8031871126e13388f50b6245dc741849b11be093a445cce3099619bcadc8bb51d3d09be46f88f70f5609bc3d4888a929b1e8c3d2812a9203245c4a548cb862a2302445c12b0719019ea3d806690eb020407e9347269e0932421ce31248920e67188dfe801f38c400747bd9c622dfa3a1ce3116051cf67188b768e5b38c499240099c62002238cce311411073671881cc8de738c4aca46f19c62564234fce312a911a7671889588d0f38c443a46839c624fc2340ce31277d19fe71893808cfb38c49b0467b9c624c3a05ace31016919b67188d588cbb38c433d46419c6230c231fce31195d17b6718867c8bd338c466345bf9c6233322dcce3118e5154e718868089a338c464a44699c6219fa230ce310d05111671890e4888338c4642440b9c6231221eece31182d0f4e7188cc0879338c465c431184c60a2217cc6110866377c00542cfab122392165cb6d0ffa2dc210fcc4b0d6a31020eec85122ea481c55a925a8363448c2e980c91e262a0c54386928357368c3f8415d8cb20414480410b97ea42e206ac0550cea2a3a066ce3118e61ffc65c4023804632c2058ce3101aa006464a85d31606007c66691150d21010e0218441066623c406a80b1014603341c681ab05f209bc1f083e91b1a06b40c640cd8162035405384410de20bf494f40b181620334a48949503ca39ec1e940cd8666035422080b102161bcc5778e2d0666035422080b102161bcc57788f1019a088c471821503ba4cb444b90ff074a43ba085d037021611a2058c15d11e20ccc220838d0162238c10f937104e102c671880430162429465c866d198102c6199844101aa2c3c81b80df03620adc1f081ad01610ab62df852483631104587833301aa01ec058c18d088a260a021c04306661104478838d0162423420582f9216e0adc03f807b05960ccc22088f1071a0ab428f88dd0f462d8c00d8897171e43fa058c333088223c4021838d0162086c17c83dd206d02c6199844107d206b40218e9f02ba23bc47880b1066611041c681b1055a0c045fa90fe836323c41998441071a1e940d842ad91e209c4448915121fe169c4ab900c82bb23c4ae4404388820ccc06a804309a20f82021c04308820ccc47880d502160bf487f8a6b17ea04ac31f87a31309042e81b82b700f65862021c4410666035406682ad0085033697b8310808723c414880b1021643fc021812d2939010e021810b21fe52544b3833301aa11043798aef071e081408a801f019a23f45858b091be22b8c3a982cf17220572167c879022a035400c9123254632b40ae8687106a1e4c4488caa82bb24ac1f58e81112e077400d40cd9c62035400c8b79198e325488a8b03195e174c8918a9712762a748ba86930d22213c40f8a9f2046033422c410b8666) (ReplayFast.packedGroup 6 0x1d0c83f457787362e7c885860b174215dc0d3802723f61b446818157804e2e7c02b839b0f461bd412d81572462154c29285a90a0902a61cd85bf063e21145428bcf11ba286c885811101522e8250dc8dd067a16fc1ee88cd0c7e38cc2208e7f0bd613443a185ed14360074a83959913f2162c55a8d98943739fc2f5884511ba286c02b864111b20f4c22a880701b616e425f8b66979f211418f8a85073623444668e331f420f4c123864100ae290c2208e7f0da22f3c5d08da70322102412d8d25160a12c407e8a89064e11e44f946d19f4223dc3688b02979f17b440385b9179b17048bd4a438736290a542c39b0c7e1ad436284410bc2290e8858ba1099a187430b86f51d2e2f342a94979909216fc468831f119a07641e4863f0bd2102c19084b1008610aca839599148625e435a86c5088217845dc940f00320fa435381a70a5a0a4438183d31086507483f49799486212420583210962010cacc9507085616fc1ee88d303b20f2431f85e912f22a1479c84410bc22ee4747940f0d4e0fac0d3870310863f725dcc5e11c16187430c84cb098a154c0c487a513092a1619084b111a20c7c466863f1c662a246d88d091b52350c55a8b211dc64a8440883eb128e0f8438187430522179c41a852d0d49290e424840b064212c402195992a0e10ac2df83dd11a60c7c46681d9079218fc2f48e33108a1abc52184412bb22a246d88d091b522ad459084a91dc64a8469f83eb160a3a3c1f08933035e0b84380889f0af61f6a521c6af2b32102c19084b107ba0c7c31f884512f20b3621586df0dc643cca07808107c20b341538077031125e6a83832506460c842df884f11a623347198707109611643488a9d156a2cb477184a91b6e252a425c5bf11a6233475d83f916361bc452b9606909321141e78bcf0961207646988cd0e0e48044a3481b9ae62a220ecc8450f6658940ec83cf0961103e21583e106be4d04237908d2a390ff63728080879f262c84c42bf8c7e1c1c2e689ed12ce4262137d2732495056e2f3815b0d8e10f444a826f14fd07663d9840f2c4a21140ec863f2a0e1c1c5f841d9908a17a4424884b0f6658942078bb9179e17cc3c683cf11ea0afc20581d907f91b1e39c8735003507664c58415060a4cac5ef81d9127e06e437c807f049a3eec497945a87fb541c48984d10b962a0c54291cf022a36fc4898a81165e2a8c31f8e33108a24046b3896717be1ac440d42bfaa0e244c42588490f1a18fc719881d057e21fc44083fd09a2172c5409031148636f4542949f239e22844ce895b03920f5a1fec88110fe21e442588491c6621141fe86c7131627c43208233217a22844ad81bf101a16e45708e752b9e09bc00d46c78f1a53921fec5cd17e10afe40e95071226212c424878d1c660ff415f8bd917ea17442e786c7129e08b45978b2d145e290457190bd07ae01b447c8a7713ea25e47ae4bf5aa0e244c3c68d6697b31e3431f8e3315f50afe489884b0c7e38cc4228423084a2fc42e686b117ba0f745ec8af7057e3d125ecc6b10b9a2f64551806a97e3262c5ef4be9871e0e4478f83dc87fb541c489878d0c7e38cc26885cb07fa2a048188d6715ca36f469e949f0b1a267240ed50710961e3431f8e33108a20744c58afb17bf24dc49a86e517052f760f88641101a1cec2dc4bd981e2342451786030f8e42f2363c63f1c66359c4a789a7165e21546848a2f0d8e42f43e384a693e3262c94b43cf8f66589471985e90c7e1e34425840f2a0e2ee44228bcf10862bec1e989131b2a102c1e78d6713e2267a5eac39107b90f3e719863f0f1a212c57d8913109221142e783cf1586269c42a86c7100219044f8894f165e342451791bf21790f3e4cf829b1316244c4f8894f165a29041e749f1931651543728934879f27c41e74afb922617343588a811ace2a8c211842515f61a425e3c115024e2f1a5e7c3211b2a102a5e3c20d09a12ee63d98bb92c492f06352936f00312eee199863f0bd21344a7683d326ca1eac3d4818915bb40dc5fa86a69037244c43f888110361a540b7816d15b9103e3d99625081e2ee66968440881f103c5d5c8ef09a1267e4008640881f1ecc31f89650d62174c2f489192c4a212c3c686210e861f0456494c71512295c348924b081e12c4193899e972f246454e8b970a6e1a425cdc4e309562fca5cbca9d153e492c19389d69727039c0184b9181c6396a54dc97f2c3924e627d91508a231444328464f8f561ea4195839f2836193c49c4975992e16fc6808c868e7713dc7cb873a90e71e7c27b8bcf2ba51a5e4ba86971fe521b64368a9b1d3e338a436cdf5015e21b48de421d8d4231042058437130221cc4b78c4b1fe623bc870821d188a0e8c5c7c805183921ce350840b10e623bc47e8b8f25b121ce4b286a126ea311c4398c4b11de31042058b51187a190c5c6487396262ae45848753161636c43508c4112ca34b47f988ef187630f410e86b1158a0e944398c02971f0e3c10ec98117ea10dc4788b8f0e8a365c0ed8383070e11d410e831d21c209c25c7c8f1095f10dc4c084ae971b25bc2e98b0b1c5e21348ba4897912e45a25c4c33d072a29140028c18970f173470c92928a2b0ee423b81b702c502ae055851496ff0c84a7349398f3e24e25bcc8f50f5609b4b0946618cb60f14330801a85ff24bc17f85e49653)) (q (ReplayFast.packedGroup 6 0x17a431f80a9002211041e988430c8205c40ec83c9108a09544a08bdf12ce002c1cd829682e31e4c4898e330b9a1c1c3588a8111aa359c57d8aa3084a108c16282c124961a440b885370a6a095c4e78008852f0f4c1958793122618fc1788b2f226241fc3a188f70bce0a5a178c32b0d0e2a0447b85c9052f34bc368425592820f4c0088441015207641e4863f0bd221142df867b0cfe0e6c12a88dd0f4a557c368811509a21d0c7db425587360cac3e984a304aa16e426484bf1b4e1fdc5d042558d8a0f4c3c9891304c2531c26885c90ec900460ec83c90bd2211469685bf109e213400884b104aa0a5c1e9867b0b7e0bc4123840b000a2cb483f90210e8610844a68f6085e3250433f88df11ba071c2bb8a42852f0c7c4a0867b0b7e18fc3e984cd052e19fc19795b10736442a14bc3d3122638cc123851f0816064400288a1165a408455789a284c30f4ca768b2d100e00143208247081509563cf838b034e0c7c12a8261063a147c1fe80ff052e41bc66d429787fa1e7c4798ddb0cee28b400d42559efa12c44a08255048219fa12ac31f034e12c44a0867f013a0bc2008c1d907922114008879f034e3df4879831f040e08564798ddb20ee085412a8a54842b3df488b82151dfa02040bc83e484ab028c0c1889f07c9081e1c581a7063e43cc7be879f085623d45de8b75113e0f940c1817d2826549c04091510b362ea2008cd2d0b7e19ec0ec83c9015218fc2f4884507a6210c10385e1002213443a18255277220741968a4284ab53b45968df1165e2b4c49d884d109e244c1e48e33108a102c555957113da2c145118a19154a0954320881509c2390ca39862e84ab175ca768b3315722cbc5698b2d0f2638cc403802f04aa16e44e88e4319c60a5c272899707b900461e985bf108a18840088641100e16e467184cb1d2e46f432a855f00ae08ac46f87a50dea121683b8bfc80230f4c3c983c10be6244c7198845048e102c18f833900220ff405e81890a462cbc59684851501148e2f08913128e408438184210d4e0f8c36f90f2890b1e4c426884f122637c45718aab160a23e450e85dd0912121445843fd8f4a34ca008c40b109a213c2f98e33108a2b446f8929515560ff4582800d0022281a1fec91315aa2cc44a38713155e40845688ae30f260f041fe8305091220d21fec5e10f260f044898e3315a22b546f88ae31662251c8108aaf0e061c4c18288351eba14b453b86a500da2074555840a860b0b9c42f420787a619ec2df83c90c7e211435a9131165a37c4950929507d617242e984d1060a190410383cf900e16e2103c4cb1d2e46f432a8207167a185a182c6b507a644c45968df125420fac182431f8f4613143e9430596662ae435a87070eb207ac21593d285ff1bd474b42cfaba61d0a108c211096108fe37383fc84230c845cf840a840f177c32a84cb1ba647ec5da823f0a4601fc37e41d183120fa20e4c5e72191046e02184b0816f15942b5856900f23ab456440a991a6234446681d9079218fc2f48e33015204c435b8441016e12c419483210816046c2df884f109a1b140e481d109a21d0c5cb8a97156a2cb495181151ce6541cacc86f683a318fc2df86c50642102c1d288ef0bca541cacc84210e0e212448041c98b7e11044b2959912ca541c31f86c50642102c1d283290262234c468831f119a07444248a97156a42bc5e384a9039223dc2f282ff0bce1b1c4978dc70842378c81083d28393234c46684d10e860b3c315411b89620c8420581c7074a0c9c194844102620c7c31f8e33082a4cac182820715b6038c120821108f2130c4cc89b713be13443a1811b0bde150c3728bc08237234c46686b1158a2a243a98a57239e1a4c0e4811a816f1adc22080a903b20f2431f85e9108a1ef44b29507079e16fcacc86c5287a134421583a5063e2124a7683d3050a23d43cf856f070e2dd405b484991a623444668b2f165a34246f881d10bfe4a841a3840a8f7b21141e7863f0d6e110435880a9287a1d0c268813111a623444668e330b7e010ca83959900762a5c55a8b2d0362473c37bd58909523ca447246b78152234c46681d9079218fc2f48e33108a1bdc3de88492772102c1918325287a13443a18979127a16fc021884f0d6a1ada4bcc1d9079202a437b8849287a1d0c3de863f07d6101487985bf00861ad4a839599034e210c3784849863e12c419083a5081634ec0838da722ae13345e847bd8dee07641e480a9063e17843de84b106420e942058d3b020e2eda3dec9652a0e178437b80a9026218fc42293b90f7a102c19183250cda50f42158bbb165e2cb449d8df11092212e79385be909313440ec83c90c7e17a471988451556338c58285b91d4e258a37bc0a9063e07641e488450dee1b7c16684b11f920c8420546f781520c7c0ec83c90dee12c419083a5081634ec0e38d031b4d1bde35780a911a623340ec83c90bd238cc42293b908160c8c192943d09a21d0c37b8b070b7e010c42786b7ab32338c42585b9160a11644b186910d6e3a9a37bcd2d035e05ac35781d9079218fc02186fd2a0e56640d386f6903b1b7c371808104924f2c153934d00ee027237bc8431039182e383858a8153234c468831f119a07641e485e9108a21242df8979073602a435785770dee110473f8a1b12ca3e84a83959907a6091c0e886d1165a) (q (ReplayFast.packedGroup 6 0x38240f2921481b343cc2e1840108560ccc4c9818d056e036410d849d071a117c09781e50f05063618a82fd1185036620082b7078a086c3c1845f06bd008600888451e4e589424b842b06663a3c1f08021063a0c6c18a8b4721161f52010c42b132611cc23781ff03f60e8c0108b47284210ac4c9847303f607fc28e88bf014e0ccc5a282fd071a0f940c680d88a3b264c86a801a892f10ac4c9839b07fe37dc237824904820c5415b8bf8891b1b6436e961f13264354463907727c90ed64c981870e5207ec35385e70de50e7e2de87250f050a260c3872907c6238435340b78f3202da12ad2690035060e0c181e882f302040bc83e283b303c4246419393260c740fd8e912b41044e24b8192816f1e6c56140a99326376418e929700b258cc1808288802317a405b83d30f260044a838965123202a40ec83c90c7e0ed422085cd0d62044c48f8ff911de2e0c2688743073e531c2ab82bd0a3a25c428388e7166d044e0089507076a17a40ec80a9016e044c28385bf12ca23bc12a8983096115de83d928b1c750956426863f08821ac42e683d30f26246471984d10e861a1ca6382bd154612dc03582548ad71ac42e691fe82270044a8383b503b202dc1e983c9108a16e40898523900e1902089c981063a091c94b9141118e4354a7488992afa006c8cc807d0a9607940f0940711ba237c3d1811301c10ed60ec83c90022541c1a88981108a10dc291831d048e4a5c2e383b5063e0ff486a8899048a237446f854b003607940ed81e12a3e2c3407080ff083d148e0089507086e07641e485e9016e0f4c3c98965123202a4422815b1d2e23bc28ec7430b7220bc268415b91e2260446f87a30f4a23bc5af937904e2056a22dc5d317550ed674b831d14421f4a1cfc63f08821ac42e683d309a21d0c34394c7057a2adc7c68bfb09c213942b042cf873e40fc22d425594be288a0adc045071902de0088013803a541a008c1d90792211400980b70816056c00882411ef9056e05b832b081500460ec80a90bd200442208013016e056c205420591e6544c0968aea82b70f243cf88450fa6128c0ad82cf2ba6244c4a0884509a2172c56494c71512207c52b82f10d2208120adc63f108a1abc36285bf082a24f205bc01303b20f243cf85e90152004412a84b1016e23cc220815b0b9217340e29152858b1ab4353857125690afe19c801b1dfa4a0c0e842578e061ce43638755282616bc46541c596561ce452a415b87921e7c05b88f30c7e056c38187071656179c8a9415b816e21144a082c50882244c31f82f1151207145978b2d15022a7440f825708823ce4348815b07b907161788ab31512110448989471296562443f949f04ae3ce43ac81c5130d02de4228941058a1104489863f1c6613443a185cb016e0bc45448ab304ae2b2415f88230eaa29244a395890612142440c8f8c84af211412b42f1922636a452c8819128d0b164b390992b3109560ec83c900261e7c4a0884504aa259c58f959884ab0954014426593520f720afc1fd02bd09560ec80130c7e211412a896b04c909560ec83c90026004422080a90bd2095416284d10e86172c1e4884520e2102c3cf89130c7e38cc3e984a3076a16fc362882305e2531a1dac79f0fa627c4899898b10f2224c8cc851d17be251c3588aec85e3206458c42c588423d3a12ac84507920954838840b0f3e1104489863f04ca1b1415f8ddb00360ed4133812d002d0afe31f8e3309a21d0c58b426587921e7c2df898b163d09563cf889504ca0c4c37d88c10a261f4a0b8c8c72c6622fc18182fd07ca0f840c088df1e02147a009c8450152004415f85e907a6110412a884503b20f240548011002605c42f4844107a6250410282970bce0afc199842b074623dc1c38bd720ba2534096812b0d8e40dc00d8549030213e43528bdb09410afe258884503b20f240548011002605c42f483d30f26210c4a08441122618fc10282bf0b7e1b14123840b0cfa53c41f88b230ba2173c7ee900715ce1c4c388842304510afe4228bf0845324440048a7729c508164b38bdf2b3105c62f483d30f26250422089130c7e173438386b1001e27b454b8967048e0c74205963323fe0f745e38610802705c425885e907a6250400884410152211400989672b320afc5ef401382e212c432085e907a61e4c42180110882244c05481d9079218fc2158333052e1884a1e83dd058a17342e7801320fe2cbc5968ad315c60bc472188070452024c102862285e3172447b83c904a60e34160c94d11c508a62f483d320fe2ccc55c8b2d15c62cbc5698793108638cc4228e430452161c3aa82578d5e1b1442542299226139c5328a6914e224447ae8ee305822692009c4410b9e1744258863f1c661c4c388825700262b044aa902114ce2cbc5698e43100e164a009c4410ba238cc31f87110b9e1c4c12b8297287a0f74199842b05c208144038012840b0a44173925507c216fc1f586c5200d004e2dc87030b9a173c2e885c90f26244c71982291c862b4457188351eba14b453b86ad0026061c102801b031213cc3d190c684531c0c2e785d10b9223dc1998e3309b2164c90b8a6527b2266420589c717d208a4a6942c58f26244c4f68a810e061c1c389871115ca2cbc2f3902115820b9c40388350a5a355c35286af298d0a5e26887432785095615f8bf082e3) (ReplayFast.packedGroup 6 0x264c0c7893f2c4a0a240fd8201004212c490a80af086e10cc22b9632815f08040ff85f3132602bc205839b0656377466e83651742090412d848f24e21a049c7917f20f502be2f483d30f2608041ee81ff03d6264c49f85bf0be600141f889e704de1df41b9864123b216e405784d10b960bf21b9c44b107109be10083dd03fe07ac4c985c50b8616e404091d906365804320418f815a0044422818f1d6e0c6c0ddc993118e43543bb8372831f1abc05685f3051200444c98845003e58942df818f06ea156490a95cf2a0e07ec9e9847308e20c6c1c783a50736117c1ee840b0376134438a8f3b13522a242588a57066609ba0ddc1fb1326380c0968b2b161e3bbc13d87da831f02b40088845031e06ec2dc43e98bd61b420ddc3d307d206ea22fc6d90dba02021f4c5bd0eee573c9e9852283770f4c4c988c7063a148a0c7c3d3051200444c985e9108a171421d88c7062a02bc268818f0d4222a20c7d42f07ba21e44228f0b0b8a1e4c2df884d109e007c3578e330b06225c2d4950709820fa425181910dba2b2458288a10e2a2a244f78da90ea6295c4a787170362492c4d18172829314a42d48a8e815f264c2e288c7062a3c2ca17805708761a8432d8a7a815b0a240088993108a02b40a48ea12c4a02bc0c785c50cb6231c2318784831f06ec0c7844b915a0e8c785804d061701648668080815f00447509625108a1e7c0574149815a23dc2f982890022264c42281490896380c3cf8a55086a07ec0968f4f0f06377c5878b2b0b8609ec185444b815a0a240088993108a1a84225845f115a0e8c18e84979e160164a7c9632889710cc225963288bf02b447b80111326211422f88bd117e16f418a845d2bb6006a22fc8450022190435083d313262dbc22f8315118e17141e7445f829202b41448011108a006c484802108bd123e47b899308160e6c6ee91951682161c685445f89620f742f483d30f26190447b83eb1326029c2de94890f061df4226845f08c6113c9938be7129a18d42d286a90b9a0bf47e5840a85fb03bc1c88b7e82930a240088993108a58945c186e10b860522056c2890022211405685bd05fa211400880ad03760dd41e983e98b7a264c86a88bd063a0c6c2d48641010215ec26083ce86eb00442de8993108a224c45e40ad8be60a2400885e9108a573c04b87890e321e4c1e980ad015f06ec7be8d0329a102b647a899305fa48540fd87810de620e44bb8dc7116a0404720848f22a1025e26880ad0b96025a056c01108820dd420a80411b4e1044b1280af015a069c0c7c5b9031e19021bac44106ea12c4422801109a21a84a8395cf08160fa43758fa52c4a043416c8f7c87d3102c220837509622114008828909a21a84a8395cf132645941f48bed2c4a043447a954d1efa2dd499b82d919b6092a1f4c9cb25e90dd61448011132643cc20086e919be0082086c3d3002217a4b1285bf10da00142dc8ad109c2201c721864104a60e8c18e954500b20a3204bc0110d420a240088845012e102c20a8ddd1b4e589408682fd93261e0c0a4c463118d04364c9857b2a9a3a4408688bc812f13441f582890022211404b84b121e61014b12804d0c8205241ee802101de0e44357857b1e762a4c4d88f590fb505264c9828504023aac0a44097867a13441f595cf051200444c985e9108a0f041909463151228ac17e9625012e0f7410083a512ee412c18d801b083e048c85881e885fb17cc1f589931706170c37787830efa080441c83dd1b221902144c01113262114144962505fa264c49f8eb70ece1d8c4de831b0b560dceae7847285fb2e0c377893485132114008899306e20a241e982fd00360c5446385c50eda16e4978852286e316f42d588bc85fb0f4c4c9873316de4a5c21d83cf0c810a264c9879f242a23d444d81fb03ca377c587828904f61f52144c267002d03664c980d92b9e16f43c1845721a9036606c8288854f264c2de85a529124d22144c9930512006c2de948901020c6c86a4289932607ec23993d308e21e0c0f486410b8a22d41ba83730b7245dc0c7c80707a50366258899301b2063c0fd828908e61e0ca8388b51535063e00d818f0b7a5222144c993127e16fc0fd847308e21e0c3c0831b071e0e6c2e28081081616e44d4800508822a5c329831f09a2457c0bb8f5f1f2e0f4a06cc99301b207ec0bd924e81b3264c00d85bd291202041b888b3239217bca5586a4804300444c98845066610ac7939625004203641448e8f07c2060417e808106360a8c1538ccf003617bc2d585a50d490bf6215833301b20f847478289132601fc2e1804d031a190415b801b05fa4234392853f071a1df43528635017103662158333132643cc2e1804d0c820bf406c83e9030e125c05c87230bce147435285870a7e006a24bc993070e117474842fd91ae23d483d8149879e0f4a026c993029100864228f272c4a00444c9802121e6013446b88f520f60f4c2dc88071d220c74320404d9e4e010c1998993009a57c418e860f2c65013687985c31e4e125c20585bf13260f74320839105fa14742c383c50f061df40f5865b0ca616e4220804d01de554a2c3c3150602230a28ed0f30b8610ac199899306be0e3422f92570c721e0a17ed0f313260bf418a8e9085fb43cc2e1899305fa1e0c0fd84630a390bf6879842b0666264c748845d1c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe747ec48ad8d62226e38385cd122a2c2c5848b131bd636c454e8da9138a2ae436185fd0d22562432b847d175d225e44488968d871b0cac048999846201464041c991ee179c0e4802102021ce40968dfa912f23cc8bb487d9ca236c47df80ef1e8d0a6627189b312f60a6443e8a731eb92256656907f195521966d495890ea636c42e58f29041a0c1c54f912712b62b04194832710122394556830902661d72256ce9d1b8a08fa1a4ce4d1b622a7c1a487c8894b12b4252810d10a9217eaa18b28909f323ca458b5a8d7b173435e92e890971ea46d2484990f210eca5a48419e5e310a41bc79f157a5532417c1870e521a9a05dc8f514fe1fc405d84f1148d207e2f387230c8d1eae22084d10b961eaa2a2c5cb12923ca42a245858bce161240ed28d00351fd6394801a8fd705fc35347bd856605623d5cb6b07b90a262f782888e2f4cbc62d40658646019221fc09522c50aa64c287ab055110f6654880918d50aa647b898505521ea421e843f0256477432847098a8e0064377c717030e575236dc1810db6187430b81050aa506b62f081b7035a1b6c30e46eb96b6251c3838c8c8db7006438486a68d3b1d54306c7050e0e32622dbcde1256632322c4ce0501010f5646c85df02220f5424ec25f093915562a1809c816b1ffc05a447f8ffe0f4a206c2010cd603ca1e6c03d257a25da1c2c1d31e490c66136849c850719542ef922b0996157c2c4847f1fae097430686af00222bd42df8e9f0f4646f46e1938f0102192c2e085b70e060a0ca6688c112ce21e44a98e4f2a0d0b6646983cd0d2506ee22085cd1232205c0088e33144e2a046b38ae715461094416895f0d7a1f5a056c7ff0b71021e40b81bb0e321034258808707a61b6c37584410b9a3adc43886ef0d5e26240088e33070a17142de82d90d3a155432080ad0632134445f871510f2270c54485fc85b317143d241bb810e0f4c75b887114160b4c16c81ba881b3adc43889890819021e3ee83d3010e363c066408787a6021c3208d8f0f7720041e4438593123adc18d8871118d09e656f886504f22e520a8c54d0d4900960128339085623d4136838502a20e323d2c5b90f1320341e440a7804a029c3fa82b689231e8ca80849100fa20dc2aa47798d762bcc580476d810250041b384691b11181e36c845f1b4e0c6c42e837f08ed14e6419882d10fe14e2197c32f0c0e02721b6d4d717820db23b2c54710811cce35d92da8e43017c678471783021bec77881888df7153c3d6883a8d47163c14c87208983250c445808103fa1302319c2ab26c641dc35193e0862f153483b42df862e100415582de8b8f15343a686330b8d10c676e87a7086220ec2a6854f0a8e41dc00d86f7a1e60562373c7030d491b9641d95190a8e0202370c9471ec61d521a7c6c51f6a2c841ef8d090bfa1814467834f0f911ade35d839e8cc701547ca82db051d0d2e5fb8e4d1be22a7c275892919062aac2ea806d0696298425a87c88c9b3a7c0fe84031171130633180550c9a1adc0b4801b098206dcaaa46b7824a193633190dc8c7307dc7ce812505ba52a40f4463580aa1faa311c981063a4a5c86a89be8bcb14fc35245dd8f3e376a2e3c45f0bde15662a6851d8e4a1a9227ec4010806461a232c3eb08ca3ccc49540cf961236a438386b5019d135e35786a4898341246bb448f80aa12fc0af8b7a889b0cf41c9811e86eb007c6f88b89124e312a1b9c04318c10c3e83b83e282db1af40b6881b0bf90bf647b93af05f909a647b864d071a192413485ea85fb53d41c3428983121a9a137cf5f09a1090682884b0844b1c549e7410da59627ca057c07f00f61bfa056ceb713120f2470184d7015a040408680af0036504c18788be821b23742f5893704da0b6411240af9c0616e41688771101a190418c88c6815b00943d484fd0bd6128204bcd0b0fb100863cf8a54802300444228289015a110401086eb1f4a589418d80af0f76043404b818f90da1bb43748ba10dd623dc77f86530c9603641689243242a283204bc10d002202b422080211f4a0c6c37596250dda21140dd82d9012e1e245b9410d802202b422080211f4a0c6c4c9884521a9036637486ed0dd623dc77f9034815f02b4220801100423e9418d8993108a2ba2010c0ad08820a240088993108a47a41ee8021015e043421995cf089a115c2de93e9264e58942d28b9901b1043600880ad088221144e58011015e07ec4c980ad08820a248b288452c4a485408688f70ca625cc3be92cd0b7a140a086c18f108a004405781fb242a02b42208289132647a401084b109a2090400d86a1062a541c237810d0736102a120c4d1031e21140089625015e07ec90a80ad08820a244c991e9004212c405388972a0e0434205839b23b6337412d8d0b04822f941c1418f908a0044057899308c6231c2f488450022589405781fb242a0f4c3c98993015a110414491650b7a1de404b92cd11ee140c4b940af815a11041448011132647a401091650bd221143c187810dc237742de86532c4a573c05780970f260f4c47a954d1efa2dd499b8cdb04f502be4c987830b7a573c2e191e907ba11cc18a80d8815b0a240088993108a17cc056818f127e16fc05787831bba170c2de840b2b9e11cc238831b062a0e3c1d2808100360f7401086f3096204b44d4817b03d102be05688450022) (ReplayFast.packedGroup 6 0x18042fd8414847f1b3c01841778daa4412087c02f11ea264c08785bf0792102c22083dd2a0e134407782410c8208fc40687a7111216e42b787f10b8a573c26c84f1178629fc45e826d113a3abc022817703f607a438184b90e5109064c9831d0746262424d423f805e1c642f4844109a2172c1ee80ef079216fc719899300ae19041c8880d0b72171411f88c5117a0c6c18a8dc110ee0b0c2be82ad0962556c26c83330856006c28081bc847f264c3ee8879282610d40fd823f0e521bcc3df845e847f03bc1c8880d04661c5494886bb1512345c4338d4306460c943e68d44837b061c1da8a6d08bd043e11f959d0cf25674414805711121e9c4c988f50b8a15bc3f88bc32b4629fc46288bd2b9e13c4136889d108a3abc08084d502ee01140fd852b03d20e1c3b0872908ba06f4071810f0a661124256841d09b6090463144ad805e41d2224c02f1896313461d824192d21da211fc23f00b2051433c423f80ba08fc8828241083b31fc20bc80b1845090602e8829048232dc4058c2e848300bc00f805d0a0e090420b8b6d197630ac6088c8f154e25a48b980ef0b962c74afd83b716162c243b483eb07ee31646d88ae30ea6265442a833308560f8470b8b6b1aae274ca974417805e007c3c6880b1866479c4b488fd163a2c2c1fb83491802105600f822306a357ec19183250061090601780ed13ed08fe01b8c4280bb264c18e826719ce0e8c04d89890fd2504201bc80b1839007e00f802f80ba363c02e8ef91a5a017401b802e810f0dfc239402f805e0f2438c823f0bd21104205886f0c8201741a89507010e09041c883dd007a0d7640685b886a3112402e42418bd21734437864100ba021c12082c384660c84a318a2b101a3efc2dc803d07b900be11f805d10de00bc161880b186a06a485242c3805e01742248cbc844703bc93e41dfa0ee006c0fd8470805f0174437802f04020e9420b803d0cf105b61d2803e805f245402e886f105200bc6158c2f183a308c600878d0b9a03bc93e90511a4500be017880b196d00be4ee805d20a221bc4148057122a202c5b68c4318fe31642e680ef0642429433c8e03191e1c5429a8a972152448c26c811700ea128c300816d15122a4c52b946313621ae43cc802f06ad06ee400880d07a61fb42dc407380e617a2041c96d0e0e245447e8b091b5256246f086b11c69017602e832b0736020c4c584ad151a365420e857f0df1020e20a898b262a442c5d9405d9a5a020c4c58869106e017431f8083047e110435881bb09a2174c205898b10d242642588321134a17a448e886f07a61e4c2b594c707ba128c1d28bcb0fa506ee696805d0c7e020c11f86972a0e1c1c205898b10d242642588321134a17a40ef807387a6210c3c981ba80bb020c4c58869213221bc111805d043a086a02ec0830446262c434909910de01741a882c311c90176041835d131621a441b8223131621a484c823f10de239421b805d1ff2056c5c1857b00e61aac7c9435d9316020c434909910de1a5c1ae89bd0437086c62649bd86ba020c34b898b10d2426443781df11c926964c5886f1afe456c69b8b8291cb23944a9d1b5186923967ea8405983e201462d435d8106088e4378c292352077e434898b106d020e4c5886f03be020c1ae88e5080a10ac583833312a650f40ea8a8b24d211cc18d82b7044642346cf932d1bb642921aed57f11c9086e61b896d0015020e4c5835d11ca10142158b070666254c04189a5074a02e40ea838d24d211cc10d951c91cb077c4c5886f11ca10dc87090a491cb21bc472910510de25b400591249227202c60f435d83be34b49ba823f2afe21bc4ec886f06ba315c489800a86bb21bc4b6800b186e314c628844d06b9244e437896d11cb32a440dc80b1851077e4c5886f0c82077c20583c90e32206ca83843721c226f240dc1df0bd218fc489823f0e0e23944df84b1160e50f4696816b07ba110457b86b1103526fe0ef85e9122621bc3208321137a34b4220856b17ba0f724dec80107a5239611f81df0bd2244c31f898b09a22394258842b160e0ccc696808302d611044d286b1074a3ad41ee95771545239611f84d10ba618fc38381df0bd2244c190913f28c640c454b8a89150e34b422081bb137a1ac42b5820d110221fc0748eb502de23924dec4d10ba618fc8be844086bb1c5448a896d0d6223f47e98d9b06b926de386896d1a0223f426c8b091f8e1fc249ac8fd0ffa25b4654486f87460c744c589b7170621bca668934936f262c70d48ad92da22b24d9c47f0b712696202840e927f24fc623498983f610d423a4871863a07f211fc98b17be21c46a9823f1da9241683b847283fb0e8c0f88904800300045084103876207f4081816892f31e6c48d497189521d543ac830900d2261a0cfc19f130d25ae1ca921a8e9b573c17e46338f4218cc2a6874c8dd72454375495fab9e46824a9c42b24a924fe1ca8c14927b30241ca8c3a926f23dc38187070bce191a48fc1bf158105462f386c702a124662e686b11a8105460a886a7030e006a484ccb7101231c2414d415023d1af638a92bf2572253a29ac3210e2a36c47288a41153a44fcab886bd229a1ae43cd89bb1142275c29a882913460f5a473c20125e22ca246ecc3b0b9630f246ac5cd21812336a79882c91972b0c93d48b3a79e283c50848b18656)) (q (ReplayFast.packedGroup 6 0xc8c192834106860cfc400804b10a636ec255806512c6293c53989b5146e0304029802f0576117c32084b1071e16fc4c9842b1e16026c18e803d076a0e643d884752baa15cc0f580690bd1030600f8f7a80d321e403489e902760454ae493f711b22d142d586a480d3007c4298ae5165e3514a86926d26660a4c0488427129d012e01783d3100219043c585bf0182007c0258b21125a1b3c0188dba80970f7c68487c9047e17fa019c02f003e043c00083c907a61e2c220840b0b7e012c019885307ee08d41a98a31145628bc68d8a5916421f242fa892c806700bc0258001021e0f4c1e4844110021904a8385c50a0e1e2c20585bf1c661d3c03489671e16026c43c807107ba03bc1a8865b06fe088c2e6872328561e14357845f03d621742f48033146228cc5738dbd1c92351430281430ab600aa019c0ef1f7e00cc3e289a70c0a26d45498053204d088e00f822286a300bc00f844107ba03bc2df8e3309a2172c54f8a5903b2279c54b8a890836228401589fb0f565062038c31d0772198a034c3d310021904a83878b0882102c03480710b9a00bc00f87230b7e264c785809b285e50ac422887907ba1abc22f80ef20862cec42e837b16422c8c2f48a2f15ce35946a2950d0066074c2c7830480e300bc22085bf003e264c78588450e662fbc39186af285501a6017801f0b7e129ca83850707a61e2c71984d10d0e172c51a8b2f153e29644f38a9715a22a24794841b114200ac4ad88852b12252438182eb285e1f9c1ee86272435012e0178001021e0f4c1e48441100219043c5840b0b7e234c19084b100d2259c785831d08560e8c33187b108de11d41ee807f07d607ac0778f95009601c40a186cf13ce1bbc7288b5680d300bc00f8001021e0f4c1e48441100219042e2878b081616fc034885307ee08d42758b2107be28bc3e4835b094603bc1ee8675210501a6000840b021e0f4c1e48801005e38cc2df83c908821be400f832311a601a469f86cf01e20d4423d46f987920f4c3c584410ddf00bc00f8323064a00c419084b111a6190428389931e160c7421583a3108a25dc3d8847506920f742ab81eb13ce03bc015814286ff00bc00f865b0b8a16fc1fc86cf01e207641aa85cd145e1c8c590942b0f0a24b422f884500220c6c1bf44a7803e0fe436780f11add0d4600f83f90d9e0d442ff447b9d0e129a0ecc3f90d9e07621a8ca931a1226c4590835b0f8e24b2000c10f00024eaa189c84507d60a863778e8e84d730ec189893c82db00bc10e832100863162000c10f0a62043c00080b32149000608780010a6105260c08eaf0ddd0006000865b021e09ac0b68cbd214a171465a86f9005e007c65d896918220a840778b0b1b6237c494883510d5e07d41b04001821e09ac0b68cbd214a17142838cb5000219d40a44001805e323c2e58cbb12d2304415083952bf62c2c5848aa71b6237c472887531c2e11ec3ca8797000111ee017801f1976001462c8c11191e36c470b839512d2172c0778d5b0d761abc5538a9f06460c94508847908f6283c3168703022a0a2412f93f686a31c8c98940018ea200020b6c10f02da14c2188c99311cd05b6188816d06a11be602a90d10a5613bc775803c86a30c4433a85c5021e42940a4c0550292026a189c38f089a2f4c01e806f1e150c46135810f06a2066447b865b058625a485287fd182603bc7a08b0b162636c40028e492522316c2f3881f0afe0b444c284ef09e60454095801b12d60864189804b0621140632d85c528561e1c3b783c486a3066400f82c312d21ff46098c91072a23f42e58b0b1b6237c443e8e1709d60d42161c02f0ffa330a135c10f108107d64c98f0b063a026c4228eaf10f257540fa83ac821f043c161826b03e239a2161c2c30792140437c85b92b3a136a35bc6af0d6d1be637c85008463007c2e590bb0462531a280c2c3088213442e5840b0792043c00885e90e321de428085b88ef300bc00f85bf007a1de435784b107e2518ca604779932600f41d2828508562b1c57042c383520b0a3b0c01f000a4ce454f43a9803e23f458487531b523ca472542c38ec20b0c1d4476187521be6087869791121e9c47a87f109e204043bf45fb91ea22243d384151fca1fc22c2c7230bce52e220ac8f511121e9c3f88bc309e209b408085ef1fe90ea620a8585075115fe39185e70c950ea62bf83a9048219e21d4c10f0752007c882896911fa2c2c6f8805b06c115fe2bf810e8b0b0904226457f805e32ec2bd845d07530ea44ac457b805e27da20ac415189909aeab791ef282609aa20ac02f189625a40878415188623f44058809071e30744ac8c38882b00bc00f8c4b12d22c2c6f8841506c2016c61c410f8352043a29ac01f0b9a26a462c8c5d0f1a088a299c02f003e32eca9d8c1918c20e54077832124f90aa600f9204821f0aa40878e030b720f24280c24109b7203432044498e461612154c10f1c0611241548c7f09ab202463242a99c060aa4161d59d0cf10aa600f802f1c0605dc1618cbb182225a4076839501de0edc3bc8c590e46179c15442c389720b0c4048c068587007c0768969072a3d0458e8b0b16260fdc1fc8df11c922424ac1836126860b0c42a44b9805e11764048c748893043c7018c43083b202461c44159012310a1c3c40312090b0e47e8b0b1ca236c40778033134e) (ReplayFast.packedGroup 6 0xf241e9878b2a0e0e3c2df86c508160f741c88641063a00c42b591ff0bce0cdc149802f003e173c2e883dd0f1616fc3628e33000a15b455a8ad1165a089c1168ee309520a1c4d7800904a62994442834189ce1f9a19bc02f003e0f241e9878b2a0e16fc36280110bd20d84421834f1646359459d8ae70e261c4441687c505ce15b45604313805e007c3c585bf0c7e1b14719874309a2172c4e68a3529e2252cac4879d1581026603883c9062600bc00f824f11ea0004acc80712a0e0e3c2df84410c7e1b1420583c9023619041c883dd013200a41b084b11642388449d8bc6849f01c412785b9079211fc038824f07920c4e2dc84db02cb0e8c0b2424f80e21104000824e855350f401484b0849f00bc2df863f0d8a102c1e4824f07a61e2c154802f003e4dd402580110b7e260c25883f1125a2c844778686855300bc00f85bf0792102c31f824f07a6541cacc88010c821e2c362803105520f741bb84d10b962fdc3e094c6855300bc00f85bf0c7e1b1409880ef1ade0fac1f884b108560a861058e8e806300bc1d1831d0b7e1b1420583c911a60c84191832509620a84aec85fd293e0f74018805505763e52150c01f151234246a78b2106c224ac1898926852712c44c2842b0f5a18da127c02f003e16fc31f86c508160f24127937526e2004425883f1125a2c8408d8a2f173a1902127c40b049e190408dc3a30235093e1e48233005e007cacc95070a0e16fc31f86c5079238cc04c80110e320d845908b1b164a0f7c6848a2f1b522ae43e484ab0966007c362824f06ae17e45f7424f803e234c0328f39293e27f453e95f5074d02661e3841509a2243c2fd4071813231fc03884d4813301c404c838f0526093c621429381320e3c038841d049f11340b28530847f303ca1e8c5682cb051402c826712fa126a04cc02f003e000404c8cbb08864bfc6548c4311fa240c5858c591be20d844958927102e4dd41f58845197a226c1504099800201c404c86790a62030e476889113020c7454888c50b3a257204cc0710a6200bc00f800100e2566447e8b0b1be2107404c8005087a20243628fc118ee313c1b0892711360a4a04cc02f08ba01c604c838f00e230ec63f844d02363b02038c02f013200041c780c31976110c97f8ca9188608342268395063a046c6088cb506ee01c40b28cbd130233ac3114165805e007c6478ca908862db49808823128e1f8c3ef90ba8187000404c838f018611341ca831d023605944c0843711e2580c82e90031762088a0b2c02f0002566404c838f0186113408d82c3033202641c780010186113408d839502ca0ddc111c7fd1825059604c8001018611341ca838f0236059410687fd003e1b1418e8c1319224c2c03885cb24162ad459686e0841b007c3628343067e397c9ab41658ffa32aa08dcce70f52093a061c841005e0874acc8c4d1882046c0618333066e086a08dc73b027e20a2061c02f1882312c3628b510c8630f42c5893b1016083460e81152501026604c800118fa31fc0178c87187625bc47e8b0b000a31444f58416813300bc00f8001023602645b68cbb08864bfc654890324be31645858b131be24bcc55c892b06c2249c1f583f7102e4dd44228acd0aca32f46b482a08133000408d85070132007c01780c312ca4dd481d82c301da059439987fd14290596017896526ea260c0b240c3805e007cacc88fd16162c245898db11be239446d48ab90586360469f8223272a1ff4655938d198a03746418deb0952472c21c80ef01861d7a111c01f005e23f45858df11a7e36046d888d306460c9401887fd271a17f204cc001023602644b29375112226049b885cd02ca08fc3b085351616202c92f8c290446303a11fc02f0a66202c619822380e24a5a0b2c02f003e0c84a2c8a1f18c2343407683471639026601780010236566447e8b0b1b6237c4728822302ca02640028d81047e04fc154423f919e1e4411f42a9805e007c6f8959920262a7c9d48c8d1932314c2e683bd06c20a4e422828b911210c204cc22302ca00043ee811b0a0e04fc017801f19623344acc88fd16121d4c6d48b0b261a4d6464b809912ea562426e8a9f29fe3ca42438063147105960008164847f1e3c20d88ca844700bc00f80012b3223f45858df11b62046c46888d306420c8c19281650446360469f80310bfa0d2430086c501da1a5c6934223805e00d46304165805e05941e3910513ee202c07680dd18510596017959911fa27dc40589d91852013c612411b805e08746258c41189a037492f802f1896087462680ed009e30f41e38840821f264c100915920962ca46694069863a026c4c983a313120a1c47b826304be2d141e285eb1e4500ce4c9842b1e16026c18e83a31df62b1c4c481411689000600083c9021e0f4c056802f003e00041e4810f07a61e2c220840b0b7e00cc4b2937512fe1aec008804b008612c41f880c1125a03bc59083dd1cb21a1a025c02f0642046a019c10f00020f4c220840b079200cc1c7804b00d217242e585cd09a2196c47b82d1103e15fc27784f30256006c2198d7480d30e3c220840b005e007c3c58a59145616fc400864100d20aa43e2835907d60fc44c9831d08de04ee21584b080d3007c07180ef07ba19d402a90d110be059426c84d1022a0a2a025c02f2a0e141c1e9878b088216fc71988d30642))) (q (q (ReplayFast.packedGroup 6 0x37c454e80051b5231644a58acb0842044415585d3032d0aae19a814921e64f841f182ab067202042a786e3003102160178003195232ec65e8969006e32d4852831d126a02140ccc707069102160018cbd006e32d46548001126a310c58585df033200bc00f8cbd197625a465a8b091b522abc5858df115562b8c5b6948b196e0d840768947129236e4ac28713010a35e20ccc02f000632ec6218001000a0d6c62c4003805e007c01b8199000625943fe8a15198632ac35a93751709000e3fe800286b7052419a940e86af007c2ec86b50a761a5219ac6df10b61c2217dc01f0d6a353a170c1491d1d0b7638186ac858705241f182fb20ee1b1c14ec54d0d59000e01782c30332566401b8cc51ba2366c00f80010be600dc0cc8c4505ba32ac2988655214a001462d80032b1206561d1842b126e13bc31b4003803e00042f980370332311416e86211be213ac5b88cab19062aac47c82e11ca22294852831d00064884002885514de28744508af115c60a741ab8335032a23f21abc01f119e211c41984890a71065600f8b7111420652001c7071382000c1a48f40832b29340ca85f685c300042f980370332311416e8cab1ba2007c2988655214a18845b88df11ca200146418aab09d6316c45282e1153e1ed43dc892706ae1abc5c843538e061ab42a3940e85c32dc40328479074610ac31b42dd803e2dc4655930b192223f45858b09162638f47268df11ca236a455c9023190613acac488a510aa297c16e88cf11a6175450c822d00060d4c4048997096a12a449287c885bb007c3a98da91e524fba0ccc199006e1ff483e80b30a610b5e271806483331ff40cc41f5a64e333c2e182b121e63ac20ccc2c3006e33144b4819905ae14c40fa88fc83330b0c01b81990ffa0d6c4c9803700020b7436b872322ca14c216ec01f006e32fc6628c4516e200041ad865305ae0c744c982c305ba2cb42988a951e1621e44a389490e0610848b283a3158d0b7600f903b132637c457183610a621abc54a814110f222a46a282e10d160b721adc7fd003e0b5c18e82c3006e00042f98b71188a331465f8c9111fa2c2c58483731b521c54ac4835a86e7007c076874f1be22b8c2758361213e14c44cd8a950aba21e46a2435ba076174c16e8b2d16b614c443c8a9485bb007c0768df115c6001426e8a9f09d60d8475d83250d7e0b72161c03705850d464c985010c123c2a1a7c66701364e0caea419992d20662189c9932baa22f445f85bd03090c164b4910485bb007c42a8459143a551a16bc037214905dea17803d079a3e94ae7885d06364f3201bc02f006e05dc65d844312d206a465e4177823600dc0bb824f12de206a127c02f20d905de0bb803712ce176a0e1c667038505de01b824f12d205da127c11b0af5070e2e2824f06263e9416e82d7118a504c0fd8820806f00dc9ba802f003e00dc4b281c319760c1465486b51709070e0e18037060a3c844b2937501da421c9b89384860b06a401b41c3805e00dc10e8965000222449ba953b199215ec4048c751fd2325c2e988fd1612518c1b94037806e1b5401b89d8834b202463b4037823600da07ac22d060900de0178001038600dc2f981a5197630ac1a8867f18b20a2c33c880f01ea04ce93087ec81eb00bc00f8ca919762db46479301124623f458e8b0b16122c4c1fb83f91be239446d487531572410cac486c9069e215447c8a190bae276c7cd80f5132e395c2ca81330c5d0d3e00f87531b523ca44ca8d788517211414580ec834b06942bd800111fa2c2c6f8834f0cf10696017835b0cfe070c01b87dd000217cc2bd837b1012007c47e8b0b1be224a482181a509d62c4c55c8b090ea636a4726880b169a3094614837f1906215453183450f92233c3c79202868b007c11687b9068a286454f437f834a159c4cd88a50e1a297c507814a86f7211407688890862244a1adc1c300020d4636b824f0cf10d3e00f8621078e1fb432a8d8306c24d143578e5a8693007c5898ab9161236a45858df1210e1ad442286e08387046c0e1433782b2006a0e1c001038632f419b802f197619e41a495a919510d260178cbb1326093c18986af1f4a01bc821831b16362a546d4887928262d6c7658d83191d02c63a98da90ba602c41c292b2866f00bc65d87dd0002211407688170cf20f1c189802f003e323c38a85d3197632a435a88fd1bd6271458441c393b200040e1857b101619e419b95a918510cde4c9824f06261abc7d2806f20860c6c58d8a951b5221e4a098b5b1d96360c61241c3800200bc42289f7101619e43da80ed10a22d341e38313184a070c61443139326093c2e292471f490bbe21090a0855307fc1c341c3838623f20a8c2b102a102c66d480b113a62d6a01bcc43006e046e08d81648527264c1d282010cd6412c1cf81f90035093e333803d2706015ca0984f5152a061618a801a82df06140f440b1803e1d4c6d485d325662d6c79484df05de10fa04cc01f0e32012c52c40719a922c2a018c01f2c210006017801f00e216fc22080010c7e1b142058e33006225044b293751306173400885e90e3212c41f8892d163628fc52b88ef0e8602c43eb89c30d261644a0b816f05de10a2018c071079202641e980ad005e026403883d300025664a83824f0c7e110420583c9062600c41bb82a8806300bc00f86210a0e) (ReplayFast.packedGroup 6 0x18fc23f8e33029e214c42887c301662cb45998df1153a2ae4555802b1c6621544f784b10b7213443a1863f08fe07bc07a83dd0d6a024469c8173119d02ce24387910842044405982ab15561b2c2e988671635018e40086410ffe16e426887430df2541c31f847f1c660c840028a97165a20cc243880909ba07bc4f287e307ba2c8431782bd145e018c1168d6282db205c0b68b1b1b52121c3c8842102220aac35a85d311cd06563ee83c908fe38cc4228011108e0a2c3d388890d6a174c41d852d094e2a8c54e8a8712762cb4592880909ba2aac0428af10b2e221a0a7c3c102da2c6c6d484870f22108408882ab0d6a053a0b6c3bd210e1abc0cb414f8ba6219a07ac5e106b502ce428885310aa211c1e0883310121e4449981110bf20aac5a9816c806f000c1e48001006e0f4c0598641101a06ec93085b88167000c00083c9006e046c1e940378df2541c31f840b08fe17cc3ee878b0ffe20042dc86410caa0ddc01b80110bd2210c0a7954b078202cc5908b2316360f7c5738da90f723514419907f2042355438987c9046a03d2059c3c10b72188423f8e3309d6320c55588eb00da289453480b3165e2cb45698ae30f7235144138e430b1a120c27340b3832a41fa01bc3dd100219043ff85b9081611fc01b814f01661c1c8ba8b2d090e108421c939f0b7619920a7c3dd1002190418e87ff0b721e2c205847f1c6612c434f8321000a1c2c0728b2d164220cc8578a2f0b1e358c113822d07460a1c131814f0e0e17644048008829f18842f9814f0d8e11e447b939f259e573a05fc47f000a2cb41bd8900806f205c40086410ffe11fc71987c3006e12c405981ed16422c6c5178da9017e05b20f6c47f1c6600dc258885110a62aac0b68b33157207b42c18439866623dcae4860f29e907b6719847f087235a2048c09103da10e43ad416d810a1c1c35a885110a620cc404843902da256c55988ec920b2adc5978833101210e44ad88ed8bf21d6a01bc85110a6001401b8b2d010a20cc857899d12b6221426a48e794ae27140e584b491cb046c33f401f803e26da466c01f12e11af600f86bc90cb007c4664299803e0a62399c01f10c9129600f84a485b3007c16c46e1803e1cca086c01f02190d2e00f834a815f007c370402f805e02ba232c01f08c908a600f8228819f007c06748cf803e3ad21bac02f06e9151600f85449197007c75d48c5803e2e1a37ec02f0df91bfe01786fe913b00bc5c4421f805e087a0eec01f03b906c600f81b0808700bc0214023805e008a08cc01f02310bde00f82f690fb007c4904309803e0c2243bc01f1b9121be00f8dea90d3007c71a4867803e353a39ec02f0e79217600f8fd0909f00bc5d14361803e0d82240c01f090120de00f9238811b00bc0464835805e3872419c01f155d20c600f8f28905b00bc5d2482b803e55820e6c01f0399208e00f94fe9043007c6b3481b805e2cd2378c02f0de1202600f95888fdb007c4a847e9805e4d623ebc02f2ad91f3601788308f6300bc3d847c7805e54ea3e2c02f1fd51efe00f8d6e857b007c15e47b9803e54323d6c01f298d1eae01794a28f3b007c4fc4795805e52f23c8c01f15951e3e0178a1e8ef300bc50a4687803e1a1a3b7c02f14111d8600f8f5c8ea3007c69f473b805e2faa384c02f26191c0601793348df300bcacc46ef805e4ea236ac02f274119fe017867e8d2f00bc5934695805e4e32349c02f27111a4600f90ba8cf700bc97a4663803e43b2321c02f0cf5189e00f8bee8c47007c8094609803e26522fdc01f126117e600f92ac89d7007c27545f7803e2c722fac01f2495176e0178cf68bab007c8e945bf803e28d2254c01f095116ae00f88228b2b007c5134591803e2a0a2c7c01f150115e600f8a588ad7007c54f4539803e408a29ac01f1cf914ce00f8ea28a0300bc5be44dd803e251a26ac01f129112d600f86928967007c41944a7803e1a4224dc02f1991122600f894e890f007c4a5447f805e16fa23dc02f189511760178c18888700bc643443d805e330a218c02f196110a60178cd0884f00bc63a441f805e325a20ec02f0e01105e017841e87af007c1eb4415803e20d21dac02f10ed0e9e0178cba870b007c493437f803e20b21b9c01f10550d5e00f89288693007c4964317805e30ca14ec02f18c105b600f87071b52252c52b885110a61ad4036808514ee256c0e583571a9d02ce2ef82ab029241dc39a829c810b214c2bc4037803e0fc419086cb01d635ba001c02f003e000c65d808526ea03b401b903b02da259465a8317191e174c5408b2106924294059952c869300bc65d8ca90886421a18bc8ef010b00bc0018cbb197a25a46218b6d006e0c5c1a48085291640ec65b884f06e62cb2042c085000600dc65a8001214a54b41a7cf0b0c120d3a1a4c02f062e02140018cbb197a25a401b8cb518862db40008349291640ec65b90a52a5a17143328373165a40841bdc421273d0dce00f80ed1be22b8c75d83612b0a20ac35f88a50a6e1a2c0328a9e8693021401b8003196a000485283512a5907d64c981f4862f00bc0428993000632ec65e8969006e32d400086d7214a54b41a79165196e1c0c47e8dab20fd065e2f0814905560c5c00c4085805e007c0018ca9197632f44b48037196a310c5b68001010a4c04647893512462c2c584931110f6)) (q (ReplayFast.packedGroup 6 0x10f422188fd16162c2458988ad1ca236a472485e7106642bcac6809511f6255450989e3137223dc0068467111a223caea86c7025a379c328400d84e6141c02983210c4209cc1bb845d10c225ac7df83ed023a003411b41978006215c3d0881718a21b5414e925f04b21f541fe88ad1616128c1228db10c0a3e1c077934b0a9a151c60283b90981023e04786f90006102c0e0800b096219041e9863f2a0e11fc10c80111086552c0cb83ce843319043d088571d2e0f3a03bc8570f42137403b8486838309cc1e9863f2a0e38cc23f86f90f6607041e0821909a206542f48011108653b43c98b2f165a2b4c6f88ae3155636e4ac2809906fe228450e8ad9104e390c2708814843305cc0e04099955636e404c41c1863a0f4c31f847f0962001459681c109a20846a768b190bd221e412e41c1896211fc0028b2d215e0f4c41983f1042217cc310817d0bd200443c9907f22624084385842108462c843368911145e163c9cf81c108f228120bec5df0f42215c12c83fd063e133405f851f0e061c1c37187ea811f023c0be8952832f074446b823482fb1be40be88fd161236a4047800b0006101410c8431032e0a2a10cc6f9011e002c0be8219068a000c47e8405161236a40cb88fd16120a3419acc6f101e30b2146cda9100a30bc3db8c24832f215c14685e1032e0cd431986e30101086600186f9011e002c47e840504320d166558805185108d626585e11cee467c46f87a3119206245a3824b08020f9a10cc4cb066610ac11a88c903a208645fe417d811e05f44a942cd900a30d20bec6f9011e002c0be82ab887a0a26402831682fb000c202817d0e1e10142ef8003085623f411a82890bc6261211acb091b5208d2144d43d08560ccc47b85df130a158c16687a3129a0a245dc903921021b1a146c70710ae1e846f084dd00ef1e4421088792a32017c12580771e120ce420183e282fb177c26586550abe05f457a8fd7176a39dc73888df09e61214464428b8df210f4384907f093508d66f087070d6a2024434408f80060c740478c4d08f6310411a8c3d124621e4773825d8f42215c74b8466846b023c62280030427255c0ddc8f70bbe132c0f7865504ba157c0dd8e7109e6573a047c0030df2023c214843d04261c2447e8b091b5241fc24d87a110ae3a5c1194213811e10a400186f9087a084c26582339006109a109c5df087a09640be849b08ba3d045848da92042108440181bb0caa109a0bec5df0cb21a345da94a08133561442a408f863a000c37c83a30116023c215833302e60654070817d099656e471b88fd11922c4c1228e491c8e4d0c04c8cb3199632645c681ed83a2235c3d18bd7031240da0e8ce9720f63a7c0c0940e82fb03840ca817308560e8c18e80590aa60a34a7c8bbf0426227c08881bb0f9e133426290f30a3e05f41f241bb8c362ed474f92431ec21f4a070c33308560e8c32683fd063e0444a0d80fb1ec203843e9817d099a147a0cac7a110ae09641fe831f099a147c0be940e82e70ccc21583a311ee177ca1e863717ae41746d6831f216e3a7c20193d303aa0f9204ccb091b520ccc2438809112a21a40cc86af17722b72047c6f901160e8c37c8c5b18ae318c4018c4f099607bc12c8c0518ba508c7a089231612314c6d48af520422534210917e80572c6c1a4400380061a840154003811e00ac00183c90002046c4c9864103860d72047c0032a0e0f241e987ff100216e4320808f12ce00ac7858845013621e418e800307921e2c205847f00020e8c019898909625754190800507e217a459680990d5e1b5c563868f0842122204cc0010056026c1d1831d1312199c04c814101232d14048408f8056000400183c907a61ffc2dc866710021904a83840b02e612c4019c3330cce264c785831d074610ac019808f0f6105ce2e2847f000a2cb44c9809b1e160e8c43c84dd09aa1c0c2108ac70ef905b641781490ab2207205dc42b040210341d2950e81670f947058d5c813350ac2e2809b078a1994181939e81230c741d195cf12ee0a1c1c1846f131204bc801408788563ee2031c9931f4a0c6c20080868057000c205802b00c64dd402587190bd2004421b89670c7e11fc4b286b511de13442e985950b2202645738a871636233c1a4816b07d60fc43c783e51a220a4443c837e80c7000c01593750e3218fc9ba801108fe102c4b286b50096116c313403789d6320c55588a08057000c01b84d10e861be4a83863f08160f2423f8e33000200ac3ee88e5096206540b685e90e32018c5978b2d07be37c4571873d09d6320c55583eb00da215453083450f920f2400085f3023610ac199864107c2203414885f10965018e001800108fe18fca8386f9006e1d0c268840b00561f7447284b1032a05b42f4863b1012137443c887f00c62c845918b1b07be2b9c52b84210e3217a425884d108160f2423f80010be6046c5608641037e072c119880d004a1f242dc80910d6a233a048c3331aaa02ec25987a905220742031d5070df21d0c000847f0c7e13443ee88e50962102c0ca816d0bd218ec21083c9208e421c35785e1177500ae26887430df2541c31f83c908fe38cc2f983d30f161ffc01580110bd2210ca768d65165e2cb436486cb07be37c4571873d09d6351442a806d068a29849aa402b80c612c440086410ffe13443a186f92a0e) (q (ReplayFast.packedGroup 6 0x86410a8220810710c447e8b0b000a00d462b4025803e003437c8003011e002c10c823f18ad007e00686f900060094214847b003e02dc2218d0d01de1174041814d005102de0128003001a0e2c2138053012b203c18b401f804a10a4001800d0f3e1be404a844311fa2c246d48753003e002c14e8219042a107c38487e9104614d440488311581007e214831d08861e7c0f9841f11ea007a04ac025001a1be4001808f0016086411f829c811f014c0014025801a1f7437c8207004a23f458580cf1b6232245c0819918990096001800d011e025410c82070f3e1be447e8b0b1be208540128c890fae313466591f71ab628ec1c2884d068e0b1c05b856a804b23f4012811d1875009600188fd16121d4c6d48b0b1be21e7c47a83330856073c51d83eb1d1e0f840c392832826009400d915109f606220e7c6c5276e1bbc5ae89230e1a14d443c881122a2073c84b422188560ccc47a879f0c3e17bc1368b79161e2ddc1d280b920f6503a10ac8f31bb6071483b82bf01461ce41104095840e1be4047800b000600343cf87dd0d2e314436a88fd01ba2c4c04a80cf108a2ae447981c50bce095c0108101025a371c39642078df2023c001800d0f3e069c47e8b0b1be2086411b90f3047e421c4228207063e08547be40cf8d6a2c4c55c8e49161236a471e8707019e1374404886f095248cc21f82f70b1508fe1c585e1047e081c74f86e30db508fe3cf81c50672432211bc003001a023c37c800b0716307c4078c4e84330a7c5a38d4a811f003437c808f11fa2c2c6f882190fae3134770803518c50866001831d006a0862110cddb0bce41dc00d81870d5a1a9c11085710839086647e82191876013c0f98c3c84332c2c002809503e7133c0fe408f80060034029c38b02c9003637c8003011e003400581f30816541c220863f08fe1b141e982190c7e11fc36284b11c661ecc11b8b2f165a2ccc6848df125e62ae47da8a3b07d60fdc0294237896218fc23f86c507a6074e41981d30b9a1c1c433848710122acc56085f90eb107ce0068953001a0d1400682ab0df2023c006889911fa000c06e81f3046e2e3c6224237961637c43628a3b07d60b1c0278db11c022c4c55c8e510f662aac0298237192232fc616943d160a304c07782f52bb108de5858df10d8a28ec1f58db1010e2d1c11b85fd0c0a08d4a1e880523cd08de4228e78846b03bc4028c0083e71be40058c1f100a1e5204cc8051845003604786f9001a541c220863f08fe1b141e9840b000602641e081f3043317a400888430f263ed459d8b2316362b9c6d4837f106641fc1738713158107ce0a883d283332bdc01d415190ae1e8418e863f08fe1b1471987b3014e13443a185cb027a2cbc59985ab1a1224ec55c8323064a490436188b2827b0f040a880af05f62aca04cc63f08fe1b141e9840b000612c433e832107e200146728b2116461efc596822715ce03a485788331d7a17a44218793226240842ea84230451003604786f900061ecc0068cc5191210a46598b810fae3134481925f18c62c2c5898db11be24bcc55c881b14760b1c1f58e1f00a6332c94a809923ed014e40b8acd0aca15a43aa85fd0e0617242e6805280cb110c0028c50801b023c37c8003001a0f044f5813d11fa2c2c5888b091b6237c456a8da90ea6343c0cc8cab188210c464695630ea22a9c41181c103a62f8c6569585252a151445294df00c9074e3d0885702a107066d886bb1e7600ea0a8c42b02a10666047800d13d604f437c88fd161636c46878b1315722c246d48df1000610ac0cc828b0d8a03740278a3b058e30f46488c9307d60fe46dc93d300da200c0f584bc833310ac5848da9102e1e8442b88ad02a305d40a48879281e4eec26e85470bde0b7209ec6f91b361be4006808f13d605440cc8cad17c62da42188c41112a351c0e988fd16162c4c6f88e490ea2560cac288f913fe07cc1e088f7287a572411f8d2702790666053800282eb05249dd883d10761b9437d82b10a9a100c19b40a790ae0b7c3d0842b087202649cf89612b96029c8794151863a000c47e8b091b5205d421e8151093644c48108421032f179c47b95c9087202649cf894d21e6152427c84c3094105465898ab9161236a440b87a110ae22b42f3814906a6137405788790d5e054441e4175961637c43628a3b07d60266215943d0541014e0a486ad0a9e153419c830e801b023c37c8053001a23f404a8099187611ec08ec04f1879026637c88fd16121d4c6d48321011610f420f870908860c1c26e87e50c450256628829d009e314a029cc410862022c62b400d811e1be400187b300a600345a88c3b08f6311461b8c4724be1b1406e8b0b161238f42c5890d109a37c46d4871111d22674810400d8df20264045843d088623f45858b09162639446d48e49106642bcac6809511f625544018a1313c626e4006842681331be462886d5053a2d5462d8c5d24be21bc3c98b0b16222c2417b8db11be22b546d4871101324e9c8108a631266387c40182eb27ce15aa029c31d0006023c37c87b3102e1e8442b805316a230ec23d8c45186e497c36280dd03322c2c5848b1310de36c46f88a411b522ae447493a7106656341f583f311f62b344fa85691fb617f40f588d30ba24f4c0ba84212b9e0f5c14895ca80a7000c42b87a1102e0c743d981970116) (ReplayFast.packedGroup 6 0x16e14f885704ea1fba012c02500e20f4ca83840b00b600240018175108605c432083cf0882190411484d10b9605d42f48793002211fc3d985070b8a07341ee805701de08dc4f38a9715a2060429284d90c521c0c0a14181899212fc879940f010e06049de8188828710ac19981cd132618b43f3811504a609dc1c6814311ae07ac83d86f321e63e3c24642378b961e4c6d88ae3252a385c79d837306460c942b3847d142108a610383ce80e3016c004800300e233140ba8171059901c602d8009000601c4622817502e22e3a06ac5c501a901c602d80250012000c3d9817502e201c45b8843d197e30b46408969046e32442e58aa711fa2c2c5848db11be22b8c6d4875310461d44ac2883110aa01b472589d314c2351c17382290a0e07346098e17047f355c25b8799082908de1038229901e31ba038c0030012016c0ba8171031a016c001800902ea05c414480030012016c0ba8171039a00940388507078202643d989691ba236c45718235100a25a447e8b091b5202646e693c5184a479c617871f0e3a351c30087931582355c1738414839b264ca178201007a1c94394845f061a006a0bac7a110ae05242e3907702ea4eecaea85ef105e1b64319845e80e3016c0048003040e01c40c68171809a05c487986dd1d3e1232038c5e70e460524a0786d90d4d016e01280090006016c6628c4d18c604a464495070852200c63b83f1040e08548fb8ccb0f2615e45bf8805145603bc61a8d6318360c741138bb080b70094004800300e211fc719840b07a611042588321000a2a5c5688b2d00b616e40e684d10b96138426f81d9045217a400888430f26390c432857905ca0a5454489171a6a2282114c44109a211fc2058005152e000c02d85b907a64f3c381899307e20c8411483dd08d236cc357878103f60032114c5b9074a148c110c993063a262400641cd88fe102c2588005165a0fc4190844107a61d3c31082210bd200444218793045212242c283dd01de0d545188a2b15ce28fc1bf8373039a1a8a114c5e70e4611fc1f883211c66108c21294b907ba03bc1aa8b7f146228ac51785cf0ba22b9c51f8b2104520dfc1b983490a5e0a6c367891a84431104001840b0962016c42b87230b720f4c10b86dd0896148a02dc47f07e20c841e98207042a13442f480110b961e4c3438b7f164203bc1a4805b07b901c603881cf03e606664b4819880e301c401280090e9e000c110850108f610f422187e9053a0c8410a870109361e4ca318595151228ac5739167100a0c5c78588451d3e0dfc1b986dd052a00f43d5855d0da508864c980030b8a25a46e88db11be208845a88c3b188a30dc61e88dd11fa20dc5848da90ea620c4ac68e4b0576243422f8c47001a07ec3948782844300144b4899311fa2c246d48215284608646a3804d063a3c2c1d184210f6108564c985c50f42215c00687d503f61ca421a8d9308be1e0a038c0090006081c0f980030012081c0e780030012081c10a896900e223f410ccb0b000a1012038c9690012264c001831d0432211474f81ff00e223f210cc31d0012264c94b963306060c04aa280592af1081e4c987232856081c36e8e9e842f23dc2f387230ab21a941d9854f0ca204b49bd812a842b0094001800910ae35c4103c9930e4650ac711831b08bd0636402880318410096004800310da06341e985b9004a148a0c6c003001221b40c681cf846610f20c6c003001221b40c6896903971854662418d8012000c43681cb031a073c0f9c9571889073e4368198831b21b46698993039e1b5c2f0882f00360c54154829308560ccc4c98e9f03e6170c266818d27f218720f9d0f301020a8c57741cf8dae17842de872529121a9474f853f054d06660cc88fc83970024012800282e30c74026899321e605c474f81ff073e0e1a0cccb0b000a047662d80839006313a038c3b728460eb2012c31d009a1b5c43683a3003e08040ff830a803f264c1cf95cf08e9003642b83128013009400f80830882173431f95070e0e11fc35a840b001a1be40018071043217a4008811d1f6a552c8ba8b6506460c9458d887f11022cb429b800914ae121c0e585f480e3007c012863f001a1be401a8070823b1734383847f0bd20044aa586e1011f20945b2407188fe1ad40384083803e0094001800d0c7e541c383847f0d6a1be4029800b043217a4008954b22ea21fc4408ab5165a121c04184d114922b02041c91f0041009600f847f0c7e009422086c52a0e102c001800d0f3e1be4041800b0962086410a801109a21d0c7da85cb1fc22c8458d8b251a1224ec6d48ab924823cec418880922762332041c47f0c7e1104362803500e30c74205847f09623394113849e804b000c00f800d0df2023c0058219047e12c200fc00d0df2000c00f8c4108622da4659802500e2002c62b8219195a020c63e811d088a32340a6c1c11615047647e8c7d0b9a10c435d8b0b1be23cc44228f3d0e060ccc010943d1b3e04b410b872c8107007c001800d0df232cc0128071001608646568b69086231043cf87dd071631ac47e8b0b161237c44659585016e02c464680831bb60f6452884c5092102de58288550d7e0e12041c5df0f3e23cc8a98c5680e32da42188c41011e31f435d85cd11fa01c46ad4025803e10c46208003001a1e7c37c802511fa2c2c0028c570106))))) (q (q (q (ReplayFast.packedGroup 6 0x10a46268c6302520fc430a8429198a02942e2886d022e322464c86bb1b66306c40286752a8230d2024c039004a00240248b5108f6311461b80e9187605d461e8957022f07ec4c985c5022d05d62e686bb12d22a9c47e8fd30b7e2c2c5b1946e81d33114001886d12ad022e32982d0809300e400480250006022c003843d046605d4003843d03f6264c2e2811700921abc07488571e160a22024c99303f6171408b843d007a43e43c1804903ce215c41c828882eb21b400381ce82e33a7c28f87a12c65022e0fd8993053a2d544b4808b023a31442e2811718a605360a688fc822f1cbc32d87848117000c436811c807300e4258800300120094205847f07e20c841e995070116045a0b0c44104ca11fa045c0030012009420581610b7211fc0028a9707a6541c13780091326000c012840b02c2541c0a186530bbe11fc1f8832107a6357430b92cd0b66038c266855106aa022c5188a2b145e17a4008884315ce2c843c9946306e61a2c1a4416188fe0fc419083d32a0e21b408bc4410d7600342f48011108601cc3c9868e807300e408b81ce82873e9418d86ed1d3e0c7c46390d50ec6140c06c4117807207cc01c81cb00720662038c6ed16e500e601c86af004a002400185c510da045c038847b001a03a614e83210852107c38a8443087a012424d86750f2608c2038c0250012000c436811711aa141c01c86af0f6601c46268c45186e30f461d89690e2a2a9c7e9833b1a02108c21285bf09c60582038c1170012000c43680390d5e00940748cc518c604a464c8c8900e20fc46d98967183650bc40286851dbe30d2074c00900721abc4b480e911f9045e004800310da00e43578025022e33146268c631912173421483f110da32244c9800d19961e4c5bf946301de2c6c60d8349285e211457f83c4822f002400180390d5e009408b847b053a21b422185cd064210f42e2800d09361e4ca318a89100a1eb42ff8317094603bc31a845c822f002401c86af004a045c622800310da264c4028c1d009a0c7478586ff00de04860ff901a822f001c62d896901d23d044028c0510be307a074c969161608646f890451e1500e601c81f30072072c01c81cf00720662045c01b0f42215c9c540718852022c631403980720024001886d004a003401e8049189a11ec61e94b7131d0126024842900db318c60d89a91911012646a80490642001c280843d083e1174221870109361c5407787930d222dfc2c7882109ca0fbc1f68aa30d722672024c29d18a6508c4c740398012000c018c65b0b8a264c87c877d03fe0f1474f8afe804b00240018025007200c4205847f0006009400484b106420fc40ba81bf022e16e402486af0dae1b742208e9f00da13448fa85cb01d203c423f84b107e20c84719805b002217a41a48b21163634242ea858f147e34d44bc406d88be050c3b98771248d012600481750e520094038812102f60094018840b001205d40908003022e23d402487290f3e264c02d806d03f610d45bb878104da467c13d84c50c2628b45b941438bce0b42038c03100060024012840b02ea045c001879f00e205c208bc47f09620fc419084490716134422081430d5e36cc08b414387161124394814302f7264c0fd86f282eb000c012800902ea05ec36e8e9f242905ee012941300061e7c0048a7f0036000c3cf85bd1bb61c9447a87f325aa06ac3f8826d0d5213ec0bf8ba904962dca0bad4130f3e014208bc14307b9014647a916c8063000c0128009007200c2024c5ef04da012201cc0510072045c21783330379045e4c99413022e07fc0ba4039932600e43cf8201039a045c0bd86d9178a117a0bdc1870e5220bc34086a911b21fec0d541179326504c08b81759d3e22f445f85c32c3d045e4c986dd08060e7c12a40ab932601348798dd880a3178430f40398f3e23cc39185e71bb6071401c8187105e0b1436e888910ae1b9201cc79f01560afa018c03102f63134631812900060094004899300b6332c0d68c1b02ea32642148005152e279c1f88b810b8a0e2c64491f701de2a846d981d906aa01445bf85670d5e28ac3cc879b007228fc08b891a835b00c40018009004a050c0ba417b80620094004844902eb31dc4078165186905be366884d069100c601280090062048423d8969186e000c02d8c4711fa2c2c5848db11be2090460e816f0716478a0b7c7531b5211ec4b4890d187a2d4461d88dd154e208c41b88311c9626744408d4680630024018802480e3179c479865f00e100c6018800302de024a0b8c20113260e7c1d2904b0fea0e9447a820113260e7c00f87832b9e468445a88e103561a920b7c9930f3e171447a856f05e6006c0fd87290f061b7422f8e9f248d050e2e28993285e00f439486dd08be504c57e4093884e203c0b2831680db1b5c4c981a70f3e147c0ff839f063a17840d686a70d4a11cc0bd81130cd100c64b48dd1028625a4090800300b61d3c3d98db11be22b8c00280651a1e1d4462e931d18a6560cac288fd00da23e41d48b09162629844ff8093110236a472480311a8e137421082e70e06090460f816f180a385c8ec823e82df090447a8993285e08041d2897716ee11c418d960908ca22ec7be414392d2374400180050716313c120880f183d0486001879f1bb61c8c01095cf038a07ec0968b0f02dd01c69b381210afd) (ReplayFast.packedGroup 6 0x1c21a879f20f65684879831b02f1001e00485c500060054120803900ae0554080802d0062264c01d843503f623d4012805b00a60644003842900da3132003c5c50006015c0aa879f11c61aac06d80df017a467c0f484a30e0601c40038049096101c646a850108f60a7420f844309360c5c22e8693064252fc544857907da295c3cc879b08b226ea003c00712d230ec61e86bb0675014e0018009002a264c3cf8e9f1c460c6c5e4404988160f744d48440807723d43cf941300a229fc8a88469003613ec2d3915f0efa1e1445e81b51d3d00e6120899304020e948258039014a10d4091898908e2275418d81b7050a105a01cc8f50f3e504c00d87f322a216f413684fb117a506c74f80f713a900c60188003002a0e2c3cf88f5175a158c4718631233d00c60018053002900b600180150bba00940048031007207ec3978049005a11041ee847f081626a403884b0805b000c0048025002a00c401c8049022e00b42148c4d191231dc60d89a918c6203c0c98c34805b000c01c811700621ecc0168b5108f630e461d89690d76173447e8d5b00ee2c2c58481a11b6237c401d85fd1a6a0e144e482c7094a292c3cd8acc805b000c01c872f03f617740168071a0ee2cac038407792d23c8451d4071825a2c3c0c1402d800600e408b80310126001e4b4800711fa2d540168c5080931774ae780d8807300c44c985dd11e61e7c00d95131dfa0bcc33b8513233d00c601086530bbe264c479879f03f61cbc3c0864b1f4a01c40f18d92802b00541e99507081611fc01c80250012000c01884d10e2a012422086bb001e16e439b80ef07ba02ac291400f88fe110435d950709a21c544c9840b001e0f740778f3b00be2a2442b800d14ae3c2c0fd85f502d6022a007c5c51326102c01e942f040202ac007842f03c2022c5b780771179022e2178857277609ec3ed84c9097e1bda007d42f007a19d42e284d10ba6541c38a899307a6003434285e90022210c1b885a70a42128c0078b2d0912108403bc3a5158d003e23f84410d7636c46f8800f0c060d1c1a4406396721372024c01507a600e4004800310da16e4031886d0b720f4c05485228063002400a83d32a0e102c01c8025000600c42dc8049088250f41ee80ef00be0484031c1930a45017e23f92911512350c2e683d31c6617a400888430f2603042bc837307ee0fe419182808093000c0048025007200c44c981430ca6177c27e8049132635742d98617003641dc266831502a60aa49ea80b2805b03cc5854015807200240018015198a264c4028c35009a0c74879842b2c01005601c80250012000c00a847b188a200c61c80990115005601c80250012035400a81cf12d200b447e8b0b16121d4c02f80e900c63d7c5ac81c118c9018e5b080f318f1017e0e789690006064c47e8b0b1be2232c5898e49161236a40929343016210bc0c981fb13261e8442b807700c6017c7a4402d804a035400a81cf12d200e405b88fd161600b4074cb7119020704648402d839e25a4016818c816f009406a8015039e00e400480030152000c092896911fa2c2c5848b131be236a472488cb268603a4058c18d192231bc65f80b12b0a02da074c7a110ae575403b80e92a3220ec3818fa50a820a9a054c993009a065418e90f301521bb40ff945d025102a60268e9f010209140544129863a01344c9801b02e216f486b9488824b264c05d401581aa00e40128009002a10bc02480d9039e000c0c9896911fa2c2c5898e4926862264079cdb11a924a4202fc5c30ff6017ca0740d98e5e07ec4c9865f024a4ff43c081e90b8606bc37f40498e5e07ec4c9865301e61e0495e95a0802b03540e780d500720094004800312d2005406c88fd161636c40248c1325563202024c969005a0122090c7a12baa03a442b883b00be1504a0740e9abaa264c00d9077062a0aa474f81f4809325a447e8b0b1b62012411a929081b3264c1008d7b062a3a44a2e402d93d61aec2e688fd1ab62c2c0168d48802b188400489930006005432984fd01d21bb47d28e9f063604847d187670eee4c9c0c785a901b104864c98201140249a4239801b078a114a074c621002a194c27e89930b664b3472d801b20ee0ce4281831502a60aa4921826881ab002401c80d5000610f41448993009a3c2c18e90f302423a7a018c11700610356004800310da00e4012896901d2045c06a8099801210bc001819303f625a44c9809911fa2c2c6f892931e620fac422847308760c6c5b7900902b2092c25f87da813321b404c40e992d221b4018808b01ab2dc4640814d1921022e018800d12d221b4283899300921aec04588fd16162c246f88da91e6221144248b5b100a3092045c993009a3c2c18e809b21e6211474f887905de2cea018c9930062022c0748057007e035455f90f281d300c432d886d0b8a264c294918909e61bfc00d8315055103564c9942f040249a41e2408b8062196c4368993009a0c7404d86ff03fe167c154404993d6026201cc049096211fc2058005152e0f4ca838039004a002406a85b904de07ec4c9872f0116058432f93fd024a39a43c085c3063a145437f408b8bbe022a06ac1fb132612c423f840b07e20c84052800310da045c22084d10d7636cc1ee803d285e035401781e503ce0e944ea84710372105a024c039004a00240018049198a)) (q (ReplayFast.packedGroup 6 0xc7c3ea83fd099a506c07d82450222147c30882b5145a575467a808280a7000c2268395000214c4024c1ef0059008e01180492a0e102c001838f132600941ee83910c820c744c4806504420134054805b00a6016422094f9219a03bc1e2801b0102017c2de845f291101962058003071e00941ee83910c820f4c00083c900ca02b2024c02300060e3c012882900923114033805b12ad019e3fe8c4280cb194c2e283511e1601dc03485210afa0b6c1da404980060e3c011802510520e54609804900da016e2e2865b1e1601dc03487d10a41014e436871b15f101260018023071e0094024403f8ffa3042012c03f021d008e00186f90046102ca8383d300a600941ee83910c82016c032817313d6029c077805e80cb008ca83863f0df20f4c029802500b61c1c23f86b50816000c1ee83910c82291433e83f116421bc4684884315ee05f4220405b80060e3c20583dd0722190418e80a90bd618fc23f88f7011e291402d84410d8a15b41138287051e098c02c86c700ee194490b812d0256006c2a4805080b711fc0028b2d215e20cc1f8832107ba18842f9817d050617a400880590f2640841ab8bbf0842108c5908227273e2554517858f06b211e40728a02804b014c01183d32a0e102c37c8003004a04c431f847f287a12c401487f9000a09cc2118425165a0e644198933146d00961c795070df250f401284b100ca00a2029c0230c7e0f4ca83840b0df2000c00083c900a60f741c8864100ce1c1c03880ad11ee01dc32a86651ada25cc2dd805a80e34e7c05f813a80cf102c00183dd0722190405688f700ee19544b986c70c1e04041d086e30315014e47b838f024e2b7c32c8b950b4e014c3a480a303b6079c0b38383089e015413980b50b71014e56f86c7004b049c37c88f7287a0be425840238df2000c02987b3004a20a4011806716a2313423d8c41188a300c10f87070b16200c6848c39037624f44d685cd2522129c2fe813901ce156c23e8a110eb212dc3cb8ab314b6043417d40678046000c01280530df20e5460d8c0f08ba304c5a487070d6a01c449e80f310062ad459687591012019a011c003071e014c0128829063a02a447b85e701163114049802300b21184a7c86c70c8e192c096933a8047000c414808f0bce0e3c18e80a900ee008c4a6812d013204ac25f80510a92573c00d88a304c654fc3e982b911564f42054c25f20810266096894d10ae575404186fb107a16ec15740238bce23dc01186c70ca1024e00182131051022e0018053004a20a404786f9072a306c6078c1300e2022c49e408f8856065a045c003072a1174362820d1692179c414831d11ee291444e86b3165a2c845918803106656348578d0915ce301c4aa895b00d6484c538870300ee194449b812d0116305442b95d5221a1f6c37d823b0255022e43d87930baa1d8414d897a8107215caea88c080ef13bc27995cf273d01c60018395105206ec036c803180d0096a1e80251882311410d837712ad009600188f7287a049c01180250262014c1c7844d06ee019438781cf0df21ad40368cc518b61f3464087c50ff21c1c7ee83210b9a231458d88e705e2023a036c6b50df2020c0028b2d100631dcac6953900d700145968ab51dea019e2fc88cc80cb1cc42f5831d024e23dc363865100ca573c2d484f90b3604044608e9f02fe019a032c37711ee1cc42f581270d8e19441d9831d273e45fc27c86a50036379c681863880b704b43a4405390820004012800300930e54016c2231821009600188f7071e049c56f943d04f22e542d395cf1e3e04040ae80230d8e2d3c00d86fd063a19ec7ce40238df2184417c844d186d001e35a8c7c8007001c10e937512ca010c012805311aa000c23f8e3309a2012c2f480110962110400283f10d762a5c55a8db306920f745908b1b25b20124684858f14ae1c0c31f8ac90f2612d489190a7242612042848ec30ead000e0038437130243840038965004a014c46a843726ea010c4c0821d000600b421e829d09360c843c9856b100a2a5c18b831d07461a842378475004619ec0d9811522fe147a016c6a10059012696c83a50402106473d402d886e4dd4021898112ca00b402488fd12de1de43c7880518fa30a44d4831d181e501c763874525b1014e477800680a313bc8634025800e4dd4021821d12ca23bc029802508fe0f4c268804b0bd2004425885d30f260fc42bc8b1b06921ad4350863e804b000c003821d11de014c9ba804300a20a7419086a112ca107c2e9843d26ea126c3c9858f154615ac54b8043053a140421b88f1130210c442788050e0a2d2c951806b004a0c5c3f1811508ba0e8c08c917f1c55014e0018007086e23c4448879f14a645141c592d522a2546c136844680a3001c3508003000e0874477843726ea010c4c08965005a012447e896f0ef21dbc3c78805195a174c1f88c290f262dfc18e83a301c611bc23a873f0cf606cc37e4049961639440028d8b18ae317462980318e0a2e32016c02d11fa25bc387402d96162c2400287530e2e315a012c3a519c6149c5638146802b504c028400980ca30ea003c007006200b40018009002a264c01c803b086a07ec12088f50f3e2ddc136827b233e3df46a884e9092637a447188af06de2622003c003001200540168031132600e401d81fb0482015c2e281550202) (q (ReplayFast.packedGroup 6 0xc1ca844d0016304c60d8003072a1134005845d13260c741c78969006e0884026893f007e227459688032042301c21087b11e1500fe2158698806f000c1ca844d007e002e4c9831d05c5002601180030df2002423f840b2a0e0f4c31f84d10e86002c1ee83910c8200dc029844101de1b145629171151212c46d4815129da17a2029c31d07a6541c23f86f900a637c45718005096206542f4801110860d5c3dc83eb2805014e268863f2a0e11fc37c8b2d042100de205800307a600041e487ff07921e2c2f98e3308fe014c25880370bd20044a768b2d1be20d2c19f873c80a71e2c190800507e20af455a8b2d090e14cc4d189e514ba2c840a583df145e163c2eb8999045a1f241ac80eb0109002e029802300121d0c26883d32a0e102c37c8003001616e402a8807023d01561e984e10c7e11fc02a85e900223f84130844101c212c202ac4e1026218fc23f805b0882172c362873702a220ac2df834d01e212c42128423130e2172005c053004600243a1863f07a6541c205847f0df2000c1c78055001612c4215864d19c61104362805f0bd2210c14b833f1fb9017e362808b03a6023c59640558a0e1ecc0988273073228f4554881480a700241e983c9015a0f24000800303de200408f40378f1603d40a786b50ba60bec428885316362aac01b8a3b120a0cfc2c74009801231144ab8003071e008c0048c4500a61be462687fd188620a418e80a9180630f4620911f08f62d4402a84cb04b224fca5b87b7165e2ccc49d8ab900be0ccc2158061254607b2030c0030856310408a81371ec21d6410f81d080bf000c41484cb04b224fc3db8b2d15c62cbc5698a4500be174c03086e30dbe3a7c6e1808080c31e4cadc8003071e0c74054922b0e7e382c032806109b2146c67087e680cb1e8c5e086a7271e168cae78f6080c3132c74b88451d3e0dcc91d80fe80bf1edc5998ab9165a2b8c597893b0f2616fc4f6862b0c522dac0648327026e397414c4055987a310488f847b16a223742f6893d0d8a162c576893b142e2c62029c9570df231343fe8c431882000c1c780531116132c3378fd71796467c6f2837906bd014e2838c3d223e11ec5a88003071e237461d85bf0d8a162c4028d09127630749208ac50c5618a4507856101c604543f192bb0cc5002601180030df20e5402980091816303c60d8c1300da1c34001838f089a0c7405483951692117402a893f0f6e2cbc5968a2f127637c444e8aab2b0a36e447c88a513b6017c2e980610b9624f2030c8d3066617cc26588c9044e51c40e883590f460fac0c48e8e80bf27b416b862880ab141c3868003072a2d2422e844d0f660c743d088571d2e24f42e5820d0d8a16ac404813d00d62912004c0530f66000c22683950046019c0048055039611341ca806513d61c3c0e786f9041a1b1402f8b71192231bc9858cbf121616ac2858b191fc22064348405f80c22cb402f40618d8a36c46f88a3b069a2b144018c6680ab000c1c7844d00a60024011839500ce197402a88570f420c7421584672baa048c0fb92c302ce09fc3ea405580a600240018023072a11340338d708013000c0118395089a014c03386f900d200242148cc51966322441691f7199608343c9858f0af22c845448a3b069a17fa004c0030046014c034844d00c2094c283839500ce1ecc37c80090e12107c218843d08860a2c380849b0fd22cbc599879313da34245698ab90fce0c8c1a183250d86138c50886008013000c226954300c2097c0298943004601a415b825300aa141c1ca8067063a1be41c78009066610ac4f5864d00e2023c55a8b2d01062f8c375407187c240dc879818707020622004c0530f66000c1ca80230df200245b88cab192232049858c5b0d2a08342d5880900d50026001839500122b44596807116d2323462b8cad2ac631f42df83f10f264084a318b1b0ea256140b7899c80e320cc038958d215e255453380930e1a1edc9db806a8127324c63c87931c8641fc2c994f080e3314c3db8c5c801300240028c57273a317498e820d13d901a6226806104be0c745d8805512860e5403386f90f42215c0348429198a32cc644882d193247dc038808b011e183454b8ab5239e0c1c34e811509b216bc247852480e33264214825f077e318c038800529e2183454b87e1060d01a642b87a1089a0c745d8805500c2250c1ca80670f661be403485010e12107c218843d08861fa404983c101161ac40e98b2f0b56234443e40938886140412f831d077e0a7403883210d6216ac5ad80af0fbe44fc55a406990ae205c2838395089a019c3d9831d07261be40348b7119563244640930b041a1b142d58813163202bc4048ad715662a64411888680d3113437c8069078227ac04586bb011e2a5c59681d30cae1bac2db8c8d110a236c560408f9b62343c079408b83020962034c8570f421134030825f063a2ec402a89430df20efc0348321000a2ad459680710dd6020c2db87df0fc6323463e89450d21020e30686b5015d01c63b294d70102153ca0d815e80d3215c3d087b316aa314c62b939d18a21b5410685ab0f3a2ad4057406781c2222c02d81cb00cb1be40e7870f023a001454b8ab5165a42bc02f8c9118de4c2c65f8b19101221fc4aa89e12492143403c819f0eb9017e4018c670f6e31c202dc88b01c20c743d0885704b2) (ReplayFast.packedGroup 6 0x15447e40518002000c1238051010501960008af50dea157a028c001040e091c03280508107063419a4071800237b41888e6880df0004123832b11ee0e6c0128e7f08aa17ac1604055961637c46d88001048e25a444c929307d60152036c001048e1c8c47b839b0b0a377422a89071cfe2c0c124845f29122e845f385430d5101ae03f87a110c6151c7c3405180020e6c47b82470bce0b3c81f8057120e1154581894d097e13bc028907b0fa614942a48da700d322ec730402b801a00aa033c001048e177c195839b22162e8474f84cd23f61b42032c001065623dc1cd910b207e2e8458192790dbe4b342a1863d07b5018600080290bbe0cac1cd910b1d3e2e8436f8a4280bf000462d8805048e307a02ad5dd04b5013e9ef800080532e9c0004003806e000c4b481a280470004333825080070004011839b005232d465e8c59191e2db40018c7f11fa013c0ba85cb16162c246548df11b520154ac683a905760fcc486845f06ae32dc6ee884500960c5402f96210102573c392948880bf264c22f854721721604aea849509a61ca40fd94390de5000e0008023005232f465a8003100631b402f86670f96429202fc00d191e1c545b68ca90d6a23f471e858a800700041cd832b221600a42f08003214a016e29880538cce1f2a001c00d16da008c6478c59197a32d46549301124623f443c8883110a4c445848e3d1d5e36a429c858b00061abc3648d79057602042a3810b0d4900a6000839b0046014c3fe8b71198a32440148c8111fa2a9c02785cb16162c246558df11b521824a278055133a0ea47e9848709aa22043818cbf132637743038783291207ec713402980020e6c195910b00b6429429880a107aa01fc044802911f9016e000839b0656442c64885e1214a14c418e80a10b8201fc2ab808911fa32ac9858b0b161238f449185391be236a443c944f0006202446088ff10b621da02ac6cf07ea28ea029c7fd18b5010e006929307f64a42017c00100920e6c0214023805e008c026c001073623dc19590a50a620094307865b00ee045c33083c50c91012e0008ddd13260e6c4c4884501da575446140498002179c47b865b05a250d440f40438c0e085a017c037214a000447b832b0c1e14c418e8077008e068c37c88fd162639249a18b0b1be238f429888f7004601246548c7f25fe00bc06e83610bce1b1c4228651025a010a024c8fd16262ae45848da9161637c46d88b150ffa316c6558c81289e037436288e9215e12a464188a110aa1f043e187b512b627942fe84d511a6269c17482ed139d010eaea846a807f15342d64023804600f64c980010bbe194cad782d1007a573c219872b0b664cf42ba86e9047a4c8201ec0011bba0e6c47b85df0ca656bc5a0962100fe032c2ba8587078900e6000824304723e942c44037887a00ce3fe83a68047008c852402f801a1be465e8ca900571ad43054029819e32aa011c5310002195447b832b014201dc00784c71ada25cc09687490b3a1482007c0010caa23dc195860f00ee1b1c4b9400d867a0002005c4211675002684383850d7631f2002ce0116b9000e38f84251201000600480050006090408f8001282a2f54205400180060014004824113260e3c01c82010002412c0e1866b081a334c0b481f9020a504c00d80810b7a0c6c8e4878700de2802004c005003a002c00180050012047c205839107ba23d41c7800d001e12c41998285213a2de444989392835003e00580050012102ca8386f9005100360058003000a002408f840b07220f7447a838f11ca12c4142835f213a224c3a5400b800a000c004844d043a000c0028009089a20a447a838f0cfe30dc199828506be4274449826d28361ea427d877f22a219e2004c165099e046a002c0090d420012004c009000600149ba8043043a2594005844d08fe012c1e9863f0bd2004425886b50f260fc4477834909a20034590400b80060e3c4c0843726ea010c18e960308ea19ec0d987b10a3e002c881854a801b174c2c74009800600149ba8043071e260421b800907a60f244008641063a580c23a867b03661ec400593a480130024298400b863a260447792d919d64f343a240098006001410e844d00020e54024400580060e3c0048037081600141ee83910c820c744c9800b0442013424b89931d3e1ec40ff95cf018a11da005c009006e001401183d32a0e0f243c580ad0002102c00183dd13260e44320831d09a238cc23f838f069e026c7858667006617a4522832107e2002c0a086af0dae2b1c2e9871508422642005c003071e264c18e89890121001601b80030012002c00283d3079e047a002c003071e002400580051796008c01b84d107a6102c23f886d007a110435785cb001e12c41f8800d0bd200443c994630055003633a803d10da08040068215024600bc0b1907b287d003e004800510da00dc011800f039900160048993006e541c205847f00020f2405d84b1000a2cb44d98993079a50bc02984210e06210c24440378012000c1c78037189a11ec622896900aa20a418e899300b60884026893f007e017c810842108ea11bc3d881ff082e3c2c2cc405f80060e3c414831d1326013401f847b165a200c61c886d1e1609ac4228e9f0f620dd40ff86b72b9d016e01b884080ab00dc62280090006002c402811e80a7264c0bb40378012)))) (q (q (ReplayFast.packedGroup 6 0x36a447b8621215e351c2108423134618dc5a0895514e211e41298a6709ce1f9c65f8c810ec20f2c14d89af0af102c6000803f063a23042d685db0ae61524535945b271d025607686f911d20d841ab87d70d8a4edc36483f3215e2d7406e403f911a00fa02fc05f0013316c3fe8c588007002400e80028013000400180e1016200244b386f9012a037c3cf88f5065637741cd802716f201f474f8fcb2a9a02d424980d704b5038605886f9000600ec00480b10df2038400140958162002437c80031c06109c0388059028a0252058c003003a02c407580010012109c00188b1012903d647a84f70bce1ce43ba40eb8162000c00080eb06560e2c3cf907b11ea00ec990887300d102c600483a7016212e206fc4b9074d02c600480b108860e9c214829d0006037c07a805d049d03d62e683a708621c1c35888fd1b36226c5858de10f1a2a7416c856a81bf037c070c05d0af5037e22188fd16162c245898ab91b5210c41d384290a0200543e380d5083e1c2429a88230e650356000832b07362de42f780ef027e03549a289aa816300241d380b10971037642a899d01b9035647a82f90d8e03a2067c31d03fa037a058c001000602c404f839b015604cc061c0c3018a044205ec9930179030e000839b014d02c60018001073602ac0998519159e031408880e6814f2b3c0734009818602c400180eb01aa007400491b312d20384053884511fa2c2c6f88f3118ca203c61140a78002000c05880c301aa0cc407b80098006030c06a801d0f3e1f7437c88fd161636c407a80070012033c42280a681c302cc22f80e081ef264c072d21503f600041cd80b5086a11c2070c0e101c903d606a80030162030c079c001066217bc7d040f183ca2baa05ac00111ea1e7c3e98da71e02130c9188893016a504a077c00107360cac6ed8b4305f9022e000839b065603ac669879f0116257c6ed865c81d722c400040d58002000c06a80c281b3000406ac1a71b4e02cc06c80808187035405880030cf206a406140518d820142074c00107360cac47983891bbe194421a8a2881cf000447a8fca81ab02c406a8969034a32f206ac0b101aa19e2072c00106560e6c6ee86810e521c947f140e180021c8c4c985e706560e6c6ee878303f6504c07082fd2c4214fc79f40e191e6483c28840dd93a6135206ac00301aa03b406e85f681bf000428b867281bb0fac05b40cf8df232240678c7c800f1aec00340d98212096a06ac0b10cf2567400140cb80020ebc6d38365013208e41218874819300042f7823920cd031647a8318816700043cf928a816302c400181a901650306a099215152a176c18a831b0102006c2be955a817f264c0fd87290de502f600081c3013e3c2a059c0b10006017401d8305016500ee000899300ba070c055839b1c061e7c01d907b1cc902ce4c9805d0386005407685f707d60004195839b16f202ac47a80d106ca2bacad68ae0801323f46f980088163000c00e86f9000602c4000832b11fa2c2c6f880b3017657c403440bb8002005405580b30bda0cac1cd8b7911ea03b41ab83eb016e015c27a8db4816f1a24000401580020cac1cd8b7911ea1e9c287856f002a13c405ac04515d502ce000832b07362de405588f509ee0f1c09f80b301da00240688b3f0e6a2baa059c0010f3e177410240b18df2000c000838b01620fac6d385f70b8221140768889246102c600080ab06560e6c5bc88f507161a2480c91db0ade09341698e6081570004195864f0efd029e2e68624806f00041d8903f02220cac47881c711c500c61178e730002041c786933e8007000c3508031087a000c11980370147000412388ef011f028c0344061931a0002018c0030d42000c9ba896500c220145b88cbf19561de447e803111de3242030c00100c2091c001937512ca30a45a68c2f12de23f401888ef184901860008003214a14c4023898c80a30fd41a4400380060144000843d048e0a22027c5e70f42013a028c00100a2000c123895280ab023c0308054813300042a7836c80a3014400180990002029c12380a9010501f6000807d00f607fc209876c815300046ee839b048e021402b80a900fa104c3fb9621097e573c276852481530004123808500ae37744c98e9f174210ec71184c9062a149412c8202804f00044c9832b073637748858e9f17421334374802723f618742c086f5013a14f43ec95cf06c611c423781fb0309029e000824712d223f45858b091c7a36c46d487530b6e1bac4a280a70146020a053c001048e01a446a83bb2722380401540a380020cac1cd910b1742133474f80851d2e17040ab40998002000c123805101060264044c091011102660008003048e024e041805500d102460008993073601f40ff86dd2c420e7cae740898002091c0428057011237744c98e9f1742388c21d86d909920c5415685810b4222a2047c0011bba0e6c19585e122161b5c74f8ba1099a47ec2c085550c3901ae000806b1741022e000839b207e071c0818e9f17421f4c261874080d302142f68057179a000404280570736369c5d093210fee1e8c25f852b045601a43e9408980020e6c81f85ef0f420f4412c907b1f96020425f8da701fa5202042c00107360cac0e3857680ab00041cd832b0bc2442c74f8ba1099a1b7c30e82ff0d0501460008003048e020c032805112d2) (ReplayFast.packedGroup 6 0x8600085e707fe0cb416140058002000c02380350a61000e00286a1006200140108003006e0e3c000822f1302228c0228e7f003a09c2022c001045e10dc195910b17423a7c0d384cd02b6025a01ec0690716023a01bc001004200141528031006e02140458082806f00c401b80048063001400e802121490096018800080430004002898d000a0004195900b11e2371c257801a800f00041958ba100f65002002c0010656001447a8003071e001c4c98ddd001e0084012879f016600ec03e80811d3e340c45e8681112603c4a094025800a000c1c78007001e02dc01280c500ae19e4019c00111ea005406080a5086a2bacb108045097613c403a4025800a000c1c78007001e029a010c00500060e3c003800f016e02f40138678801f00041958025007a027c06580a5112613fc39580211f3217ac06880e8800f00140018099016e001c02f80ab2365001e0008005013202dc37c88f500060e3c058808d0f3e01a4045800f006603cc00388d50e0e3e840678421086a3784a098b2f0bf6454449d900118f1033e000903f11ea377c06d849309323d2caa6915103ae22ac4578474811b001404c80b7095a02c40028099016e1be400180cf001e02342f680570cf2000405b88f5017613d45908aeb1276045440594c51845033e0028099014f029c05bc001065623d41339267063a4adc28b85b1016e403c82a884a81630004195800500060e3c88580b1034e2e82058c0050132000c005838f0186029c005c00104ce4adc807800a81330014001838f013e032c052802113b20014001838f01960294010809f0162026401940cb80020cac3a64099800a027c33c80010006001404f838f0df20264058808d09ee0f1c7cb88350bd603bc40589ab183e308c071876901a902c604f80a7815619e204fc13f10e10266000838f0266177c00580a680670c5c1cb845c8017000404f80ce800b00040018005087a002c22e8397062e091c0194093abaa3abc461401f80020cac05086e90f960f5401e831d1326262400f876b012618442f2801a812704bc05c8f4b271e1d1c354405380a60002005c005087a08cc0428001008e4292002c00b0106002c00280a92149023661583971821018e000805b01220cac4c983150636013422f80810de602fc231801b0a7e4b14354402380021b5c2f086670046185c30c84c72645016e0008ddd13260804825804d0f061b6422f8da706360df2026c7250fe9002e0008247009a001400581a30002091c18e804b12d2016c2988a9510f202343fe8c7f00c6323a046cc811922018e38a806280b70004123805a80170004123800503460004001838f048e0c740258969012614c44c9809b1e1621e404686af00162b1a046c001013621e4785808d0192264c01685730132337428e95ce8133023406483eb213e2c6c6d486e709b900b6048802c81270004001838f048e0254298408d80020c741008bd3003e1b646d3404d809a001401e806f2149017e61a8397183501360008247000a00f4026402da8d20002004c0010cc2444a002c0050012429404780828013000412381a3000200340028009048e017c37c800319b2183435a808d0596162c9d8802d1a1224ec95f813525224eaa046c00106560284001838f2216001400482470df2183435a93b10a62174c2e0808d207603b41b086272a9645d458d9423165a295c16c85b6811b000435a831d1d5e02c4ae788c110f21bac7ee8b3307d62ae47088ab0801300240028093011901ae00085ef0656215c3d0806b1f96104ca658367013203f2046d0a5001300041238cd90002091c0d18001048e14c40008005048e017c001838f01ae17b400493b10196151c04640cb8e1a1be40708b2116362c94684893b1b522ae458c947d0d8a45e2046c07f063a216c058808d11ae1d94a6b80af877e0a1a046c49d114e03aa004c001000a091c37c805f00060e3c06b80090bda0c746d3808d01c22c6c5928da9157202bc0898f0f0a4216bc2dd95cf01ba11b2057c00101ae032418e832b0df202bc06f80ca815f1abc39d841d035e0ed43568703015d038607683611f6a3b0497f40cb81921be400080190d4a02e43818f78811b00046d3824701ae03242f6832b01c2153c2a68f0f0a0a573c2908cdd116e03ac46b808d019503ae000832b0c1e12741078aea81c300046d380c901c22f0412d40e180020cac04640df8002369ca40808d178103760f5875d0ebe1c3432240d780020cac1ea80a10dbe02542a98683134238e45e0409580020cac05086df07aa0c74263861d01ae0d8c143825f012a027206bc00107aa0cac05086df098e187419780958a862f0202fc001008e14c2002c00100060e3c00290a500ce017c73f83e880bf0214041400f98520e5c60740058002017c00182470a62000419588f70c1e02d4123831d0df20e3c03b8005001e001c66c8095207603b41b08b1b1b52295c0d18de12a961c1c16c86e128f90256058884510b2025205ac00111ee53d457540b18b762234460409580022114757908708262c9455c81a31bc21c1c210875903d622e2007c0010caa02842e084c70a410016000837700ee141c123832b11ee183c37c838f0bce003c3638651025a006c2c185bb007e02c443c85a5000a2c6c26b8360800b33646d4903b0df202545908d09034600140008d431ac2)) (q (ReplayFast.packedGroup 6 0x21b41e7401b8006541c4218019800600243d088571d2e001ca8383d30032009c37c8003000a005c26887150ba616e431f802d1e5500660338008800f000c00f80072a0e0f4c01080230bd2004400c801b0c850066001879300d2006400d863e804702f400340218006001c004950710f2210c3d08857014e1b92003c0032a0e001c0108642800f000c00f83d3000e17a4a838843002212c4018863f0043000c00480f90c820f4c04483ce800f000ca83801f000e008c32140078006001c43c801f00121e8401095070046001400184d10882172c31f86c50bf62c62003c01f0012215c3d0883b0a8e025c0358007018100860019507003e0084321801b00060024a8380210c86007c03640218006007c00480f90c82541c1e9802f00d200842f4801110861e4c00c82290c7d0066001800500f611043628fb516762c8c2108ae700320f82017c003003e0024a8383d3096200bc2f48011108600c4036863e8063000c00b80050f2611043628fb516762c8c58d8ae71b520dfc419829b0796268c4d78626805f013c004401f80aa002200cc29106fd002600f8993001200640178069012e10ac08180871d1e11bc23890a301a6043a00cc069132600e2004c03d0006005c0028019005e11042e686bb0962007c4c983d307921e2ca838045063a002426887151ed616e40258989013621e4aea8b9b0bd201cc4e18329064e2a2458d897b08360d2402883f311490026001831d008a264c1e4808511ee2624038860f001202b2017c03d0006007c1e983c90006014c056401f800a005c00180190792541c31f86f9003e0f0403d8069006a110448c8a8916363ed46418853008500b649d802a803f000c00283c90df2006431f86b52a0e1c1c017881707a612c400f802d00621902016c003002e0014a83863f0df2110402485b9010a173438386b507921e2c023802b03ba0f74684858f005a066c9488ecd06520c9c47b84ab172625ec307885314e602d45b285830a7501260018005002e0f2468c803f9a1200aa00fc01f007b000c32083d30063000c3dd401f800a000c1e486f9003218fc35a95070e0e00bc1e980030962021400f80a10aae00b2017c003000a541c2f488431ac900b60018005002e541c31f87070d6a1be41e4878b09a2174c01585bf1276163c85381b11e560c9c2718963133229e44d185b50a6a39ac34e401f810a028442d807f008a0c7447b860f016a22342a0883f075602ba00dc03100d201ec4c980971d1e016c20780d301ad0066001801f00360f4c1e4899f0006025c02d83c9019200bc3ff85b91e1600f40168573007e184405c8018807f025c02d80c9009a1a9201ecf0b012e016c06e845e805f000c1e480490159008e04b805b020a02444c981171d5e00bc05f80630125007e00d800300820f2404b801f00463b3a00dc017000600141e4950707a618fc37c801b007a1104362803f165a27346f884d100420d8201fc00300d200fc0a4802101160464268403f8006001403d83d30bd20044421836120422c8c2108ae707c20a443dc403d803600d606a806908563a3c10580c68037000c1e983c9133e000c00d84b107920f4c0568003002e001431f84410d8a1be41e983c90f16541c02383dd006a13443a185cb139a00342c7890114ea0f0c42e4035800600142838097010a1be431f83d307921e2ca83862100ee23dc30786c7016a160c2dd803f0bd2004442183611aca2cec59087130842108c56986371df6244423c825314d20d0200dc00307920f4c4cf801b0006033200dc0970129005e0018e32800b11fc001c035002e0014001807b002e00d40d390f30036025c040403581ee005c01a8002802f005c03a401b811e03c474f80e8802f005c0018099010621b4032803c8013002400d401780ea14c4852800300f6037c08080a10216170404e8665002d00160018069000a23d404b80a701f603042458e2080eb000c034800517c203ea018c03100ea01ec0a482d5006104662108534821b1e9c034836881fb025c00740f7818e000a079c06901e610bc3de40c780d2021c85180f6817b01a417040a5885a0ac407e40398856043200bc00300f6011405280c700d200142158e8f0172005c13e846f08da07543bd8038805303ac01480bd03e209b412640018eda000208bc6070001044e39080008223193c000410f84120002086ccdd0001042e1b58000821338fc000410796820002006c00d0b1504166ee80008207384c000404180820002080cb8b000103fe849800081fb2fe400040fb84b6000207cc2470001031e063800081ef476c00040f38e4e0002078c6f5000103be9ee800081db2b3c000409d813a0002075d351000103a6ad8800081c30cc400040a18142000206fc6710001011e023800081a3034400040dd9576000206dc9ab0001035ea40800081ab4ee400040cfa67e0002060ce7f000102f64978000816300344e440a788120002052d10b000102668428000812f0e6c000408f82120002046c1070001022e6788000810b0cac000408186ce000203dc32d000101d6203800080d30ffc000405f88220002022c39d000100de1d880008063117c01885ef02d900c600081490566519c3d78fcd10b61d92002c001000a0ec40019057065a0ffc1b382c901f2130c56d886b010a55340414005800a19e400280ab2149) (q (ReplayFast.packedGroup 5 0x2400380850076025c08280e100fa3a7c0724005800603f40004003800200740018017000a001c220863f0d8a0004004879f2a0e1be400584d10e86172c3ce800d0bf62a5c55a8d09101220c418380790d8637e4184400b80060014a838007088218fc362800100120214005800f1f6a2c846848ecd09460424ae9400f8006000400480b3108a004414f8889112e04341df400b80020724004c0030002004c001800b0b72002404b83c90002190c00780b709b5002e0048097010a0004055801d16f21be4019805d00ad002600280030016001c22080090d7600041c28b21003216e400a80128033000c684809700120f24003844100023464406863f0c82003c05b4015800a000c00384410d760e1458d8da9164224ec04b800111ea02143b480e3002a134405b90a90d7a036c26c8f66802b025c00088f5013e032c06d856e8017000c0008011002a16e4ace87890c8100260018001012e0024007805b016e0314320805700661e92004c0030792000400485b9001601640a284da8017000c00485b9010a0f24000811124ce136a004c0050006001c220863f0d8a259437c8001017602ac5908b2507ba2ae400484d10e863662004c097010a00045bc85ef0156001c04f80cb01ea403c39a80d11bc5001e00080d90012001c00080970186000404b80ed0bbe039a004c00b0001001e00180410c7e00dc0468001010a23d407780eb0016033c6e3805f1f7600940149289020e0e24a8386f909a2136421081150fd9000600086a10006000400380f90c820f4c05183ce800f000c1e483d3133e000c00083d3019a011c0304001800600241e980f90c820f3c0028003000e541c00080111086552c31f80a90011000600d8069003201ec00380090f42215c05280211326007c00095d5111a03cc0fd87fb1f5e077c34d8785006e11a2000c993014a215c3d0806900f620eca8c8113199e10ec83b845708a216f42a080008043000c002801700d2110435d85cd00f60f04a83863f0df21c1c48c8a8916362acc3618fb525261d640ce80b08037001400180070012541c1e980f90c82006c00888432a9618fc05483ce8037001400180072a0e008426887150012006422086bb0b9a0f4c3d08857003616e411284e1152e2fcc54e84a3094e03fc917852d1f0d006e0048007003202a400195070df2006a010c003000a001c00c80092a0e007c00888432a9601bc31f401f801200640378017000a000ca838009000e006422086bb0b9a18fc37c802b1a1217f425182588037000c00280170c7e110435d8259094600fc7664019800a000c00d80070012541c1e980f900321904008954b0c7e) (ReplayFast.packedGroup 0 0x1400189930002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h91 h96 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z2651 52),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z784 96),Z3473,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1509 96),Z4015,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2821,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3697,Z982,Z982⟩,⟨(R u1 Z1650 1),Z4117,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2274⟩,⟨⟨Z457,(R (R Z3099 u116 116) u122 122),Z457,Z457⟩,⟨(R u71 Z1155 71),Z3839,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2381⟩,⟨⟨Z616,(R u120 (R u96 Z3299 96) 120),Z616,Z616⟩,⟨(R u91 Z1368 91),Z3937,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z1952,Z2484⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z3521,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1534,Z4036,Z1534,Z1534⟩,Z2170⟩,⟨⟨(R u71 Z310 71),Z2846,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3735,Z1031,Z1031⟩,⟨Z1687,Z4135,Z1687,Z1687⟩,Z2309⟩,⟨⟨Z504,Z3168,Z504,Z504⟩,⟨(R u57 Z1223 57),Z3876,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1846 u116 116),Z2404⟩,⟨⟨(R u6 Z650 6),Z3324,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1405 91),Z3958,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z1997 71),(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2751 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3591,Z880,Z880⟩,⟨(R u91 Z1573 91),Z4055,(R u91 Z1573 91),(R u91 Z1573 91)⟩,Z2214⟩,⟨⟨(R u1 Z373 1),(R u120 (R Z2908 u116 116) 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3773,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1724,Z4155,Z1724,Z1724⟩,Z2339⟩,⟨⟨(R Z552 u44 44),Z3211,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1271,Z3899,Z1271,Z1271⟩,Z1881,Z2427⟩,⟨⟨(R u7 Z688 7),Z3375,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1428,Z3977,Z1428,Z1428⟩,(R u120 Z2049 120),(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2785,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3641,Z928,Z928⟩,⟨(R u96 Z1626 96),Z4088,(R u96 Z1626 96),(R u96 Z1626 96)⟩,Z2257⟩,⟨⟨Z417,(R u121 Z2944 121),Z417,Z417⟩,⟨Z1110,Z3801,Z1110,Z1110⟩,Z1754,Z2361⟩,⟨⟨Z575,(R Z3260 u125 125),Z575,Z575⟩,⟨Z1307,Z3919,Z1307,Z1307⟩,(R u6 Z1918 6),Z2462⟩,⟨⟨(R u71 Z727 71),Z3425,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1476 u125 125),Z3997,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2096 121),(R u52 Z2597 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u52 Z2661 52),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3485,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1513,Z4021,Z1513,Z1513⟩,Z2147⟩,⟨⟨(R u7 Z292 7),(R u120 Z2833 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1000 u116 116),Z3707,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨(R u1 Z1658 1),Z4122,(R u1 Z1658 1),(R u1 Z1658 1)⟩,Z2280⟩,⟨⟨Z466,(R (R Z3104 u116 116) u122 122),Z466,Z466⟩,⟨Z1164,Z3858,Z1164,Z1164⟩,Z1800,Z2386⟩,⟨⟨Z625,(R u120 Z3304 120),Z625,Z625⟩,⟨(R u91 Z1372 91),Z3942,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u7 Z1967 7),Z2488⟩⟩,⟨⟨⟨Z35,Z2719,Z35,Z35⟩,⟨Z847,Z3545,Z847,Z847⟩,⟨(R (R Z1559 u27 27) u32 32),Z4040,(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2858,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3743,Z1037,Z1037⟩,⟨Z1698,Z4140,Z1698,Z1698⟩,(R Z2326 u125 125)⟩,⟨⟨(R u91 Z512 91),(R Z3180 u58 58),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1235 57),Z3880,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1850 u116 116),Z2412⟩,⟨⟨(R u70 Z661 70),Z3331,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1409 91),Z3962,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z2003 71),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3602,Z889,Z889⟩,⟨(R u91 Z1579 91),Z4060,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2218⟩,⟨⟨(R u1 Z382 1),(R u57 Z2923 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z3780,Z1079,Z1079⟩,⟨Z1731,Z4160,Z1731,Z1731⟩,Z2343⟩,⟨⟨Z557,(R Z3233 u59 59),Z557,Z557⟩,⟨Z1277,Z3903,Z1277,Z1277⟩,Z1889,Z2432⟩,⟨⟨(R u7 Z697 7),Z3382,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z3981,Z1434,Z1434⟩,Z2064,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2790 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z935 91),Z3651,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨(R u96 Z1630 96),Z4104,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2261⟩,⟨⟨Z431,(R u121 Z3028 121),Z431,Z431⟩,⟨(R u7 Z1126 7),Z3810,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1769,Z2366⟩,⟨⟨Z579,Z3265,Z579,Z579⟩,⟨(R Z1319 u122 122),Z3923,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),Z2467⟩,⟨⟨Z735,Z3434,Z735,Z735⟩,⟨(R Z1480 u125 125),Z4001,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2104 121),Z2632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u52 Z2668 52) u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3491,Z814,Z814⟩,⟨(R u96 Z1518 96),Z4025,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2156⟩,⟨⟨(R u7 Z296 7),(R u120 Z2837 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3713,Z1004,Z1004⟩,⟨(R u65 Z1673 65),Z4126,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2297⟩,⟨⟨Z472,(R u57 Z3112 57),Z472,Z472⟩,⟨(R u96 Z1194 96),Z3862,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1821 u44 44),Z2390⟩,⟨⟨Z633,(R u120 (R u96 Z3308 96) 120),Z633,Z633⟩,⟨Z1389,Z3946,Z1389,Z1389⟩,(R u7 Z1974 7),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3568,Z858,Z858⟩,⟨(R u96 Z1564 96),Z4045,(R u96 Z1564 96),(R u96 Z1564 96)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z2893 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3757,Z1045,Z1045⟩,⟨Z1707,Z4145,Z1707,Z1707⟩,Z2330⟩,⟨⟨Z527,Z3198,Z527,Z527⟩,⟨(R u121 Z1252 121),Z3884,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1858,Z2416⟩,⟨⟨(R u70 Z670 70),Z3339,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1413 96),Z3966,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2016,Z2537⟩⟩,⟨⟨⟨Z163,Z2770,Z163,Z163⟩,⟨Z897,Z3610,Z897,Z897⟩,⟨(R u96 Z1618 96),Z4079,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2222⟩,⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3786,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1742,Z4167,Z1742,Z1742⟩,Z2351⟩,⟨⟨Z563,Z3243,Z563,Z563⟩,⟨Z1286,Z3907,Z1286,Z1286⟩,(R Z1900 u69 69),Z2439⟩,⟨⟨(R u7 Z704 7),Z3388,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1451,Z3987,Z1451,Z1451⟩,(R u57 Z2074 57),Z2586⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2794 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3663,Z947,Z947⟩,⟨(R u96 Z1636 96),Z4108,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2265⟩,⟨⟨Z440,(R u121 (R u91 Z3038 91) 121),Z440,Z440⟩,⟨(R u71 Z1139 71),Z3820,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2371⟩,⟨⟨Z599,(R (R Z3286 u32 32) u56 56),Z599,Z599⟩,⟨(R u91 Z1353 91),Z3927,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u70 Z1940 70),Z2472⟩,⟨⟨(R Z760 u32 32),Z3443,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1488,Z4005,Z1488,Z1488⟩,Z2112,(R Z2641 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2701,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z828 65),Z3510,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1523 96),Z4030,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2841 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3719,Z1019,Z1019⟩,⟨(R u65 Z1681 65),Z4131,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2302⟩,⟨⟨Z481,(R u57 Z3122 57),Z481,Z481⟩,⟨(R u120 Z1202 120),Z3868,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1832,Z2396⟩,⟨⟨(R u6 Z642 6),Z3319,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z3952,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u71 Z1988 71),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2742,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3582,Z873,Z873⟩,⟨(R u96 Z1569 96),Z4051,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z2900 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3762,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1718,Z4150,Z1718,Z1718⟩,Z2334⟩,⟨⟨Z539,(R (R Z3207 u122 122) u125 125),Z539,Z539⟩,⟨(R u121 Z1260 121),Z3895,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1874 u5 5),Z2421⟩,⟨⟨(R u70 Z677 70),Z3353,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1418 96),Z3973,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2042,(R u52 Z2545 52)⟩⟩,⟨⟨⟨Z189,(R u120 Z2781 120),Z189,Z189⟩,⟨(R Z919 u27 27),Z3625,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨(R u96 Z1622 96),Z4083,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2253⟩,⟨⟨(R u65 Z405 65),(R u121 Z2937 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3794,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2357⟩,⟨⟨Z568,Z3254,Z568,Z568⟩,⟨(R Z1294 u58 58),Z3915,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1909 6),(R Z2458 u44 44)⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z3993,Z1456,Z1456⟩,(R u57 Z2081 57),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2806,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u52 Z966 52),Z3689,(R u52 Z966 52),(R u52 Z966 52)⟩,⟨Z1640,Z4113,Z1640,Z1640⟩,Z2269⟩,⟨⟨Z450,Z3052,Z450,Z450⟩,⟨(R u71 Z1148 71),Z3830,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2377⟩,⟨⟨Z609,(R u96 Z3294 96),Z609,Z609⟩,⟨(R u91 Z1360 91),Z3933,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1947 70),Z2479⟩,⟨⟨Z772,Z3469,Z772,Z772⟩,⟨Z1500,Z4011,Z1500,Z1500⟩,Z2126,(R Z2645 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u52 Z2655 52),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z3477,Z787,Z787⟩,⟨(R u96 Z1510 96),Z4016,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z285 7),Z2823,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z3701,Z989,Z989⟩,⟨(R u1 Z1653 1),Z4118,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2275⟩,⟨⟨Z459,(R (R Z3100 u116 116) u122 122),Z459,Z459⟩,⟨(R u71 Z1156 71),Z3840,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2382⟩,⟨⟨Z618,(R u96 Z3300 96),Z618,Z618⟩,⟨(R u91 Z1369 91),Z3938,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z1958,Z2485⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z837 65),Z3522,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1549,Z4037,Z1549,Z1549⟩,Z2181⟩,⟨⟨(R u71 Z311 71),Z2847,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3737,Z1032,Z1032⟩,⟨Z1693,Z4137,Z1693,Z1693⟩,Z2311⟩,⟨⟨(R u91 Z506 91),Z3172,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1225 57),Z3877,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2409⟩,⟨⟨(R u6 Z651 6),Z3325,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z3959,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u71 Z1999 71),(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3593,Z882,Z882⟩,⟨Z1575,Z4056,Z1575,Z1575⟩,Z2215⟩,⟨⟨(R u1 Z376 1),(R u120 Z2909 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z3775,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1725,Z4156,Z1725,Z1725⟩,Z2340⟩,⟨⟨(R Z553 u44 44),Z3221,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1272,Z3900,Z1272,Z1272⟩,Z1883,Z2429⟩,⟨⟨(R u7 Z691 7),Z3376,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1429,Z3978,Z1429,Z1429⟩,(R u120 Z2051 120),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2786,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z929 91),Z3642,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨(R u96 Z1627 96),Z4089,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2258⟩,⟨⟨Z421,(R (R (R u121 Z2945 121) u122 122) u125 125),Z421,Z421⟩,⟨(R u7 Z1120 7),Z3803,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2362⟩,⟨⟨Z576,(R Z3261 u125 125),Z576,Z576⟩,⟨Z1312,Z3920,Z1312,Z1312⟩,(R u6 Z1920 6),Z2463⟩,⟨⟨(R u71 Z729 71),Z3427,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1477 u125 125),Z3998,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2098 121),(R u52 Z2600 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u52 Z2662 52),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z804 1),Z3486,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1514,Z4022,Z1514,Z1514⟩,Z2148⟩,⟨⟨(R u7 Z293 7),(R u120 Z2834 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1001 u116 116),Z3708,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨(R u1 Z1659 1),Z4123,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2281⟩,⟨⟨Z468,(R u57 Z3106 57),Z468,Z468⟩,⟨(R (R Z1187 u32 32) u56 56),Z3859,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u52 Z1802 52),Z2387⟩,⟨⟨(R Z627 u69 69),(R u120 (R u96 Z3305 96) 120),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1373 91),Z3943,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u7 Z1968 7),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2721,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3563,Z849,Z849⟩,⟨(R u96 (R u91 Z1561 91) 96),Z4041,(R u96 (R u91 Z1561 91) 96),(R u96 (R u91 Z1561 91) 96)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z315,(R u120 Z2887 120),Z315,Z315⟩,⟨Z1039,Z3746,Z1039,Z1039⟩,⟨Z1701,Z4141,Z1701,Z1701⟩,(R Z2327 u125 125)⟩,⟨⟨(R u91 Z516 91),(R Z3181 u58 58),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3881,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1851 u116 116),Z2413⟩,⟨⟨(R u70 Z664 70),Z3333,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1410 91),Z3963,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z2004 71),(R u121 Z2529 121)⟩⟩,⟨⟨⟨Z141,Z2760,Z141,Z141⟩,⟨Z892,Z3606,Z892,Z892⟩,⟨(R u96 Z1615 96),Z4061,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2219⟩,⟨⟨(R u1 Z383 1),(R u57 Z2924 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z3782,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1733,Z4161,Z1733,Z1733⟩,Z2345⟩,⟨⟨Z558,(R Z3234 u59 59),Z558,Z558⟩,⟨Z1280,Z3904,Z1280,Z1280⟩,Z1890,Z2433⟩,⟨⟨(R u7 Z700 7),Z3384,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1439,Z3982,Z1439,Z1439⟩,(R u57 Z2067 57),Z2573⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2791 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3654,Z937,Z937⟩,⟨(R u96 Z1631 96),Z4105,(R u96 Z1631 96),(R u96 Z1631 96)⟩,Z2262⟩,⟨⟨Z433,(R u121 (R u91 Z3029 91) 121),Z433,Z433⟩,⟨(R u7 Z1127 7),Z3816,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,Z2367⟩,⟨⟨Z580,Z3267,Z580,Z580⟩,⟨(R Z1320 u122 122),Z3924,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),Z2468⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1481,Z4002,Z1481,Z1481⟩,(R u121 Z2106 121),Z2633⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u52 Z2670 52) u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3495,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1519 96),Z4026,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2158⟩,⟨⟨(R u7 Z297 7),(R u120 Z2838 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1008,Z3715,Z1008,Z1008⟩,⟨(R u65 Z1675 65),Z4127,(R u65 Z1675 65),(R u65 Z1675 65)⟩,Z2299⟩,⟨⟨Z473,(R u57 Z3116 57),Z473,Z473⟩,⟨(R u120 Z1196 120),Z3863,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1826,Z2392⟩,⟨⟨(R u6 Z635 6),(R u120 (R u96 Z3310 96) 120),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z3947,Z1390,Z1390⟩,(R u7 Z1976 7),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2725,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3569,Z860,Z860⟩,⟨(R u96 (R u91 Z1565 91) 96),Z4046,(R u96 (R u91 Z1565 91) 96),(R u96 (R u91 Z1565 91) 96)⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z2894 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3758,Z1048,Z1048⟩,⟨Z1710,Z4146,Z1710,Z1710⟩,Z2331⟩,⟨⟨Z528,Z3204,Z528,Z528⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3885,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1860,Z2418⟩,⟨⟨(R u70 Z673 70),Z3341,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1414 96),Z3967,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2022,Z2541⟩⟩,⟨⟨⟨Z164,Z2771,Z164,Z164⟩,⟨Z898,Z3611,Z898,Z898⟩,⟨(R u96 Z1619 96),Z4080,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2250⟩,⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3787,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1743,Z2353⟩,⟨⟨Z565,Z3245,Z565,Z565⟩,⟨(R Z1291 u58 58),Z3908,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2444⟩,⟨⟨(R u7 Z706 7),Z3390,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1452,Z3988,Z1452,Z1452⟩,(R u57 Z2076 57),(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2796,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3665,Z951,Z951⟩,⟨(R u96 Z1637 96),Z4110,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2266⟩,⟨⟨Z442,(R u121 Z3039 121),Z442,Z442⟩,⟨(R u71 Z1142 71),Z3823,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2372⟩,⟨⟨(R Z601 u5 5),Z3291,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1356 91),Z3928,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1941 70),Z2473⟩,⟨⟨(R Z763 u32 32),Z3445,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1490,Z4006,Z1490,Z1490⟩,Z2117,(R Z2642 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3512,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1525,Z4031,Z1525,Z1525⟩,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z303 71),Z2843,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3721,Z1022,Z1022⟩,⟨(R u65 Z1682 65),Z4132,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2303⟩,⟨⟨(R Z495 u27 27),(R u57 Z3123 57),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3873,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,Z1834,Z2398⟩,⟨⟨(R u6 Z644 6),Z3320,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z3955,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u71 Z1991 71),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3583,Z875,Z875⟩,⟨(R u96 Z1570 96),Z4052,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2204⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z2901 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3763,Z1057,Z1057⟩,⟨Z1720,Z4151,Z1720,Z1720⟩,Z2335⟩,⟨⟨(R Z549 u44 44),(R Z3208 u125 125),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1261 121),Z3896,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1875 u5 5),Z2422⟩,⟨⟨(R u70 Z679 70),Z3359,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1419 96),Z3974,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u120 Z2043 120),Z2547⟩⟩,⟨⟨⟨Z190,(R u120 Z2782 120),Z190,Z190⟩,⟨(R Z923 u27 27),Z3632,(R Z923 u27 27),(R Z923 u27 27)⟩,⟨(R u96 Z1623 96),Z4084,(R u96 Z1623 96),(R u96 Z1623 96)⟩,Z2254⟩,⟨⟨(R u65 Z409 65),(R u121 Z2938 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z3795,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1747,Z2358⟩,⟨⟨Z569,Z3257,Z569,Z569⟩,⟨(R Z1295 u58 58),Z3916,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2459⟩,⟨⟨(R u71 Z721 71),Z3417,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1460,Z3994,Z1460,Z1460⟩,(R u57 Z2083 57),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2817,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3690,Z972,Z972⟩,⟨(R u1 Z1644 1),Z4114,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2270⟩,⟨⟨Z451,(R u52 Z3070 52),Z451,Z451⟩,⟨(R u71 Z1150 71),Z3833,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2378⟩,⟨⟨Z610,(R u120 Z3295 120),Z610,Z610⟩,⟨(R u91 Z1362 91),Z3934,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u70 Z1949 70),Z2480⟩,⟨⟨(R u96 Z775 96),Z3470,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1502 u32 32),Z4012,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2135,Z2646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u52 Z2656 52),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z792,Z3479,Z792,Z792⟩,⟨(R u96 Z1511 96),Z4018,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z286 7),Z2824,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3703,Z998,Z998⟩,⟨(R u1 Z1655 1),Z4120,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2276⟩,⟨⟨Z460,(R Z3101 u122 122),Z460,Z460⟩,⟨Z1158,Z3841,Z1158,Z1158⟩,Z1798,Z2383⟩,⟨⟨Z619,(R u120 Z3301 120),Z619,Z619⟩,⟨(R u91 Z1370 91),Z3939,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u7 Z1962 7),Z2486⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z840,Z3524,Z840,Z840⟩,⟨Z1550,Z4038,Z1550,Z1550⟩,Z2185⟩,⟨⟨(R u71 Z312 71),Z2849,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3739,Z1034,Z1034⟩,⟨Z1695,Z4138,Z1695,Z1695⟩,(R Z2323 u125 125)⟩,⟨⟨Z507,Z3178,Z507,Z507⟩,⟨(R u57 Z1226 57),Z3878,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1848 u116 116),Z2410⟩,⟨⟨(R u6 Z653 6),Z3327,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z3960,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u71 Z2000 71),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3596,Z884,Z884⟩,⟨Z1576,Z4057,Z1576,Z1576⟩,Z2216⟩,⟨⟨(R u1 Z377 1),(R u120 (R Z2910 u116 116) 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3776,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1727,Z4157,Z1727,Z1727⟩,Z2341⟩,⟨⟨Z554,Z3231,Z554,Z554⟩,⟨Z1274,Z3901,Z1274,Z1274⟩,Z1884,Z2430⟩,⟨⟨(R u7 Z694 7),Z3378,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1430,Z3979,Z1430,Z1430⟩,(R u120 Z2054 120),(R u52 Z2557 52)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2787,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3644,Z931,Z931⟩,⟨(R u96 Z1628 96),Z4102,(R u96 Z1628 96),(R u96 Z1628 96)⟩,Z2259⟩,⟨⟨Z424,(R u121 Z3026 121),Z424,Z424⟩,⟨(R u7 Z1122 7),Z3805,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2363⟩,⟨⟨Z577,(R Z3263 u125 125),Z577,Z577⟩,⟨(R Z1317 u122 122),Z3921,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1921 6),Z2464⟩,⟨⟨(R u71 Z730 71),Z3428,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z3999,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2100 121),Z2606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u52 Z2663 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3488,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1516,Z4023,Z1516,Z1516⟩,Z2150⟩,⟨⟨(R u7 Z294 7),(R u120 Z2835 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1002 u116 116),Z3710,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨Z1661,Z4124,Z1661,Z1661⟩,Z2283⟩,⟨⟨Z469,(R u57 Z3110 57),Z469,Z469⟩,⟨(R u96 Z1191 96),Z3860,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u52 Z1805 52),Z2388⟩,⟨⟨(R Z628 u69 69),(R u96 Z3306 96),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1374 91),Z3944,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u7 Z1971 7),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2722,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3564,Z854,Z854⟩,⟨(R u96 Z1562 96),Z4042,(R u96 Z1562 96),(R u96 Z1562 96)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2888 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3749,Z1041,Z1041⟩,⟨Z1704,Z4142,Z1704,Z1704⟩,(R Z2328 u125 125)⟩,⟨⟨(R u91 Z519 91),(R Z3183 u58 58),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1249 121),Z3882,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2414⟩,⟨⟨(R u70 Z667 70),Z3335,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1411 91),Z3964,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2005,(R u121 Z2531 121)⟩⟩,⟨⟨⟨Z161,Z2761,Z161,Z161⟩,⟨Z894,Z3608,Z894,Z894⟩,⟨(R u96 Z1616 96),Z4062,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2220⟩,⟨⟨(R u1 Z385 1),(R u57 Z2925 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3783,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1736,Z4165,Z1736,Z1736⟩,Z2346⟩,⟨⟨Z560,(R Z3236 u59 59),Z560,Z560⟩,⟨Z1281,Z3905,Z1281,Z1281⟩,Z1892,Z2434⟩,⟨⟨(R u7 Z701 7),Z3385,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1440,Z3983,Z1440,Z1440⟩,(R u57 Z2070 57),Z2574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2792 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z939 91),Z3656,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨(R u96 Z1634 96),Z4106,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2263⟩,⟨⟨Z434,(R u121 Z3036 121),Z434,Z434⟩,⟨(R u7 Z1129 7),Z3817,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2368⟩,⟨⟨Z590,Z3270,Z590,Z590⟩,⟨(R Z1321 u122 122),Z3925,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2470⟩,⟨⟨Z746,Z3439,Z746,Z746⟩,⟨Z1486,Z4003,Z1486,Z1486⟩,(R u121 Z2107 121),Z2636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u52 Z2673 52) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3501,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1520 96),Z4027,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2161⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2839 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3716,Z1013,Z1013⟩,⟨(R u65 Z1676 65),Z4129,(R u65 Z1676 65),(R u65 Z1676 65)⟩,Z2300⟩,⟨⟨Z474,(R u57 Z3117 57),Z474,Z474⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3864,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1827,Z2394⟩,⟨⟨(R u6 Z638 6),Z3317,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z3948,Z1391,Z1391⟩,(R u7 Z1977 7),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2726,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3570,Z863,Z863⟩,⟨(R u96 (R u91 Z1566 91) 96),Z4047,(R u96 (R u91 Z1566 91) 96),(R u96 (R u91 Z1566 91) 96)⟩,Z2200⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z2895 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3759,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1715,Z4147,Z1715,Z1715⟩,Z2332⟩,⟨⟨Z530,(R (R Z3205 u122 122) u125 125),Z530,Z530⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3886,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1866,Z2419⟩,⟨⟨(R u70 Z674 70),Z3351,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,Z3968,Z1415,Z1415⟩,(R Z2034 u56 56),(R u52 Z2542 52)⟩⟩,⟨⟨⟨Z187,(R Z2776 u56 56),Z187,Z187⟩,⟨Z902,Z3613,Z902,Z902⟩,⟨(R u96 Z1620 96),Z4081,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2251⟩,⟨⟨(R u65 Z402 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3789,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1744,Z2354⟩,⟨⟨Z566,Z3246,Z566,Z566⟩,⟨(R Z1292 u58 58),Z3911,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),(R Z2456 u44 44)⟩,⟨⟨(R u71 Z714 71),Z3412,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1453,Z3991,Z1453,Z1453⟩,(R u57 Z2078 57),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2797,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u52 Z955 52),Z3666,(R u52 Z955 52),(R u52 Z955 52)⟩,⟨(R u96 Z1638 96),Z4111,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2267⟩,⟨⟨Z443,(R u121 (R u91 Z3040 91) 121),Z443,Z443⟩,⟨(R u71 Z1144 71),Z3824,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2374⟩,⟨⟨(R Z602 u5 5),(R u120 Z3292 120),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1358 91),Z3929,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u70 Z1944 70),Z2474⟩,⟨⟨(R u96 Z768 96),Z3446,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1491,Z4009,Z1491,Z1491⟩,Z2122,(R Z2643 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z832 65),Z3517,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1526,Z4032,Z1526,Z1526⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3722,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u65 Z1684 65),Z4133,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2304⟩,⟨⟨(R Z500 u27 27),(R u57 Z3124 57),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3874,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1836,Z2399⟩,⟨⟨(R u6 Z647 6),Z3321,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1403 91),Z3956,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z1993 71),Z2511⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2748 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3585,Z876,Z876⟩,⟨(R u91 Z1571 91),Z4053,(R u91 Z1571 91),(R u91 Z1571 91)⟩,Z2205⟩,⟨⟨Z368,(R u120 (R Z2906 u116 116) 120),Z368,Z368⟩,⟨(R u6 Z1063 6),Z3769,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1721,Z4152,Z1721,Z1721⟩,Z2336⟩,⟨⟨(R Z550 u44 44),(R (R Z3209 u122 122) u125 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1269,Z3897,Z1269,Z1269⟩,Z1879,Z2424⟩,⟨⟨Z682,Z3372,Z682,Z682⟩,⟨(R u96 Z1420 96),Z3975,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u120 Z2045 120),Z2548⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2783 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3633,Z925,Z925⟩,⟨(R u96 Z1624 96),Z4085,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2255⟩,⟨⟨(R u65 Z411 65),(R u121 Z2942 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z3797,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,Z2359⟩,⟨⟨Z572,(R Z3258 u125 125),Z572,Z572⟩,⟨Z1300,Z3917,Z1300,Z1300⟩,(R u6 Z1914 6),(R Z2460 u44 44)⟩,⟨⟨(R u71 Z723 71),Z3422,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z3995,Z1462,Z1462⟩,Z2086,Z2594⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2819,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3691,Z978,Z978⟩,⟨(R u1 Z1647 1),Z4115,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2272⟩,⟨⟨Z453,(R (R (R Z3075 u44 44) u58 58) u59 59),Z453,Z453⟩,⟨(R u71 Z1152 71),Z3835,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2379⟩,⟨⟨Z612,(R u96 Z3297 96),Z612,Z612⟩,⟨(R u91 Z1365 91),Z3935,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1950 70),Z2482⟩,⟨⟨(R u96 Z777 96),Z3471,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R Z1505 u32 32),Z4013,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2138 u44 44) u58 58),(R u52 Z2649 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z2657 52),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3483,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1512,Z4020,Z1512,Z1512⟩,Z2145⟩,⟨⟨(R u7 Z287 7),(R Z2829 u56 56),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z999 u116 116),Z3706,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨(R u1 Z1656 1),Z4121,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2278⟩,⟨⟨Z463,(R (R Z3102 u116 116) u122 122),Z463,Z463⟩,⟨Z1163,Z3854,Z1163,Z1163⟩,Z1799,Z2385⟩,⟨⟨Z622,(R u96 Z3303 96),Z622,Z622⟩,⟨(R u91 Z1371 91),Z3940,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u7 Z1965 7),Z2487⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3534,Z845,Z845⟩,⟨(R (R Z1555 u27 27) u32 32),Z4039,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,Z2188⟩,⟨⟨(R u71 Z313 71),Z2850,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3742,Z1035,Z1035⟩,⟨Z1696,Z4139,Z1696,Z1696⟩,(R Z2325 u125 125)⟩,⟨⟨(R u91 Z510 91),(R Z3179 u58 58),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1234 57),Z3879,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1849 u116 116),Z2411⟩,⟨⟨Z656,Z3328,Z656,Z656⟩,⟨(R u96 (R u91 Z1408 91) 96),Z3961,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u71 Z2002 71),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3599,Z886,Z886⟩,⟨(R u91 Z1578 91),Z4058,(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2217⟩,⟨⟨(R u1 Z379 1),(R u120 (R Z2911 u116 116) 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3778,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1730,Z4159,Z1730,Z1730⟩,Z2342⟩,⟨⟨Z555,(R Z3232 u59 59),Z555,Z555⟩,⟨Z1275,Z3902,Z1275,Z1275⟩,Z1886,Z2431⟩,⟨⟨(R u7 Z695 7),Z3380,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1431,Z3980,Z1431,Z1431⟩,Z2059,Z2560⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2788,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z933 91),Z3645,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨(R u96 Z1629 96),Z4103,(R u96 Z1629 96),(R u96 Z1629 96)⟩,Z2260⟩,⟨⟨Z425,(R u121 Z3027 121),Z425,Z425⟩,⟨(R u7 Z1124 7),Z3806,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1768,Z2365⟩,⟨⟨Z578,Z3264,Z578,Z578⟩,⟨(R Z1318 u122 122),Z3922,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1923 6),Z2465⟩,⟨⟨(R u71 Z732 71),Z3433,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1479 u125 125),Z4000,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2102 121),(R Z2620 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u52 Z2667 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3489,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1517,Z4024,Z1517,Z1517⟩,Z2154⟩,⟨⟨(R u7 Z295 7),(R u120 Z2836 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1003 u116 116),Z3712,(R Z1003 u116 116),(R Z1003 u116 116)⟩,⟨(R u65 Z1670 65),Z4125,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2287⟩,⟨⟨Z471,(R u57 Z3111 57),Z471,Z471⟩,⟨(R u120 Z1193 120),Z3861,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u52 Z1811 52),Z2389⟩,⟨⟨(R Z630 u69 69),(R u120 Z3307 120),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,Z3945,Z1375,Z1375⟩,(R u7 Z1973 7),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2723,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3566,Z856,Z856⟩,⟨(R u96 Z1563 96),Z4043,(R u96 Z1563 96),(R u96 Z1563 96)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z2889 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3756,Z1043,Z1043⟩,⟨Z1705,Z4144,Z1705,Z1705⟩,Z2329⟩,⟨⟨Z522,(R Z3184 u58 58),Z522,Z522⟩,⟨(R u121 Z1251 121),Z3883,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1855,Z2415⟩,⟨⟨(R u70 Z668 70),Z3337,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 Z1412 96),Z3965,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2011,(R u121 Z2532 121)⟩⟩,⟨⟨⟨Z162,Z2762,Z162,Z162⟩,⟨Z896,Z3609,Z896,Z896⟩,⟨(R u96 Z1617 96),Z4078,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2221⟩,⟨⟨(R u1 Z386 1),(R u57 Z2926 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3784,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1741,Z4166,Z1741,Z1741⟩,Z2348⟩,⟨⟨Z562,(R Z3237 u59 59),Z562,Z562⟩,⟨Z1283,Z3906,Z1283,Z1283⟩,Z1895,Z2435⟩,⟨⟨(R u7 Z703 7),Z3386,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1450,Z3984,Z1450,Z1450⟩,(R u57 Z2072 57),Z2577⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2793 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z942 91),Z3661,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨(R u96 Z1635 96),Z4107,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2264⟩,⟨⟨Z437,(R u121 Z3037 121),Z437,Z437⟩,⟨(R u7 Z1130 7),Z3818,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2369⟩,⟨⟨Z596,Z3276,Z596,Z596⟩,⟨(R u91 Z1350 91),Z3926,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1938 70),Z2471⟩,⟨⟨Z752,Z3441,Z752,Z752⟩,⟨Z1487,Z4004,Z1487,Z1487⟩,(R u121 Z2109 121),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2700,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z826 65),Z3505,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u96 Z1522 96),Z4029,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z301 71),(R u120 Z2840 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3718,Z1017,Z1017⟩,⟨(R u65 Z1679 65),Z4130,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2301⟩,⟨⟨Z478,(R u57 Z3118 57),Z478,Z478⟩,⟨(R u96 Z1200 96),Z3866,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1830,Z2395⟩,⟨⟨(R u6 Z641 6),Z3318,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,Z3951,Z1395,Z1395⟩,(R u7 Z1978 7),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2729,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3581,Z868,Z868⟩,⟨(R u96 (R u91 Z1567 91) 96),Z4049,(R u96 (R u91 Z1567 91) 96),(R u96 (R u91 Z1567 91) 96)⟩,Z2201⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z2899 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3760,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1716,Z4148,Z1716,Z1716⟩,Z2333⟩,⟨⟨Z533,(R (R Z3206 u122 122) u125 125),Z533,Z533⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3888,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1869,Z2420⟩,⟨⟨(R u70 Z676 70),Z3352,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z3969,Z1416,Z1416⟩,Z2038,(R u52 Z2544 52)⟩⟩,⟨⟨⟨Z188,(R u120 Z2780 120),Z188,Z188⟩,⟨Z905,Z3620,Z905,Z905⟩,⟨(R u96 Z1621 96),Z4082,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2252⟩,⟨⟨(R u65 Z403 65),(R u121 Z2936 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3793,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1745,Z2356⟩,⟨⟨Z567,Z3247,Z567,Z567⟩,⟨(R Z1293 u58 58),Z3912,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z717 71),Z3413,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1454,Z3992,Z1454,Z1454⟩,(R u57 Z2080 57),(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2804,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u52 Z961 52),Z3670,(R u52 Z961 52),(R u52 Z961 52)⟩,⟨(R u96 Z1639 96),Z4112,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2268⟩,⟨⟨Z448,(R u121 (R u91 Z3041 91) 121),Z448,Z448⟩,⟨(R u71 Z1146 71),Z3825,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2376⟩,⟨⟨Z607,Z3293,Z607,Z607⟩,⟨(R u91 Z1359 91),Z3930,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1946 70),Z2476⟩,⟨⟨(R u96 Z771 96),Z3454,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1499,Z4010,Z1499,Z1499⟩,Z2124,(R Z2644 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z834 65),Z3519,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1532,Z4034,Z1532,Z1532⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3733,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u65 Z1685 65),Z4134,(R u65 Z1685 65),(R u65 Z1685 65)⟩,Z2306⟩,⟨⟨(R u91 Z503 91),Z3158,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1216,Z3875,Z1216,Z1216⟩,Z1838,Z2401⟩,⟨⟨(R u6 Z648 6),Z3323,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1404 91),Z3957,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z1994 71),(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2750 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3589,Z878,Z878⟩,⟨(R u91 Z1572 91),Z4054,(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2209⟩,⟨⟨(R u1 Z370 1),(R u120 (R Z2907 u116 116) 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3771,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1722,Z4153,Z1722,Z1722⟩,Z2337⟩,⟨⟨(R Z551 u44 44),(R Z3210 u122 122),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1270,Z3898,Z1270,Z1270⟩,Z1880,Z2425⟩,⟨⟨Z686,Z3373,Z686,Z686⟩,⟨Z1421,Z3976,Z1421,Z1421⟩,Z2048,Z2551⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2784,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z926 91),Z3635,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨(R u96 Z1625 96),Z4087,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2256⟩,⟨⟨(R u65 Z412 65),(R u121 Z2943 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z3799,Z1105,Z1105⟩,Z1751,Z2360⟩,⟨⟨Z574,(R Z3259 u125 125),Z574,Z574⟩,⟨Z1301,Z3918,Z1301,Z1301⟩,(R u6 Z1915 6),(R Z2461 u44 44)⟩,⟨⟨(R u71 Z726 71),Z3424,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1466,Z3996,Z1466,Z1466⟩,(R u121 Z2093 121),(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2820,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3696,Z980,Z980⟩,⟨(R u1 Z1649 1),Z4116,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2273⟩,⟨⟨Z454,Z3097,Z454,Z454⟩,⟨(R u71 Z1153 71),Z3837,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2380⟩,⟨⟨Z613,(R u120 Z3298 120),Z613,Z613⟩,⟨(R u91 Z1366 91),Z3936,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u70 Z1951 70),Z2483⟩,⟨⟨(R u96 Z781 96),Z3472,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1508 96),Z4014,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R (R Z2140 u44 44) u58 58),(R u52 Z2650 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
