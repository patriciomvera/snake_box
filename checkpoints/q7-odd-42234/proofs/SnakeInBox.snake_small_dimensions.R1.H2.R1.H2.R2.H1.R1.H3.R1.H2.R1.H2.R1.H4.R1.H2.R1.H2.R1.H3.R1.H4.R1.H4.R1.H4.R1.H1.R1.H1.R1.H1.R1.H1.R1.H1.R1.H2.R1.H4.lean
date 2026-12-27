import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2477029 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 52233044189211) (lf 3195139)) (node (lf 46732801155093) (lf 136902151184565) (lf 130857454854342) (lf 16912523388)) (node (lf 4362346521) (lf 69823216705567) (lf 1067481769849749676) (lf 92369177608216)) (node (lf 6789194545579406164104) (lf 3837319124235667931144) (lf 545000433883349080) (lf 139650460008506))) (node (node (lf 581639) (lf 846777897163456660) (lf 8389369885) (lf 3326223)) (node (lf 3246879176145877778452) (lf 104466155389082) (lf 66528037642341) (lf 589831)) (node (lf 29140078338083) (lf 140200551866527) (lf 69826438291535) (lf 100066832859176)) (node (lf 129205167022243) (lf 15906480325) (lf 8389615723) (lf 917576))) (node (node (lf 1679493) (lf 35737953558581) (lf 51683221241888) (lf 3252619)) (node (lf 10604478619) (lf 68723570810909) (lf 136355080077480) (lf 16912449543)) (node (lf 56627600613411) (lf 141300197744829) (lf 4169459615997977296944) (lf 12080185396)) (node (lf 15906218149) (lf 62127843418185) (lf 139104127525053) (lf 16643981402))) (node (node (lf 1187857) (lf 35737953443865) (lf 4280113054993776934948) (lf 589829)) (node (lf 10805829787) (lf 139100905971885) (lf 68727060930661) (lf 688145)) (node (lf 8486285992611741450374) (lf 46734412161093) (lf 8121131109) (lf 126456051843126)) (node (lf 16040583343) (lf 1630359) (lf 141304358756543) (lf 138554169589866)))) (node (node (node (lf 1089541) (lf 33538661834773) (lf 1810525) (lf 3178761)) (node (lf 98966516703364) (lf 106115288604825) (lf 130857387475110) (lf 1187975)) (node (lf 725166411895472272) (lf 106115691405495) (lf 62129856929895) (lf 105563317338136)) (node (lf 8560118009301034107016) (lf 58829979639883) (lf 545000433077911608) (lf 125357211287616))) (node (node (lf 1630343) (lf 4353710855362368127014) (lf 16913244316) (lf 3277083)) (node (lf 119307280507029) (lf 35738222026781) (lf 66527500738601) (lf 737287)) (node (lf 88253503491431971867082756) (lf 9371810785588751483038) (lf 131407411994799) (lf 11274977320)) (node (lf 3288703013) (lf 6376005711) (lf 8523833435) (lf 737364))) (node (node (lf 918828892453732484) (lf 35737953558569) (lf 6913040483) (lf 1106053)) (node (lf 10805813403) (lf 106115557187741) (lf 130857723322538) (lf 10200743953)) (node (lf 56628540137507) (lf 141300197728433) (lf 974965) (lf 126455917625396)) (node (lf 7449485359) (lf 522468140216131652) (lf 139104060407996) (lf 128658162139236))) (node (node (lf 663569) (lf 106115288719541) (lf 129757943210180) (lf 737285)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 68727060930605) (lf 15302008932)) (node (lf 57727649128487) (lf 13691822212) (lf 8389566549) (lf 138550679928886)) (node (lf 62126769446959) (lf 5973385289) (lf 140754602934462) (lf 17046683760)))) (node (node (node (lf 565253) (lf 4279914871868140961828) (lf 6241869853) (lf 3244301)) (node (lf 10256524826167014998022) (lf 7084382990303170461848) (lf 57731273498697) (lf 11275395112)) (node (lf 3615787041520735256611) (lf 106115691372703) (lf 69826572574823) (lf 125354526933016)) (node (lf 58827831877675) (lf 1679437) (lf 141303956054201) (lf 136352327729216))) (node (node (lf 684626317392527492) (lf 105015777091735) (lf 6376087583) (lf 3178801)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 62129453998121) (lf 15435874311)) (node (lf 125906229436579) (lf 35737953509409) (lf 140203773452463) (lf 128654135607336)) (node (lf 11879686315) (lf 14966972619) (lf 8255135803) (lf 917588))) (node (node (lf 1695889) (lf 66524279136297) (lf 7181492323) (lf 10201636888)) (node (lf 10805813397) (lf 139100906021045) (lf 62129722712165) (lf 12080021521)) (node (lf 100617059377319) (lf 9445602264933595480224) (lf 1007735) (lf 138550545711156)) (node (lf 11879702695) (lf 1827033) (lf 572024230805094494) (lf 139653278580836))) (node (node (lf 1712273) (lf 106115288719529) (lf 1062977070777794724) (lf 15436128358)) (node (lf 14966579351) (lf 35738356244527) (lf 130307900350669) (lf 917521)) (node (lf 3837174995301750325256) (lf 56630151028807) (lf 7852433461) (lf 12482936890)) (node (lf 62126769446953) (lf 48933972287513) (lf 141304359002305) (lf 62126769446953)))) (node (node (node (lf 1613957) (lf 103366442524836) (lf 6241820749) (lf 3211535)) (node (lf 12282224791) (lf 104466222637226) (lf 62129454243881) (lf 12214919222)) (node (lf 93469629776035) (lf 105015911309487) (lf 69826438324327) (lf 136349643374616)) (node (lf 129205167038635) (lf 13758980293) (lf 140754200232120) (lf 737352))) (node (node (lf 1417361) (lf 101167352037526) (lf 17114587295) (lf 3318163)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 136904835915945) (lf 917511)) (node (lf 6641602578041397330052) (lf 292768064398032928) (lf 62129856946257) (lf 139649252048936)) (node (lf 11879686309) (lf 16040845519) (lf 563017031415988284) (lf 15301640282))) (node (node (lf 1433759) (lf 66524816023605) (lf 1876069) (lf 12214902838)) (node (lf 14832345237) (lf 106115557138589) (lf 68726792478821) (lf 12885426193)) (node (lf 127005338427555) (lf 1613893) (lf 1007667) (lf 12214403126)) (node (lf 12819226795) (lf 14967054487) (lf 572022031244836926) (lf 138553901154406))) (node (node (lf 29138736029715) (lf 136901614297257) (lf 4353927054535982596134) (lf 1089648)) (node (lf 2214846489) (lf 35738356211743) (lf 139104127590605) (lf 16912449553)) (node (lf 128104984289447) (lf 44535120453701) (lf 8523800679) (lf 128655343566906)) (node (lf 797232803100295312) (lf 8120901657) (lf 141304291852480) (lf 797232803100295312))))) (node (node (node (node (lf 1335429) (lf 3959873587) (lf 549490837760467018) (lf 3219847)) (node (lf 46732801187861) (lf 101716973658265) (lf 130857454854310) (lf 17046683653)) (node (lf 87045020344130017658339344) (lf 69823216672815) (lf 1135037413930401964) (lf 98966247473176)) (node (lf 8560081976655523119240) (lf 3837319128084159971336) (lf 545000433883349048) (lf 12885491776))) (node (node (lf 1122439) (lf 1499191) (lf 68725718556749) (lf 3211543)) (node (lf 3246879172297385738248) (lf 1548349) (lf 62129454227529) (lf 1105992)) (node (lf 29140078370853) (lf 140200551833775) (lf 110621361578709332299202606) (lf 102265856147496)) (node (lf 837765199746654370) (lf 15906611405) (lf 8389615707) (lf 16643981384))) (node (node (lf 1417373) (lf 31339772813353) (lf 51683221176352) (lf 3187075)) (node (lf 1286173) (lf 95509714830349899919622172) (lf 1925227) (lf 16912539772)) (node (lf 56628003282983) (lf 141300197744825) (lf 508967238280806448) (lf 12080283700)) (node (lf 15906349229) (lf 7583965261) (lf 140754468831452) (lf 16912449626))) (node (node (lf 139273) (lf 66524816023593) (lf 4280131071041755185188) (lf 1089608)) (node (lf 10805829783) (lf 139100905971869) (lf 62129722662989) (lf 1187924)) (node (lf 8486322024707362447494) (lf 55530505183301) (lf 8121131093) (lf 128655075131446)) (node (lf 1450033) (lf 14966907031) (lf 140203773386943) (lf 139653681234026)))) (node (node (node (lf 73733) (lf 29140480991253) (lf 6241869909) (lf 3227913)) (node (lf 1237015) (lf 136902151184553) (lf 1908841) (lf 10200743943)) (node (lf 864779649745649808) (lf 106115691405487) (lf 69826572574827) (lf 10201137176)) (node (lf 1400875) (lf 58829979607107) (lf 544999333566283832) (lf 126456722931776))) (node (node (lf 40134926082057) (lf 4353710855362368126998) (lf 1826911) (lf 3178785)) (node (lf 119307817394327) (lf 68723839311931) (lf 57731139051561) (lf 1106010)) (node (lf 95119098552483) (lf 9371810785588483047582) (lf 140203773485263) (lf 11275026472)) (node (lf 7315234853) (lf 7449747535) (lf 8523833403) (lf 15301640276))) (node (node (lf 9961593105864873607174) (lf 35737953558553) (lf 7181475939) (lf 1187845)) (node (lf 10537361557) (lf 139101174472891) (lf 129758144315562) (lf 10201735192)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 1007733) (lf 128654940913716)) (node (lf 4228243495) (lf 414379549934518292) (lf 1153060608667254972) (lf 15301738596))) (node (node (lf 1187977) (lf 101717107974313) (lf 129757943210148) (lf 1089626)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 68726792429613) (lf 15436226662)) (node (lf 3837174995301750325284) (lf 15302434948) (lf 8389566517) (lf 139650191573046)) (node (lf 35737416605737) (lf 8120901717) (lf 1153061708313116862) (lf 138555109113976)))) (node (node (node (lf 1122437) (lf 4279914871868140961812) (lf 51133398294605) (lf 3260685)) (node (lf 100615985504407) (lf 9150449853405433495704) (lf 57731273498665) (lf 12080021511)) (node (lf 11208532131) (lf 140200686117047) (lf 62129856897071) (lf 126454038577176)) (node (lf 58827831894059) (lf 7315529805) (lf 136904835801273) (lf 138551351017536))) (node (node (lf 756683911430455428) (lf 105015642742935) (lf 8523604047) (lf 3309885)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 66527500509225) (lf 15436144742)) (node (lf 125905692598437) (lf 292768064666533936) (lf 1076488969238724782) (lf 11275206696)) (node (lf 11611234469) (lf 16040714443) (lf 2072701) (lf 16643981396))) (node (node (lf 1302663) (lf 66524279136281) (lf 6913024035) (lf 11275378728)) (node (lf 12684894365) (lf 139100906021037) (lf 68727060930667) (lf 12080783412)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 974947) (lf 139650057355316)) (node (lf 12819243183) (lf 1777863) (lf 572024230805094462) (lf 128658296356966))) (node (node (lf 1543675923) (lf 106115288719513) (lf 1892455) (lf 15704342533)) (node (lf 14966841503) (lf 35738356244511) (lf 130307900350637) (lf 1187952)) (node (lf 3837174995301750308872) (lf 12027628456416746422278) (lf 8523817079) (lf 12482986042)) (node (lf 91882494582086001678942224) (lf 66526426865689) (lf 141304358969537) (lf 91882494582086001678942224)))) (node (node (node (lf 73735) (lf 103366442524820) (lf 8389369941) (lf 3244303)) (node (lf 819742003801809030) (lf 104466222637210) (lf 66527500755017) (lf 12483354682)) (node (lf 1351717) (lf 105015911309471) (lf 61030076833871) (lf 138548666662936)) (node (lf 102816082649251) (lf 14832738507) (lf 136904768684216) (lf 15301640264))) (node (node (lf 1679505) (lf 855785096552431766) (lf 139652943691934) (lf 3309933)) (node (lf 1269787) (lf 68723839311917) (lf 136904835899561) (lf 1106032)) (node (lf 8412490009117514285188) (lf 292766964886405152) (lf 62129856716849) (lf 100067638165556)) (node (lf 12685025453) (lf 5436465225) (lf 563017030879117372) (lf 15435874394))) (node (node (lf 1695903) (lf 31339638497305) (lf 4280131071041755430980) (lf 12483338298)) (node (lf 14832607389) (lf 139101174472885) (lf 59930565189677) (lf 12886089792)) (node (lf 127005875298467) (lf 46734143692867) (lf 811059) (lf 12214501430)) (node (lf 16040452267) (lf 14564253847) (lf 4686022498755334094910) (lf 139653412798566))) (node (node (lf 46730922074131) (lf 136901614297241) (lf 4353900032388126785574) (lf 16643981317)) (node (lf 4362346527) (lf 69823350956087) (lf 139104127590573) (lf 16912621692)) (node (lf 128104447402121) (lf 40136939708425) (lf 8523800631) (lf 12483166266)) (node (lf 864788446912544912) (lf 66526426767385) (lf 141304157634752) (lf 864788446912544912))))) (node (node (node (node (lf 1335431) (lf 3691405347) (lf 549490837760466970) (lf 3227907)) (node (lf 99516339658901) (lf 136901614280873) (lf 127558852591782) (lf 17046741118)) (node (lf 106113677910169) (lf 69823216672799) (lf 1135037413527748780) (lf 100065759117336)) (node (lf 8560118005452542083208) (lf 3837319128084159954952) (lf 545000433883217976) (lf 12885590080))) (node (node (lf 1237127) (lf 65425170161703) (lf 16913244364) (lf 3227927)) (node (lf 3246879176145877778440) (lf 35738222026805) (lf 62129454227497) (lf 688135)) (node (lf 55528357437477) (lf 140200551833759) (lf 140203773485287) (lf 105564391079976)) (node (lf 1053937981860438178) (lf 8707854109071898132676) (lf 8389615675) (lf 16912449608))) (node (node (lf 1679517) (lf 31339772813337) (lf 51682952740896) (lf 3219847)) (node (lf 2214830107) (lf 106115557187765) (lf 131407546245291) (lf 17046683655)) (node (lf 56628540153895) (lf 141300197744801) (lf 508967238012370992) (lf 12080332852)) (node (lf 8707709976289488486564) (lf 7583965257) (lf 140754468831420) (lf 17046683738))) (node (node (lf 270353) (lf 66524816023577) (lf 130307766132901) (lf 688133)) (node (lf 12819112095) (lf 7084401006900703232156) (lf 62129722662957) (lf 737297)) (node (lf 8486322024707295297670) (lf 55531042054213) (lf 8121131061) (lf 12214730806)) (node (lf 35737416622121) (lf 122060287819926) (lf 140754603065566) (lf 16643981424)))) (node (node (node (lf 172037) (lf 33538661720085) (lf 6241869901) (lf 3178765)) (node (lf 30238247673875) (lf 136902151184537) (lf 62129454243941) (lf 10201653272)) (node (lf 1335331) (lf 140200686117051) (lf 62129856929871) (lf 10201235480)) (node (lf 58827026571307) (lf 13826097355) (lf 141303956185305) (lf 128655746220096))) (node (node (lf 79790579942186610048679940) (lf 4353683833214512447510) (lf 6376087631) (lf 3277089)) (node (lf 119309428007063) (lf 33539064504365) (lf 66528037642313) (lf 15301640199)) (node (lf 99517145063587) (lf 9371806279240076607646) (lf 140203773485231) (lf 125355600674856)) (node (lf 7315365933) (lf 6375989319) (lf 8255266907) (lf 15435874388))) (node (node (lf 1302673) (lf 66524816023607) (lf 6778806339) (lf 1089553)) (node (lf 12684861595) (lf 103916399665325) (lf 130857655943338) (lf 11274616849)) (node (lf 100616656707747) (lf 9445602264933595545776) (lf 958563) (lf 12080513076)) (node (lf 7449600047) (lf 522468140216131604) (lf 2089087) (lf 136354743648356))) (node (node (lf 1319057) (lf 101717107974297) (lf 127558718357668) (lf 15301640197)) (node (lf 14966579355) (lf 1564735) (lf 110016824868412175078228012) (lf 15704342545)) (node (lf 3837138962656239321096) (lf 1630279) (lf 7852564565) (lf 105565599039546)) (node (lf 62125695672361) (lf 5973385241) (lf 140203706269886) (lf 139654620758136)))) (node (node (node (lf 1220741) (lf 4279896855820162596884) (lf 68725718605909) (lf 3293453)) (node (lf 10671562903) (lf 1531963) (lf 66528037642343) (lf 12080701492)) (node (lf 11476967587) (lf 140200686117039) (lf 69826572574799) (lf 128653061865496)) (node (lf 102815948431523) (lf 7315497029) (lf 140754200363224) (lf 139650862661696))) (node (node (lf 9887797121271134814212) (lf 104465954168998) (lf 8523603999) (lf 3309887)) (node (lf 7969822186296669536392) (lf 35738221977645) (lf 136904835916005) (lf 15704342535)) (node (lf 125906229469349) (lf 292768064666533920) (lf 1144045712696787118) (lf 136350717116456)) (node (lf 12684992683) (lf 14966972615) (lf 563017031416119388) (lf 16912449620))) (node (node (lf 1433735) (lf 35737953542185) (lf 7181459523) (lf 12080021509)) (node (lf 14832378013) (lf 139100906021021) (lf 62129722712141) (lf 12215001142)) (node (lf 127005875314855) (lf 9445602263833815416992) (lf 974899) (lf 102266795671606)) (node (lf 16040468655) (lf 1777815) (lf 572024230804963390) (lf 15435956326))) (node (node (lf 1812111379) (lf 136902151184567) (lf 61029808365639) (lf 15704563818)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 139104127639757) (lf 16643981329)) (node (lf 101716168335525) (lf 15503843527) (lf 8121147495) (lf 125356808634426)) (node (lf 106114751783081) (lf 8120901705) (lf 141304224751809) (lf 106114751783081)))) (node (node (node (lf 188423) (lf 101167217803412) (lf 6241820701) (lf 3260687)) (node (lf 1253401) (lf 855787295844155546) (lf 66527500754985) (lf 12885426183)) (node (lf 29139809902627) (lf 140200551866551) (lf 61030076833839) (lf 139648178307096)) (node (lf 129204361715875) (lf 15906480331) (lf 1153058409375531192) (lf 15435874376))) (node (node (lf 1286277) (lf 104465886920854) (lf 6376103969) (lf 3285391)) (node (lf 10404224882845128286226) (lf 68723839311901) (lf 128108541542568) (lf 16643981319)) (node (lf 8412526040113556504708) (lf 106115691421881) (lf 508967238281003088) (lf 102266661453876)) (node (lf 15906250925) (lf 7583965263) (lf 4612235521360850026556) (lf 15704342618))) (node (node (lf 1695919) (lf 66524279119913) (lf 4280131071041755430948) (lf 12885426181)) (node (lf 6375596059) (lf 139101174472877) (lf 68726792478797) (lf 589841)) (node (lf 127005875364007) (lf 46734412128323) (lf 549504033510670386) (lf 12214550582)) (node (lf 12819226791) (lf 1827015) (lf 141304358887647) (lf 15704391786))) (node (node (lf 46732801122323) (lf 106115288703145) (lf 4353927054535982366758) (lf 16644087928)) (node (lf 2214830105) (lf 69823216705591) (lf 1135037413930598604) (lf 17046683665)) (node (lf 128104984289445) (lf 3837319128084159971396) (lf 7986798647) (lf 136351925076026)) (node (lf 3691421747) (lf 16711884953) (lf 3162371) (lf 3691421747))))) (node (node (node (node (lf 10872733828) (lf 1482805) (lf 549489738181591066) (lf 3350935)) (node (lf 85772108734596) (lf 136901614280857) (lf 1071984270166769830) (lf 1187847)) (node (lf 106113677893785) (lf 96114251522628260181950494) (lf 1957999) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 58829979623499) (lf 4464643554372395663416) (lf 12885639232))) (node (node (lf 1368199) (lf 2287648496959042666518) (lf 14832730268) (lf 3195163)) (node (lf 3246879176145877762056) (lf 35738222026797) (lf 66527500738633) (lf 1106004)) (node (lf 55528894308389) (lf 7084410014100092207262) (lf 131407411994831) (lf 11274879016)) (node (lf 1053944579064430763) (lf 1695823) (lf 8523833451) (lf 17046683720))) (node (node (lf 1679533) (lf 66524279136309) (lf 50583441113120) (lf 1089543)) (node (lf 4093911069) (lf 106115557187757) (lf 130857723322570) (lf 17046757502)) (node (lf 56628003266595) (lf 141300197728441) (lf 508966138500743216) (lf 125356405981236)) (node (lf 1433647) (lf 14027440272) (lf 140754468700348) (lf 126459138850916))) (node (node (lf 401425) (lf 66524279021593) (lf 128108474179749) (lf 1089620)) (node (lf 14966595743) (lf 9298023808194401632412) (lf 68727060930637) (lf 1187930)) (node (lf 1384489) (lf 55531042086981) (lf 8389566565) (lf 136351656640566)) (node (lf 62125695688745) (lf 1777753) (lf 140754603065534) (lf 16912449648)))) (node (node (node (lf 303109) (lf 2213861519564692815892) (lf 8389369947) (lf 3195149)) (node (lf 30238650343447) (lf 136901614182553) (lf 66527500755045) (lf 11274616839)) (node (lf 2617548835) (lf 106115691372719) (lf 62129856929839) (lf 10201284632)) (node (lf 58826892337187) (lf 15705161931) (lf 141303956185273) (lf 12885819456))) (node (node (lf 79791760533807327459983364) (lf 4353710855362368028694) (lf 8523604059) (lf 3227941)) (node (lf 119307280490633) (lf 68723570860085) (lf 66528037642281) (lf 15301927012)) (node (lf 125905424130211) (lf 1581121) (lf 140203773452495) (lf 126455112319016)) (node (lf 3984766962290204688420) (lf 13893198023) (lf 8255266875) (lf 15704342612))) (node (node (lf 1433745) (lf 31339772715033) (lf 6778806307) (lf 1187973)) (node (lf 14832345243) (lf 103916399665309) (lf 1941613) (lf 11275477032)) (node (lf 127004935774371) (lf 9445602264933595545760) (lf 958515) (lf 136351522422836)) (node (lf 11879702699) (lf 522465940991410196) (lf 69826975227999) (lf 138553766936676))) (node (node (lf 1450129) (lf 136901614297269) (lf 129757741613220) (lf 15301910628)) (node (lf 12819095703) (lf 35738356244535) (lf 139104127639781) (lf 15704662122)) (node (lf 3837174991453258285064) (lf 56629748359235) (lf 7852564533) (lf 12482838586)) (node (lf 62126769446957) (lf 66526426865737) (lf 141304359002361) (lf 139654889193596)))) (node (node (node (lf 1351813) (lf 4279914871868140847124) (lf 51133398294557) (lf 3162383)) (node (lf 12282175639) (lf 4501284810151336165402) (lf 62129454243913) (lf 12214255623)) (node (lf 11476983971) (lf 140200686117023) (lf 69826572574767) (lf 10201464856)) (node (lf 129204227498147) (lf 3984911095072614334532) (lf 140754200363192) (lf 688200))) (node (node (lf 1286289) (lf 104465954168982) (lf 17114587343) (lf 3342663)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 128108608659625) (lf 15704580202)) (node (lf 125906229502117) (lf 292768064666468384) (lf 1144045712428351662) (lf 138549740404776)) (node (lf 15906218155) (lf 16040714439) (lf 563017031416119356) (lf 17046683732))) (node (node (lf 1695879) (lf 35737953542169) (lf 7181459491) (lf 12080685108)) (node (lf 12684861589) (lf 106115557138605) (lf 62129722712109) (lf 12483436602)) (node (lf 100617059360931) (lf 4765294659) (lf 1007715) (lf 105565330604086)) (node (lf 11745452199) (lf 14967054535) (lf 572024230268092478) (lf 136354877866086))) (node (node (lf 1220629) (lf 101717107875993) (lf 4353927054535982596166) (lf 917509)) (node (lf 1318945) (lf 35738356211759) (lf 139104127639725) (lf 16644186232)) (node (lf 128104447402149) (lf 126457663250566) (lf 8121147447) (lf 126456320278586)) (node (lf 106114751766697) (lf 5973286937) (lf 141304291885248) (lf 106114751766697)))) (node (node (node (lf 319495) (lf 103366241058964) (lf 8389369933) (lf 3293455)) (node (lf 48930482233367) (lf 103366643761306) (lf 57731273269289) (lf 12886007872)) (node (lf 55528088969251) (lf 140200551866543) (lf 69826438324271) (lf 98967321215016)) (node (lf 129205167055019) (lf 14832738501) (lf 8523849851) (lf 15704342600))) (node (node (lf 1417349) (lf 1515577) (lf 51683221241936) (lf 3309935)) (node (lf 102815008792731) (lf 68723570810925) (lf 136355080093864) (lf 16644104312)) (node (lf 1368103) (lf 106115691421873) (lf 508967238281003056) (lf 105565196386356)) (node (lf 12684992677) (lf 5436448841) (lf 563013732344234044) (lf 917594))) (node (node (lf 927837191354318982) (lf 66524279119897) (lf 3984965149814424109092) (lf 12885991488)) (node (lf 6375858207) (lf 139101174472861) (lf 68726792478765) (lf 1187912)) (node (lf 6715398561535624495238) (lf 55531042021443) (lf 8389599349) (lf 125356540198966)) (node (lf 16040452263) (lf 1826967) (lf 141304358887615) (lf 136355146301546))) (node (node (lf 46731190542357) (lf 106115288703129) (lf 128108608413863) (lf 16912449541)) (node (lf 4362346525) (lf 69823216705583) (lf 1135037413930598572) (lf 17046839422)) (node (lf 128105521160357) (lf 3246987285079943315464) (lf 2039929) (lf 138550948364346)) (node (lf 3959857203) (lf 16644776088) (lf 3187075) (lf 3959857203))))))
set_option maxRecDepth 524288 in
private def p2477029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276e25a848293b30fec2c449d7895a0fbc41a49d58b5227424e9c57313a310bc2e849cf826a273625b846c93970bd42e949c98ada2562425c06f00da0a0442549c7896e11a24b8c23f11f225c4369461b8c36012a4e2c4ad0b01270e28c85d093830bf42ea49bf8ac21172481c26712061b3a4dec5f111b126ee15c856b0b7d26e62d088ee936f0fac2c249b58b4616e24d9c4e10b7d26c62d185b4935f17cc037806d062609d41a949078b4a241a4d6c24d10f521be2d2886e9357049c0b749a989c216d24d3c4cf0b69269618486d693470ae44d0c56b0b71267e036806b012e267613d80b6933712e436748f580de01b42f888f4933314242288476932f0f141fa843e932b07f41084993828a05aa4c8c3f7088d263e17685070bcd26361fa86de91fb0fe447e498b8ade049c41f498987fa22ca4c3c3eb106925562d38954930b158c1f5881893070fb44b44215810208524c0c3e9078a10fa4bfc08107e20d941e5497d83fa15724bdc56d12f3049c108497783e20cca22fc36508bd25d6093845e92e7025c365497180de01b411f824d10961b6a4b7c56307e623f24b6c0370c9e025c043496b86b20f224b4c1010881259e036806b047e099405b86ca92cb049c10a49638056049c4464961891612d437586f3028a257e0f8817092bb00dc327808892b707c429f495986ca0f224abc06f00d609e447349558a1617424a9c44b09a211724a8c2750da9253e20d85b4929b0a142cb494b89461bca4a4c5670b69240e037806b047e094c4814947894216224a2c15b0911250e0ad848492830404453493f88160f3249ec2f510cd23fe2b088fe927715b437149398a3211da49bc92b0dbd24d60158385078a1bca499c4a50de524c6101822a925f09bc10c4917922e116a496c1f112570f142a3492980de01ac13c8188924f15842ba848f0b0124962bb86d50aea1bac11f82630d9e248e037806b02aa0602490c2ed05fa0d4416586d6923f146423c491d84ce162248dc2ef04552466343864b00c201ec03f881e922f1b7c1b286e28c8b158422584d10942116a300c6450c01183e307804a922b0f1429e491381f60be419c48f980de01b412c824711f21b6a488c1010889243e1528334921b15d42c3490b88160f22306c60d0069242615185b8920f0abc2dc4905861a0d42481c18702aa1b52480c081079923fe25388ec91fb09942c248fb85da0a622ffc25f0b0917f62ff85fc91f323d436a48f789421bca47ac31306a523ce15c85b891e3020410948ef89a616d2476c36508b523ae17a85d691d30204093825b0429239e0aa818685bb0b7c16e48e58f9a128c3d148e38bca17a418b882e91c30e7c1b448db91b6238439384a50f35238625884a30e59236e46d87ca91bf11b433748dd84b600ac05348db8f4212ac39948d9862617a246bc2630b112356177833491a716a42ea48d18b5222c2467c14d047123362ba849b0b01232e2d585d491930f9c2c448c78aee160a462c4b30b11230e09f8228918306fc02448bf87ce161245ec2fb0ba522ee257858291730a1c2cb48b787fa166a45ac2fb045122c62bd88b091670a1c2cc48b185f61752457c2f50ba922b612f8878875715cc2c043a987520eaa455c2c5043122a625685888c4315dc2c246078096181c31048a7878a1112421c56b1085229624b83848a4315e429048a384de166a450c2d10b91227e16d85c68a4314842e8489d8af2226e28885d0913310cc2ec48978626219244ac44908ed118e224847a88bf117c2a6846291270c2411b489182aa120a447c31d053522360f88172911710dc444c52f0bc9221e0ee805e910b09bc2cc43ab87561742441c2810b31220628885d290ff0a8c19a487d840608a243dc57710ed189e322862690f315942c248778abe161243ac2db04d20d3a439c2d1053521c6137823690df0aac2dc486d89f60122435c4b90516165a008c011001a0f3a434c2810b2d219e21785d490cb09a411b4863826a086216ec2dd00912186135823890bf17d42cc485d801e003410a485b850a166a42cc40f0b71215e2fa885584ea165a10bc5710429083e107854f042d214e2f885c290a309d42cc484f896a1652426c4ef0b89212e16d8354909309bc11c48478be2211616d85c4908707fc157821090830e7c02444618ada0d94230483f8892117241ec5ad0ab920ae1cd882a907711b423583a106d120be1db882e907314c41db805e906f068426648358ac61602419c14f09721212418c5730ba520be0f0805e902715ac409482d828a11e2415c39d0b8520464088000905301dc1e64827864210e42f64825828a08a2411c2d51035186626484cd03860e74024460f8c32180e01a86030c1d208628484788bfb17f4000481f800200d42fe86430c1920762f785e4903713dc27a8048903312542c048178af60bf42e9481589c2204e15c85b69023012c30086450c31162e30c804a8b13162c2a48588901f053c242480d892a15d42c1480b82aa1212404c5610942160a403c49b0f412016256879c8ff71fec3fc47fd84b21d5a3fdc7fb0ffa04d4401c7571003098c39047ff8f5a12543d847fd8ff6094412681350e491fee11f82190ff31fdc3ab82590e751fde123824d0e7d1fd63f987cd0fae12343f247f38fe61f1c24a87ca8fe7123c25087d48fe316042b085630f55) (q (ReplayFast.packedGroup 6 0x1a42327c6570d19192632886888c8319c4320463d8cde18f231cc6530c7118be32d862e8c4b19ac312405f8c9e017a30fc64f0c3d008e009802280c7005c5374033802600ca018c0130061002e031800a805b018c016400b8036002a016c01b0059017e324805e800b001402f40078d76001a353c6a7000d1a7e34f80068d331a6400346ab8d86001a351c6bf000d1a6e36380068d2b1adc00346918d46001a346c695000d1a2634680068c831acc003463d8d5e001a31cc691000d18be34d80068c4b1aac003461f8d12001a02ac055000d014e0298006805300a40034027804e001a011c023000d015e02b8006804b0094003404b8c72012a308c63d0c21181631e860480031904000461d8c8218ba309c6410c49182e320860a8097187c02546118c3a012a01ac611006918163098034800318140004807892a201a54dc44b107925262708948945312445144961849225824f5c49713d5238e01488e2902b159c40a43058af60c12475c5ab11d529162b9858294731234522498b805228e2483c56b120d23e6249898a907308fc47c4373805220e2048c01d012107ce03381f2820701940814129801e04a2017c02106e5002e005802e805b002c0164a978b3e204a537c1b314dd29fe2fa8a7494970a04455499f84fa292a425c5f51095255e1fe899e91c3006447043c78972255a038c071078d0dde014837686d700641b54033804600ca043c015010d022600a808883f301bc0fc4031804600c2084c06d021120be014882e8137009404d4163804e058a0afc02702bd0da600c836883f701bc0fd410b80da042a0b2c02702c905860138160827b005c09e413b802e04ea09cc0170271295e0368a5694e300545384a678202095c19a4a5f8942160252dc2ed0ba5294e1ba8488901f203c184875b061a1edc2bd87a90b520bb42ea8a51885e1ea2526c3f90b1127862cf85d2901f278424586a70dc6199c526879714a61eb452881f50f6212b425187b30f560a2c52a83490be6203c02d8a5f0a69203e02f83b7101d29463cb89e1152e29443cb8a5314fd29463cb89e1152e1e5c4f08a9b0f56122c528875b051617d452587b50e8615ac52d82a30b361a9c371866707fa299a52dc9e10516122c2cd86e305160ff452d4a9b89461ec2526c9e1149a1e5c52987ad10d62a5e54b87b294a7294c4f04a9985162952526c9e1149a1ecc3cb8a97895a1ec2545c3f9115929364f0848b0dc6199c14585f30bea1edc3d887b5149a167c3cb849709461eb43d58a8b05460b24163804915262a043d74a9587f21612549c4f1098e0e642344a8b93c2122c3538667090629b40034a65899e14fa30bc6170095293e0db81a493c329443ad8a650f6615dc3cb8a8b14ca1ecc52789e0952303dc2234a8f88420b042dc4305860a2a3621a85d495170a2413e870d0e860fec4564615806a18e430a49e194a21d6c2bb89e10f2d2a1e2d08a8189a616da53ec40f0f51299e3868031048a299a526c5670ad62932532c7b10dc6199c3cb8a7d14ca0a2c54387b514aa1eac1e28a80950f0b2c2e285c7069a0d3c0de83a301aa0122541c3fd0b31299653e828b0f2e29443ad85f50f621ed41e28a830e8615ac54383fd0b1a1c341228a64951310bc4aa4a658d4e1b8c333803114a21d6c3a181fd15120a8c1a48a6495131b8c3cb83c514b6078c2a24a8795021eac542c4bb0b352a0e2fa87b50f620a2c52587ab1503138429e4a7d94fa1ec428385e70f6e144453fc86b0f5929f628386a70cce17cc3db87b10a221eb425c8483029e001a53dc4490f551806300800094f3103c4dc4a7780ee084a53ac2cb0b8929ce26887ae94e3032c0444a6f822a04f2536c117053129ae2d18a69881e16d2533c1fd14cb062408d821094c70a8c2db4a618a0e1202407c80f000d114e2be814908a611e252fc00714bb068414c4a5b8536295c1a54a59858a0d3a52bc0e10192042252ac4bb0b2d294e24b87b094a31a9c3338271046a05340034a4f8ac21594526c7ab0e86292e09a88aa94930a8414c80cd0c31291e162834a89ff13bc26444fd89fa011c27f4a45889215e428884789487055411a4a41894a256a40bc8170ba628fe17a8756947b056c11e4a3b808a010c2804a39863620ba4b7c57312dd28de1a38341046928d6022804705c928ce1e28509092e134c29e4a31843a086406b8086945f15f4516c4510ab928ae3bc82ab0f1920ee41d801908d928a622488ec92a30b6c4a84a2788a211e2512c20305de08a2511c3650f3128861b2840b143f15b41e44a1d8afa2092443c027110d286e1f48958943307fc0fe8754942f15c42b787aa942b0c94509c4390bd12846224844b0fa5190e093845c8c2f190c30b45fb8bda179418685fa941f23dc37b497183fe084247ac5f1047e25c447a86d493ef16844fb4a0d8b3e16d2505c1f10a8d2826246845a935315a44d44a078ada23b2502c5690b69280e36d86cf140312c449649ff82020cd24fec5ab102d27ee1e283e906ca0df24fcc5f30b3127de26c85b493eb167c4d149f38d9627c604b86d493df169c2e949858aea26124f6c5250bc927ae22489e989c223b24f3c0370076109a4f2c6df13c70fd42c449e187ea16024a8c2d1064d2486037806d05da24844a88352924301bc036892093bf07c419d48d3885e234a4eec2ed0469) (ReplayFast.packedGroup 6 0x1aba1c9c71f0e8a10bc2ea82f505fe0c043a7840f052a1abc2dc81ad05662af41c982670d3d0e4e36886930caa2cb41c94b718a2e2bfa59fc4e10e992cb6596874e964f215425a8b5a8c570aac4ff43a98da600143274393967e185c1d4862b07262c9a5b7cac5120d29f620d8a7c96db2d741074b6b81aa02e25aecb5d0f522da6207890696cf001431c4b65800a1a425b1c08b01490efe20f83be8753180c1d4858a95b714643eb43a988662cfc1d4841f15b611125b0c09701692d7e03e83cc96bb106c4834b3f88662cfa5a9c61716a6162a5adc74d0a221d225acc74b0a161d325abc50713f92d561b2838096a718341ae860096a30bd45a548e98c2e162c30d80010c1a23a41ae48ad87da22b25a7c11703452d361b4846e96970a945334b498f2a0bbc3b54b4791e21c725a2c3fd15e92d0e0ad802696830fa43d1435d86ba0f2259fc3a9087d2cf636a89570d952cee56e8714967314443c54b378f96142c3e44b138f1a142c3c74afb95ba194257cc4a508b92bce15280fb06692bae041821295cf039c1a84ad9805605c256bc02b07092ade40d85c4841f2b8c10787530e861c7c3a88ab70e9e261c55ec4b30e812ade3a2842f0e862af43a18745156e1d1c3a2842f15e62c4c2e84abd87ce0fb42cc870314520a34458873e956f102c57344058a1627f2107c20f0e721edc3e284050a3e1fb2202c7b708161ce420287d1156e240438e4ab787fa16542cc84b504f60a3458b87da880b240438e83fd0b320a34575420f95c62b5c202820e91d3107420c8602880b2b5c12e89b70809147e12e89b6880b2b5c12e858309661e5a107cae3041e1ed43e187eb085e17544e082f516221da43c9871b04ea2a0a107cae3080a10bc21a84330f5219a435486e50f8223a43dc851f0c2e2adc387820f12010ab628889fc841f020412d841d083218341568123041d2ade1fe85950b3212d413d828d0f761efc28888168a3f0bfc2e985070a3e2c3c3de48e9885e23a4480870f07fa16641468afa91d310bc21e88e90e1e0ff42cc823f04f60a343c38aaf121d23a609381ff04b60852202c1ff15c617544e085d105ea141c20287a90f821d743c3827515f216643de83fd161e1c3c47487b892cb02044b2440595c6175417a82ed052a10143d98abd0f222c4438c809704e608da202cae30baa0bd417f830115b22c4455b83e707fa1012588c40b12012b662e885070baa0bd44e086e30cce1e143ad82750b320f9c1fe870d04b62c443d78ae108122b6458787aa95b31754176812715b12cd625a846c95ef10641df4add87fa2b7255bc59915ee2cd41468ab6966b27043ab4b3393021c5a598c789096a1e2a597c3e90f052bc61e283f7087d2b5e39b87290e5610bc59787350ba2141c56b872d161e2bc256bc3eb15ad2cbe3958729081624f43928b2f0b320a34380890187da2402597c3e707fa0f340408700965b0fd43a04b2b82020292594c6bb0d8e1c7413d876a964f040c2234b25828605044084b2384ba1e9c2598582877f0efc21f4b2188da11a40e08138963f025c11b4b1d885e226a58dc1f10d752c660a2891e962f1dac35f8794962b1f741e2879e96271d2c2838b0e962325543d84b0f89de131c2e185c510562c22586c359023611b2585c4ef0b861714234839f1613036c2134b0788162602582c1f104aa0cca581c4b50f392c0625a848095ff079c2a24afd86020bfc3074afb92f21e1a57cc9550f7d2bde2cc827504f61c2257ac27b0b312bce4aa874c95e31cc44aa873295df03dc1a94aed878a0e0a575c9790f292ba6034806508891b9e37380050c492b9e1e483650e812b961b287a695c716ac2d887c495c3170c2e382df10352b7e09f817095bb0a342cc4adb8206181431644058d161b2438780c5881610fc22083a90c2218b408180c508092b6622080f7069e0a8c4b84ad78ae61604250873295ab2b5413182590e3d2b56392825d0e7d2b4e569825104ba1cea569c71f048e1c82568c25d0b0928fe5518a3e92f30a944bc4aa38b5616a43b94a3f947e2a8a567c40f0f812b3617782ab066529260d08a4895970f0c1de860e95932b2439082670e092b2612982510e012b1e07680c0958b103c3e24ac381ce0422560c1db03be046255fc15909112af63b3877d13821fb255dc5a50b421de255cc707156f27043824ab58b4616843de491f88a215e448f4ab3881e1ef2558caa3147e27042bc8760955f0bd417e8756947f17544e08a3e95471db4458875489b32a8c3ee84d90f9527062bd89c0955b005c00a821c955716942cf878095532aa41fa83f90e152aa638c83f70f4500ce0358032954f00cc05c4aa5954a1c841258700954b098412487049547134c27087c88d5f2a8435785b50b6e0abc20787449543168c2d28772953f103c3124a9d8b4a241c2da84e10e8d2a6e0148027091129be3b38691022e08d235bc1150d6d28a6381827b0e7527ae09388429363087410d81bf02751abe35789b10ee525e60ff825512f11b1e177824906651b0e26381b709991afe2be86b28d770404130833a8d6f06cc09c46b384060bbc12488248d5f103c3b946ab8ada2a6a353c56d14511a8e2b489ea8d3f157c52240078cf2001a34dc6670d4d1a6632f869e8d2b196434c46818d021aaa348c67d0d451a36342869a8d1319d434a466b8cc6))) (q (q (ReplayFast.packedGroup 6 0x5c10e8347043d2f1632c8003067e2f143488577048e15945e4c007178f160c46fc48b0032005c25088de978b0c5c2f98a129783129423b4bbf81022e225ddc015002e2f1219fc659067e076c29685311792000c3208bc10cea2f3c5df8507007e00640208017177615f422880190006005c5e6846d0c9e122c5e8867d15322f1a5e8c57d0aca28b25e4c659067e076c298852d0cea2f3c5df8bc8979f000c2d085af0d022f3c3174bc98cde000c32086590d3615f42b68a2c908b0fcc32445878afa094445d433f8cb200fc001805f07720edc297852b02ca06944228003000e19045e486750a0e00fc0208bc1177e0cfc2818bcd0b0e193a5e4c003092e19aa2c3c0030c8217a42be800305da2f243298a990d222f2c2b2822b0b0e022c1f383e4979315f40a28bc904512f3e18682cb05312f3600a801705b6087a5e5c23f048e2f0a5e4c23f04862f0e5568656867f15f422880190026000c00b847109162f0c34085c50bd20cfc19e8181178f20b431c4bc38afa114400a80170b422f0c33e8a2d0ad6195c5e2c28104392f0e2be855f0ab92efe0018203177e0c343174bc18afa19d422880030be217cc2ef86810d222efc2af85a10ab92ef618685e89777140c237484580be14ac33a80030a5e19041dc8659007e01043378501177619f42f980030bd20c3432d82030b5e28bc2b3856f0d02211432b4bbb80be14ac33a80030cde14bc3208041007e140432c81a5177a2f0432c8003177e2eec2d085af0d0229d43174bbf80062efa5e0c0030be21a042d08bbb177f080c0fe862f0cae0b1414c4bbd80be14ac29780030cde19d43208659061a196c10185af177715845174bb983aa07e2579c2f315e52a362d583011519226628a8898976f17c42e24bb58a62017a5c6c019002e2e3204fc0f70116005400983e7013e02cc3284bb3894e19aa5d8c5ab139519361268620855b12e415686408c8f001c226c1f116450026093864d0c8e002457e844d08c12ebe01f8013002e2eb60c2818903a207ea5d2ca6705462e942e34bab899e14f210bc127042d2ea60a28ba78afa11e25d2c40907952e8e1fe8ba1851e16625cfc1f10a2214fa5cec5e716c310e421b831500bd113e00a801316c11136226844f103d1b1e0f886c6973702045ccc57104252e5e09384a507592e5605c80b501c6042a5c9c101088d2e4620d85b8971f0ae42df4b8d899e13845c5c46f0cdd039e073810a93bb13cc278804892a70b841718048908317142e182e105c62102460c5c50b8611ac06d88c08c6f04d423546078ace0ae412a8127075911de2b78952875b11742ad821086f30c7414c41cb826a13cc2788219043a035c02440df8af228e42e9813f13b900be224848d0af21444017847680cf09bc11a402f8b3e14442bc85d1075a0de401085d30396037c246844909c2159c03386070c6e116c1d68357005d0de6288848d089213842b3853d06f2116a0e5c1cb14712e262b882af042522ae13f88aa970f10dc5c2c52f0bd92e0e2f98adc970303a404d4b7f8456072c1164b7d82aa09e40c2420180f20804109482188a220825bdc00500492de61db837696ef02040514b7583d20cca5b9c25711e12dbe0e182e492a7049c4a949ab80ee0f3a034c01b003e26ac356406780d2019c2a24b5d8b560bfc54e486d89f221b2594c4ef002e00642374afd86ce138c4ba48af8b5622bc3c74aa784ba09543c846d1854a25da1b1c4cf0b910ace04083ce841f2ca435d87530b561b4434986550e9a083c21a843306c60acc54ec5170ba50d8e21984350b561b44349865505fe0ace30b82b185620acc306841f09ce16d2159c421056616e2107c6bb0ea616ac2ea86bb0ea616ac2e886bb0ea60bf439d82ed0e3e2ca4553820f0b6617dc3a68741153a0d8c3814a9d84ea2c7a1b1c3f70b560ac428887490a2a141c1e284b10da21a4c32a802b15ae0e0c1b68b010e8e2a741b1842115f90ac61588b2f89d216da594c6bb0ea6083c3a88aa70bea2ca4596c42f0e892ca637c873e964709840808338954f1aec3a7874d165a1aec38f84af0b011aee0628b6f018a083c3f78b230bea1e543db87e90e7207c439c8255054a07fc1098077127a1c741fe87390dfe1aec19d8b290e3a03dc5534b23818a1ce459187ec80e701cc0484acb878a1c9a062cb5d018924f612d88f08db301a4565451f896a166a062c51f041e031439b86d9085e1caa36cc5f50df21c92062c51f041e1b643da80c50f261be4465c42f0f851be617a88ca818b1f0c217832f0df21b042d585d506020bfc58880c507d21e9236cc5f5127a2d043c28787085e1a7436c85ab0baa0c0417f8b11165e03124cec09707fa26725a0c2f5160b0a94582493d8b561efc49e878e8deb0fdc01583c509620e0a366c46f0d5f1adc265469f8fbe112c3e6462d811608aa308c3c109aa14f2081c1030c2218b22ffc02100362bb4350451f8b562dcc2ea830105fe0bd428f86cd0d1e1cac39a872907d617fc062451f8a3e1abc58888ad0f81147e34f85ab0baa0bd417f83010a3e1f0435e86f5168203125b9c42f0e561ea428f87c096db13bc2e44b2786da0e0a55ec4ef08dd1abe54587b28d3f1ecc12e87b1095e29121c9c06900ca111a107c295041e2aac5b6875307261d142178295138217542e8873b05ea1cfc5938747167e) (ReplayFast.packedGroup 6 0xcf433e89cd136612ec59a86630c72122c1a38b290cea1904284805f04720f1457d85f50cbe07c42a24afb95f616641f383fd0116000c31c864f0c92096c0158b770ccd2cd60ee8160939b006400b8b34936726cc32f8347165219d419e867d00be006400b89cd08e2133c5c58279175d2e2e00186410a122b6631c8ac783e2126429f49cd868e2ca433a80030c8226cc19e867d097618e432f800315f6193c12a86630916017c4e68235047a09ec04586490056199c1f88b76939b07c409f89cd0bde247c34249cd80062bec327825500be2d1456c864893670d1c02f833d0cfa00f400182750bea08d411b8a550b32165c25a816100b207441a980ab815604221a3c003067a19f457d864f00be00fc00c8041002e1a042b583470d0a001c4e68b8d091612ec25a86390c8215e4288820f12b618bc34c8275061208d40b0805d03be075c2378ac70a050d1e33c8347067a19f400c8017136611ba57dc05f002a005c137821c9367273425a89b300be00fc020850315f608d411e858f07be17a257dc0030082058402e81df03ae2b1e1c684cc939b006400b846c9367017c13c8a550976196e2f98bae868f000c3408b8d00be00fc01e8015002e0c4c18e865f05ce196c10f85a51026193a19ec66300060cf431c8afb068e278a46fc13f047919662d285b6868f08fc12e8bc2867b000c19e86410cb215d4327856513661a641a3800711be16024dac3130d090d1e02f827100060f9c22783469367000c32c864f0aca0cf43208259101a001a32cc05f002a005c135821c867b006400b89cc813f0d6c40f405f8cf2027c32c85770cfa000c02f8657002a005c10e82850c720a1c324821f05460cf458d865e813f000c02f86570cb2027c101862f13661a042a78559002a005c10f8a95121126ce00a8017121f0b4410f409f80be195c19e865f0cb2006400a8003002e027c177862f043e0a8c1688681152a199c2b485bf121e133c5c5490f854626cc33c409f813e017c32b823f155905a62b484151369027e02f8657067a197c00a8003002e027c33e821d043e0a1c15189ff0c91027e32c822b0452017c32b833d0cbe005400b821f05460cd4199809f02d21622461c415079922fe0fe8241118521e60f88621878a1512073c2b50246084202fcac70ca20cf432f86590482000c333857100be0f9c1fe86210d21017e19e8ac70ca2017c04a86670ae2016432f86590482081c01e80150026000c05980f701ce039407088790d0a17a42f6890f0c5e00fc01e800305420a6c0d282eb0a4a17bc00388bf0c8121e619e80030c4a196432f862d8b5210bc458405f80061a6c19e865f0cb2017c3428ac7048221e419e865f0cb2017c34282fb0af600f40858ac70ca207f41208015002618b405948798ae215ec328800307ce0ff42c2869080bf2b1c328833d007a042c43c805e923707f4120891a917f20343484879802a004c1e883df0165017e32c805f17aa0cf401e810b0cbe0904001887905da22fc2f68691176a1594003880d0c8121e656386510cb207f419e865f0482005400980030456022c05983e707fa21e43484bd58aee15f433e8671176a207202fc33d007a042c56386510cb2197c103803f00061a04175805f17aa0f9c1fe89ad0d212f565638651002a004c059808b067a197c32c81fd0482199c20d89a30aa208aa5dac52f1769017e19e865f0cb200fc00182ed05de18bc14c805f0bd92f4e0eb84c897a307841954bcf882a27d25e6c2b906652bae2b882b715d505a60f1813f0026005c24581690306194a487c24105de243a02fc1db00be14ac0d24bcb8a1627ba5e4c4b90b352f1e2d189a2958f000c56386910cb215dc5454ac78cb207f419e865f0482000c56386810d3623c615c856b11e12b1e5638663117e199c1f68081067a197c0808a6705462f1c2e38409165e19e25e3c0030b1a16445d788dd0c712b1e19e865f0006199c56385ef0d0a0fb40808bc7177611025e3c003174b102c3124ac7917e199c1f68081067a197c04e8207067e19bc3318365174922fe19e865f0cb200f400182ed05de0bec31786850bde179c2f4843708722b1c02f81db05410cfe2cc859509760a4219ec33f00060cf434082cb117e19f42fa85c7007a01042134bc58102085a19ec003067a1a6a5b4c3e90cd50cf6001833d16d219aa19ec33d0d0a000c5ddc42f0c492da620d89810cf12d863318b2f878a111a45fc33f002a005c45f8657058a087a57dc019002e122c236407580ea02f254fc2bf165d2a560018a9e917f19641238565067a1a14001800711be291219fc659067a196c19f8a9515f6194400186910d02000c5e6864f048e159434282fd040615ec00a8013018a0a24115808b117e02d257dc0030d221a04342857b00062f34545864e952b000c19f8681179a193c54a8afb0d362c462b88b1095f7000c19f86810bea2bea54ac0030c49211621185b4868f2114333433f8cb6000c19f864f16d2189219fc33d0d0a19642bd80150006005c5dd821d0d2208fc13f855f152a192219ec33d16c2000c1a38681067e19645ce86910aee2f2c2af8bc8973b17cc2f34347867a0cfc2f88b9c867b0cfc32c85e500060cf432785f10be61a0434880070ad615dc5e58bc6867b005400b821d043e0d1c19e85ea867f0cfc5e28657062e10e42f48347802a)) (q (ReplayFast.packedGroup 6 0x2dea411c00310d9207e00189dc9037000c55b41cb8006072a404c00311811a8e0018b428d23000c57046858006292202ac00300a9014e0018052804b000c01240578006015a013c003004d00a600180288cfb000c54d4679800628c216ec00305b9012600180488c33000c30c46718006206a337c0031045101606d80cf053906ee2d4842f0bad047e1cc838c80bf06ec0fd403d895e128431c81350c7900660018027004a19bc11c8003007a17c4346800700a6015434a80190c5e0cb402f84050c4a047c3468b57099118960d981a2855b000c156440585b619bc10c411f880a1a2202fc66f05b60864001866f007a17c434685f50d220b6c02a861f00be070410d811f0c7a04d443681f901a20d2a00cc66f007a17c434685f50d22001c16d821b000615cc02980190b92036433882ed0c4a2eec2ea46258b521892338c0c110e5006602f80190a161a22337c03d0bea1a44003823f04fa09fc31c8649095e293201ec00305b6015401e866f04fa07e40de85c48cdf000c01e82db00aa187c44f85c500be06f41d181f90092140406c81350441047e2b0811e807b0b6c2e3800305b619bc30f803d156e171443683a30a02070410c466f80060b6c30f803d000e08fc14082690d221a542e2886d0c7a15dc404403d800e0b6c3318355050209f413486910c721a542bb84af0079198e16d80d50b8d195e06a81088ca3033c060444f848e231a08fc00708b2128427e8a4500061a242d3850b10620bb42b98027004a08fc11d869505fa0bec31786990596006202fc0030c3e13bc27b881b000e0b8c08f8691089e1a3402f86570d32036434d821b043e25bc09d82830c91113e00184ef0c7a047c34885610c3e206c1718007004e00a433185c7089e1a64328880d0c82199e29284888cc7000c277863d000e047c34884a10c3e206c17180d90d36086c1f5865f847e162232bc0030c3e206c171811f0d2213bc00385c7089e1a64328863d0d1a15cc4044651847e099410d80850c91113e2f8805e855b141c2888a9b0c81047e001861f10360b8c27784f7023e17bc2e380d902f3086c10f82850275047e0018025004e212434a861f10360b8c00384f709de014c02a80230d1a017c195869903f60bec08f821b0432032c09d8873030e0ab4317411f800e0a1c1428649089a18e202fc2e30d1a017c34882810bea037e2e380d90435017e31e84a10ae600f2020c34310e500f64c3869a8033000c02a8689149e23ec4f74013824a047c40f400981020102001c00900062da4001869a80130064337805f0006004c004803d0ca209ec13b80de807b017c0048013003219bc001803d0cae09bc13580de807f14942f3403d80060064337803d0ce2004c0bc803f0006006433789b30c72001c25289630cd500fe01f869082f3000c00c866f00be0024009869904ea09c406fc6910c7212a42c44041895605e201fcbb30b1100f600480190cde017c001803f04f200f201fc05f000618e401f865f0012010432780df0cfa09ec32486670202020446e866a842f15bc4bc40418006002400c866f00be09bc01e403f803219bc004805f000609d401ec9270d21005e04c823c802b00540b040098026000c01f848b00121624348401583be2f4a004c03f0cc6005400980030d36000c556864f0916005c31c80190cde0d94245800302f225d4003808300fa13940044017803219bc1b28003155a193c2b7803d008226cc32080070892005c351845b0d02133c21385c282f3049c10b855b08c100fe227803f0cf902ae20d89a8807f000c00a8ad90d02017c556864f003219bc33c86390026001c4f5862f11260c2401f81790ce208d40ae81f9015617cc342859f152a2522055c03d0b3a0d4c07180aa8cf3000c4d98641000e05e600b8596802b000c3358003002a1a4400c866f002605e232dc48b0b11194e20d8900802b197c00180150c9204040038b6100062e94333444f80260064337866302f3129c2c440df8032249c33740138006004c34d4017803219bc00185f50be61a040178684802708fc00c866f00be000c33c867d155a193c0098685002e192412d82570ca61a644d98641000e28e4288813f01be08d42d583090c5d005e33c867d047e005602f83fd089d004e001823f155a193c0bc865f04aa095c32986510cb6017c01e801500260c9400b8233021602c200bc03f0026005c23881808cb72c7c02f4179847e19e433e805f062608dc04b805f047e0c4c11a82370be6000c556864f007a192412d86530cb605e41a980e302112bee2f9859695b317d42cb465b847e196c2cb49cd885617a24dac41b13e926ce02f8013002e12e45be4679847e0064337805f007e004c00b89270ce226cc4da865302aa06040c281d3091607ec33c8834936b26cc00c866f00be000c2548263106a1a642b989b49367017c00c866f124e19c411f8003148608dc31c8267012e194233cc05f0aea15cc33886850ceb0c4c521447183a607ea1a3c2af0b6d0cf613980971125006633c8003067a19f44e68641068e2ca433a8019002e14244d98471099e2bec2cb85f50cbe2ebc56c4afb802e00644d98471099e0d1c594867500060cf433e89cd0c82142402f827904ea18e4563865e93670cf433e89cd068e2ca433a80030c82142402f848b097618e433189b304ea21e432f49b38006) (ReplayFast.packedGroup 6 0xea441c893b065a1b2c01b8273118d00de037806d007200dc174835491ff23fc36f4917829a08d2463c8c70da92416177893091ff1bdc379813d0dfe279c1e283f50b86133c47f86cf120a1b4c44f8a0b0db523fe37b86e3065a1b2c379813d0dfe11644f385c3099e245c3698283007200ec28085c7009e013447f845f0892046c375803f1246254248bc3f5120b04f437f8839128d0cb619686f291ab0b144824873861a179a196c32d0dd6112443986fb09c212342b3891690f712f42cb465986aa1b5c151865890e70cb4375848d027a1bfc4f3887b0dee17bc2e188d5113e21cc36d48d5899e0cb43758449009e013402883a90ade245a439c101027a1bfc4f385ef0b86171c49482a305a21b5c43988d50da921ce09e86ff065a116413788850b2e0f544248873097924a62f7823f0b2e166449486db04ae098412586d30d9e1b5443983d5109124a6027804d00a226bc16d86d5048a0ea244fc5f1113d21ee19686eb07f2249a196c32d0dbd1a1e089867888ef07f4116432d865a04f437f894b0de61a1c37b84770db621ec36784b912521bec49a86ef08961b8c4b2c56713d124d62928483029e187a494c6870dee0cb44a586f308ee1b6c43d86cf097211644f3813d0dfe00e401d85ef0b2a170c28085250bca239e1eb848090f70984015895e88ef1a1c37b86f3129604f437f8477061a24a436b8b7d10f61bea23bc8e70d9e04f437f85f300de01b4027804d00a200fc1a986ef050211dc1d449298d0e1bdc47386cf027a1bfc4d786d5125217cc4f3806f00da0c3436b887b0df6159c2d289650da60a04531835491cf04f44a986fe90f704f437f86870dee26bc36a892913ce013c02680511096254c1d486cf0ade2592343c94b027a1bfc343887b0db623d44ec487b9296192a343c94b0d0e11642bf88e7098204f437f887b0daa240e1898ba490f71bec1fb813d0dfe24a443d48e79296240c4ec46878db6192e13289d8865b1b7c4a5832c80c31a1c030864b011e0234408432d8de61b7c1e2813f027a1bfc49a848906da120c19686d512520fdc1c188e70056266c37b4935827a1bfc36f85070a4a1bcc37783c5078f134429e432d8dbe04f437f89350dee26bc1e386db0d9e12ac196850710f21bca196c6df126a1bdc1e386cf005612ac1fb813f09120db41964965824e04f437f89eb12e21bec15185f10b8d24d609e86ff0cea1b7c25389d88ceb08fc13382650d9e19d436d493389a214fa494c24b049e094c36d86cf12a61bda473c3f9128d12a64c386e2827b04f437b86e307d615cc2b08a5f0de504f609e86e2865b2bb4379413d8ada04f437d8b7d15c104f625486eb027a1b6c2fa886b0d9e0144027804d10960ea42e6806f00da239c1a98355134a0a8c165832d044625ec490c25b1679239e093856d047e09d414686d50d9607f410a44a98ada04f436d804f009a014454a86fb10960ea4473823f04ea0a2c14684a891cf04f436d8a950df617d44908bc30af201bc036835505961b5c2d585d289531b5436786cb03fa2592249c59f00de01b452d8352827b2ed45d9849311ce1b3c3718bb50446124c59e813d09521b7c1b2893491cf0f1c5e186ea9123164411b44a984462cf41fb86de89271bdc2b0857309261bac247896689271bdc2b985611766141c5da8967091612a4448413d8916116401c88e711ee1bdc49986eb09261b3c13c8929177604f2499c8f70dee0f1c49986ce91cf122c037806b17b21bdc254848f0d9e1bac13588e697b31b7c24884ab0dd60f1c3674bb3976a088c5d9857317b21bda5edc44908f12ece027804d00a22ecc5ed4bd9967a04045ec4bdb93a21b9a5ecc04f009a014437386e317af10bc1f6840b08812ece027804d00a22eca4b3c5830b020f9c4b34bd589ca18325e9c4cf08b92f0e28886f2977701bc03581890226061a5dac6d5009e01340288bb5085e1b9a5dac04f009a01444588bb38b521b9a211c56908460d841e44baf80da01ac01b8089017121060f48840974f12d42cb4ba584e2290a5c6c131043d22360158261111927ce2d282ab0b6d27162b989c4901712dc405489191221b3a4b3c24d12ce09944f94b8b81f211025bec4e10de528162698a0496f715a44a74b69899e1a9a5b0c6eb0d4e1b7a5abc57917612d0e2e186fa966b15b425188ec96530bec2ec4ae18836283255bc41b13712416037806d12090ba61a9830d05d126960fe81ff134a1b52556c06d00d6013c0268051016e0a0c40983a89537053c0c14a95805e1bca523c06f00da291a527c2d10531293611c8b35046d29260d084ca9367087410c80d71365291610c8a31859a0b3c02449dd843a0864235846d01ae0e844d9c1c30091201640287d490b712e442d48ed89a223b21dfc67105c6171a1ddc1530905031e1df843f08820eec063860e92f317c4445896f129225d621c83170bd125be2f889638a620c542f349538be621aa4a4c6d5000a1a5247dc6cb000a1922114c1fd048208a2460c5090e9521ce0bb813f09761ba425c86eb0892164c2c6848b13ce00e401d85050b8e230428388730db626bc5d386d4918300e401d84bb0a0a0f4440e48738892141c43986d308f215f436a8b450cf121ce1978449007200dc10382e508f215f436a831d07a217a2420c1ef0c1d000e001884090db000c4a948318006)))) (q (q (q (ReplayFast.packedGroup 6 0x68a4cdc0370b620efc40d87a9052a17144cb80d9109a1ee4267840913361d744d287c1135616641f38a23143d26ae2d88281050e0a143c3870f0e560bbc22649a58aa2152c1f58a5e9337155c10f821b023609ac137872b0f8212bc4df49978ef616c43df43bf806e0efc2e140df806e0b4406f881a932b0ebc1c6498d8972120a4b9c12f158125c629885ec92db134c3a5440382b6015a129c2530e7503761928323075101d6203840301ba01d24b3c36d0ccd259618b8315075125861f483c892bb106c3694957882a28324a5c59f0ba1251e4dc874a927b1cf4101873a9277090412a872092731dec2708774926f0bbc3154935894627ea498c491091a1e82418c037106124a62248a0891831d344608748924f054411a40f181e223da492c3231241248e21b852b0bc9248629685e6923307842994901806e001434048ff81de20ba47bc1df095300dc25448f5806e10e40028949004e23c6012823c91d729f42da48d589c223e2158c5a50561221e2b788869097059c42548c384b62f12062c20701891bee2bc86fa8dab12d441d44298af21b52212c425008a10a245ac4a31229221e12a8b969097173410748178b422812009c4a312c9003e00780128dff07fc5c440c58b9a031237dc5a713851bde00f8b24875b07fc5df41038ade0eb2032c06502051bce2d588168ddf15ec45a46eb84ae23c2374c56b153d113e2b2844e81cf095407346e3894a2bf236fc57112011b6e1f48af68daf15c449e46d588a224e2369c56713ed1b3e2258b348d9715a446146bb8ae22d7a34cc5ab138119d60eb8b4e8cbf0ebc1bb4625822a1892320c037000a190230fc037000a1a62290c037000a19f2260c037110d12a60028026868f0b2c2e34037806e1b7a0f6c1310cf101be120899480c30bec028c1450451013e21788ea807710ac4cb4037806e00ec1b4404d885e00e6207843e806f1bcc03786f7095a130401b86e900c211a4379806f0dee00e401d81ed0a06013c02680510752159425683f5095216244e286db11ea1bfa037c0370dd2018423486f3078a07b437784cf00de1bac24b86f30a1214f2037c061068e1484037861e8a4300e401d80370dd211a40f6850308da013c0288b210226121424185350bde124e1e98594868f00e401d80370dd2018423481ed0a061bcc26789cf1096280a10ac56515a107b601b86e9099e13bc2904141863a08d2030c0610de501b604b826d047101ae2b8821480c3197c37b86e307d200dc37484b509761b3c245806d00d601840a0823f03da092412786db0d96212c1fe86fb0172106c2b4882883db08fc37586cf006e1ba402786d5167a255c13086790db604c442589af02c2293437d86ff12da15e4288821b146e124a0a0c48b0cbe1bdc01b86e9097612d403086e307d21bac36783c5068e1b5459e826f12ae00ac56b836106b619e408d813102e605bc52681ed0282022c48c80a2868f1b8c01b86e9096a1bac25d86cf0916051433a86cb005625840b786db0236212c23786fb099e0d1a33ac0370dd212ec36784b50dd605142be83e9091601b4035828707fa02e405b8077011608b4117854f0ab6080c176847b079e1b5c1bd8a4712c21b6a030c6e30dd61b3c036806b009e013402883a90cea1aec0fe857d028a018411686cb01160ff44ae80b28d771b3c028804f009a0ea433a857107d21b5459e808111ba00ac08080a30db6022c4d7827511261bfc36b85790d7519d612189208cbf122c01b86e9009e013402883f50b1213041d4856504ba16043678575096e1baa260c4c10dc514861a386fa89830fd425486db0b12158c41a8985138a15dc37586ff0daa19d44b988968953162401b86e904b2098c37186d30d9e20d409a892486af15a457043478dc615a4027804d00a229ac373411d8b4a0472196c2ab0d8d079e2198520827b0a0c10e406f806e1ba425b806f00d604bc54d411d8ad60d1a030c57d028a07f41e283f7005605c40b7822d15ae0e0c0f3811d06ae0dc40304037806e12a4260832d0d961b8c46a82870b3604f436784b916c104f646a8037027a1bfc32f85f30db61bcc0f884a9065a1b2c143859b0916130449b48d5827a1bfc01b865f0bde1bec371841b0be61b6c260893b009e01340288b8f0751197e46a86fb006e12a4028804f009a197c1d484c112760cb436586e3175e106c1468b8f0db52356028804f009a1bcc32f83a913ce171c15184c1127623543678127094a23dc11f83ac91ef00dc1968a830d95235601b832d17461b2a32fc03709820cb4365828711721b8c24586df0cbe087408d845e8cbf00dc19686cb11661b7c371836507ce24ec4d544c193ce133c2608b7d1685130601b813d0dfe17bc5be86fa89530cb436583fd006f1bdc4c68a0f0cbe0cb436586f7095215dc36a80970aea1bac01b813d0dfe1164036806b016e08dc11c85df02aa1304463c3d3090120e608a813a8953283c25486f68cb301dc11046078342132201bc6f711ee1bdc49d832d0d9604f437f806f00da23fc37d8b7d006e181c46a827f0cb1181e4c686db0c0e235c3674607865a1b2c141898d13ca093436a832d0d96249c375815505d3025c11c40378df62df409e86ff009e013402883a9107200dc36d893b0c0e1b3c19686cb0b12259c1f385510aee27c45564037827a1bfc028804f009a) (ReplayFast.packedGroup 6 0x247439c4b658966278a4c5c37513160c6418d85208cb7196c34649ab896e1212493c37506220c3c493493f86120a6a464c4b710ff04bc41d4863813221fc36787e28cb70ee407981e1000908ce25987a6834f15cc2ba82330fb624fc32d81a706ea1e9c46488630e7212cc11985730aea1f6c0d387a7127e1c7432d83751382192c3ca486382b609ac431812d01de20c40e989aa919315cc119868c834f15cc11981a70d190fee46483e4834f15cc2ba82330fb6250c245893f0e3a069c3ca826513b21e9a0d3c573046624fc38e87e9034e12bc3d383fb1239069e11985730aea1f6c32d826906220c244e0830f127e1ce40aa8863091221fc02b812d135604640fb81a693830c442608269061e20c411c4927800a00a232dc5730aea08cc3ed893f0e3a249c44b873904ce1edc34683f30cb6250a493c3e1147a1a3243fc5290a4e20c2119c233127e15d443f461d8c3a00d243fc325013208dc135823f10fe02641928a3d00a5225e1358a428c8f056c002852f14a508ce119893f0aea191c44b878b0e2609941fc87d511521e72431c26b15d9191e43183230c8e100e2ef852106ea100c24446478466225c431832305da24fc493886113821794297861f0c8e26ba4e0c23310c6249c430889706460bb449f85e3086e270430f8647800a191c47d492791161302431c233046e09ac11f823d127e15d44938b650e261cbc2ba83f910c52d960ae8b5f886e12a2493c233046e09ac11f823d127e249c0ae8b850951249e2ba887f8e260fe4397886396fa1f523f9c269058a08d45368024846715d4119887f127e1c4c3f9823f04ca099c11a878b0e5e2d9c49387d9106210dc5c487d48fe708cc2ba893f16ca1e2c134871307f21f545af85890fe612bc431872e971315242f688f7155a1f4c53c87ba96bf15d411987d5127e21fc5b2878b04d22d9c3ec871307f20a8c5af872f16fb12bc2c44b5f8aea08cc3ea887f0a9215444938831086e2ab45af4b6785b6227c2f88657069d2d962ba8233127e1c4c1fc810101161f545b2858904d612bc3974b658faa02842c480770fe612bc10e81350e5d21fe2ba8233127e1c4c04582ed062608c43c5810104ca0fe443f821b00ee028243fc78b04ca21fa5b0c0d9010d2d7e54087d28373061c0c281b903f52ab629585ec924f09ac4934233964a08cc244837507c62ab44184233846605745c38830827719e4043804302752d3e0dc81f8927f025c49f4b438262087259ec3ef0b112cd60ae832304692c962978531106124fe49f826d15fb1a8c11c493f84da15d403687ad004e044c10e80770aea1eec2a483eb127d295e18e85ec880b07440fc429d874617d42028351069a03541468049036e295c14e4405874606f40248405039e07e257cc28b069a0d3c0fb80d500912bde042821a95db055411c42d785b20b5c0244ae3899a1b0c33a48b9897a22e2570c5750aee1d82568c26b006d16be2d785ad0ee52ab61918970953f13c425a8b010906265408b84cc953704b410c4a95826211ba0cec19d000929d629885e694c7056c0a684be94bf0a7c52dc0eb01810b2616482c70091291e16a82d3009129162e385c305aa208a51bc3870c1d28c61ce850494470ae45404a13861208d2507c5670ad61d1a42ccaa110b126ce20587c0806f00dc4d94a09806e29124eec03713b9000e01b800290db00dc4364823806e208a40fc037103d206e01b881a839700dc0e54809806e2022348c0370d211a1601b8684800b00dc002498b806e262a471c03711c50b7601b82dc86e700dc1b94031806e00c2417c037105d012601b80488c3300dc30c4671806e19c2337c0370cdd194614f829901d61942502c5f114e9280e2b28259101926ae01b89aa819b033406049ff84ee2c7a100c257040127ee01b8b6493ef00dc21c843716c927c601b81350c6e11b41d089b293d31fa417d878e93cf15242a5888093cb00dc51849c385da17b24e0c0370bce179444580f306462d9a4d7c03716cd23fe01b8239090a23fc24148198aea20624cdc1df02bd265e08d816a91fb23f43f785a30f8923f62cf85a90f850b863f3859f0fd1037e01b83bf133613bc2e0867109ee033c06c82e101be0a7c10f84c50342046c09d817904fa0a0c0ba817f09de133c47e84830fe923f62ab85510a9611743e6878911fa1c42170c03705c20efc4cd899709de1dd433880d90b82133c2ab854b135e087c08d812d15f21c8a4d7c2e11336265c2778775135e128c3b749af806e0b841df899b0ce213dc3b889af09de03642e089c102f21df24e0c5510a9616024dfc6a70edd068e26584c703b6068a4cdc03713360b842e282d1077e2a8c3c0886d0736132c26381db0a56284c238499b806e0b842e282d1077e2a8c3c0877110da0e6c16d876d0546102417684c703c214ac29289970eee11c41928755099618944cd89af87ce0fac1f6877d11661c1a4cdc54b079a01dc10e823f13fe1c1c14382830efa161c3914471806e001431742e1806e0efc14a8ae30b62266c43685c107361ea417087c1132e131c29289850f750b8601b83bf15c616c44cd82e10b820b6c436839b08e217a42f383b90a5a10e43734471806e1e1c14a84710996131c0ed8675134a14ac2928625000a1eec192875d0d7e1cac1428181043a16640578678935700c40c049a583b2)) (q (ReplayFast.packedGroup 6 0x1dc43db80c50e85279e3d887b713ce1eb24a3c907128e1d32602c0810795300e06c80db043d30064dc877897ff15942b1874297fb080c5174bfb855e0aac39f4bf98eea21bc3c44bf78bee22125fac77f0ed21e4c3ec86bf0e6d2fce244892697e317d456e4bef93b216d25f6c9e5043d2fae2be87fc950316e420d87af15021ec25f4c7e30fde1e9c3f48a330fb52f9e5f387b50ae21d425f3c56b0ad21d0a5b2c03b16ca1fb25accb590ea52f961cc836897c71ddc288877a97c30b5c10f4bdf8ea22d2c38d45838076160a5eec5630abe1ed25edc571041d2f663a687490e8228cc3a54bc58fde15e43ec4bbf80ba0c9a507ca0f177d2df65be820e97871dac1238752977f1f3c2b7875090ef00ec43b47fd828a20823fbc7f70ece09043c847f78fee1ff25ddc7d10f6e1f8c3d387ef0fd2112c0094bb58ada158c3e64bb380761f5c2bc87ec975f2f043a84b978076261c3da4b8f808a011c1734b898f120ae43a34b85966a1dac2be87da96fb2df42af856b0e9d2df63f585650ea12d9e0f8878893b313644ec87ce96cb00ec2bd876696bf07740cd8118968f0c7c190800493b31f8426887e6921b24344ec4b4383c207642644b3d8abe15a43d949d993b21fba59ac5790af61d8246bc8d70f9e15b43da4ae1864a0c8c00245818076160229fc7af0f621eb439487b50f0a07c428484d30a7d2b6e05a80b701a20222564c77b0f1e1d345a5871695371ebc22887ac94230b5c4f1c269043127662cf85a70fc126de56d87de93170a1454d4967850a086248fc7e90faa247c3ee492794221f2422887c6921b167c2d087e291eb17242e182cb0bf1235e2b385690f55205e20d88168d1b03bc07482a08c6b1f6420a87ba8bf702e454280328bc700ec2478bda8aef00ec4db4573826a09f411043ff800a1a321a9c1f5061e0d4a1f0c56d08b503762b0890c807703742bb803a85d3012416b8af6815314942f6403b8ae61dac01d82e901521d6a174c43708722522054c5730ed62b8401d80a906ea25241f0831705d10f8657087650ae61dac2a483e10ed217ec2f643e18ae61dac570897905d102a62b9876b15c20ba44bc876901520f9401283e1012a2c942f284890bda0d0c1a2814f02260c341a0875504321cec56980330dfe01dc05c43e18ae61dac57082e912f21da4054875d082a0f943b285490bc6026a054c7650ae61dac57082e912f21da42a980a90ebe004c3ac40a987ce1d9457082e907c202a431a83ff0c8b053c4d5463580762b842b9876b12f21da43b28549015a17ee2928ab70ec50ffe3908ac916f902b62408489096e057a054cae107ce1d942b9876b007602b404a80a9164a1d642408489095a12dc0af8b4315a616221f0cae10eca15cc3b582e912f21da401d85490afe1d7434a841507fe232401983e11292178e18b85ed0a4a23d21f0c5730ed61a5457082e912f21da42bf852f11162e1c24485fb06860d041a281130eaa0864058873b15a601dc37f42e98aee03743ac857701ba1d943ab8ae1095a0fd4174875f0d2a232446b872085d303742bb82e90eb60df6205875c85d303742bb83f507c21d6a01dc57701ba1d942b9876b15c214c401d815311e21d7c3ac83f5078a178c250864506fa259c3b1403b8ae615dc06e876b15c20ba43ab89790ed200ec3ac42e98aee03741748764860f18d418348f593721d8a01dc0dd0aee15cc3b58ae10a6223d43ae840f0eca00ec2f6490389c229aa47ac5730aee03743b58765062a1d5c47a82e98e42098c25782e891eb15dc06e875901ba15dc2b9876b15c214c40ee88f10ebe076447a857701ba1d9425085530a92116c32284cf09921d8a47ac57701ba178a478c4b70905178e1b2875a880707740af43e388722d7a1f0c54912b10ba64f187588467103c4d141a78aa6152432140dd87c20ba411981a70aee037421b84030bc2177447a815d82ba08f447883e3157d100e06e84370872100c2f383230a41100e06e84370a62178c47a40dd81ba100c368c5ed07f611c651e80270479100e19183250805037644588d90bd22b54176831d06460c9406e84710c8e187c31c86d1000d214e4d1878a8aeb214c2e382df104509ce04b827304750f862ba81a70e920ba4397825d16ca1e72174c57505d20f843d648638e261e7443187d491db054411d43e185d20f841194863895a097c4ec409384ee024a1f0c155002e1a6c32383230a6228f424483e312e10ba611981a705d215d43a483e1047e1a263a083ef11521d321f0c155002e2bb459a83fb0c8e00a424442e984660f8411f825904be1a240aa890305d21c22344c3e104be096411985750f161c4c18989fe87c315d41f0879d0aea0fbc45487d487e7053400b4093864a024c11d43e187c20fca32dc4d111690fee04c8b2487e7055411985530a9200a44058667090a122c335863d0d1223b400343e182aa08cc00b8647064627fc2988483091616241f983ef0e15005e19280168467069c2ba85730aaa15243ed87530d1a1edc0ad83e1047208f411f83fb124e262c3ca8781054a08cc39c8277168d08ce2b985750fb61a340ad83e1047208fc11987b7167a1e9a1fdc5730aea1f6c346815b07c208e411f823d090a1224245865b07f50f862b987a70ae615d43ed868d02b60f843f4848509161edc04b871d07e6122443187d11016) (ReplayFast.packedGroup 6 0x17542e882ed0a0e1a1264ecc9d0f6d347e25d86368b4b16942d587ee9a3b04d44ee8165831206140e881649a3717bc1df4c4b8892312a1e3c7af0f5631e41e348ed84ee23b268cc7d109de1f8a68bc78916e61c4244dc89b0f61248618a89209a2b142432d4d138eca1afc399466b800a19aa688c28f14a90f1e2468509078d343e28487ae9a1b0a940ff8b73042e1c02685cc3119d5342637c87b69a0f15c4682c083083a0f32681c083079933563f58c2f0f9925061fb894082bb0c8c0ae429d853a29fa574c49917d5148601d88d283b3149401f888b0bca10e429081d9099a2d0c1ce84c1132a1222063cae9018d32fe2b883c898cb1734632434984d20d2255dc54f19a928ae55d8a2a98db09244af49c184d22702511c5a1144517061858c6c82bb14c40ae429d8b820a72425c2071095275e01d89d696e715c45b949578ad2255a45dc03b117522b62398cbe8aef158c2bb448f807622b21a9c27106a5037624780dc8cc70d143314a8b80762a2a10ac03b0429161601d8584906b00ec41a4aaf852a2aba3fbc2070fed3406277846a99ff03ec2204cfd90321d3267dc7850e1a31e45c94c2f89de11a4617846a99f3196c3ce4cf7850e22da663c7d10fb61f8c3f48cbf09a2331a67ac78d0cb61e0a679c2f5159133c614788b699df2c143804ced85da33ae3c2874316961c321a4c13518760d240c44ce999d2127c24b873299d31e8424c872693bb04c44ee4ce78e2a28bc3894ce597ca1aba671c28f0b392e6e1228b9a99b70a9466d4ce1826220ea617cbe50c4b30bc31284ca99bf1e14315870c99bb09bc2cb4cdb83fe2dca004c25b0011336612082450e1127ae3d5874313d61ca2669c7851862334c3ad420b84160f3264ecc9d0f55335e065808699ab20a410d4cd3849618aa668c74709a21d2a667c7970ae21d025a8c7890eea1d1c3e88b510e2133361b28c049997083c3bb4cc98e722f043f14cc7916a1e9a662c24304b61c12639cc730fd1330e3f385110fdd33064d487d0997f146428487e2997b256c3c14cbb92b61e4a65cc11b00ee087236bc1ff0dad19661b284610cb20f3a64ccc99043130860898026938327046104c1f983e1dc20e2c2430e9d04ce09981c4996f0c5418b89fa85cb208c2e4846f037e0b9265ac1010e292efe02d8bbe99670c8c2f64cb18916160a3f8c03b0fe130963ad873b0dbe1c12600c05b00b214ca4a3c947180230925fcc619036a0b9a49ccbf90b6a16e449c84e105561e3a657c8f90e6932b6002863c99572acc3f04ca98646179a653c66f0b8d32961fc8702994719c42e44ca187f21c6a64fc1a10231034606880d3043532763d8802f0f692b9e0798ae69937076414d4c998236118232cc11b0cb1325e0168384992b0cf439e400b801605ca23dc021003e11ea41cc1b31071324e13182650e0132463b88bb10f09323e3ee8b150a79323623284f1006d322e042822099131d041238758990f1d0c123875a965324fc40646f780f21bda00ac117002924fe12e82670e05167e164893e85c33164170859f0fb21da43c98511165131662ea85d113d2144462c4c5b98b61d9a633cc670fd9321635b84c885d309fc1744c83857e16e2640c29b053e07640d24c7f848607f40354c7d8f220ae43a74aaf955e2d2263dc03b0fae15f43b34c79878a1e5a63bc729028a1d6a63ac029004a0f923fecb850ff9302e605879698e71ec43a68571187d1ff63ed87390fc61ff43b5491f8e661f543b28145123d31c63f385670f95285e50b87430ada1d1a635c3510b1e0d2a619c3eb18d52ed65da8c330f652ee65dc85e698df0ee429a4baf975e1f3a636c299039e0d325e2c77f178a083a635c3f50f2d31a63a181270e5131962ea8c6512aa27a2633c76705f61e42401c803049a09443924c658f1a22c43b14c638ec60bec3c64c61876a0ee42444c5f82b2001262ec76b18b707f451749e993d21d9262cc78b05f61d8262bcc450f6131560d082a0930f00ec4c34c538eb615a43b4490d8a3224342e84c518eea1c8c5e0873c989f144445e482d8e3e20b439d4c4d8f1a1d8c3e986bf0e612c5e3c087db162e1ce236bc2af0dad1ace399878f0d661d92625c72d0f121afc3af4c498f160bbc3b04c4791aa1d0a622c41b0fcd310e10f8219050e021a5fdc5b917f61cf44d1876c967b2fec59e873c945716e42da8a2b09a61dec437878e988316ac37c8b390ba130fe3bd80c50e9930f63bc80c50e9525b64b6874c96932d243c04c2b9856174259ccb390f1d30ee135821882af08f42548157004d30e6386872916361e124efc78b13be1cba59ec2b90ed9055e0ab823c8c3b2cf45ee87ea825318740944c378f1e0bbc3b24c3198621d6a5b3cb670e5930d61018766957f148433ecabf0cf930ce2b087aa98630bbc3c24c2f898e076c2654c2d848e097c3824c2b985614443b286990ef530ae3bb86990ec130a60958118984f16fc2dc85a5127130963bd89070e99308e28c85d094331db417d8754927b286449e4c21846e08d401281571061307e17e875a983b1dfc17e87689837174c28cc5190a22142c3e945198faa14643ee4c198502086a60bc7d90fce22043f74c158ebe091c3a34c138ec6134c3b24c118a12256a607c5f3110530363be89070e9d302e578870c97b71e043db8bdb0ea5302636f871c980f))) (q (q (ReplayFast.packedGroup 6 0xf9c3cc80310f7e1ea447f875d11321ef41dd895d0f8a15ec5468ad90f0e06e40808b2f083a106419b877305a2378a546c7a90f86378447e89a892bb12e414285970f321efc2cd87a911321ef429288c69133196c4ae850b0f8617bc3e2433785ea22645468b5d1082185c30682a7066d38063d487c31bc22a844d44d599602266e4cd848492e7055425b8d5f11e2009c51e89731ab137fe1cf8c03084d37f61fb8b929bf709e45424df98eb21c141fb8b9308161d6a4eac7610ed62e1428889d497270f145c94175896a1b540898175148537de240894b8a0e252a536c117065629b415082cf018132e63c487b90c5a1d7a465c8cb0fdd029e65c80a69beb2b143f74df3885e11026f8c3ed08812d2614f829901d62f42557c2ab0f6928665a48aaf143137be3d283650f9d37b61b284ab07c137ae3ae82fb0f0d2f56217875c8de71bcc50c85d28b4f169c2d487bc89c7138c5ea4dc39b862b943db87c5081632fa494c4cf12510d8e151856f079e0f24106840906c6117a6f4c09715b50d164ce8345163d379e1b78371102108b6045822c9a4b104469249b393661eca6f2c7ab08161ee26f1cc210431378653e87c308161ed26efc74716221ee26eec4b90b2d376e151816891ff12e447f4dd993b229aa32cc56d0cb1375e1cf84269bab0c5c2604dd38b8a37461d184269b9f1f943eb88210fbd309e53e8c2696f7168c5bd4dcd8fd620d43da4dcb94fa2fba0f2c1e505e22c8a409c8130f29372612489929b8f01dc1e54dc585b617d42e24dc387d21eda6e0c7c50ea61c7458887b69b7f0ae44bb4dbd857215ac42c8772823b1d5408e873a81eb17742ef80f49a73207c23781370262068c1cd8048930b26143d6872f095e261a4c2c9851a7136ee4aa874a95cb1edc57287d09b37366c3d941c3837a070c1a84861906212a44304cb38a5a32ca6dcc4b70c6d36de18e85e884cf1c941338708908b139c4224db58a6217926d9c6df0e1127ae4f587709b631ed43b8875b0f620cb43944daf897225324a1c15b1286163c11a4dad9806310a113c2ef0482089a6d0cda10fc136ae15789a09b531e2c3ce88790e5d369e619858091531d6c3c288a90f61369608b815e9b471d94123874c9b431e9432d87ce834b06cc0d24aff8a1e2bfa049c80b02aa23c4049837291e305544784d9f895a12bc3934d9d82021c2a472c4a10fca129e25387ca894312844724d9b8f460d943e64d99975611a26c3c36d126912862508d8691531e5c12688a894071eb43a1878514061ec255bc7d50fb22adc3e94801849a2002308c6111a55365e1268576801707c40054d61896a3582430c3a910c226ba6cac9a90f110eee25c83ba9b271ca42f7894c9b230bb422644a7894e1e82616c75b049a16225b7cc790f61201e2e38b6f0b8520164038804912b016402e84c101511fe63e788950fb11fde3fb87f90e9d094e61682530e05113e3a8844f0ed116ee15185ba9b1f1f8422587ce9b1336243204d8d8abe20626c5c49b0b1136264038580816300cc0584b6f94762dba6c3c4ad0f3532ee3f38cbb0e6d36163a6892b0e81054e0a988f097bf2f7c3c94d83894614f26c0c7931aff1e9449687368b4316843c748f384aa1c022d0c7dd0e9a16844794a238ad6288a6a7c2ed04510ac630b82b0830f353c47b818697bf1dfc3b482ef0efe2f7c3c94d7d92b61c9a294c4d312290eee29483ba948720ec5908139008e0da247fc15504f223fc52149b18ede1dec2588722827704ec4d84d479a8e1e324a0c7850f2e25043864d7b81a2042a6aacd550f11004e009875e9af31e4c17d87689aef0ed41dc84809aeb1fa43e884a30f4d07560ea81d1090535ce3e886cf0f4d35c60eb81db090535be3e587170e6600243d04d639ac61ec26b6c7a10a161e7a59bcb370fa106560ca829e89833584260882f0905009e0138029090935ae2fa886a9ad317d41a34d67902e1fba6b2c74703fa1d7a6b1c50b0f5d358624288f70901357e24183b709093576610848499cb13bc6808ce508d116fe4ec85be902b1fa43ca87d1102a1fba62ec7db0f2a1dac3a980510e71018603087ee97371f8c62e87528ddb07f45cd4673851e2a12327c04500861412307c6730d6a1bb430746498d3618e431e86950c92230c327406b848a01aa14ec5f5053a0d1a64dcc9b053d01863ec87510f261cdc0308768918707f44614d5b8f6a1c6c3a887cf0e6e00243d24d59813220c26aac75f0e2235543a34d579aae1e5c1f6870a9aaf0fa41fb870c9aab07f43754d538f0a1c34125875a9aa3212426088709a9f12a40dc4d4d99d21f5439784b10f39352e3c18a330f19352613c8a54999333243e84d478fba1e7c4a087149a8b0904124871e99931d4c66487e899eb1e3c67a878899a333443a64d438ebe1d8c2688764830f07540c342eb83860baa467c097119d009601280270471034e06981089a831a9c3d34d3f95f20a7269ec7ad0f6234e43d74d3b93021e724b3c13512cd304624c8c10993b32743d64d3995d21ca264fc131193d34de1438d329a6b12ec14289f09a672794504821b026e02140244d31892e1882329c5710fde194c38e4d2f85722c6a696c2f703d20ce2695c3c5108215124d3c9a708d134a619085e89a4f1ca412a875b18ee1bbe0fe86ee9a4b03f42204d23941614f428487309a43) (ReplayFast.packedGroup 6 0x164c0f684b507aa293204fc0d1021101fe2b483f10d960f24211807f00f6027a0d8c1a1053d00f618b83150079061e0dc8059030d04ae09581b118510d0638e850b0e290b6625b89f08397149433a866682f30f8416c81cb09e2011c022898b010e05e20e5c2d9132209f410c81cb03830704282433796de013216cc3e11322133c16c881f11ae12e44348341112e0b14151827d0b360f9c2f98de10ae616dc19b897512b226be21787b692eb10bc3d345b78fa210bc3dc457391fa15cc3f4871d0f8a1edc70187a68ae7235c55c89af0fce1e943e18e030f690f861f083ef897233c21f0c975132215cc40f84cf058a0a8c46b83e10f521ed42d185b687c30f8446b83ef135e1faa1f7c8d707de1e944d7caa10b6d0f8647283e111ca26ba1f0c55715421f3c3da8def07c1293e3dc89fb951a1efa4d7c9af1b9927065b7843e935f26bc02b87b2935f015c3f287cd159e26a22b9c04500860b6404285730a0926b62418d5f0a69264616d897584fa086409680548fe32a8c2e8405780ae1fc2253c5f510d1128628587e480ab014c02a40578942129a02ac05700aa00124b0c4151345252614683fd0b39240e22c87c5081624063d38ae512c121562f9885491f71ee4252872a91bb1efc3a687e7081e2f1a2afc26d163d07362af8582818f10bc18281cd018d20be089815e9017021417346758cea1332077c8f112e60554405882f01de08e2156c439086e0ab2462c01d003e11dc34b41cd8ba207342ea48b989762bea43ec30d0539218630f886890130e7c40446e7864a0012366c207142e0a9410886cd1a1a31a2366cd170f551a6e68787b08d032efc2f383b90bd119ae140885e8ca3017419546498e1e2e4c3cc464186ca1c2a21dc5790bb219ac2ea41b784de086a0d9c1b305a210ec4508651036e086c3248086836f06dc328843b114217bc2fa81b305a20a141378641043e310c324ccd714760a7c0d086488cd716a428887be8c830b4441c8a4f053e2d2432080eb008a28ec19584cd00ba0e32328c6510876228427d84ef05a206dc0d98cd7190207b4098858f1075194648781310c9110ee16886511b5a045432441b785a217142e383a30c7219440db80491b5a036408a817883670b4414382190436021432081b3009210ec2e283a30b8d10ee1688287043608640428641022a17bc21d464980ae0154029802488770ff402b8053087631d2320c2d10c8117662ec85510bad190652f8a4e8c7b20e410c463985a217142e3884d104613ec0678c030262320230fc5ef0502371416d889f07fe0b6c6e282810bde22e42b0c8230953119464543ff87fe0d3c2f480d515850ffe18b83150cae0d540de81f8875317cc490892312ea0092128c56712050856080899082f733dc44c806d02f600ca013c42f0df100663cd84d10f3d001e53987aa800b00944fd8251004e001c4d7802513f6094400283ff0c3e006410a83a887ff001c4d7802513f6098c00389af004a27ec12888c50cd50ab601289fb000e26bc01e861f04c612741288588807b0ab400389af004a27ec24e83fe804713bc3664007895200140148007195a26ac3208023004a27ec1288d8b0cd5008e011861f02ce00944fd8005049a2182003c02513f615840028251000e00f42c0462f837a07ea0d8c1b10305008e01289fb055a0944011802513f60ab4128858487ff09442c042ad804a27ec002855f0aca1a0400c83a8807b00944fd8005005212a42458495090a1902013c03d12010096002800704a200a434d89c107fa19ac47d83c5004e122c0128d61097218f44d7836515ad009601380050cd61a6c12886e70816009431c84bb139218f2012c9c1000a1a6c373840b07fa23ec335800704a22e4c30f80250d0200644d6402593820ff447d866b000a1a6c373840b000e2bc44e080050d36190412880070cd60f1401289490afa1b9c02683ff07fa23ec127840b1726187c0a280270b1a10ac4e68bbd05da21f431740278c9200944a489c107fa23ec33580050d36001c12880270c8215f4373840b1726187c56c89010b462bec1ff82ad13a119264e08005000e19ac1e283fd11f61a6c12886490c3e0404373840b088d009e00280268c9327042c9802507fa0014145828114861922418c275062608ea012c005004a27041fe88fb000a1a6c41884a910920ea4040866b04a209d413c861f135e040446e49c1800a00a441883e5000e1b9c34d840b0856260433549ad96220ea243bc5071751094600282510d351a56093816a84a30fa4335403d8abe21dc01189ad0c3d008e2c08d89091608fc0028023106212a41288639030a001c01e83a9048e2bb434a4251800a085412883a913821a524d6c00510ee26b4131886184b2218434a4e0d87ea16023ffc5630ffd382e6f783c89c131d043858b110f31381e44f8dc51c0b28ec6e84e0388162bc252cc40b131236bc52c879b0fa21c442178af09a4b01fc1e64a59881615b44c48d5712b2236c20589891aae1c2c3d386610d421c9c2d4842f088210fc69280f902021e0c1408a590eb22d74176856d0baa175c2a985170a721b64092845c96bb0a040338b2f82b604ea52cc1010f0603dc21785a90af61a642ea876f05da29624aec42f13012266143899d163e03946bd43bb878a129456b43378dca1aa433482850972165c45b859b0e1e)) (q (ReplayFast.packedGroup 6 0x1ec433286e10d4a37f4222840908221034218842d0b86210453243f3885e1112196c4bb19e10b5e25d82851a3a12ec67b8030802b0fcc5f388d71a6a00541f98be71496279416b88d7163a12d41968c5319ba17dc292848109062654571432d87e62f9c00a8a4b05ae1ed43d887290f0a27941968770963b1eb439483f317ce005452582d70f0a27943b888d706d20154098846f006e1afc1378c5294970fcc5f388d71a761ec45258b1d0ee1292e1f988d717ce00545258d3714122fb43c2870d19ae0a1414d8d910e512c761f98be7043209bc1408b1c98330d3c1aa81d303f12c763c28295050a36c21f9c3f3002a06fc50b83bf10da206c06c8c1907e600540df8a170f0a1ec41df87970812262458e41bf89de21342e180db009206fc5a643f38f5200541f98ce5096a30bc68084ef0366291c23485c917ca06ec3574ce5935e17d43c285ef0f6e152450b81b30df21dc24e5ccf719ca285a1f9c7b10bde1edc2a4854b0f5a1ea428889af0ba1005600a89cb0f521eb41f98a171ac2362c2f78d890f6d362e27a85c310560e7c0114d898a92152c4d7889a9ac313d425d8d1f88d6279e097805487e7005427a89cb0f52152c0d98dc507e6279c3948d1f0f6e10bc5584d1f850a1e143cb85ef0b8616643d8840907fa2c766fe870c93cf0fcc3ad801509ea37143c281b30ee2272c35f87ac87e7005427a8dc50366272c3d4804507e6279c2f780030b86337469c84bc93cf1e143b88549004e1eda1f9c01509ea06cc6e287850ee2272c4f384f5008e17bc41584c70996068c29583f30339279e3db82f513cd005646b8be709e2272c3d487ad008e01142a4854b1ac211bc1cc87b11bc2005458e87b6802b347c26580151b120a1c10c8055193e0ea41734d898f2e1c346ab867905022e4c3c24d6191ae34ec5f34d3f885e1fc24e5c9cb17ce235c27884b51a1334ec23549cb8a92152c27a8d09096a2a4c234846b1616141c29283990bea1edc26589cb0f0a1adc47f88bd0eb5342627a8549142e06cc6e287710f0a272c41587a90bde26bc68449cb89ea37143c281b30ee215242a584c70a0e14944e587b69a7704c402a465180b6194268bcde10b69176e21785da94a713241d984ca8a4f149c52940eb81d601740cf829903c2343e26484cd073a0e32075c0eb1a1e0862075cd1704de03ac0d0805481d70a6414f832b01d62e0400284370a56248c2c883e5075e133268bca4b058a0a04687c8390436335c14f42eb8232058c25a851f08d60a1c41182ea9a1b2ba43ed4cd988161f12611c7cb13021e6a4d7c5ef135d2da661183a70e8a1d343a3875316d209443a84b69837617bc48185c30e822da43a44c23897633c4611828b050a1b22611c4bb19e20e9c6118d350d91308e4cf88b90ea50e9e1d38cd9133e1d14611874c99b306ec6b48a8d0f421e64666c7a5197309443cd4a8d997227ee2e6842f13f616da1d3c5cd074e10bc3a287bf03660a142fb8a55151a16da1d3c5cd074e06cc14285f714aa377465c802f8f421e943cd802f0f3932e646b889d930232021d3c89d0e9906ee204842503660e9c2f781bb0e861d343a28753184710bc44ec9810e8106ee44e8409184606ec53ac6df0e2d06ee204842503760e9c44e8c230bde164c65c86df14e9164e2c987c4997310bc3df870f085e1e1c6fe87989847227421283a70bde102414783fd150a2f2461185b7199a10bc65c8798999b15c450d87a69847308c65fcdc30f4d308e61187990f7232e61f48365197d308e2d48cad0af2308c6908054995b34ec3ea4c818f42302e50d87ca913b10941d385ef0f521ec43db85a9085e302c14783fd179222743d64c0b8f5210941d385ef0f6e1ec4204842f181531d6316875a985325a439f4c058f061e643ac862d0f4d0cae14f829901d60caa57cc73f15db1e1c5888708959f2c443e24505957214147044ab99bbe1c42282cb330a0a1d3470187448a0b0d946028b32874f2e8c28283a7037610940d9840915721b7c3644ac39bfa1efa55cc71714eb26043854a7394761712481c88b112e234e190831f0009225e44585e914ea175e21c80048a0b1ec41d384091746302a1d3c1bb08120e9c3c28ba308471e5c3868dfd0f610e9e21581bb084a06cc20484230bca36dc2f4850703c20c8400283a70a5e14ac2828ba30bad21766fe870e8baf30942eb86c98e9a19d6381873f1bfa1d022ebc57103fa336436f8d0710ba1c24387870b0e2e1c4c38a86c90d1610c424b8610884710940d984230f8a1d4c5d1859396221c722b9c7951bfa1fa2211c425037606cc204842f084514161f38ba11aad108e3a2879907d2108c5a28d490e1e33342db44238f7e1e643c383c508460a3c10a870e88471e641f4859914aa0ff465c8ccd0e1d06ee212828b059629fc2fa84cf07462be443582ed06120c345c2842303761f143df851108761e6452a88b50b6d06ee21281b3101e17d453f83a305962be4186828b037610bc3a98571120629542db41bb901e06ec21281b30bea21ac53f83a305962be4176830d16221d4c5ad85a90bad06ee21285f510d629fc1d182cb15f20bb41868309170a108c28287170e3a14440dd450597e21092211c7bb11a61f6a1f0c2c90bea34fa035c1fd00d50ac621a82b0866f1edc19b87a8837309bc4ee8135149a0f5445140d187fa) (ReplayFast.packedGroup 6 0x1ff64918925142a001207cc003075203e2001c0150ae2000c5f387fd0bde272c54c871f037e2594514873b047723644288275062610e421b83d9047623dc2f34965912e222c4b24a29878e00542b8874b15d21d224e5c003002a15c439f83c70e8a102c4e5870315a22e4c66749cb80062f9c3fe85ef078e00542b883fd17e23444427873f199e1c7c0df88c107e51ff64e580150ae2000c3fe870307fa1d4c2a4854b15c6174c28f828d14520bec39f49cb802a15c400187fd0e060ff4339875317ce2d645ad84b513952b8e00a85710a92152c5ad89d10e891ff656880150ae2000c3a98b2d0ff92b461f680148ffb00542b880030e8a005420580150ae2000c3a98be7078e15243fe85f5153206fc6dd47fd800600542b88c288de707c417a8b22837f362c0df44a9851a2b62233cb5b10590b3e14281351b7206240de8ad0800700542b4800308ce1e4c3d282cf19ee1c6c1e38de11bf9119e00a80030ad21e941678cf70e360f1c1408afb1bc2232c57842cf800600542b487a5078e12d425d87d90e6e0b3c23384a9050227e40688c5315d20ea43f044a9802a15a400184bb0e6e12d43ec848b09521e4a2ddc68500a912a600a85690e36098401583c7111a257c08d81450b76314a233c3c7002a15a417542cf897600cc25a8003002a15a43d283c708ce12a43798c53059e2e0c175cde111962602167c3fd050e12ec39b84b50fb21e4c35f877f059e323402a81310342327c17581df09911bce4c482870de512a64c4828709521bce1a2889888cf0a1c25d8003096a119c2548de300d912a600a85690fc21cdc3ec83c715d2314a233c28708ce292c254881e88cf119c10c4003836621e425a84bb000600cc143898907fa17d42f788990ffa1bcc5b68ae31bae34e2571c08516d51bce277886d162e1bcc1cc8d3b15791bce2a4854b098e141c3794ad1826a2eb24d7c42f18c91ffe395850b07e51ff61e38d4d135e1ff2359c0db03661acc40e400380aa04c40f6858f0ffe0b8c411800308dd2abe2058dfc94cb37e43ae4a118eda1c1c5c9876e935f173450c85490a96306a48ecd9d0f05158616d85f5094e15842e243ff85c6208a1e3c0150ad21f9c2b687cb0ae21d342b187e5078e1efc21783ff0fd2226e2f7898887ff0ffc21581b3085e1fa42f7881d01b61aca410c4bb12991ace2f481e10ff609bc34085330c9712d443c43ff85020b6c2fa87bf085e1fa444f88b907fe37121e3c3c7002a15b43e585710e9a158c3f285690fce192c35987fb83da0152359c4bb096a1f540d9877b0a920a0413786b28c9700542b687cb0ae221e43a643c7802a15a43f385710e9a158c3f281b30ef615241e385f50bde1e3c37c87e8878f00542b8874d0ac626243f242e9855a17a2051c5c31612171200ac0150f6e028c3d4842f0f5a15242a5889a802b192c05180150afe0ba42458bb517ba2ffc1e3891d026a30ec3fd8820923b00542bf80a3097e0ba23ffc5c50b8e208c2328c02878f17c406d85c509f211941e3464b802a30cc5ee8bff05b61e14051857f05d2122c25f8c2d002a2ffc3cb8bdd05b61e14174848b0ffe192c38647ff84d6233c02a4589810a2472174c2e90f0a00542bf8bb517ba26bc3d884ef0f5e133c05187ad0b123044394458985d200542bf8bb517ba26bc5ff84f910da028c3ff813515a200dc3fd82830b1126be00a8bff0afe34245da498597521ca248ec26d043512be6ff85c885d300545ff8bdd01461eb417487b105b617142f887b70a22152c4e987a885d300545ff8bdd0afe2ed427d84f905d21c3427780a30ffe2aa41e38135123a1ca21e3c7b10f5e0b6c50882190eb609f44c240a3802a15fc5da8bdd17fe1ec41e38785135e264427c84fb0e5212bc39482e9014526be00a8bff0afe2ed44d78a4b9a7611ba4d7c01517fe2f741e389af0f09028e2bf80a2935f0b6c496c8e10b9116265548588878f1ec400a83c70e5212bc1318821986616221e3c01517fe15fc5da8371826a12dc41d40db8c7213bc1df884d0006036c69c40a39552247438640158f620f1c3db83710f66028c00a882117ce17bc2ca8903112e0ff4676877090431ecc41087710366235c00a887999c20152410c015078e1edc1b880a30f662084386878510f223fc66e8c390bde2aba43cc78519a630c43da844d1b25208600a8cf70f6500561b8878501461ecc00a848b096a12e43cb8007125a1ca237bc007148116ee137867887e712c443c437186e21edc1e3c3f30f650dc63d980a3002a17cc07c84b5112e222c6ea40f991ae381c50b40a38f6626bc00a879701461ec43d687af0bea28cc3da40a38f661eb41e387b1002a26bc52587970e5212643d786650dc215242cb8599097a0f9c4cc882106e20dbc09f8c7715ba034438687430056028c04588310b75028e12d80a5014603e437b4a4b8e5200543d7827515d21d6a4d7c7b30f0a1eb41e38729002a1ec40f884990d362dbc2a245bb8f621edc1f9c0150b750f1e00a83f30f5a0f1c3d845bb8f521ebc2a48a8887e700543d883f31a921ea43d785490b7617bc4d789550f6d16ee3d883f3002a1ebc2a58be70f6a378409a84d30b7630ea37dc42f0df50fce16b8be70f5a0054196869b1aae0fcc206c5f515310fce3c287970f5a1ec424b870d0f522dbc08083f30f6e17bc38687850202))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c0c38c21022e062431781fb0996011c1c643179bc2058c18b8785176e1c2218bcde1062e13f42f0811b0232068459645e1978e308a27ec74d0e062e4c3a041838bde3784296831707ce2da46f08bd9030610e667d87b0884b005c0f2805507a210e400284250bce16542cc8ac102fe0a42212c06316d210e400185ef0bba3784038838f17b22ad40c187b10f5e1ea41d2c4d314d10e3e38d875106e71b7c3da41839c121b7c0abc71714661c52038c055033a343a00bc017087210dc1ef8156802f018c0f285e90bda17bc6f08071002e0c5c0c1836b8a5614b400240718bd2079403185ef1bc217b4038852b03060c5e3f387930e361ed43d283ed1725060e5b48bd9156a268c095cd4b0f1d01c61bb88f7013222441f2406380aa0c5c44b8b87025625c4002806302b6005a031c317112e2e1c09580630bde07941488071096a147c41d83d31ab904ae1ee84390bba2afa038c8751ab6168c6f0800301522fba031c317112e17bc2128de1170e01c40f2803100aa12e44648833029e04ac1b583dd131a25c4054850706e607ec1c784fd03060e9403180490bc202fc15045e1800628ac6d087e6862f015418b85df118e17840a7898c918f2b841ba89448bc30c5c2ef88c70bde37842f081e500aa0a4428f8d5b165a2d1c190837501360f92596c00315732a845fd48c78b1a231a18bc05511162b840f281d9120608ec1488597096a21d42b883170927201c70289b2862f000c6ad89d914d108ee02a84b9092620ca0f2c5f303ca08ec2f98055062e0f4421c84370b2a27e4002848b0516248418a85e70a0e2b0408d8c23165a1ebc55c871498471c3c3d487450eba31fc3954b2d800616b459687490e9a1d0439d8a2f146624f443e8750965b16b4596875b03fa2f72596c40b14e63094228882c862f08ec18b8b2d0eb50c5e2f9823b0bd20c5c18a8005124617945de850716d215c449e85f3000615f45f68a99124e157260fc40b1622320438886cf0e152ffe56887ae97db35345ee882d08a22b42416c57d175220b43808b110e5508ee2f9823a97c333643db4bdd80061ebc3d68a2f0eb52ede36f873e975b2eb43864bb59c121e5a5d6c7170e1e1c7451ac40b12b90b9657184ef16d612d45d681bf0bde17d402a88e117ca2af435b8a5309920e3429b8045073601640f080c118aa0b92470c05509de008c524836911c228d45b64b7989de197c5bc84c6975b2dac06d858f0ff52dae57186af89de11a46808c2f17ca06cc35743cf962202043df8799079e14241e2849706b236625b4ca730f592d4e3db87c50e3a1e9c2058572965b1d743828b110e752c7e3df8717163b2c443a64b098e8a102c5b44ae3897621fc02a4ad18e2a1ef455ccb110e9529ce38987bb16221d2251bc5ef120528a6364840b0e89287e2168b529437342c3b84a1591920152404c8090ee50f8e1f18c6e92ab1e543ab857b12aa10bc3c346b387fa1c243c287870d662c4439f46b387fa17bc3594389871228da504c3f70e0d26ce2e28a350145266e00189658816286a4b1cc1f0f6d24961b283e9143d21d63ae88738f721cac3a2870f11861ea2404c73d0ee22c44383464194ce1c3a2c9c5930f6d18762f380f30bc916be55c87aa8ae316bc3bc85b10f79158e3b1878d0c5a1ef22a4c8090b8512be0f8874109623612202c5f310e507964b1888b03ca225a1e3c5e903cb0c5c00240e3846e21d4071809e80831c7c12f870115aa2b4c11f803b0e3e15940208b1e818b101411a404186260c2439c80c50e450056320870c800700542b88563000618743a7896503ca0b6c4f180030c3a25945da804109f211bc0018bb50c3a010427c80150ac615c43a781e505b6259425740418006187400a85630ae21d3c0f282db12ca2ed45f0821904fe335c2a48041078d152627784af15790f1e00a85630ae2000c3a789650c3a2ed43ef83c71046300c2a443c78006187400a85630ae21d3c0f282db176e00542b18003078e1fb42858a148083010431c4549878e000c00a85630fbe15c43a7861d03ca227c3f6850b0ece1524514877c843f266c24041e5800600542b18bb50c3a15c43a78a09078e25940f282e31046087c3c882a30e322c6c39a82f384d619e210fc46b124a01520f2c0150ac615c4001874f14120f1c5da861d13661e444b286bd0cf630ec10f82190e6a08fc13681f10e322aa466b810114e61df4226833b03ca0bcc15382a90db2111a539c639111e17e2504c003176a187400a85630ae21d3c4b28a09104629cc257846e94e700542b180030ece1e442b8874f0c3a0b443be82a3078e2ed44b289b31412208c23783590f4637f438c8a730d8e1cd2539c0150006158c1f485710e9e26cc4b28dc70279282600a85630ae2000c3a789650c3a0b8c50482830e32000c00a856314e61e8a141c283191529ce00a856300060f1c4d98dfd0f2128265398003002a158c3c883c70e6a07c42b8874f12ca0114504876694e7000c30e80150ac615c43a7896505c6021410f4a098e320a4c504877d05de2c8a514c2fd13dd28563e085491a7d272e24c8ba892cb000c00a85630ae21d3c69d8bb4924b298c03648d99ba6171a07cc2e314e5000e00a856d00061e6c00180150ada03e42db8de5184503e600180150ada235c50b80f90f1217bc4c487110f7200542058dfd078d) (q (ReplayFast.packedGroup 6 0x1d2c3f181450bde1ffc5d444798afa1e3c3a687330fba35140fe8145163211443f4882508f217bc4c747ff8a0e353c2f346fd945e1d2a341c73f03fa22422f0c5ad0a120c2e185879889ff0c5c5f885af07fa01542f781c7180a13fc3c287b70e86349c3d644ff80aa0c5c1fe85af17e217bc0e385e109fe2f8420587bb0eba1bf441944ff862e2fc42f7805507fa16bc0e38b850bc20d8c6a686830aae1bf42d489d50b5a1ce43ed8bdb0fc6068443b84fe8dfb15645c287450f8a1eec395875d1bd624ec4124683862e2fc42f7805507fa16bc0e385e10d061f143dd88330eb91a0e2f785af00aa0c5c1fe8bf1038e2e1422c800313aa2604215842f0e721f6c5ed8d0d173634644708b790342294c1c683e509fe011404a8bd1018231522f0c787146a1e5229ac1dd02c5071e001810d0bee227425a851f10761abc11f8c2113b6357c29a81c70bc21fa43a98be10e721dac3db87c50f4e1a0c36286fd0f2a07f40f883e91a0e1aec0738913143e26022f0c4b50d5e17843c789550f19178625a883b1842276c28385e10ffe1efc31687648fff12d441d8c2113b6141c3ff8a3506151ffe00187270eb207c42bd82fb0666083c15187ff0edd17863d887850bc21e5a44ec89d06c61e1463a87a886c722741b187830f0e28d43c74363913a236c00188d1081637943df87990e8a1cac6f583e906ca24ec0f883630665234646d8c8111a21d645ea898091a3234431687b891a3351448888d10c5a1d12488c62d0e552346488879912ea2342488c1f1079e0fa41b28362913b32fc3a940cd862e2fc41468b831bc222dc47e80cd113a12d448888cb0f6d244648887b10f521ed448cc2510f5524464888a4e8027154c2bd87590eca004c3b44911922233343d049119bc22a3244ecde10f761eb43ed842f1959033618b8bf1170623f46f0805508e603342b98c9d113a232e3f48cc10fdd22762398de1000600bc4fd889c819b0c5c5c185af08e62e1414688b709162fc46f083fd00aa00cc25e8adb012a23cc0668163000a24445f48473123e246421788cb0f3228cc3de491988e62e144864911834222f2479c003041e11cc5ed8c73008e1dbc464c95d0ee522f608c846514a511de04584768b5f0c5c02a827b0b5e233c0194891945e1e3243fc595037e12f2419c57d189d201e2be84730e7e1d4c5ad88bc8fff12d441d8c21022a2d244ed464985f607c41218bcc8b5f0ff413d8de8879f0bec1994317802e16bc2c98d57062e0f3c3ff8d630c9210246f085f50d211ffe5288b6f0f2e355c4e087b1081237842fa85c70b860b7426784f91b061eaa1e7c0170b5e0c5c3ff87bf0e1e1e6436f84091bc217d434885c70b861ef416e850b09f20f3a3ffc0170b5e10bc20586b316222cca359cb110e15194e08d883a8c83015441983d3179116be3a687030e8a1d0c3a086410ea515ce25d887e862f0c5c1c7c73f0e9a1c0c3a28743155e1d0218bc0170006355c5da8573062e16bc1c787850e1a2dbc5288910871f14141b282b30e1d0c5e00b838f15c60c5a2b9c71d17c215ca1c7c38f0ca61eda1c7cde111fa355c359838f134636ca359cde10c9329444e04505881610bc2824641885e380a18bc2e5002e2ed42c98d57062e2bb43c24317862e1efc38b8b110f610c5e18b8d630bc30fcc3944317862e0204380834107e50c5e00183cd17fe102c3ff430b87e61caa118ca7d134507964d18182802b355c00186df07920054388419b8e2e1d341d6877a819b066c185809b8542033414c406380c61c24479870280c7018c12d82570e49018e39f82610e3d011e00187b70f5a15e4603401780aa07940318017062e0bb40fd8b69008e2b8418e87fd086e26cc2f284cf0a0e0edc04d8ae31a9a08c43598ac9084b2b1c5658d2286e72d2c677423187ca08c42cc409b9c0a201a023c1e500c62da402a8017062e011c5a3843712461794283809b084a156c493845115c62fb43b1409b80c607ec0f28055002e0c5c0238b47124610dc2f2850706e60bb404d8b0915c606ec5688cf50b8e16b41518640813707ec02a81e500c6005c18b8047168e248c3178321013610dc2f283b707ca0f9c1488597097a291435984090bc118be3df85ad0fb917862f085ad0c91178638a8b930f3d109603181fb03ca2da402a8017062e011c5a38923086e179428383730642026c1db83e5084a2b8c3598d4d105a29943b24425884a1d343a087470cb61d2a212c00317fe307c3df8799079f196c3dc43738f521d6c3a187af03fa16b45ee433f800e14f2023c1e500c607ec5b48055002e0c5c1768bbf159226cc02384cf067e0dcc3c2870d0e862d2c3b8437395922da41b984490f1237943888dfd0f350dce5b4837315f10cfe0f28063002e0c5c172833f12320f442f2437386e60f3c5a58a28879f1c2c503871086e726fc3ba41fb83ca07ea18bc5ef03f737843648de1030607ec4d185a30e1e1b7c3d441fb86e61c6a0c3c5ad0f85060e6d98784808f122c24b8ce9126221fc3cd401780c6005c023805b086e026c2f485ed155a17bc1db8de107ca0f9c2c68c2516d215f46f0800317fe11440c1871b0ea21ed41e78e0a8307000c5ec8ab512f9011e00b806303ca000c02a8377084a17a42f685ef1bc2011c1f2809b1702300462a8ab917bd011e2f7803107ce16442c681830a66) (ReplayFast.packedGroup 6 0x1d92340c65f0d021c845cf87608d032a5c40387488cbf2e1462e45d39672174a322cd790fdd13f6419873a802f13bc07984cf002e0ea42458de109fa016c6c082ad8006197c15644fd9bc2355c27e87e70f4a1e4c5c9871a89fb378400184fd055b29ac3c3401781e6191400b859b0b2a17cc148805b09de378400184cf1a9a0ab43a287c313761e1a156c2ad14d61e4a156ca6b1afd005e07983fd002d00961568d290049197e32f89bb0e89197e0018a6a89fb26ec27e464581e616ba31ac5f310a114d648a8cbc898b23743c741cb954a1c24392824f0ead06e63f3877b0e2e1e3c61b862a823304c464f868516be058a079c0f309e2279408c819d94ba015208cc0f3037234d429a8c9f00a903ce0dc8d35039621e4646858f050213c4340838d023201542f385e5099a03cc0ce41198a5a13140b18055026204622d2c7b519be1dc2282caa10b6906e6278826f191a06e401b41cb89e2072c4f2850504de24bc64681b88ab712645054505839613c44f285050ab601522cec0031a2d156e0d0813114ba2d7c1954505839613c469b84b385021fea23cc00311fa345a23bc42f0e1d072e00184ef11fa13c42678d350396323401b8de1037216d45c287ef0fb2307466185d28397000c47e828104de2c5c5fa85b50852072c20a87bf0e56126423b41cb970a072a23bc7bf0e562e7c3c344298c6a1eb2045c35501160d3a1dbc495172d0dde504876e845b1694555877e83971dc43d887b712c61eb42d28880838f09fc69941978e6612cc3d0412d87460d3c1a680d5037a012205bc6c3039502b632280ac816b227c1d185c48117074c5a7405b87fa1efc3d880030f42022c3b2840b00b637ec605405b80b6022c3b2827b10be01b2045c0b50fd2016c3df808b0bea18b43c7408b816a1fa40e387d50116167411f828f050e0a34399878f028a1bba045c48b00b6071c3ea8599174222cc04540b580b6071c3ea85ef0b2a2bd42cc8ba11166122c3b2808b851a21fc23c405b80b633dc3a688b719e209ec146876503fa02d202dc7b10f420fa43df87e7082a000c02d84bb12b21f2a02dc05b025a1d945c1878f0f62071c3ea857d09161efc3f388e10e6600cc0a2824912c21d3414380b50ab6080c3bd8ba90a0e209c6bd80b701160f7c4e1822e816b071c3ea87a10f621efc3f388e10eca1e3c39989610e9a0a1c124814500660fa436581c70faa15f403b822d016904b602d885b0f7e1ec43f38415000601b46fd8c8080db025c13d803311322b6a02dc05b051a01b456e812d097600cc1a2412d8f7e1ec43f38071882a21da036c76500b61fa40e387bf0faa01b43bd82fd00e101b603687650e9a0a3401481c70faa14143998033028a090c23b8ada80e310bc21d406d8fd21efc3d887e7082a1e844558d3b1519016e3f480290916071c470806d18b2071c470848b121601b41db87e910921d34014842b00aa016c1bb83e5012a00140388ac1025a04c425e405b80aa0a1c02d8196876f1fa40148c1a832f0edc0cb8115034208744058218876f22f408c812d0979016e02e805b00aa308408b8a6d1bc62e3c2e9803714a61462036c1c70faa1fa448588490e9a025c036891108560f9402a836d0cbe0ddc1db8117085213343ee4911838e1f5421d87e8921721243a682ed13d2025c43848498f1e1fa43df88490f6123863f385a30f7d23462078a0c90b70a344fc46ef8dde1d32424cbcf0fcd1a8e48587be88ff17bc2ca41c786520ff402a83ef0f7e11fc143828d07b6213c0e3884f0f1e1d343d885ef0fce31145e3447f87fa147c1edc7cb0f421ec400189650f7d00a601d87e50fd215e42bd87d50eca00a4194c27b012e2bf2014c03b0fca0c5c3f4857b0eca00a401d87e504de1fec01d87e50fd215e43ea857b0eca23fc13787b10f42154c3e588db19320a8c16d83290fcd00a638b87a10fd215e43ea857b0eca00ec3f288ff0e6600ac3d883f10f1e0984014810100ba01645b18d5086531ec40b487be80531fa42bc87d50af61d9401d87e50e2e1e3c3d080290f620fc408083db06520264351884887b71fa401d87e503661efc62b8df280531fa42bd876500761f9401483db07aa21c209dc261165500a601487e90af61d942bc87d500761f9418b885b1146221413784b5128604ea014c7e90af61d942bc87d500761f9401483db114611fc03343db80760c5c3f240298fd215e43ea857b0eca0f6c51e8028898303cc260489d93461e3a282c5050f621efc20583fd0ce621de0018c808a0b1ec438b83ed040e1fa43df8ae30a0920ce39f82fb0ea5209600185b48fff1c545a5874a8d2b1e3c3f48cf30ef5195e664820f18a230f2317c355069a039432b43bb86ca0eea2f0c7b70fc635cc3f445a7851e37720edc5710b4e061c51b81da868f17a44448db5064200120c3cab5030e1f820edc5a70ae215440d985ef05aa076c1a387d30ec61e343178ae30bc118be1a385a70fa615c42f781db0ec60b543c681b30e9618bc3e486950e620d1c2d385710bde1ebc0d98ba315a11a560f881450932090434a43478ae2169c2d685ef03b61d743dd862f0ffe2b8c3dc8d150f310b562f7834714fe0c341d183e083b70c746db85e70772300429981db06f20a8416a80c08fff16b4574872a8b4f169c3f185ad0f8917862398d4d0b4e18bc2ab85e10e62))) (q (q (ReplayFast.packedGroup 6 0x1e74284879e898b1f2412887bc840b1e0428c850703b61fa43df840f040a20942628c711272141c41944c58a3208143f4850710661e041028845098a09bc3a648458a32026c3f4482588ce1e841fb87bf081e295c202842b12d21e3a102c4670f421e043df840f0fba1f5422886f10cee1ae40ed87650afa000c34d8205081e2092419c3131739201e12887ba8f031f643f385090fc11b4e56286d288ef12d423441f988ee07e43d4447794fa0ff41f388330f021c7423b871713021c323c0c3e70f021ec436588070a6d1e061f383fd14fa20cc3c0884515ca1edc1fe8b110ea609bc3fd4845878a0132419c7970e162c443658741100f01dc6ed81b68f03000c1e4833683f329f41fe81f907ce1cac3df879909620f1456b85b3149e0d642d785b311fa29f400180d1134d022e16d808b0431131610385b309891dfe38a87759bfa1e7a244c5070a762b7c244476f881e320a3b6c7210eb20fcc3ab473d8bca179c18f84368e4715ec10745378f7e2c7423343f98572000c54382b90f5e05a43de411980aa04c40d0811915820fe429b40cb81960302383c7410e7e1c7c258895a842f085c39741bf81b606fa214c5b300061f4c21489b88dff3314381824f0e751b5e3d787150e961b5c398407f882a01fa377c1451449175e2e68029187d081626f8204886f10dc2eb45d38ad62162102c55d040a01fa187c30f06220012060c0e901810ba601e82e8895309e407743778ee21bbc1bb8775124a1dba1bbc76f0dfe1e0425487550ba612d442a876d0ef61bbc19483768dff1dec3b787710dde2322254c5d30952000c3b8876f096a1dd41b283e90dde0f22254c7230eea1bfc25487070ee21bbc3b7877f12fe1cf23bfc77b0ee21bbc253877f0cbe26a2391c6ff0e461dfc25388068e47174c37f80030e460a2c45c8781100e36e43b984cf11a11c8e3bd85d309521dbc1e287710e0e0fb41118723136200ac4038ce1164e3562403c83b023612a4383877100d61cf237fc6ff095312a467b873c8953201c3bf84a9100e1dfc1fe85950bde1e043b6862d0ee5201e27e8806901305d44ed48079b7a1db237fc76d0ef61c1c37f86ef8dde1dc209cc11302711bbe20587728dd7128c1e288411a56151c28b861709c51a065e985c88ba71dcc3b8840b0ef6174c375876d0ede0ddc340806d87fa01b22e9c77b0dd61db43aa85d30ede1dc41f4877308161ddc00186ef092e0f1440483c90d020d64391880703e2005c2a2846f0a0e32122e9c76f0ee20fa43b9840b00061bbc3bd83c50ba620b61fe8813879a01dc1438779952217ea2e9c77b0dd61dc43b9840b0ba51bae3bd876f0eee125c3b887730dde1bac51a87810be60ea43bc8451146614243bf88131532218413a882d0ea9204e3bb877114661dfc3b98a350f0217cc37786eb1172218440443778e0e0ddc5c9480b81ee2672403c7770e461dec24c8beb0ef11bfe6fe876e8ddf1dcc3b887750ede1bbc20589c90ee11bbe1f4876e8dd71ddc3bd86eb17061e02375c7730af210bc344c5110fe11a0634486810d9b17bc5d146898ee61dfc207832d0eea1dbc49287708d031e043b98777154610bc028c57900a1197e550877e8c8f0c4c138834c8a0710d45c543a18742140a322c5ef0bcd190e1e287e68b7f16cc2df45d386ee28422b7c56f0c85167e19786cc89e7000c61340b19a9a02c21e7c241079d12762e6890c891f2cd461543e180062a0202bc57f00ad0f7e12a8dbe864b000c47540b78a4a02da113c1ff044d07b62b48844829b0f846b4410b8a4a131a058c72f0e261e743ea888d0f15026e02a809b047208dc0a68c21062602c433c8033113207b2058c055013608e411b83df064a0c4c0a685af0112042c058848f0f821ecc3a78b110e31123e554806308f3000c2c243f9903e294a1efc09b0472015461083f904320f7a1fcc09b0472015461080d7043a0f7e2d781ed94c620ea04dc09b00aa025c0f685af0132025c1ef80550006123c2f68917164a127423c874907f233f223cc003093a097c1db8478893b1c4c3808b290e2d123e02a83130646191c24787030e1209642bb870c891f280c247873f04ca1a2204dc055012e07b42d783df0132000c38c87b30e9e026c3be808119b61e444de83130fd6245c37f825b0e69026e111831d14de026a23cc74910c61f5a1dbc80d0b06127439942ad881633fa079c4ef01921fac3f383b70fb1032600b84bb01e613bc67880c9055907e60fc871c855b1d4414dc7c30f6a2c4438d40c989de378407984cf08f20ea415640c58f0e1bac38740518ba231045f1401780060144277801701e613cc40f84f1099e0a6c3f387d90e6e330c5e28499197609d4184859f05920324062834a88cf016c38b429b899e13bc00b847883f31c2c23b8b32839f0fc4365405180a2005c5c284ef11fa305c00b8d4d170a03cc0e7854d0ad61d4c2338748839f005c27788fd099e345a028c051002e2e1427780f309e20bb40e785d30592297452141cf85da014400b80f309e6207c27884ef0c8a0b240e78c6b01920a6a0e7c1f9039e0a62322cb850ba7000c6f088f3199513f614688b680c329ac3df405189de005c47e80f3099e353402884fd0c8a204c2778017099e03cc6a680510c8a13f42b588d11bd501465c288fd00c2197c2e98b850d021f543a6873300a2) (ReplayFast.packedGroup 6 0x1840ea8003040a05b44a3420580b220b4030820507f233dc46041d580b2013442481cf0a0e076c202882d03aa01642848061045e33dc38a422f8a0e013402c8849080a20b428481cf0ee9081602c85090e2a073c10287751059081602680591092073c0308507080a05b4419837683e71f4c02c8509085107564d188c0839f2acc20785090f7506060ed82330301072602a848109060dd462f41818302016446087030e7e25b41f784af0e3d0606207809d0d9201640ed840f030206e63a589a30f1906062b589b880b30134030850703b61fa43df80590fce103c0c0874d0372215444e41b980c201343f481810a0e01643f3874d0ad61efc20784670eca09142d08467080a0ddc1d687b0830301840c088a3009a1fa40b6850700b21f9c3df840f000628ac52b831d07b221c20c0c061009a1fa428380590fce1efc20781b905da17b4215846702da1e3c08081808373119c02687e90f7e076c28380610fba01643f3840f02da1e3c3b2824b0de219dc35c81b90a9e155453484dd09be27642dc82a3057a259c30687330c961f5428d851d028a185c047822e8373018402687e902da1e3c23381010a0e01643f3876504960ce40e4833505761efc37886b9037210b42188617009618c431f81f3143a148a0dcc46700c201343f4816d0f1e141c02c87e702021efc20781819be21ec20b6c28115f5027e3b2878f049606e202cc5ef103a191430e85950b2e08fc02c84a703663374142878f06ee0c9c3b2873303ba0f5c24387d50afa1bba02cc64505da20742f7805b0e7a10dc18a8ac8809b013402c87e700c205b46b1842f00b6027c3bd81b3062d027e2e6802900b622bc2538b1e80b3358c02684670b9a01645ac808102da073c6b64059809a06043b28059162618b40b640598a0e1464030820513b601340c0805b03b60a044ee89f102be01640ea81dd013e0d2c15183e0840b01342e68b371ac6000c2338d6d07e20d9453e83c8830314642e68061114623fc0fc404d9ac6142c1028731009a06043f085190b9a01840ed8cf707fa0ca45ac87630c922c4c1468cab0a3e26a459b4205809a0184678404d8a1606043f085cd009a2d641a085150a2e076c6b18cab07da140c4d0820505820afc273860e840b255c3de404d8b9a0d041028b130a1606043f080610502166c1f38b15009a1ef210bc38306da1202102c50b03021734030832f0bee0814398821716b23374631844c842f142c1028731030234bc3f042058b9a060419785f70a161f8428c8daf16b226d46b141818a32085c102850b0301085e0b68d63040a2c4c28585cd068232d45eb420582da17340308ad9094e0a345ac83411622358a0c0c3290ac505b63df850b0f7901860c08d6300c206042e685190af600a42e7850b0f7a1e7c3b183291c060d02030c1811ac617341028b5906c6060428c84b90e621e7c10b871500560fc42e684b5166e0d9403087dd0916141c1c283810a7614e41b68a0717e6122409f824f04c205b43b18b1302360b6c49743638302358c00185cd0a3212d459b850b08ce1e841f883650d45085e03081b306ee060402d850b0f7a085c0138b12842f060402d850b00c202742fa8b3a840b06046b180030a3212d425c8061040e08141ee83630bea085a1eec1810a3212d425c85cd0cad0d8e0c08519096a018410b8a7f05960c4651d88d8842f060428c84b9096a358c102850b0e62173459b879f00121c54103806106520d8a102c05b1add074e2f7861f1042381a0c0c3dd0da6018428382050c8a20742f7873d086e0ddc18a882d03022b8c0e988251a25074e1ee818100c22b8c10285070c8a207421b8315105a17bc39e837705da1f543978b0511822624226871283030f7410280610a0e191440e8437062a20b42f7873d06ee1b4c188818100b62e8c4c488c103a6085a416c78f0f1a14243c548258a121cc435f876283a71424626418180c2141c1028645103a10dc0e981dd062a17bc39e83dd091600c425e8493050a060408d88250d371a6c3d648258cfa0c4449384608cfb20943d043dd80c2141c102881d086e0f7433e44938bde124a369c507040a01842f7881d08eb32a421b43118f8e1f2428487ca81c7038c0458311013d08163f187e9109212d459b844b09a21e9c25c87391bda1eda030c205096a276403087e10f92159c0ed8ab30b69018610284b513b212e403087cf1b1e1cdc3d28ded0f69018610284b509720184416873280c3081425a89d900c215342258a6b0f71018610284b500c211d43d0406180c21b4c10284b513b2141c20284b5108a21dc70087b890ef000c53c48458f9637b43d846d3840a12d4369850b0f7e2cdc2b38dd88da7081425a86d3166d131626287e080c3081425a89d9108a018242cc859175e103c3dc8bc10e89216650789b9175d01863f38c7100c1211610284b50972201e4038737105b1cac128872c900f27640ed83250f4a28043c9447599721e62102c1db0f020814412880708ea21141e281db0a121e345598dfd0e2a268c3a580030f5e0fa44164849915a1f6a23ac807040a1e040ed8475108b1f4c269832488eb12ec412848b0a0e076c28488ad0e6210142f98377078a000c3d783e916762e0c01586d7181e03443b1857d0406157423a83829067241c4604807840a1e0441988070f8d20ce28484c4904b)) (q (ReplayFast.packedGroup 6 0xf8625c8ce287bb12ac034413b803a1ab41f886b1003e006c09d85f50d721a7435084a307ba0ca41f7869718da1a3a1eec6b9003a1ab435084a307ba1a2a09dc13b0d710f761fb85fe8277007435686c109c2159c53586a8803b11b41ee82750d3a0fc435883290d1612a434786a1003600741fb813a87bb0fc43588a150d721a3c1ee884f0d420f9c25885fe87bb0f7436086a90d2e17bc2fa83e10d890f7634b846d047e11ec34983dd0d8a15ec46243dd8d5211ec349856b0d720f741d48a790d690f761fc86a90b460f7423dc3f10c961ac2236c6a907e21ac428f84b5116e1a2c352800307ce1a84236840b07e21ac458883c90d260d644e786b909621a3a236c3f10d62147c1f3847c87bb0f7434e43f187e2121c236857d0d2e2d14345847b1a921a8434783f7093e11f62ff86b888f71ab435486a508162494350446d88f611f423686ac88fb121c1f8847b09161a9400d801d0b2e1654350823f07ce0ff424f868b0d1e20845bb869288f7121c1f88473003e008423d845108921ad435680c908fa141c24486c50a221ae2244c5e70bca2d0c21b44878d7a00ec243854d0d42126c23d44878d7a1a8418d86b888530b145de85c1086d09de13b88ce87e31ae421483f10d7a1a841fa85fe88530fc421486bc88c7257c35c442989361a821f8c4290d8a15e41f886ad003e0084231846d89221a82214c3f10d5a17bc35486c104a21ae21fcc40f0d510fc6571868f0d72126435086a507d217fa1f0c62d0d390f764d1869287a71bf43a4434d8ae21f5c3ef8bfd0ef9066e3f3874d069a066a1d9caa10b621f0a1d6c9a90e210e4e3b489a90ebd053e25c85250906053c02a438385b6278a0e4c6dd0dc21b941f4840b0725017649780670226058402e81d703910af62f78548857713642da41c78906045c02a411d823a071c3db8be1057a19cc15d42bd8e3a0af456787b6857b1edc1f68003023a071c3a9817515ca2f841e4411d87fa0eb43d387b7038e047420682bc823b00c40e383ad05161edc47e8df5119612ec1c18a550ea604741a48d1d02f218da1d6c3fd16a50e0e25d8cf10b250e0635e867b10210d8e6bb84c086ab0a2c542434d840e1bfc39082450e010d061de842d087d0c9e5c68054863712b470643198fda0c563f487a713ae1eda156c43105590b0e65385c28017185401a86330c16002c16142c18e561d14425877281f303e446c42bf91de1ef215ec7d117c2249210bc4b50d5d071e3db8217057a1fbc6fa82bf0f2a23f44d187530bee262208cc3fd051a147c0e3804502310afe15f8217051a1e9c3f483c5057a37d43f783e907fa1f1436580770ef10afe15e8df505750af65f082170f4e1fa41e2811d00060fa41fe82bb037e204c27f42bb8006240210bc7a70f6e085c15d85f5023a2f840df89250fa10aee2c9875311fa085c1408df50f6e1fec465422d86ee08b46d542178e721c743ca87a707ee1fa408e84b1078a085c1728ae515ad085e6fa8dfc83ab132426583b30719073e341878a83930a6418d8319000906063c1862d0eb105d61428a84823b04743db40e58bea0a0416d834d06aa03943318108823b1f8c08e81810fc607243ed845100061fa402687a7198e125c5718739039e05d45d4876a839f076c2fa886910ae2e6a0e4cbe10fd201343d381c90e3a37f43ca85f510d237020e4c7a707de2fc439c83f30f2906066b387e8823b1f8c08e87d108961fa426881810fc61fa408e87d109a212e46a087da83031ce46f687a6823b000c0ed84b509761f6c5f48be1023a1d4c5cd81750bea2b74604417597c21e9c3f4879500da05d208ec4b517c21e9c5f487db00061f8c3f481db03660ddc5fe876b023a1e540bd81759bfa2eb208ec4bb01a219aa030c4b1042d01662368113164101360e7811d03920a34030827502ea0a2c1408059009a141c00185e110ea06042028d5b06ee29e436b41c980c2047456c8175009a2bec5dd41758a0e01840e7811d03aa120c02c804d000605d457d87e303921fba0bac28102e907562418ad9094e05d208ec1cf00c2141c08e81d484671dfc3c6422f9bfa1e5a0eac48107a6166a08ec1cf00b20184283811d00aa120c0a781130daa201a0e4cdf51371047603081cf0a0e04740c0c5ef103a191444584c0823b141c02681cf023a060402c871d03922cdc268844b0f4e35d450387b683932b8c58087390f4e0db437a411d80c20164147828707fa047427f8594823b0ff414381cf009a076c08e8753102a06e62fb884e823b141c0e7828f050e06040308059023a1c940dc8858823b141c0e7828f050e06040308059023a1d4439b8bc10f9e06e60ba8482823b060402c84d3050e0a3c0e78329047e06e459e811d12ee288c38f41b98a0e073c0308827039104761bb82ef0239060602680610fc61e343de81b9050e0ff423f81810fc106e602687e30f1a073c28381db0e2a07543a581b90fc2191451b82ed16960dda0dccab30371075638a8059009a1f8c3c681cf0a0e0a1439881f116460bb4322864b0989073e02c804d00c2141c42481cf0f0217bc40e86450b2e0bb40ea8509045e1cf421b8377062a32a44168825050a1ffa117c04d00b221240e780610f0208162f781f387fa16520eac04d00b2212428381cf0f02207421587bb0d362c1c33e41cf83e601640268849039e) (ReplayFast.packedGroup 6 0xac209ec7a901be005c3c387990bea37840e140f786ee037c00b87870bea37843e189070e890316395827d0f31005e3cc80df02ca04743df85ef1bc2217406f8165023a1efc19785ef018a1d14057872b03e21f0c6f08003096226e43de80f7096a1eec00b813d17ca11bc08d81bd1b921d7209ec32f01be059408e85ef018a1d1405787bf0e561f0c6f0800313721ef407b84b5002e061426340f7818a33dc3a240af8ae604d40ba805f006202bc09e40c581be059408e85ef0f860cbc0e885590f52031419680df02ca04742f787c3065e07442ac87a9018a0ff406f8165023a17bc3e1856b057207442ac87a90e5603dc19780c50b3609ec3ae865300dd03de12a80df02ca04743df85ef0f860cbc0e885590f5203146f082b90ad616342c78799078a0fa422380f714ee17ea0e8c0df02ca04742f787c31bc2268a0dec3fd1bf601b20c2c50707e505960de85cd065e17dc06f405f826a12ec142818503120744167805f125e05920dec7bf15c61cac3cc83f30f7e013428882170f75037e2bf82210f0e090408e82890af60bec0de87bb04521efc06f8880837b12d411087870482047414482fb0af608a43df8b6b037908a6110879904521c3c3c38de1158508a611482710f7508a6688872b04421e1c120811d05120bec2bd8145045226243a242898eba090414487c3023a08843c38b4505ca013415e826f03662e9c1bb8b570f750af63a2875d1a9209045a2811d04421e1c3df872b057a2d041bb42bd8e1e0a243e187990f7e08843c38a451aae10245c942898eba35241208b4503f2221418b427187fa213a120c7bf04e208843c385e905da0a243dd82410e1e0af43ae8d49089a1caa120c241009a1efc11087871a220c2a144c84f07fa09c42f4834706ee0bb411087870e1e2d2c325874484e309c414442d59bc216e2144c2890f761d7415ec241009a1efc3de84510f32125c5d48ae30e550a266a4872b04421e1c3df81f10f761264120804d051109063fe8240851318843cc4241848203243dd82210f0e05c43ae8489124614b43cc80250f7e0ddc6f08dfd0511090625a824113d90a2635f870f1a221caa13ec7bd0f7e0134258852884e312d41b1889684830d8c01f42218afe1f0456e84b3062e1f020e1c9810f7d053618989bd10a2191421b83d903be20c202cc4b512de053402c82bd09f20da20a6c4b5090a10dc47141098f821efc16a8a7f1ad204741d1814d05da0c243ae857b021206f65e587bc821335a453f83a3029a0c243ae81b3059605c440d84f70376035460c828d10e5037e3e081db01be1d14084875d037a0b0c20487a90dbe2d1438741bd8f8204243ae81db15461ff408e41098f82076c06f87450f0e1efc2ab854b02e204243dc82c30f5206ec39588fb024e06f41518bd30b8906f6120855912f504263e081db0f0e037c1bb82ef021204b626789b282131f040ed80df0e8a0a940b887b90f7e221c3958b4b17461c3a007c5f1001e25bc44589f7196e17a201ec0030ab9003e2f885c50b8e003c01e830d06261d9c001834c816f0c442e2403d8be204b43ef87e50fae1424228803d0e9e09a413e876713961cd201ec5f1025a1f043ef85ad074600f43e68003104613ec06a8351016e09c45dc40b798b61f5a01ec7d7099e116451d8501037a070c01e8109051232ba01ecc0115ce17aa007c5f10b8e10242e284cf109a206c3e680d5001e1d3c05b87f50fae1ecc1108923007908861a787d7089215bc36f873505121c6205bc5f100f727b401f830d196e0ec41da80b6801f17c42e3881b01b2030c42687cd0812171426787e5001e07643eb400f8f66000c224848d08b60d7c1b3883f0236088413f827d15521c6439a83cd00f6003a0bec0d905c6086a072c28b1171038e13783830bea03940be80e28a4701345d4451d92da1c1a276c5070a22191408e43f987f218ec276451b8eda1d9228cc0ff01f612ba191c3230dcd142e39b8ba90ed1140e312846e871301341c444e38a0e23c428c44a18fbe1d2c1238762871312843ef41c595a61cd40e28766849f04c445541a98c7a13220b8cb0b097606fa0b7ca7b0f5901fe0a2802b049e05bc0b88453035201fa0d5c48707c104a61b2846108b606ac094438188da0f820e4c1c90701002e0e4800a8037072400d838889bf006c0e486ea89bb072427140c78036031a158c01b03920ac2262c01b0392379a03fc01b039201fa094c1c90251130600d81c911d112be00d81c90c2112a600d81c91081003e00d81c9001d019600d80648947006c36c449b80361802000c01b0001121e00d85fc88fb006c0e4858a88f7006c0e4861a88db072400d86168097006c0e4804a88c7072430243f98392185201ac1c900690fc60e4860287c3072430643dd991e1f4c24b879e83ab29241cd81d48767076c06f8020847730d43be413b899a0ec468740f985b617c407c40698eb61dc4528869880430ecc32f401f858a086a00dc6b900361af435083f5095a17fa00ec27101dd006e010869d07ba1a2c034868f04c21a8400e86ad0956007c00d846280d30fc4358813b047500861f886b1027621ac350801d0d5a006c010868f095601a41f38b550d4901a609d86a1003a1ab425583dd0d16220c349825b00d10f761f886b102761a8400e86ad06520ff44c486970d260f84347824307b9)))) (q (q (q (ReplayFast.packedGroup 6 0x4e08e85b3002601c4128811d083615a42d988fd0b7228340d6879b0cda1d7c1f480c683871d94128875e8383020c0b440f1880a17cc13a8db71426224c1dc80f081a312d413a885503f2147a008ca7d0be62b741408597110603445d3800307ce0ea40948011009a002c24585b3000614144dc8ab718261c543cf807f0e6106266ab81c115c606220e0c40b0f422b8c0dbc9c90f95062612582ef0c5603146ab8b4b030a2abc0c4879d1b5e17bc0dac62d02390626330810104960bbc101840b000615f4512814b029208ac19a82ad0682023415382a9098106163a0874313361d1a0b0cd5702c21d043a18a210e8d05860b081759aae1c2c3868a210e2105861528295127a2dcc50d40d789aa104c1b083c1070e0e5a062c0c501ae1e920afc2790cf1035e06b87e6827b102457840f78ca2343a06bc2eb0f6903561b687f8819b075c6d240c181aa24bc10e80cd01ae0c740a0887102c2030462a40d59072035403385df099a13241ce81c081ab044c0b040cd925e087406b8b8f17f20b9c01b852b036a0e3426540cb863a1a12062c7a5018a032c38d83f70006378470587b4818b03145c18792818b1e940018de10f6a0fa470580f70a0e035406687d90f4a1f9c24b832f018a06f406487370ed2131c0f88249028a2f94084c99708dd03de3d287e70f6a378400180f7018a0fcc39b40f78f4a0fa470540d5819a1f643f08451009a1e943f38497065e190c06a80c5037a142a06ac04d0fce276429e40cd8fce1e940668737018a053c3e780f70fc103363d287b507d237840018e0b0f4a190c3f38de10f6a0fa421f842b088e03fc00582ad068212c40b3867f01861f8402684ae81971c6c06587930f4a0fdc3f38de11725032e06285f305361d440b680cb0252303c1d987d906ee0ea406887e100062ff43b440cb8fce12d40b687930f4a37846fe8cf70e35031607280c5015e1d42062c4bb19e21c6c0058b110f69030e25a85250152225458089db1526265426386c3099a2a7c4d28a5702bd020e15182ab036e0ddc18e888f019621c2035c07d010606aa00bc535122a1c9a005c0170f72033439581090f7e05d43c381f100161ef4026893280171efc066872b02ea1e1c0f880d5018a1f0c2f7813d0b8e236406c800b0e8a06cc0db821b06ee1d7414382ef16461c3a005c0c50f8603542f7813d0b8e236406780c30b8a133c3d487bf019a1cac0ba87870212005c3dc8669024e095408182a5056a0ddc447875d0dc6117c035800a827b033439581750f0e03143e18109002e1ee4151813d099e13d44368745024e0954081413d819a1cac0ba878701aa03143e185ef014620ac08587bb027a1d140d983770d7e061209ec0170f72035406287c30bde028c415810b0f76112415187bf02ea1e1c08480cd0e5604f40c2c7fd0eb904f612a81f117520ccc17684ec818b1efc06a80170f7216cc2b384e1027a3784062874502521412062c5b31bc21ea43df80170f72031401089a8818b031406a813d0f7e033439580170f72101429288d50f7504f63c380cd0e56005c3dc87bf03e21384084892b0f31031606680c482530a042f984288213005c066872b0f7212ac3cc40d580121ea202ec51508f9002608e80cd0e5600243ae81290f7e017420480d503660ddc17e813d01161e1c22686c70e1e0a8c1438af71945035600b87b90ada102406a87bf019a1d742bd872b0e8a0b0412181090f0e37ac0f888b1087a0ce206ac7bf002e033447d875d0e561ee42ab8aa3036604243a28787024e07c41e782a30d01022e2fa828105b6022c1df80d511b104f63df80170f721ef4026865b0f3104262bf85f5021104a63e188fd1bc2005c3dc89a90f7d00260048017149d04660fc8bf681d724240754009823a002408c8bf102f504660d9837704de1efc08c878701c62b6208cc70f019a1bcc395410f87da0eea004c7450f32033439580170f7200243878bf100d903363cc813d0f7e043c0668409002e1ee409485ef029e046402688b4825305d43c3811d0f7e1ea40668419083a005c3dc8669025205e6219843509bd04a60ba8787021e12e4678870f02021ea41f488a70f7d043e09e87bf002e1ee43dd848d089205d43c387a90006033420481670cd21e641b283c5083a10641f481790bde047428888b5099e139426e85c9006a0a8c3058461126a0e1451c810f06de00b40948201090d05e609e80170f721ea41b287bf0006033420489290b8505d609e87bf0f52033420480170f7217d434887bd0d9e1e6209ecde10199046600b87b9099e13842e187c281ef013432d40cd8f5201763cc8017124a1ee200bc0170f0e03dc02e899f0199037e1818a9c80bb03dc06f80170f0e17d46f080030f7e1f0c2f988fd00ba05d409e8119057d04f609e84b502ea22dc387805d1076046c3ae87a900d61d120bac13d096a005c3c3805d1076046c3ae87a905020a343a2806b0e1d04f600b8787027a0a041468316827b03dc06f80170f0e17d43e187bf0be61e643dd8a330f7a0174066811982321fea02ec0df002e1e1c2f980f70bea1f0c13a830903f2147c06682c500b903de06f80170f0e03dc09e8165850217d425d813519e200c41a481891a3a07dc4e7863702f20e8209ec0df002e1e1c2f9811d027a10cc3cc87bf078a0ddc2fa80030f8619a439584b116e2) (ReplayFast.packedGroup 6 0x1da43b0840d0ebe03243ac86a70752350a061c0e115061d6c00487690bde030a075cbd5087d03863ad80090ed20a3414780c90bde03843af81bf009a146a070c75b00121da406485ef051a1d5c3b2828f0e420a1c39d823f024e12940708755054a04b408140e188b21d6c0048769019217bc14781f3146e12f2064c75b01871dac5ea875906fa26043b240b384a21d7204fc135104621b4141407f847e27c4649826680e30cbc03887ad0f76002421787d903661be43bb4071837a2cd2012c7ad00121f642f7801517460ff425e847e802b1e2c3ea87ad00121f642f78171009a00543898d110e5e0fcc3ce40158f76102c3ea8dfd0f39004e0fe8b7e80230e541e44009802600443b280150faa15f402d8717004a00242d9807105ae1ccc6a6814500fe027c1d4804d144e1f7203fc01300221d9402d8717002a009403882d70e661e843ea8d4d0cee002c04c804d00fd026616b80c9013101c600880710015004600580250022168c20d856900aa24244c54011801200441d48025002a004c00585a3083615a42d980c3038212f467b81cb01660e4c49b80eb06ed030e1d480c9013201540988b4d008a2e3c621409980aa068464f84c903be058a008c025002a004c00585a30836013440b879f0fa626a43e482d70e6200441f9812a80230054012801305ae004400440438eb21e745fe879e805f010c1668a5b0329009600a802f0e92004c39d80250012106c2b4874d01320ff45c186730e7e1c7c6a2814503e212643a08bd9019204241f4896a813300bc00a800908362f641d486c8805f0024005809901862e0c1d48b11005d030e00580c300b6168c20d856913461dbc0f687830cba0fa41e483cd06b601ac063c10d00a9030e00585a30836079204cc0150016168c20d8853002a00245c18a72804b002400580c3004a17cc09d841b0ad202643c440258186004c004800b01c203f401280c70f361f2c51987c907522e8c6aa40c78b46106c2b484490aba07f4063402581fa030c00980090016168c2b4813b0ebe35943968a2f0f920ea449187890d7e0ddc39e852d004904ee005841b04a2016c53a40fd802a03f400540e1802a002c07080fd8f8e09443ea40e18026002c2be81c28187106c3a389250e8102ce20d83ac802b0054004814f02ae2b8c00ac0b3096a0052059c00901660ea40ab4015801202cc2f9890306ee0ea400a801302da1b5c2d98817033502ce00580b301fa12d406140b381c2002400585a30a4a02cc2c784b502ba0702059c0090a4a004c059848107ae06a405440c3816600240a8813b0a4a239c0614151802a002c2d1878f0462192c1c7413b802a106c40b8232822f29e43c640e18012106c2b481d9120628aa059c0b306ea00240708525038e343a070c013002a166c148800b0c9603f2059c595002600542cd82910012002c2d185690902121410f85250a5e177447b811719c20f9434684d9038227cc1bb401580b6002400585a3083615a400a85f3016612d425c858f02a20704292815c816700240b480b30a4a02a421b8d71027502ce678800b0ad202cc67b88b7101206e2059c009002a17cc2978531000a02cc0708169001615a467b88b7047e074441d81b883a3013408d86b705420ddc421851c81670024298852f000a00cc00a83fd19ee02540598a7101e905a60b48cf102d2002400a85df0906002400a80130bbe05a40d4800b0ad2077441786d50373136453541a98902120c201811706ea343a0b4c009002a177c2f9800b0b46106c2b484b50972163c0e0815102bb168c20d856902d216d404c82a3099e06a20a8c4b5057500560048b830b4e002402d83fd03b2213c26c804d11b6005a009c01506520054004806701a2004c06085f30bd5019e0ae84368027002400a806701a2295c00940d18a5e0fec191847080cf019c191852f0181019e13788ff00ce026c59740c1918e0152057c46713061e3a04cc5a314d616e44d18b3f1711005600480990c6a06e4068800b0b46106c0e080af002a061204cc1b901a2002400585a3083615a42d981d10be6164404c81510382020c2df80c107a232ca0e0c41b1b2a1e3a0a8c00b0382061204cc00903a217cc068800b0b46106c2b48099063a24e204cc1d10b220024068800b0b46106c2b48237046a02641ec8151000a2ab415d41d181a200243fe81568383106c00a41b980120ff442d806d030309dc02a4157801603f62d1841b0ad20aea068c00901a22e0c0de40d1801216cc0fd826f013502be00481c1001500be0ab870a8027106c2b48ab88013004c08e85b311fa106c0c082070012002c2178029074e0ddc057802f195a0fa40f3843b05fe0c044c084410db611b433b84670f9603f41f084eb0d4d02be6a48165015d00a613785b303f200cc4518885097a17dc1a287fa8013004c0c0811d0b6623f420d88ff0652355c004800b03f2034444285f7087e2d7417685d50bb200a429c8956801304742178008835b1d04040870a81a316cc06881b8830316bc009401f930214da009c009023a10bc00985b311fa106c2b48181170a17440d686cb079201dc1ac811d170a174428382e1093a123c064846908de132425d86b70502007a0d6c3e90f3a14443d041818026047420d8569096a2dec267847706b20f241f48d5709fa0602009c0130015031e3ac89250ebd)) (q (ReplayFast.packedGroup 6 0x1c32092c00b086210b420584111bca10043328729024a1eba0a2c00b005e0ddc2f78cf5009f013c08e41178bde045c030412981a2033e6ab800b025217bc08e842f019d04a600581d9023a29642178940802f236c00b8019078a15145b384d11a8d045e4fe811c822b045c3c740f7818a0024017837718621692068c08f0189033e4a0840b019d030600c8d7c81631114220840b18f1029e03380d1018217b2051c7230239026601789b280e309bc2f7859907aa051200ac0330faa005404c80710e910266397878b005e0ddc15282551636277c405871280e300543ce872f0f1600cc44c826f0e2602c4130810107ee00ac05340158faa1cbc3c5802f06ee15fc624807102ba005425e81f1005e0ddc5828b230e9233dc38940718e5e1e2c017837718921f540f88b4116461d243898071097a33da047c009005e0ddc001878514fa21ba041c1490296125c2be808d011e13144cc4045822a0692017c129005e013405180450132020c0c28191001203140d9829110f617bc07b41918f621ca43d586f70f0906160058003005e076c02d8185018a00241d287ae830b028c0418099005e076c0d98003008a016c094804d124e018407b80250d06061438f8cd114821d1a0c2c57d12f903de07b800a825301140178129059617d405b41298146011404c80c500121ec464e87ad0e521eac0948c4681ef00bc026809903b6020c08e8b8513a1028e05180450f5602643d68797092200bc02680f18f622dbc19f40a3801602640178045009a028c3e487dd08160f744928018814700bc02680450132028c3e38cf90fa9028e00480c5037606cc00580450106018405185ef1746171c151818500161bb40ba40a38016022637d811c808b2b8c022800b013200bc0ed8083009a022400480c510fa0a7408e8b8505da176a044c099005e020c69e8060808b2b8c022800b013200bc0ed808300c2013403781b3071e07f46a68003032a2c44673406f9aae03146f080090871011602283fd0ce603dc06281b30112016c27c839f09fe170a022c06f008a064c044cd3707fa19cc0018099005e076c041806117e202240e780991a9a016c017804d03b6020c0308da9000603c41f981fd145e1e7a044c05b005e0134339800b0132020c030857f0e4a1cbc316815d0bde11fc051848b099e1092037c3fd0ce6000c22c808300c2064c0d9882314fe015423784690112045408d848b032200cc1518b95047e06ac0d4806f0e3d06ae01781db010601843418b308353016c04c808300c207c44c98749004a0f3c08e41958f5a2a6c4c24193818a03de1fe867300121ca43cb809900121eb424f802f1536020c2918060819f10fc22083c51239026604c8009018a28dc04c8009018a06cc01780cf0bea0b2c05b84b512920c5a067c08300c204742bd800b005e076c4d740998016020c03080990f0a06d40678a370189033e01781aa8133033c04c811c819f0c342f98896813300bc02681db010601842bd80f6805f026406780c5001200bc08e81930a221ec2017c3a9005d064e06780c50012020c04c80610afa002c2d180f794a2174204cc0cf018a0024017880f010601843d680f7023a15ec5288099096a37dc4a584b513b62a4c0668995099903de29284048133033c06280090f5600bc06780c50012002c00183a9023a234427087b0805f033c062800901ee064c04c87ad0a4a16ec02a8607106e00bc3258a308133064c06780c500121ec4005808308e6026448c4193819e031400487850016168c6f089a30e8503de06780c500121e140058083036a0182075c40b0f09033e02a80830342064c337867114ba06c406780bf058635a42f780eb01ed064e0d0800b03aa170c2f7811d085e002c0d081d50b8617bc08e85a9010601842bd8d20823329ac00540f18e7e1d041f9871e81d70dac5e840838326031400480830f0a0c2419e80eb062d020e1978193018a020c08e80091bc206a40c98083032a046406240838326031400480f11bc21e14004800b0b46000c4d185b901061d0a0d5c7b100121ebc43b800a835327d43a1419b8a6e1ec20cac193018a00240ca87ab0f62138400585a30b3906560628009101e1e1400585a300060b5400482a30572259c3a14193836616ba0c8ca5f053105a6217800a82c70ddc3be415d823a1fb2092c15d08fa0fc426d8191024a07ac0d7415d85e2064c14b415787160e1c0d541518a32111a0a2c2390d0e293209dc96f086d04b62f8896f11120f1a095c1550a4e0c3c5d2410f8aca0c6a086c5f11246248417440b38be215d2005c7bf0166002a070c0030b01002e00580e10f81042602a81a114a503f646f85e281d71fcc43240e1930e1ea2064c3f51199030e17c847c8167002c3e084ad0f31012e025830680c3032403080e10eb600243b480b30eae17d4061837d10c23092059c75b01861c141f6876506fa2e4c3ac40618eca030c38280610eb600243b4837d07da25e43ac876b078a03aa030c75b00c21d7c3b280e10e42030c382810f0eb1018625a80610ed22dac026876501c21db2030c0e101861d943908705016612d43ac802b07ee0f1403085070ed9038607080fd0e76040e142864081fb030c382875b15c61d7c1f680810eb20d941be83ca81671d7c059876481c31d643ad837d01c21d5c3b280c31bfa1c12070c75b0012) (ReplayFast.packedGroup 6 0x2c00b8007085e05745c18316802f00541f38d57002e0d545c18046802f00541f38d57051a217c6f080c5003e1d0c00b83a91939005e0178377055e000c00c8016800f007c3a18003002a0064017837700b2001c0628de1055e01341d48016809b007c19b80c4800f010c00a85f517e21ec43868007027a1a42003c7ad00161ebc04487b1000e01343d7801517e21c340218b6f0bea1eb43d5849102de1994001814d00c215f447c87290516017c4cc804309220dec22d405f848a15f40218491005e0ddc0ff8015144e150404181e3045602941768aee80b3007c3a187ad002a017c03180c50bea103402c8047029a01b2023c01f005e011a036c7291a9a01343d68ba900c1018e0218015005e0ddc19b83a91706039436b8a330f61017e0178377153601640628de1120d016600a85f502e1007e02c801f00860fa4005840b002a000c1e48365079a1d1c5c1808102e9016600480c5002a007c07285f5037e000c005802f029a24f400c806107a6102c5c186df19cd007e005840b00860474217801e809f010c4c087ca8087010c3a087970012031400a800b0bea2b743594043802a1e5c00480c50bea129c16d80430f3a2c0c25c808b016d010e3d08043023a002c4ba802f0af21a22021c0150f2e002406285f50752010c140816d01f22e9c0e94043802a0ea43cb800900be1c2c0178377009e080c11180c50bea000c00c8741035a091410982a3016e039402c804280bf2e0c00a404f802a1e5c00480c500c217d40a64031805e031400489ea804b09440054019805e0ddc2d8800a802b013c0308015005e0ddc00180190afa0094018820e804b2b8c0124031804a0064239800b002a00bc027806106ee353404780c50bde05c404c804d099e066c2d88003084a1a0a012c01908e6013c00a8025006217bc02f887b097a0814148405f80620094366800b1aae017c3c280eb022d017e00a802f009e0ddc0b0800a806300bc00a80c5167a13ca012c02f06ee0064239800b0b62013c0584019802a00643d68b690016102c012810319590066001801500c600c41fe806d0016006425a851f08fe2024062852500be0452036c04f00c2005401780a306ed0066031801903b217bc062800900be1e1200cc00b002a00bc249801880630054031804f071e00bc030837700620bbc1b98ac880630054031804f071e01843c2878f0e121c9446187890062002a031c003002a00bc027837700c6286457183ef1aae2d44675806d0e7e1e0c3848365056501b60178377002a013c0308063023a28641f7869519d62b8c5a885ab00da19543a087031bfa22c420e841902f101b60178377002a013c031811d14320fbc34a8ceb15c62d4425c8b4b0e16013c030857b005e0ddc5d88d8714c1018e027814f00c60fbc07b4063802a00bc571849280bf013c030802f06ee0bbc00a80090f621d0c1ef872880a311d42f24031881612d400a867508160054031802f06ee060c6ab8030809f00542d74027804e002a018c2a503fe000c1e4859f161a084200bc4d90b7900560378015002e002c018840b1bc21eb43d789890bde0222018c01519ee01bc00b848b0062013c06280090a7d013e00b8031000601bc00a81db005e0ddc027806d0085013e00b80310916002c037804d002a016c4c4806d0bde018408e895d032900c625d806f00160064026802f06ee33d4027889b002900660018dd90189005603780310016005c026807100be10b421880150816379420887ad0f2e1ebc33287b1092212ba00ac01700de00c40388423002a01bc01880171aae01c402f842b00060144493804d001203142f7881d139a253405b8c0103c2122c4a8815f023600640db87a0803302bc00c89c91bfa1c42057c91508ba1e6a038c78b0f061e143c687890f1e1344353405f802a005c028806f1aae017c2f7894d0916002c02680710812102c2e18b6f17561ec2038c06f009a00c46ab8015002e014402f85ef129a122c0788cad00e200644c080ae803300643d0407180e2260c38540718d4e24543e5405f818a378400489c08063005414280310976277402f4015802a0314004806f002e353429f401580de076c00b802f06ee01c403081cb040600540018891005e0ddc10182ef143a002c39487010e4e2abc399407180de013400b8071023a03042bc8014819f102c4c140b1823a28645c2886680df01bc00580b10816033c6ab80d1022f1e0c4e4878881a3005c067800b01a204940588003022d04960ba800a822f01840178377040616c40c480150afa312c2ae40b1819e0344030800b0afe1e1438687b10f2e18b40ae80b11bf903de06280f70012354a081c42f023903460178377002e002c2d88003019e01bc02880b10ffa17bc49c80c48163102468d8de080a3002c08e80b100a101be06782e500dd02c62178d57081603ac38687b1020202c2028c00b023a10bc01783770b6203440288cac81a31eb43c285790df1033e067889b01a1033e0178377023a16ac00b800b085e05ec5584017805e034400b8989065217bc030811d001615ec2178a3e802f034400b804d05ca033c1ed40178c96005a060c00b085e00bc3f8401787b603440178377002e26241948116802f034401783770252076c08188db028a02dc151886d072233d400b8125029203040058aaf0e22196c38a4149845e))) (q (q (ReplayFast.packedGroup 6 0x5c26a84d700b6016420584b1078a0fcc57f850d01f6111a034c129003e002c018840b028201540188003099e25ac54a406780620186030840b00150186005842f0062011c4c0803e803b0074041404582aa26b2013c083011627ba003c0670056052400380450aaa153c0188027005e083c0ae8059136a010c0b184cf00c1009e022815d029204a400f812500a6009c0214007824a010c0228067099e001c01781ff02c600bc018802b00c31b7c2048068800f019c6ab80310252010c022815d029201642aa854f003e133c6dc8135000e01845d8816280c322844878409105101160338129003e133c052804d016e07f40178045026a049402188a1121e300c0434045814a01340fe802f016e0524033806102960b4410d821919ae0112052c1390016033c216843100ce00ac0188d57014e0084005840b00be153c027805b008e02940a1846d1a4a0532052c555014904e60058067005604a40188b11003e00bc09a82f2819f002c0a4805900ce00ac067803080cf04a409280670292013c09c814e804f18e40138162829f15540ae8bcb008d04e6021815d00b2007c26782ed05ea022c4ff8163012e157c11e805300d217141698a4702720e7c2374067824a1554094801f099e010c0a7802f03fe07f40b1804d063a025c4ff8067047a04fc052414f829e02dc136809a829f22840a7808500aa109c1cf8a94829f0b44193414d89ae13541f041498252007c0a4814d029505060a08030829b02dc0b181ff005e34ec1c14149829204a400f814d009a07f4017824f00a9053619e8149829201340fe802f016e133c0a688a1029505360a4804d0252007c05b81fd005e0b145b08326829305240a5c12500850526267814902c607fc017826905b6172420480311aae2aea0a4c2cb0b8a17c40ae8389001615542ac89d0825311640944045853e326c02240ff881603fa0a2cb11005503fe492803e804f01642aa802681f703fc07d838082830fa401f413d8dbe00aa09dcd9f032d04a6027804709a2007a033c0670da1049602784d3008d047e06684c9099a13d41d8838c823b03942c2410980aa04244698a5c822f00bc001874d06361d0208ac801009a092402f40b58be202d2035c56b0b660024547400d801a01aa089c863004102d616d80b48207077c1f140fd9942010a07bcca5005d03ce644803e81e3305400f40ed990e00c2074cbc302b90106020805e81cb039412c85650f1e0c6c3c140e581962b5439f826503021c0a071c047004234c401f40a5808e008402f84990149037604b88ec81ab30cc02b4007800e26da068c0070941032e00387f6818b001c0e2400f800e003a03dc00700f503060038318816f001c11d40b1800e0722057c0070d3d02b600388e4814b001c6e740a3800e366a04cc00719a9023e0038c7a8117001c6334089800e31f2041c00716c901c60038bb280df001c5be406d800e3032034c00711e9018e0038aa680c3001c149405f800e1cd202dc0070cf50166003879080a7001c2fc404f800e1f7a026c0070ecd011e00387e48087001c3f5403f800e1e8a018c0070f6500be003874e8057001c38c4029800e12fa010c0070fad007e00387cc8033000c6d340098012061a00ac17702fe0502004c8fd001200841b58321003e23f4004836b01d2015400388fd001214ac010800b0b4614941b58321002a1f3c0798a49023e1f643f588e1092a11bc0898131047a113a00ac015000e116400585a311fa002429287d90fd6238424a85070aa2035200ac8fd004200241b58321033a001c00c80210016168c47e80090a4a1f641b583210fd600a400a8769049a091c3c982c50ea100a600c88fd00120dac01480ed000e23f4004800b0b4614943ec87eb07ca0f9c06e4029804223f4004836b0642007e62a80548033008447e800906d61a340d08052802b001c28380fd0fd5002602a80210342181c00481b10c32193c01081a11a1e20dc47e8685061a00240d8800b0b46181c1ce89e50ea21e4c1d782ed01961da42a880f3117e199a004c0070016168c01088fd01961da43f58685061a1e4c12688370342343c1d7831f0c0e152c00480f311c202b445d87368013193c52d4007803e00545f8801f00b6031400380090f56138400c8324800f007c0038015005e00ac0628009006217cc08e8cf702ca12d401480688063007c4c480068057005400382810ac1007e00a80070502007c00480c5094e0b6c015821908ca3712015c015000e007c00480c500560ea407c402b803e00ac6f285b7009d00ae0038015003e002406284a7023a002c021848b05b617d46ab82810cb21124225842f0056102c52c8cac8057005400387d50fba35ac045401f8006001c00a857f0f62007c0ae800b02da0ea43d78a79018a005c0e9401f800e0054017801f018a129c0718068803f17346ab8336800f000c0038043002a00bc1bb8031023a00fc2fa8d6b00162fc410785d70af6018413a8857174e122c51a87430e521eac3868c6904b600ac2aa81a702e6084426781e30546007a01fc02f018a00243a1803114fa08b2018c007002a00bc1bb8953007e018402380c500121d0c39482430062210c25a8652808f001c00b8014807f00542f9800704ea0c4c5d3803f008e005c0624047800600642d98dca803f18bc2e54017827604b2003c0150afe) (ReplayFast.packedGroup 6 0x1761518049804a02fc035400180a6045c0058077006201340fe8059001a102c575804700b601ac0008163054a0bbc5cc8a6700fa2bcc36380a506660d0402f847b03de12a43058613094600b4048891b044e023c09f89ab007e0db41b0837e800301dc0278053022e002c018804d03fa0164006840b15d6011c02d8003052a01742a980b1173201f41568341013a07bc19982f7044a012423d862700ea0e2c0008121031e044203ac5ad00e902c6001800b00a6045c03b8059006200341568059008e002c2058341056a013414a809d818e013c0fe840b15d6016c04e803582ae00d41ae85ad08c618a405e8406813b102c35d4035809e001c02d8001016200d40f4850f0786150a02ec04f0816016c060845508ae0ab41a0805d0d760272060c5ad12f9027624d801280f301ac55e84ef004a0c7402a8a5d013a2922009c62308fa0244009402780d6014c01284ef0a4a042c5f289c7004d017608080791a5a000424d847b00ba0ef4222406b80d60256619807780a6039423c405380ee014c0a0407780a602540058031081601da05fc4ef02110286240848306ea0334687409580a601aa02ec42d00b9015e00187ad0e52161c3d840539866014c04a805300061eb4064879680a7014c02b80a1017e04ec41a40bf84d60b62050c05700061e142c2823f04c60b64394409f82162f945254095900a20d2029c8a900a6015c03bc00307920f341ac807700aa2e341ff8a9480a7002c205800b00a603aa046c0030089014e001864d0eb501166198584804b009403880bf0182027c0504025817e01140238059004a014c0468b0b096e025205fc02500a6141c587808c80d701ac00f40a18232174204fc16901810236022801f008a01ae01880ff0015011601280530006035406d8b0b01ca32c2013c4ef0992131c35b8be515790096035804f004e0084012800a804f0234060806b0712013c0238059004e011404ac05f07e600fa046c06b008e013c0608389003e196c01f407f900a0062035c03b00d601fc0608b130ae205a42e8407f8142030404a80bf0aee261c6cb83eb01ca098c245807f013e023205fc003017d027e41184f905c6162404f8720812b01ac06080950a42002a050c06b018202841f5805680d7014c0358639018502fe18d879680d7014c03580bf018501ae51d80c31ba201aa061c0031866047205fc2d10b8902ae20b8d02814300ec6b18c90811b000c4e280e10b0a122c09d82590c6e1d02022c4b711e225cc0f0804480f301e404680a0814b0bc45ba40a381f6111c222841107e2017204ec399148d02563f482f50ef5022e01f80ad122901ae16880530b8d019608a880300b10176218847c80930bdc06140258df60572006c0ab0062003407480ab00c1003600680ab0146032c0248021140a0092024c0170195009600580ab02c616c400680a3019603b4205803f07d217c4001808b005e07f42be89c9003e02cc00782dd10560e7c2818a2d01a100360558043008e003401280f0801b017403580cb0156010c01f804701460034062809d0042012451980d0809302dc032830d086e2ef42f6836b020a025407a80bf0092037c052805481bf0e64067ca4900a902de0cf852d09910276065805d00d60c3405580c50206043c0038437015101ae0558043005e058c15785d3001501960fb82c7033204ca02ec08301d202ac0048047011600bc00680cb00ca017421a843300d6037c23e406b815600bc0218009008e016c0358421083e0272035c0ab005e010c5f38009008e016c2da84e709d201ac1f8405d808e00fc1e280430012016c0358443083e017404ec6e907e10176023800901be0c1402e85d080cb010c0358043008e027419780b7086a10cc03285170606278205bc009008e027419780df060a174428a8064815703b40678da28147028c006c08b04a6003401740a3814603cc0a040a381e600fc02380c5011602dc05580e901060f14056809d099e059c08c810d122a0c1428a846d0c12028c64b410d8232037a055c00b016e03cc045802f03fa03c406580ed0156005c04780210d56043402740ab808e00240558042823316a400540f39b4602dc50b831b01e5040e2988152816f133c04580cb016e045c1238103021f022c08b82470086000c08c410390460b7c00740b7820600fc08180e9099e02dc2778be70086283420d8030816f040c045802f048a03a4065823f01a20e2400180b70086133c07488d1001502de02383c50056020c267882309f2041c5e5854303c602da081c4cf0116091c6d180f3095a0f1408184ef16b214f2081cbe70635033e4eb80f2816f0bb417e834b0592058a045c08b0ec90296097846e811703cc026810f0e7501a624c849500bd019e103825d00810036122802a800f013c0038021008e142426a84d7024a010c033815d0016016c2678031081600fc24b83e900d2003402c8087878a0d040a8400d8042011c24b80310006013c2848847005e0144026808f13320dbc1e68453001901462f889bd06260144081827280d3002c0188047005601a401583c5001600c4205821500b101a64238b11005d001e033815d014e019c0ae8125008601a40178129003e001c2678087096e11a42a485f1019612dc234846b023624b415180030421021e033815d024a010c027803f00be011c00580310282)) (q (ReplayFast.packedGroup 6 0x6400680010012005c01f83c500f6003c01985250016029c050801b09e2207c2328005003a10ac05483430021007601c8014803700040048007002f003402d400f8002005c2928009096e003c5498368802f003400a801b002e057200dc019002a000400684cf09c2018c00f40018012006c014800100a9006e004800d007e279c005800d002a00c41f4800314d6005420a84cf12d611ba00cc00d008d005e1ab8030802b003400d400199c20002009cc9f0001004601b8000801f273c000400d8032000403f837101a9001e04f8000800b00041f380351aad000600280010185001600d80010112007400340018002002c00d840f001a006c00e8004801b000400d8031001e00340058ddb007900160928004801f002c00080270035003602d8001805a0004053803b001e0084012800d00ce3254009400f80020074012823f001a06040778d570029000600e80170056003c00080108057005c00e802b0e9203dc67e402b802e00ac12f87170e26355c6c6402b8056005c089801d101900ae00b8a8b0e2d005e00e802b005e005c0078067076d00f6186819c805f00ac08b8067005d00ae0c0800d005500be40281cc80232064008402b803a20142c14027881e01b2003c0070061009600e80448047133c0024001800203f2010c00100dd00760008be680370004021401780021d42008c0010fcd003e00087d8800b00142da40098002001406a801f0086011c270803111ae253a003c001000a2e440214005801200060008005001e00f404183831a76001a007c005007600bc0008031001e01c4047800b0be2012c0288144801f010402e4005801600440188005007a05740308046800b006c007801d0002008c01385f1002e013c0028024802f006c013800b0002000c017800f009a07f42d68a2f002e0082013c01b00b5008e000805d0be2012c00d802f003a013c02f801f1782011a007c011008e003c01e815d0046013c544800a8047003c0038001070604dc0988269004e00aa007c00700220074000802f00ba17c4059800f0062102416e882b073e008c028813c800f004400e805f11b6007c02e803d142e00bc0938053000e02bc22e403d8022000416d800e803b00f400e807100ae023a00ec049007a000400b801c809300f401d8001008e0124038808302ba04ac1c480070115012601e800100ae005c047403d80220004018803d05b6003c024403d8022000402e8017004217c4025804f001616b4228802f00ae01340fe803c80c712dc68f4061946a00fa02ec01100b700c4024c06102b9004600d8001002217c444f80b5084e036416d804b064e03e2012c0291615006e00080110be2012c08b805b00ce000c01280510035009608b805b00ce01242bb802480b730cc0088057001a11e2002c001025a25bc2f885250c3a047c630800480af00044de85f10626179c1dc804100ae300429980dd03ea0d4c069864680af00042f887fc80a700042f8804b9246248421b83c680930044020c017000100d613f8107010a02e2008c3150022006609d8018802300440058035000630cc09d83aa806b16a406a8035005a138c4e94035800200b4095807e805b0034046402b80020b6c2778b6d034605f41cd8426804f000416583090339009602b875a8037355c2c24015815a1602009c93f008100464c88001800202540a0400180ee016402385b3004a014c03584590002004c0138015002200c408b81630042006c11f809a803707bc15281ff17320ccc04082ed005607bc04b89ff047a017c034813f024605aa008c0030016045c01880ab0986102c02d801b00220fe200dc00300b200c40b180ab055a0084205804700b600b400d84a3088e0cc42a3848b013100b6205834100b20ab415281ff00b62e640528081094611b4051855b0c1200b401f83611149006e010804700b207a428980e2802b01ac277801508d22f940674015804a009c03c80150051004e012800b00ee00c4000804700b201ac02981170006013c009816303fe0a94156804903de006c19d833302020bb401a802a80930094029811700ee01640098163054a013c00580310002102c023805b00d6000c1a08d050036029425180a301ae00fa00dc00b0816016402d811700c6095c020802b01260084284803f092e021a009c025001601dc0278007006200042058223008e01640358053022e17340018295063a004c15683410092006c0f7833b06660404025802b031a017401ac0350126039c02f405d841606ba024c31d00b2045c0318257008227fc015401b818e006a01ac04f000e008460889ff00bd006e001800b00a6045c03b80590062011c14a82ad08160d0468286bb009e102c02d80348027002c02785ad0816016c15182b7056a223c1bc80bb03160ab400980490aa61aec1e6840700ba0834053801b0222051c010405d8b5a055c20340498016013c41e8451014e0082009c2090799000603b8047001600c402c8053022e013400681fd0816000403a801302c60a941778b9914ce241457980a5068211ec30980728027000403a806b09de0094029811700ee00c402681fd00b2003402380b700ba2e64040807d002607bc19982ed004e10dc2f6850701c5004e03b8059001600c42058341055a014c08b81fd15d6016c00983f10722291c024405d80ba000203ac027011d) (ReplayFast.packedGroup 2 0xc00c8001002a26e453e801480030004006804e80030054000800d001200140058003006210540118006800b00040068015000a003c004800b00aa004c0d0803102b605646ed832a801f0064000800d002a003c02f800500b207c400b8163014e01340328acc800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477029 : (runProg 6 (evenMask 217) (s2477029,get4 s2477029 0) p2477029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h48 h64 h100 h105 h107 h112 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477029 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1226 57),Z2280,Z3319⟩,⟨Z437,Z1414,(R (R Z2641 u113 113) u123 123),Z3936⟩,⟨(R u48 Z758 48),Z1550,(R Z2802 u120 120),Z4015⟩,⟨Z998,(R Z1823 u164 164),(R (R Z3073 u64 64) u188 188),Z4089⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1321 u122 122),(R u48 Z2345 48),Z3390⟩,⟨(R Z550 u140 140),(R (R Z1480 u89 89) u125 125),Z2658,(R Z3955 u100 100)⟩,⟨Z850,Z1576,Z2823,Z4033⟩,⟨Z1048,(R u70 Z1950 70),(R u57 Z3110 57),(R (R Z4109 u100 100) u120 120)⟩⟩,⟨⟨(R u70 Z276 70),Z1376,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3854⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1500,(R (R Z2699 u100 100) u120 120),Z3975⟩,⟨Z902,Z1617,(R Z2882 u184 184),(R Z4051 u100 100)⟩,⟨(R u70 Z1102 70),Z2023,Z3204,(R Z4137 u109 109)⟩⟩,⟨⟨Z315,Z1392,(R Z2565 u178 178),(R Z3915 u100 100)⟩,⟨(R u71 Z714 71),Z1525,Z2764,(R Z3993 u106 106)⟩,⟨Z947,Z1704,(R u57 Z2948 57),Z4071⟩,⟨(R u71 Z1156 71),(R u107 (R u105 Z2211 105) 107),Z3247,Z4160⟩⟩⟩,⟨⟨⟨Z35,Z1275,Z2329,Z3351⟩,⟨(R (R Z472 u73 73) u106 106),Z1418,(R (R Z2646 u113 113) u123 123),Z3942⟩,⟨(R Z787 u112 112),Z1561,Z2807,Z4019⟩,⟨Z1003,Z1866,(R (R Z3077 u64 64) u188 188),Z4095⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1344 u155 155),(R (R (R Z2378 u106 106) u109 109) u112 112),Z3446⟩,⟨Z557,Z1484,Z2662,(R Z3961 u109 109)⟩,⟨Z866,Z1584,Z2845,(R Z4037 u106 106)⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R u57 Z3117 57),(R (R Z4114 u106 106) u109 109)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1380,(R u57 Z2490 57),Z3898⟩,⟨(R u70 Z661 70),Z1510,(R (R Z2748 u113 113) u125 125),Z3979⟩,⟨Z913,Z1628,(R u57 Z2914 57),Z4057⟩,⟨(R u7 Z1120 7),(R (R Z2138 u41 41) u170 170),(R (R Z3209 u122 122) u125 125),Z4148⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1402,(R (R Z2588 u113 113) u122 122),(R Z3921 u109 109)⟩,⟨(R u71 Z723 71),Z1532,Z2768,Z4002⟩,⟨Z958,(R (R (R Z1741 u97 97) u100 100) u106 106),(R u57 Z2952 57),Z4075⟩,⟨Z1172,(R u48 Z2234 48),(R (R Z3260 u123 123) u125 125),(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1291 u154 154),(R u48 Z2333 48),Z3375⟩,⟨(R Z496 u43 43),Z1422,Z2650,Z3946⟩,⟨(R Z814 u145 145),Z1566,Z2811,Z4025⟩,⟨Z1013,Z1905,Z3097,Z4099⟩⟩,⟨⟨(R Z189 u100 100),Z1354,(R u48 Z2386 48),Z3545⟩,⟨Z574,Z1490,Z2666,Z3967⟩,⟨Z880,Z1604,Z2850,Z4043⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R u57 Z3124 57),(R (R Z4119 u106 106) u120 120)⟩⟩,⟨⟨(R u71 Z303 71),Z1384,(R u57 Z2499 57),Z3904⟩,⟨(R u70 Z670 70),Z1514,Z2754,Z3983⟩,⟨Z929,Z1637,(R u57 Z2919 57),Z4061⟩,⟨(R u71 Z1142 71),(R u107 (R u105 Z2197 105) 107),(R (R Z3232 u64 64) u191 191),Z4152⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1406,(R Z2593 u122 122),Z3928⟩,⟨(R u71 Z730 71),Z1536,Z2785,(R Z4007 u120 120)⟩,⟨(R Z976 u148 148),Z1752,(R u57 Z2956 57),(R Z4079 u106 106)⟩,⟨Z1181,Z2238,Z3294,Z1181⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1317 u89 89) u122 122),(R u48 Z2340 48),Z3384⟩,⟨(R u107 Z519 107),(R (R Z1476 u89 89) u125 125),Z2654,Z3950⟩,⟨(R (R Z840 u89 89) u113 113),Z1571,Z2817,Z4029⟩,⟨Z1039,(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123),(R (R Z4104 u100 100) u109 109)⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1372 u89 89) u123 123),(R u107 Z2427 107),Z3756⟩,⟨Z579,Z1494,Z2682,(R Z3971 u120 120)⟩,⟨Z892,(R (R Z1612 u64 64) u160 160),Z2862,Z4047⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),(R (R Z3181 u64 64) u190 190),(R Z4133 u109 109)⟩⟩,⟨⟨(R u71 Z311 71),Z1388,Z2541,Z3910⟩,⟨(R u70 Z677 70),Z1519,Z2758,Z3989⟩,⟨Z937,Z1693,(R u57 Z2925 57),(R Z4065 u100 100)⟩,⟨(R u71 Z1150 71),(R u107 Z2203 107),(R (R Z3236 u64 64) u191 191),Z4156⟩⟩,⟨⟨Z424,Z1410,(R Z2616 u179 179),(R Z3932 u120 120)⟩,⟨(R u48 Z746 48),Z1540,Z2796,Z4011⟩,⟨Z984,Z1800,(R u57 Z3010 57),Z4085⟩,⟨(R Z1212 u120 120),(R u48 Z2242 48),(R (R Z3315 u112 112) u120 120),(R Z1212 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1229 57),(R (R Z2297 u41 41) u173 173),Z3320⟩,⟨Z440,Z1415,(R (R Z2642 u113 113) u123 123),Z3937⟩,⟨Z760,Z1552,(R Z2803 u120 120),Z4016⟩,⟨Z1000,(R Z1824 u164 164),(R (R Z3074 u64 64) u188 188),(R Z4090 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1322,Z2346,Z3424⟩,⟨(R Z551 u140 140),Z1481,Z2659,(R Z3956 u100 100)⟩,⟨Z856,Z1578,Z2831,Z4034⟩,⟨(R Z1051 u69 69),(R u70 Z1951 70),(R u57 Z3111 57),(R Z4110 u100 100)⟩⟩,⟨⟨(R u70 Z277 70),Z1377,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3866⟩,⟨Z633,Z1505,Z2700,Z3976⟩,⟨Z905,Z1620,(R (R Z2883 u64 64) u184 184),(R Z4052 u106 106)⟩,⟨(R u70 Z1103 70),(R u48 Z2025 48),(R (R Z3205 u122 122) u125 125),(R Z4138 u109 109)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1393,(R Z2567 u178 178),(R Z3916 u100 100)⟩,⟨(R u71 Z717 71),Z1526,Z2765,(R Z3994 u106 106)⟩,⟨Z949,Z1705,(R u57 Z2949 57),Z4072⟩,⟨Z1163,(R u107 Z2214 107),Z3257,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1277,(R u48 Z2330 48),Z3353⟩,⟨Z474,Z1419,Z2647,Z3943⟩,⟨(R Z789 u112 112),Z1562,Z2808,(R Z4020 u100 100)⟩,⟨Z1004,Z1869,(R (R Z3078 u64 64) u188 188),Z4096⟩⟩,⟨⟨Z161,(R Z1345 u155 155),Z2382,Z3469⟩,⟨Z560,Z1485,Z2663,(R Z3962 u109 109)⟩,⟨Z872,Z1585,Z2846,(R Z4039 u109 109)⟩,⟨(R u6 Z1076 6),(R u7 Z1968 7),(R u57 Z3118 57),(R Z4116 u106 106)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1381,(R u57 Z2493 57),Z3900⟩,⟨(R u70 Z664 70),Z1511,(R (R Z2751 u113 113) u125 125),Z3980⟩,⟨Z916,Z1634,(R u57 Z2915 57),Z4058⟩,⟨(R u7 Z1127 7),(R (R Z2139 u41 41) u170 170),(R Z3210 u122 122),(R Z4149 u120 120)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1403,(R (R Z2589 u113 113) u122 122),(R Z3922 u109 109)⟩,⟨(R u71 Z726 71),Z1533,Z2771,Z4004⟩,⟨(R Z973 u148 148),(R (R (R Z1743 u97 97) u100 100) u106 106),(R u57 Z2953 57),Z4076⟩,⟨Z1174,(R u48 Z2235 48),(R Z3262 u123 123),Z4165⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1292 u154 154),Z2334,Z3376⟩,⟨Z506,Z1426,Z2651,Z3947⟩,⟨(R u65 Z821 65),Z1567,Z2813,Z4026⟩,⟨Z1019,(R u6 Z1921 6),Z3098,Z4100⟩⟩,⟨⟨(R Z190 u100 100),Z1365,(R u48 Z2390 48),Z3603⟩,⟨Z575,Z1491,Z2667,Z3968⟩,⟨Z884,(R (R Z1609 u64 64) u160 160),(R Z2855 u120 120),(R Z4044 u120 120)⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),Z3158,(R Z4120 u106 106)⟩⟩,⟨⟨(R u71 Z308 71),Z1385,(R u57 Z2503 57),Z3906⟩,⟨(R u70 Z673 70),Z1516,Z2755,Z3984⟩,⟨Z931,Z1638,(R u57 Z2920 57),Z4062⟩,⟨(R u71 Z1144 71),(R u107 (R u105 Z2198 105) 107),(R (R Z3233 u64 64) u191 191),Z4153⟩⟩,⟨⟨(R u1 Z370 1),Z1407,Z2594,Z3929⟩,⟨(R u71 Z732 71),Z1537,Z2786,(R Z4008 u120 120)⟩,⟨(R Z977 u148 148),(R Z1768 u43 43),(R u57 Z3000 57),(R Z4081 u109 109)⟩,⟨Z1186,Z2239,Z3297,Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1318 u89 89) u122 122),(R u48 Z2341 48),Z3385⟩,⟨(R Z521 u73 73),(R (R Z1477 u89 89) u125 125),Z2655,Z3952⟩,⟨Z845,Z1572,Z2818,Z4030⟩,⟨Z1041,(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123),(R Z4106 u100 100)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1373 u123 123),(R (R Z2432 u109 109) u112 112),Z3816⟩,⟨Z580,Z1496,Z2688,(R Z3972 u120 120)⟩,⟨Z894,(R (R Z1613 u64 64) u160 160),Z2869,Z4048⟩,⟨(R u70 Z1097 70),(R u48 Z2016 48),(R (R Z3182 u64 64) u190 190),(R Z4134 u109 109)⟩⟩,⟨⟨(R u71 Z312 71),Z1389,(R Z2562 u178 178),Z3912⟩,⟨(R u70 Z679 70),Z1520,Z2760,Z3990⟩,⟨Z939,Z1695,(R u57 Z2927 57),(R Z4066 u106 106)⟩,⟨(R u71 Z1152 71),(R u107 Z2205 107),(R Z3237 u191 191),Z4157⟩⟩,⟨⟨Z425,Z1411,(R Z2618 u179 179),Z3933⟩,⟨(R u48 Z749 48),Z1541,Z2797,Z4012⟩,⟨Z987,Z1803,(R u57 Z3012 57),(R Z4086 u120 120)⟩,⟨(R Z1213 u120 120),Z2243,(R (R Z3316 u112 112) u120 120),(R Z1213 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z1231 57),(R (R Z2299 u41 41) u173 173),Z3321⟩,⟨Z459,Z1416,(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z771,Z1553,(R Z2805 u120 120),Z4017⟩,⟨Z1001,(R Z1825 u164 164),(R (R Z3075 u64 64) u188 188),(R Z4091 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1340,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3425⟩,⟨(R Z552 u140 140),Z1482,Z2660,(R Z3957 u106 106)⟩,⟨Z858,Z1579,Z2843,Z4035⟩,⟨(R Z1053 u69 69),Z1952,(R u57 Z3112 57),(R Z4111 u100 100)⟩⟩,⟨⟨(R u70 Z278 70),Z1378,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3868⟩,⟨(R u6 Z635 6),Z1508,Z2730,Z3977⟩,⟨Z907,Z1623,(R (R Z2884 u64 64) u184 184),(R Z4054 u109 109)⟩,⟨Z1105,(R u48 Z2028 48),(R (R Z3206 u122 122) u125 125),(R Z4139 u109 109)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1394,Z2580,(R Z3917 u106 106)⟩,⟨(R u71 Z720 71),Z1528,Z2766,(R Z3997 u109 109)⟩,⟨Z950,Z1707,(R u57 Z2950 57),(R Z4073 u120 120)⟩,⟨Z1168,(R (R u107 Z2221 107) u123 123),(R (R Z3258 u123 123) u125 125),(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1286,(R u48 Z2331 48),Z3372⟩,⟨Z477,Z1420,Z2648,Z3944⟩,⟨Z792,Z1564,Z2809,(R Z4021 u106 106)⟩,⟨Z1008,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3095,Z4097⟩⟩,⟨⟨Z162,(R Z1346 u155 155),(R u48 Z2384 48),Z3472⟩,⟨Z563,Z1486,Z2664,Z3965⟩,⟨Z873,Z1586,Z2847,Z4041⟩,⟨(R u6 Z1077 6),(R u7 Z1976 7),(R u57 Z3122 57),(R Z4117 u106 106)⟩⟩,⟨⟨(R u71 Z301 71),Z1382,(R u57 Z2496 57),Z3901⟩,⟨(R u70 Z667 70),Z1512,(R (R Z2752 u113 113) u125 125),Z3981⟩,⟨Z926,Z1635,(R u57 Z2916 57),(R Z4059 u120 120)⟩,⟨(R u7 Z1130 7),(R (R Z2140 u41 41) u170 170),Z3211,Z4150⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1404,(R (R Z2591 u113 113) u122 122),Z3925⟩,⟨(R u71 Z727 71),Z1534,Z2778,Z4005⟩,⟨(R Z974 u148 148),Z1746,(R u57 Z2954 57),Z4077⟩,⟨Z1176,(R u48 Z2236 48),(R (R Z3263 u123 123) u125 125),Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1293 u154 154),Z2335,Z3378⟩,⟨(R u107 Z507 107),Z1428,Z2652,Z3948⟩,⟨(R u65 Z824 65),Z1569,Z2814,Z4027⟩,⟨Z1035,(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),Z4101⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1370 u89 89) u123 123),(R u48 Z2392 48),Z3611⟩,⟨Z577,Z1492,Z2675,Z3969⟩,⟨Z886,(R (R Z1610 u64 64) u160 160),(R Z2856 u120 120),Z4045⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R (R Z3179 u64 64) u190 190),(R Z4121 u106 106)⟩⟩,⟨⟨(R u71 Z309 71),Z1386,(R u57 Z2505 57),Z3907⟩,⟨(R u70 Z674 70),Z1517,Z2756,Z3986⟩,⟨Z933,Z1639,(R u57 Z2922 57),Z4063⟩,⟨(R u71 Z1146 71),(R u107 (R u105 Z2200 105) 107),(R (R Z3234 u64 64) u191 191),(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z373 1),Z1408,Z2606,Z3930⟩,⟨Z735,Z1538,Z2787,Z4009⟩,⟨Z979,(R u107 Z1789 107),(R u57 Z3001 57),Z4083⟩,⟨Z1194,(R u48 Z2240 48),Z3303,Z1194⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1319 u89 89) u122 122),(R u48 Z2342 48),Z3386⟩,⟨Z527,(R Z1478 u125 125),Z2656,Z3953⟩,⟨Z847,Z1573,Z2819,Z4031⟩,⟨Z1043,(R u70 Z1941 70),(R Z3104 u122 122),(R Z4107 u100 100)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1374 u89 89) u123 123),(R u48 Z2439 48),Z3823⟩,⟨(R Z601 u5 5),Z1497,(R (R Z2696 u100 100) u120 120),Z3973⟩,⟨Z896,Z1614,(R (R Z2880 u64 64) u184 184),Z4049⟩,⟨(R u70 Z1099 70),(R u48 Z2019 48),(R Z3183 u190 190),(R Z4135 u109 109)⟩⟩,⟨⟨(R u71 Z313 71),Z1390,(R Z2563 u178 178),Z3913⟩,⟨(R u7 Z701 7),Z1522,Z2761,(R Z3991 u100 100)⟩,⟨Z942,Z1698,(R (R u57 (R Z2929 u41 41) 57) u185 185),(R Z4068 u109 109)⟩,⟨(R u71 Z1153 71),(R u107 (R u105 Z2207 105) 107),Z3245,(R Z4158 u120 120)⟩⟩,⟨⟨Z431,Z1412,(R Z2619 u179 179),Z3934⟩,⟨(R u48 Z752 48),Z1547,(R Z2800 u120 120),Z4013⟩,⟨Z990,(R Z1820 u164 164),(R u57 Z3014 57),Z4087⟩,⟨(R u57 Z1220 57),(R u107 Z2259 107),Z3317,(R u57 Z1220 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1269,(R (R Z2301 u41 41) u173 173),Z3328⟩,⟨(R (R Z469 u73 73) u106 106),Z1417,(R Z2645 u123 123),Z3940⟩,⟨Z777,Z1560,Z2806,Z4018⟩,⟨Z1002,Z1860,(R Z3076 u188 188),(R Z4093 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1343 u155 155),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3443⟩,⟨(R Z553 u140 140),Z1483,Z2661,(R Z3958 u106 106)⟩,⟨Z860,Z1581,Z2844,(R Z4036 u100 100)⟩,⟨(R Z1054 u69 69),Z1958,(R u57 Z3116 57),(R Z4112 u100 100)⟩⟩,⟨⟨(R u70 Z279 70),Z1379,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3897⟩,⟨(R u6 Z647 6),Z1509,(R (R Z2747 u113 113) u125 125),Z3978⟩,⟨Z911,Z1626,(R (R Z2885 u64 64) u184 184),Z4056⟩,⟨Z1110,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R Z3207 u122 122) u125 125),Z4147⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1395,Z2583,(R Z3918 u106 106)⟩,⟨(R u71 Z721 71),Z1531,Z2767,(R Z3998 u109 109)⟩,⟨Z951,Z1710,(R u57 Z2951 57),Z4074⟩,⟨Z1170,Z2223,(R (R Z3259 u123 123) u125 125),(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1290 u154 154),(R u48 Z2332 48),Z3373⟩,⟨Z480,Z1421,Z2649,Z3945⟩,⟨(R u1 Z795 1),Z1565,Z2810,(R Z4023 u109 109)⟩,⟨Z1011,(R (R (R Z1904 u69 69) u97 97) u109 109),Z3096,(R Z4098 u120 120)⟩⟩,⟨⟨Z163,(R Z1347 u155 155),(R u48 Z2385 48),Z3491⟩,⟨Z568,Z1488,Z2665,Z3966⟩,⟨Z875,Z1587,Z2849,Z4042⟩,⟨(R Z1079 u150 150),(R u71 Z1997 71),(R u57 Z3123 57),(R Z4118 u106 106)⟩⟩,⟨⟨(R u71 Z302 71),Z1383,(R u57 Z2497 57),Z3902⟩,⟨(R u70 Z668 70),Z1513,Z2753,Z3982⟩,⟨Z928,Z1636,(R u57 Z2918 57),Z4060⟩,⟨(R u71 Z1139 71),(R (R Z2141 u41 41) u170 170),Z3228,Z4151⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1405,(R (R Z2592 u113 113) u122 122),Z3926⟩,⟨(R u71 Z729 71),Z1535,Z2784,Z4006⟩,⟨(R Z975 u148 148),Z1749,(R u57 Z2955 57),(R Z4078 u100 100)⟩,⟨Z1178,Z2237,Z3291,Z4167⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1295 u154 154),Z2336,Z3382⟩,⟨(R u107 Z510 107),(R Z1452 u157 157),Z2653,Z3949⟩,⟨(R u65 Z830 65),Z1570,Z2815,(R Z4028 u120 120)⟩,⟨Z1037,(R Z1926 u166 166),(R (R Z3100 u122 122) u123 123),(R (R Z4102 u100 100) u106 106)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1371 u89 89) u123 123),(R u107 Z2425 107),Z3651⟩,⟨Z578,Z1493,Z2677,Z3970⟩,⟨Z889,(R (R Z1611 u64 64) u160 160),(R Z2857 u120 120),Z4046⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),(R (R Z3180 u64 64) u190 190),(R Z4122 u106 106)⟩⟩,⟨⟨(R u71 Z310 71),Z1387,(R u57 Z2506 57),Z3908⟩,⟨(R u70 Z676 70),Z1518,Z2757,Z3988⟩,⟨Z935,(R u1 Z1644 1),(R u57 Z2923 57),Z4064⟩,⟨(R u71 Z1148 71),(R u107 Z2201 107),(R (R Z3235 u64 64) u191 191),Z4155⟩⟩,⟨⟨Z421,Z1409,(R Z2615 u179 179),(R Z3931 u120 120)⟩,⟨Z739,Z1539,Z2788,Z4010⟩,⟨Z981,(R (R Z1795 u97 97) u100 100),(R u57 Z3003 57),Z4084⟩,⟨Z1200,(R u48 Z2241 48),(R (R Z3314 u112 112) u120 120),Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1320 u89 89) u122 122),(R u48 Z2343 48),Z3388⟩,⟨Z534,(R (R Z1479 u89 89) u125 125),Z2657,Z3954⟩,⟨Z849,Z1575,Z2821,Z4032⟩,⟨Z1045,(R u70 Z1949 70),(R u57 Z3106 57),(R Z4108 u100 100)⟩⟩,⟨⟨(R u70 Z275 70),Z1375,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3824⟩,⟨Z609,Z1499,(R (R Z2698 u100 100) u120 120),Z3974⟩,⟨Z898,Z1615,(R (R Z2881 u64 64) u184 184),Z4050⟩,⟨(R u70 Z1100 70),(R u48 Z2022 48),(R (R Z3184 u64 64) u190 190),(R (R Z4136 u109 109) u120 120)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1391,(R Z2564 u178 178),Z3914⟩,⟨(R u7 Z706 7),Z1523,Z2762,(R Z3992 u100 100)⟩,⟨Z945,Z1701,(R u57 Z2947 57),Z4070⟩,⟨(R u71 Z1155 71),(R u107 (R u105 Z2209 105) 107),Z3246,Z4159⟩⟩,⟨⟨Z434,Z1413,Z2630,Z3935⟩,⟨(R u48 Z755 48),Z1549,(R Z2801 u120 120),Z4014⟩,⟨Z992,(R Z1821 u164 164),Z3052,Z4088⟩,⟨(R u57 Z1223 57),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3318,(R u57 Z1223 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477029 ok2477029)
