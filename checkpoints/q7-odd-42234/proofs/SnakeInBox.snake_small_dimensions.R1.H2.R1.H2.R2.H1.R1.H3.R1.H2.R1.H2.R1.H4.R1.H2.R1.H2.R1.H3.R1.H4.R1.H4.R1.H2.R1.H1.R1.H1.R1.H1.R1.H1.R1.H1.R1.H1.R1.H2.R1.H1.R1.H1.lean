import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17249067249) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 121510733455517)) (node (node (lf 810733705035423890) (lf 3244331) (lf 810733705035423890) (lf 810733705035423890)) (lf 7449485359) (lf 5839052867) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3342685) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 6375989323) (lf 16980517101)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 1761367) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 1867876) (lf 97318121808009) (lf 97318121808009)) (lf 17248526513) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3522871) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 5436399685) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (lf 101717107957927) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 1376296) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 999917878962176198) (lf 25233924152))) (node (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 138554572243056) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 1859683)) (node (node (lf 10330428900450345598996) (lf 3342661) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1466419) (lf 14698520779) (lf 136904835899561)) (node (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 6107586627) (lf 140203907735759)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 51133398212635) (lf 1711436585126035516))) (node (node (node (lf 29139004497941) (lf 3211553) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 5704884293) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282388627) (lf 14027432139) (lf 130857723248842)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 51132995510293) (lf 1657386792527724592)) (node (node (lf 10847144912193109418018) (lf 119859250413626) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705567) (lf 999920078253801626) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 17249018097) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833759) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3309873) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 6912925767) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 7449862223) (lf 15906676941)) (node (node (lf 12013838499) (lf 125354526933016) (lf 12013838499) (lf 12013838499)) (lf 103916399648939) (lf 1540282755446358086) (lf 811091))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 2064508) (lf 128105521225897) (lf 128105521225897)) (lf 855787295642878112) (lf 122610245099727)) (node (node (lf 100615985488019) (lf 3309881) (lf 100615985488019) (lf 100615985488019)) (lf 1369121227842879528) (lf 180325276237892) (lf 1071984270166999206)) (node (node (lf 12684861595) (lf 3244397) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 1513271052884099148) (lf 69826572574767)) (node (node (lf 10773132750418941878306) (lf 136350717116456) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860077) (lf 999917328870719638) (lf 141303956054201))) (node (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 11745452195) (lf 139654889193596) (lf 11745452195) (lf 11745452195)) (lf 15235326147) (lf 6913024067)) (node (node (lf 88520954929301) (lf 3424585) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 14698504387) (lf 1117020816129425576)) (node (node (lf 6375596059) (lf 3506547) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 14295916739) (lf 16040911023)) (node (node (lf 1026919682631049378) (lf 116560447045686) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12685058205) (lf 12765561280206010400794) (lf 141304224522429))) (node (node (node (lf 10182981046451145187346) (lf 3195173) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12684992683) (lf 11953940565911115702338) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 14027432133) (lf 130857051963562)) (node (node (lf 10805829789) (lf 3539325) (lf 10805829789) (lf 10805829789)) (lf 101716973658265) (lf 1531274456545656852) (lf 141303419363561)) (node (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (lf 11732696719070832476190) (lf 51133398294605) (lf 141304358756543)))) (node (node (node (node (lf 2751668233) (lf 3195139) (lf 2751668233) (lf 2751668233)) (node (lf 10920724719606218145800) (lf 139652339056726) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248542909) (lf 1135028616763637916)) (node (node (lf 47832447000599) (lf 3473717) (lf 47832447000599) (lf 47832447000599)) (lf 12819243183) (lf 118211393151171) (lf 56631493189671)) (node (node (lf 1286173) (lf 3342691) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 14966989007) (lf 132507057823949)) (node (node (lf 15235080355) (lf 138548666662936) (lf 15235080355) (lf 15235080355)) (lf 105015911276699) (lf 119311441748167) (lf 1859795))) (node (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1153025970560958624) (lf 140202699612319)) (node (node (lf 819742003801809042) (lf 3522875) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702697) (lf 180325276221448) (lf 132506789404901)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 1728595) (lf 13503584176538181550126)) (node (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 136903762026649) (lf 140754200232120))) (node (node (node (lf 14161207443) (lf 3227927) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 8338874188302428700867) (lf 1876195)) (node (node (lf 119309428007063) (lf 3244363) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 6241755211) (lf 16040960203)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 14430134419) (lf 140203773452463)) (node (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 122610379350171) (lf 140754468700348))) (node (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (lf 15906250925) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 10404368998033204142098) (lf 3490135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782372) (lf 15906480325) (lf 62129722662957)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 16711622825) (lf 121510599237781) (lf 132507057856721)) (node (node (lf 127005875298467) (lf 117661971955796) (lf 127005875298467) (lf 127005875298467)) (lf 17114325179) (lf 68725718605853) (lf 140754602934462)))) (node (node (node (node (lf 368669) (lf 3293443) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 131956025983066) (lf 128104447402149) (lf 128104447402149)) (lf 12685090993) (lf 69825364451415)) (node (node (lf 10256777031044749778962) (lf 3408183) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040452267) (lf 117661570228418) (lf 1612349146650951718)) (node (node (lf 6241361947) (lf 3457381) (lf 6241361947) (lf 6241361947)) (lf 11437260579666835947542) (lf 16040714443) (lf 139104127590605)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 855787295844221082) (lf 119311441649815) (lf 2039929))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 32438747504683) (lf 136354877866086) (lf 32438747504683) (lf 32438747504683)) (lf 5033730115) (lf 1004422578034032798)) (node (node (lf 963870386419851410) (lf 3277119) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030833321) (lf 113813212455107) (lf 132506789404841)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813337) (lf 5704933395) (lf 16175194287)) (node (node (lf 125906229436579) (lf 1474612) (lf 125906229436579) (lf 125906229436579)) (lf 12685107357) (lf 136354006204568) (lf 68726792364093))) (node (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (lf 3288703013) (lf 6778560579) (lf 15504007363)) (node (node (lf 119307817394313) (lf 3293521) (lf 119307817394313) (lf 119307817394313)) (lf 12148170915) (lf 7315529805) (lf 16040878283)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (lf 12416639129) (lf 1744981) (lf 62129856716849)) (node (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 122610245001371) (lf 69826438225983))) (node (node (node (lf 99516339658901) (lf 3457321) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486564) (lf 1026937276964839618) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3440987) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 5436465223) (lf 68726792429613)) (node (node (lf 6644080675) (lf 92369177608216) (lf 6644080675) (lf 6644080675)) (lf 34638710399003) (lf 990910679573217428) (lf 141303419314385)) (node (node (lf 1035927981128999074) (lf 126458065109076) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 17114325167) (lf 12839492372788972978204) (lf 141304359002353))))) (node (node (node (node (node (lf 548883) (lf 141304224751857) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 119861129461846) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 954848893111279762) (lf 3309867) (lf 954848893111279762) (lf 954848893111279762)) (lf 4228243499) (lf 6912794691) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 7449731147) (lf 16175177933)) (node (node (lf 87650737709102135901454371) (lf 117657945423896) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559987) (lf 52232641470535) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 1884262) (lf 128104984289445) (lf 128104984289445)) (lf 17248526497) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 3211577) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 4765294601) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 62127843434573) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 999917878962176150) (lf 25233924152))) (node (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 11611234467) (lf 139654083887216) (lf 11611234467) (lf 11611234467)) (lf 13356277955) (lf 6913040483)) (node (node (lf 10330428896601853558792) (lf 3227975) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691421747) (lf 120410416439491) (lf 136905372803241)) (node (node (lf 6375612447) (lf 3391859) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 6107586579) (lf 140203907735727)) (node (node (lf 810742502202319010) (lf 138550545711156) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021037) (lf 12765570287955625001034) (lf 1711436585126035516))) (node (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (lf 7315365933) (lf 6778626117) (lf 59930162520133)) (node (node (lf 7969822190145161576584) (lf 3473749) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 13758980293) (lf 130857723248810)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 12416622761) (lf 1531274456545771588) (lf 132507192107241)) (node (node (lf 100616656707747) (lf 1523770) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 990912328639266970) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 1157564759124410608) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 131955757547606) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9371806279240076607646) (lf 1135028616763703500)) (node (node (lf 47830433718291) (lf 3375413) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 56630687883331) (lf 1062975421309026468)) (node (node (lf 981886983952629915) (lf 3342687) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 100949364644900102929465414) (lf 15906676909)) (node (node (lf 15235063971) (lf 126454038577176) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 1540282755446358038) (lf 811059))) (node (node (node (lf 647215) (lf 3178761) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 2080894) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970829459632) (lf 140202699612375)) (node (node (lf 118208171532435) (lf 3359035) (lf 118208171532435) (lf 118208171532435)) (lf 1369155862660497452) (lf 1477224662940811272) (lf 8781695141208057757862)) (node (node (lf 14832345243) (lf 3309933) (lf 14832345243) (lf 14832345243)) (lf 855785096552530086) (lf 132505178595533) (lf 69826438291535)) (node (node (lf 10773348923201055662114) (lf 138549740404776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860061) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 14161191059) (lf 3227925) (lf 14161191059) (lf 14161191059)) (lf 12550791339) (lf 13624729795) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3457353) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 981897982156300482) (lf 1117024664621465768)) (node (node (lf 4228112407) (lf 3539315) (lf 4228112407) (lf 4228112407)) (lf 11511025036863824265240) (lf 14295916691) (lf 17114718415)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 16980091061) (lf 12765570287405265141786) (lf 139104127525053))) (node (node (node (lf 10182981059645553156114) (lf 3227941) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 15906218155) (lf 117111747289283) (lf 1603340847750594628)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 14832771277) (lf 1941613)) (node (node (lf 10805829785) (lf 3359103) (lf 10805829785) (lf 10805829785)) (lf 136901614280873) (lf 119311307530437) (lf 132507192074449)) (node (node (lf 127005875314855) (lf 136351925076026) (lf 127005875314855) (lf 127005875314855)) (lf 12819325111) (lf 68725718605909) (lf 140203773386943)))) (node (node (node (node (lf 145138219417609) (lf 3219847) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218129416) (lf 1785946) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248542905) (lf 1135028616360984732)) (node (node (lf 47832446984211) (lf 3506485) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 127007486173379) (lf 1612349146651181126)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 16040730831) (lf 132507057823917)) (node (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (lf 105015911211163) (lf 119311441748119) (lf 1859763))) (node (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1153024871049330848) (lf 140202699579599)) (node (node (lf 963857191877664914) (lf 3178813) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030849705) (lf 1663051) (lf 136904835916005)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 855784546461073558) (lf 5839167571) (lf 16175194343)) (node (node (lf 125905424130211) (lf 116560312827956) (lf 125905424130211) (lf 125905424130211)) (lf 11658900734477227884572) (lf 136354006221012) (lf 136904768684216))) (node (node (node (lf 12013756563) (lf 3277079) (lf 12013756563) (lf 12013756563)) (lf 3020251173) (lf 1613893) (lf 15369789635)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 7315497035) (lf 16040960171)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 14698569923) (lf 9372026984762097385646)) (node (node (lf 56628003282983) (lf 126456051843126) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 121510733439179) (lf 139104060407996))) (node (node (node (lf 99516339626131) (lf 3309863) (lf 99516339626131) (lf 99516339626131)) (lf 12684992677) (lf 116561924366530) (lf 1603340847750348836)) (node (node (lf 87421711769747) (lf 3539287) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608782356) (lf 15906611405) (lf 68727060930637)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 16711622809) (lf 119311307415701) (lf 132507057856689)) (node (node (lf 127005875364007) (lf 119860995244116) (lf 127005875364007) (lf 127005875364007)) (lf 12819292335) (lf 68725718556749) (lf 1153061708313116862)))) (node (node (node (node (lf 630829) (lf 3326211) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 136354072559706) (lf 97318121824393) (lf 97318121824393)) (lf 12685090977) (lf 52232909938719)) (node (node (lf 10256777044239291965458) (lf 3424567) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226791) (lf 126457663250626) (lf 128108608643271)) (node (node (lf 4093911069) (lf 3539301) (lf 4093911069) (lf 4093911069)) (lf 11437233557518980268054) (lf 14966972615) (lf 139104127590573)) (node (node (lf 29139809902627) (lf 116559507521576) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 122609976631447) (lf 3080313))) (node (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 138553901154406) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5570601027) (lf 1144036915530088606)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 16174686381) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 6107619411) (lf 140203907735783)) (node (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 16980091067) (lf 1794139) (lf 208915598770268))) (node (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (lf 4094042157) (lf 46734412128323) (lf 15504007331)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 6241755205) (lf 16040878251)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 16711622839) (lf 51132995625029) (lf 1657386792662171728)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 120410684874907) (lf 210015244632158))) (node (node (node (lf 117108525703317) (lf 3522857) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 125358554316997) (lf 130307497681093)) (node (node (lf 120407060603027) (lf 3490139) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740197) (lf 6376005711) (lf 13429734148748914294828)) (node (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051498) (lf 972894631594852500) (lf 141303419314353)) (node (node (lf 1035927981531660455) (lf 131955623329876) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 17114325151) (lf 12839492372788570325020) (lf 17249067261))))) (node (node (node (node (node (lf 141841429446674) (lf 17249050873) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663433) (lf 1753174) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 954862087519248530) (lf 3178801) (lf 954862087519248530) (lf 954862087519248530)) (lf 7449468971) (lf 5839118407) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 6375989319) (lf 16175177901)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 52232641470487) (lf 9445818464106941382832))) (node (node (node (lf 13691617436) (lf 3514795) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160357) (lf 1966192) (lf 128105521160357) (lf 128105521160357)) (lf 17248493729) (lf 12913148743045081579550)) (node (node (lf 118208171548823) (lf 3227961) (lf 118208171548823) (lf 118208171548823)) (lf 62125695688745) (lf 5436399625) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3539303) (lf 10805813403) (lf 10805813403)) (lf 101717107859607) (lf 7583965263) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 972895731106496662) (lf 141303956185305))) (node (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 12550774955) (lf 138555109113976) (lf 12550774955) (lf 12550774955)) (lf 13624713411) (lf 6778806339)) (node (node (lf 10330428900450345598984) (lf 3375433) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959857203) (lf 13893198019) (lf 1117024664621465828)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 14430150867) (lf 17114718439)) (node (node (lf 1026915284316102818) (lf 139650057355316) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100906021021) (lf 12765570287955625000986) (lf 141304224653533))) (node (node (node (lf 46732801155093) (lf 3359011) (lf 46732801155093) (lf 46732801155093)) (lf 11879686315) (lf 6778691653) (lf 59930162520101)) (node (node (lf 7969822190145161560200) (lf 3490133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 14832738507) (lf 130857723052202)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622745) (lf 1531274456545771540) (lf 141303419363565)) (node (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 999919527894007962) (lf 141304358887647)))) (node (node (node (node (lf 13020446866) (lf 3162371) (lf 13020446866) (lf 13020446866)) (node (lf 10920688686960707141640) (lf 136353804124246) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12819341497) (lf 995415378645057692)) (node (node (lf 30238650343447) (lf 3391797) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 14027448523) (lf 16980484301)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 1540278906820018198) (lf 679987))) (node (node (node (lf 148439304618014) (lf 3211529) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153025970829459616) (lf 122610245099679)) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (lf 1369155862660481064) (lf 180324605132808) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 855785096552530070) (lf 14027440332) (lf 69826438291503)) (node (node (lf 10773348927599370608674) (lf 139649252048936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68723570810925) (lf 119311441764505) (lf 140754200363224))) (node (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (lf 12550758563) (lf 14161600707) (lf 13060754226330580041762)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 1679437) (lf 1117024664621449384)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 11511308765289750265880) (lf 14698602707) (lf 17114718383)) (node (node (lf 30239321546787) (lf 119858981978166) (lf 30239321546787) (lf 30239321546787)) (lf 16980091053) (lf 122610379350227) (lf 140754468831452))) (node (node (node (lf 86321931657363) (lf 3309861) (lf 86321931657363) (lf 86321931657363)) (lf 11879686309) (lf 125907840311491) (lf 1603340847750594596)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 15906513101) (lf 68727060930661)) (node (node (lf 10805813401) (lf 3383707) (lf 10805813401) (lf 10805813401)) (lf 136901614280857) (lf 121510330785941) (lf 132507192074417)) (node (node (lf 100617059360931) (lf 138550948364346) (lf 100617059360931) (lf 100617059360931)) (lf 12819325103) (lf 51133398294557) (lf 140754603065566)))) (node (node (node (node (lf 1245321) (lf 3227907) (lf 1245321) (lf 1245321)) (node (lf 97318121824421) (lf 125358956118106) (lf 97318121824421) (lf 97318121824421)) (lf 17248542897) (lf 1826911)) (node (node (lf 47832447049751) (lf 3522869) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 127008023044291) (lf 1612349146651181094)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 13893198023) (lf 139104396091597)) (node (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (lf 102816351084699) (lf 122610110881991) (lf 1728691))) (node (node (node (lf 13825851550) (lf 3260685) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034107016) (lf 139653278580836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 140202699579551)) (node (node (lf 963870386017198226) (lf 3195197) (lf 963870386017198226) (lf 963870386017198226)) (lf 16174686383) (lf 50033081278531) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 6107603027) (lf 17114734831)) (node (node (lf 99517413499043) (lf 117659824472116) (lf 99517413499043) (lf 99517413499043)) (lf 12685107381) (lf 119311374647448) (lf 1153058409375531192))) (node (node (node (lf 7748434236364146507923) (lf 3408153) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094009387) (lf 5167947843) (lf 15369789603)) (node (node (lf 119307817394325) (lf 3457359) (lf 119307817394325) (lf 119307817394325)) (lf 12282405043) (lf 5436448837) (lf 15906660523)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 14698569875) (lf 1974385)) (node (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (lf 9298010295745849426076) (lf 121510733373595) (lf 1153060608667254972))) (node (node (node (lf 117108525670547) (lf 3408169) (lf 117108525670547) (lf 117108525670547)) (lf 15906218149) (lf 125358017388738) (lf 130307766132963)) (node (node (lf 102815008792731) (lf 3359067) (lf 102815008792731) (lf 102815008792731)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 121510330671253) (lf 141303419347121)) (node (node (lf 819750800968704162) (lf 1736788) (lf 819750800968704162) (lf 819750800968704162)) (lf 12819292319) (lf 68725718556701) (lf 140203706269886)))) (node (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289447) (lf 138553095848026) (lf 128104984289447) (lf 128104984289447)) (lf 17248526521) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3473719) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 126458200121538) (lf 128108608643239)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (lf 11437260579666835849238) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 55528088969251) (lf 117659019165736) (lf 55528088969251) (lf 55528088969251)) (lf 846779546229620890) (lf 118211661586583) (lf 25233924152))) (node (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 1342104577880981547) (lf 139653412798566) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (lf 16174686377) (lf 13893214411) (lf 136905372803301)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 5839151171) (lf 132507192058063)) (node (node (lf 125905692598437) (lf 126455917625396) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 52233044189211) (lf 208915598770236))) (node (node (node (lf 29139004465171) (lf 3244315) (lf 29139004465171) (lf 29139004465171)) (lf 7315267629) (lf 55530505150531) (lf 1859779)) (node (node (lf 7969714099905612644488) (lf 3375445) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550856883) (lf 7315497029) (lf 16040681643)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 51132995624981) (lf 1657386792662171696)) (node (node (lf 10846928735012546469922) (lf 116560715481146) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823216705591) (lf 999920078253867210) (lf 210015244632126))) (node (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 1630279) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 7449747535) (lf 13429788193594314162220)) (node (node (lf 3422871587) (lf 100065759117336) (lf 3422871587) (lf 3422871587)) (lf 11584834534455804051482) (lf 990909030104334484) (lf 9445818464107210014928)) (node (node (lf 1035927981531652258) (lf 136353669906516) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309487) (lf 121510733455565) (lf 141304358969585))))) (node (node (node (node (node (lf 1335443) (lf 17249050865) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 125358687682646) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 6912860231) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 7449731143) (lf 16980484325)) (node (node (lf 11476967587) (lf 1245208) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 47834326425623) (lf 9445818463007429755056))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 2031736) (lf 128104447385737) (lf 128104447385737)) (lf 17248428193) (lf 12913288357382577569822)) (node (node (lf 118209782161559) (lf 3277113) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 5436383241) (lf 1071984270166999238)) (node (node (lf 10537361557) (lf 3178861) (lf 10537361557) (lf 10537361557)) (lf 100617327796375) (lf 7583965261) (lf 69826572574799)) (node (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 999917878962077846) (lf 141303956185273))) (node (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 139654620758136) (lf 102816082649251) (lf 102816082649251)) (lf 14161584323) (lf 6778806307)) (node (node (lf 10330428900450345582600) (lf 3408201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3557187619) (lf 14698537163) (lf 1080992019110461608)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 14698586323) (lf 16040911055)) (node (node (lf 1026919682362613922) (lf 102266795671606) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12685058221) (lf 12765570287955624935450) (lf 141304224653501))) (node (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (lf 11611234469) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 1269787) (lf 3539285) (lf 1269787) (lf 1269787)) (lf 6863008549520194945170) (lf 15906480331) (lf 129757540335786)) (node (node (lf 158331889238044) (lf 3473789) (lf 158331889238044) (lf 158331889238044)) (lf 16711622837) (lf 1531270608053633044) (lf 132507192107185)) (node (node (lf 100617059377319) (lf 126456320278586) (lf 100617059377319) (lf 100617059377319)) (lf 11732412989545260630046) (lf 1810525) (lf 141304358887615)))) (node (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 138552827412566) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819341489) (lf 1135028616763703452)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 12027736550504854511682) (lf 1892455)) (node (node (lf 981886983952621714) (lf 3195235) (lf 981886983952621714) (lf 981886983952621714)) (lf 1499191) (lf 14027448519) (lf 16980484269)) (node (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (lf 105015911276715) (lf 1540282755446259734) (lf 203416228479026))) (node (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153025970829394080) (lf 140202699612367)) (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (lf 11879702701) (lf 180325276237832) (lf 1071983720075411622)) (node (node (lf 12684894365) (lf 3162479) (lf 12684894365) (lf 12684894365)) (lf 828762948696850582) (lf 16107839692) (lf 13503521126143398363182)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 136903762043033) (lf 140754200363192))) (node (node (node (lf 12013723795) (lf 3211543) (lf 12013723795) (lf 12013723795)) (lf 837765199746654370) (lf 15235342531) (lf 15504023779)) (node (node (lf 119307280507017) (lf 3195211) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 5167996997) (lf 16040960227)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 12416639157) (lf 14430134467) (lf 140203773452495)) (node (node (lf 56627600613411) (lf 1490998) (lf 56627600613411) (lf 56627600613411)) (lf 16980091037) (lf 122610379350219) (lf 140754468831420))) (node (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (lf 12685025453) (lf 125908377182403) (lf 1603336999258325028)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 14832738501) (lf 62129722662989)) (node (node (lf 88521290514584) (lf 3408255) (lf 88521290514584) (lf 88521290514584)) (lf 12416524441) (lf 121510599237829) (lf 141303419347177)) (node (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 12819325087) (lf 68725718605901) (lf 140754603065534)))) (node (node (node (node (lf 1376393) (lf 3260675) (lf 1376393) (lf 1376393)) (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 17248542881) (lf 52232909938767)) (node (node (lf 10256632915856673923090) (lf 3359031) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 127008023109831) (lf 1612345298024710182)) (node (node (lf 4093878299) (lf 3424613) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835947558) (lf 14966972619) (lf 139104396091565)) (node (node (lf 8338730055520019054755) (lf 100066832859176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221098) (lf 122610110881943) (lf 15168323762))) (node (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 1144036915530088654)) (node (node (lf 963870386419859607) (lf 3277117) (lf 963870386419859607) (lf 963870386419859607)) (lf 11879686313) (lf 1486230763086635074) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (lf 31339772813353) (lf 5704933443) (lf 16175194319)) (node (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (lf 12685107373) (lf 136354006220952) (lf 2072701))) (node (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (lf 7315234859) (lf 5704818755) (lf 1892579)) (node (node (lf 119307280490633) (lf 3178833) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 6241787981) (lf 15906463915)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (lf 12416639145) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 122610245066955) (lf 2089087))) (node (node (node (lf 117110136283283) (lf 3424553) (lf 117110136283283) (lf 117110136283283)) (lf 15906349229) (lf 125358554259650) (lf 128108474425541)) (node (node (lf 120407194837147) (lf 3391835) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 1695823) (lf 68726792429645)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 990910679573217476) (lf 132507057660081)) (node (node (lf 1035923583082487970) (lf 125358553464916) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 17114325175) (lf 12839352759550854397980) (lf 141304359002361)))) (node (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 139652607492186) (lf 128105521160359) (lf 128105521160359)) (lf 12685025441) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3506487) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 126458200178887) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (lf 11437260579116744491030) (lf 16040845519) (lf 1957999)) (node (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 855786745484361882) (lf 122609976533143) (lf 25233924152))) (node (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 11745468587) (lf 136355548954736) (lf 11745468587) (lf 11745468587)) (lf 5033746499) (lf 1144036915261587614)) (node (node (lf 31337759301653) (lf 3547567) (lf 31337759301653) (lf 31337759301653)) (lf 1080961229026328744) (lf 13758980291) (lf 132506789388457)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 5839151123) (lf 132507192058031)) (node (node (lf 125906229469349) (lf 131953475846196) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 51133398278171) (lf 208915598639164))) (node (node (node (lf 46732801122323) (lf 3277083) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 55531042021443) (lf 1859747)) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282388643) (lf 7315628109) (lf 15235375275)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 46734814781461) (lf 1657386792661942320)) (node (node (lf 10847144907794660253730) (lf 117660227125306) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705583) (lf 999920078253867162) (lf 210015244501054))) (node (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 5302181955) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 5302214727) (lf 16175177957)) (node (node (lf 6644097059) (lf 102264782405656) (lf 6644097059) (lf 6644097059)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 9445818464107210014896)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 139103053766869) (lf 17249067257))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7bc3544c5f86ae0caa62ecac10995316e3f687f107f62b5a61ac49718693166277847298a713bc23c4c4f989e1c6438d8c5298af193c3444c55989e1c5c38a8c53950e0094628c3cf0fa1313e3e687cf079a2a1a626c343189700440634a878c0a2a1a624c3f70fe130561e58306911b30544464b658b5a2d92623c7330d4d2b3639f8acc976304c42798bb0988b0af42154c4395761e6a620c2b7046930fe0f1832e987b1e5419648df8ace237c40f8c3b92a21e6a61ccbc70fbd30de410879a919724fc4654823895a232c41189570f3530d639e86a698671bac3424c3185ae2a42617c1cb0d5d30b60f8832e98572ccc4a84c2984e60092613c3730f6130961b687b09847195c3534c2183960cba60fc3f7065930763dd8c1b964a257a60cc5af0f65305e39a8ac6982b258c43a4c1392da244a608caff0b11303e4aa88ec981b2a642c44c0b92da23a2604caed1225246648c87dd104625ca1f3c02d07ce22e642089311171301e0e58698916b257445a4c058e021f32601c6510f2d30062ff87d297ff1bfc3434bb789f62eda5cdc36317352d561b18b549207256c4814bfd85ae0ed41824bfb86c60af4214484592162076016881d10892fe61d3837c97ef1e4c3714bf58f1a159a5f9c44309352fc616182f497df0d543d94bed87821f4a5f5c105073d2fa6388802490f70f2c3e84827904e21ea5f3c72b0fb521de4aa887697cb2c944894be397b61efa5f0cb3b15d12f7e38a8bb097bb0fdc5ae4bdb94ba223a5ecca5d11c12f5e3908bd58c861a4a5e9c6430d2d2f4632187210d292e5e1f58b96979f07ac3544bcd922a21d25e5c51d0f092f263ee8bc792d62f16414894f0f352f0e3198bc18e9e1fb25dfcbb310a92ef614d8034951b2a344b54bbb8d6e1eb25dcc3550f61209641289590f3d2ede27e87da976b0d9c3d84bb392c6223248ac96312292ec638b8024975f256442bc90d10ad2eb63ce88219042254a42cc95b10b12eae3ef85090fb920f601680f1107a216e4ae885a97470b745d14ba98dda2b9a5d3c4b908a12e9626485e297470eec1cc4ba18e6a1fba5cfc5890a0e1f6a5cec7270fb52e6e15e843097330f041cc4b9785ba0cb25cac74b0fd92e4e4ab89230d292e462388024971f14cc2b34b8d85aa0d541964879904621e25c5c6291713131c2f24b8788d615da5c2c71b00492e0e3ff8b818d760dc43d74b7f8c0e1f325bec7a10f7e2dee4a88b7992c625825bbc5ab0f652dd62d587b096e7223440f8875041d2dc62d587ac96df16ac5b6c6b30f652dae30a87de96d31ffc5b3c3670f5d2d962a285a496c71ffc3d74b6187e229aa5afc6150b452d7616a834f06592c16582820e96b718b42d44b59862e2d5e587889696ab0af42194b5395ee0bc25a8c4c90bc922564138894969f0dc415e823296972d2c46f4b4d905225ac3ee4b4b903e2d264a8879e968f0f340124b45964e1e7a5a1c7a112a2258c44682f49683159c59fc82511c92cf640287b09677159c59cc919127e238a59bc8e5166b243444948c7918e2cce4b188de96630dac3d94b2f95422242596c72116571e8c594c7dd164f253c592c96d12d52c8e576894e96432aec3d04b1f92a6255449d4b1d8c5616a258dc6430cdd2c66465893f12ad2c5e407887d047521c64a68870962b0d6c3d74b138e661aa2588c37b115720a44554b0f9052253c3d04b0d8ff61f32585c35b0f612c165828878961316ac35983670f652c1e35987ac960b208c4ab87a096071c1c3e74b01891a1624284869295ff23b44aa897095fb0d9c57dc8090f5d230e4a688c2902700b4409883c95f314ec30b848d0b11204e409887f04752bde3d08ab99572223257ac2d506aa0cba579c7fb07961f3a578c2c5074e0bc2577c2c3066e075417a869711162bb64b6891c95d713bc0124ae988ca19ba573c6430cd92b9609b861109ca13cc3734ae388e215cc570c30b15bf0f241e38024958313945604add8a8a16ac2d14adb8d121a1c278871300492b66344868709e211ca56bc51d15912b563a88ad38a3a00d2568c24d0dd12b3e0f286bb0d592b3639e803495971ccc3744ac9853e00d2563c7fd0fd92b1627385e29587162c4c38091139d2b0627387cc957f1e541c585de957b19543cb47f98e821fe43f64abb922a2ae64b18950956f02540498a64956b261c559c06513712ac618b8695113a248e49f8922955f015c2b24aad83321a2a555c04f0f2d2aa620286350fe92a9e1cc81630bbd2a9608285de9547255c3358aa19046246254fc09106312a760ea83169537261c04880650b16159454cca8d11d12a5e27986e0952b1fec3e84a938da61f943e74a918cae1e5a547c05f0ac92a3641488dc95171a2c34286c103852a2641488e90b1129d600281a714e92a1e3018024950b0f145374a838dc61ba413b84e700492a06244869294ff20f453ec01d1063204c418480d901a001253dc65d09921b9a53cc06714ef001453ac01d101a256c4174a73929e29c64b6889694df1c3c386802494db131c31785dc94d70b5c1da839894d30f743ee4a6789861142532c1d903b6298e002802d1022257441e4a61907a00b252fc7bb14bb20844b24a5b928225b44a74a59889211143704a578a9e15440064a5583ca1ab2529c0a70b4929460f586ac949f11bc2bd4a4d80fa15ea525c1270049) (q (ReplayFast.packedGroup 6 0x6f411a4e1386e236aa708c6d70bc5223e4aa888e9c1f06f43434e0d842a1aa2705c1250859382638486e109c61a124b0c96112a1381e0ae839897631f3c5d887d09c0b1c0c38280249c0729bc3e74e01848a0e5a41dc83b005937fe25e86e09bfb12246d14dfb89de1a2a234c4af096210dc2344df9875e1efa6fbc28b05120c5a6fac6570d5d37ce03083af05e537c60de824504f137be09082f2906f007448488369bdb186429d85889bd71e243354de98dd61a2a6f3c5b90b45379622984a89bc7055c2184de18586024419c831b196a163a6efcb7911d53776215842d04e213cc6edc131004937662d787b09baf1b043d94dd59a9a0c6a6e9c64313ed20464088004910f18542d4483185520074418888697ef2fdc1cb4dd184fe09f418b4dcf87761f3a476c95511da162a6e6c047024e02126e5c4fd0ec137260c7818d072d25ae4b5875c9b8f02444c04dc595fe32926e1cc1b0f7925864b189610f79370613383969b7f1d143fa4dbd83b2192c34a48b98e461c9401688b907d136ee12683969b730b5c1cb4db7874236d60cc82f09b6706fc5fe4db18c561fd26d7c151024a05ba591cb230f35368e6d186929b5b1b0c3d74dab8d821eba678c3a10f792476678891c9b5313142284da782c200d26d2c53b13e5368e3c4858c9b431d743de8b791271367e0e58087066136761cf839702522a0a5f4c6eb0dc51c4e3898be89b3707ac1954d9985960f741be4d9783e20cca6cac5470bfe1f446358d938bba09dc0948d91958200926c7c4890f36329c2c74d8d87ca188c3ef4cf399e629a26c5c4990a1e14743c04d898c12181c0124d8789f216226c2c41d08220caa6c1c309060a04cc0414d8187ea028c19644ed89da14b2638c64318e135fe3618c989287250c3c74d7d83661a1a558c1d51561231e46384ac9af71cd43fe8d758fda1fbc31986351ae935e616282c3138d35de2a285ab0af135d61fc80349ae713ac3c14d71881218d43f84b2f834a2cbc6094d6f82be16a26b6c1290bc52f365e6820e9077256c41d4b2f965e0bc2604c693181219aa6b5c13317bd32ce3c78cb30b1135a61f887f49acf1cec6a5492f92b624ba5e2c02d012e2104498885291d32f144744d65858a0bc259cc563167219ba6b1cd390b1135863fb87ec9abf1ff43d64d538e8a354a6adc6ed1ab523864aa88e09abb0e543cb4d5b88ca158c52fca5f11c1207e3ad881f1271245e4aa89169a9f353c4b94aef834a2bba6acc7ff0fe1355e3ff87b09aab20245dd4d538ffe1fb26a8c809176933d63768bd719ea1eea464c9551191228645f88a09a9f248c3494d4d810e16a26a5c8010fd9352636f839e9a8f014c0834d458a9a1e5a6a1c2dd0f2d350638f86e29a7f0b045484d3d86de10a269dc4890b121a4c69cc92311dd2c3e587891c9a0f341c2d14d378f5a1ec41b886c69a6b132c3704d138dda344a61bcc3712c934ce39987809a6307943544d2f8022083a696c2d50f2d34ae1eb832a9a530b5c6014d2792aa23b42c4493d927e24f2692c2d70f2d30ae3cd8c2b0ac5348e16d87969a4315142d04b358c9e06fc35a868891cb239459a82f297ab12245ea4d1f8e42122468ecc110fb5346e65a83188aaf001c00585569a331ad43424315862a1a6268bc319156e0c5a41fc83f0059345639a87f29a27254c3cd4d1189121632687c6b10d0934363a287ec9a172d143ed4d098ff63122683c087063134163ca84c914f60e542f24d03849a0e7a680c0870b1d33fe29d8ca499fb1bac3434cfb874e1efa40fc81f12c21eea67cc7210fb533de3ce86ed12a533d6576895e99e71d6c4b5c96b19e325b449b4cef8ea61b82676c2d7073133ae03e80e499d3306c3df4ce78f76306c3ed4ce592a61e725d6cbad12c9338e3908ce1978e1f6a66fc35b0f6533761b080e299b70b741cb4cd987ae1fba64fc47d193d335e02b8cce99ab1c7c3f74cd380ee0c2a668c0a716c9333e229857a9827069457348979826225a666c6db073d30962d78c24840308043ae4ccb8dd619aa664c06505e9331e3218cc583aa1a52661c31712e2226e4aa889a998325c4490c955124132fe0d282f1165e2ba265ec06518eb31d43d04cbb8cae1b8265cc7010f9d32de06d85b4996b23c4486889e996723ac4b18942953314cc24484650b122a642b14cb185aa32be3278796995b0e843df4c0d981a325a655c7450fdd32a61a487a0994f302c4a74ca58122162a651c58b104b20944784c9d993a0bca650c5330ac5327e38f8692993b302c4454c9b8aaa041a64cc36b0f5d325e2998564992b310c3364c93957619b252dc78f14b61e82648c1f10d5d297652e8916991f118c3354c8d8a7a2032645c6eb0fa532260ea8696990f14dc29c8a76902325744084a7f94fe00b2642c0910b19320e03082f2971f01945c7482f905e0072640c3470f3d254e52f895298ff14cc63ec0650ac931ee232866a901f2cec335480d901e203263cc4890b1131de3cd806518eb256459f856498e701941794c7188ca19ac59c8562971715345c54c6f805a1cbc4218909126523364ad88cc98db11142718478864b0614192830898d7151c2ef4b7f900e31ac5a3871516fd31ae3e887cf0c122f7a414c7bf12be20a44b58a6898d3013c0584c6786ae31960f58232968f0f3c5a34c6389da13a43424c618e7e) (ReplayFast.packedGroup 6 0x3b6a76ece55162a273a76dc6510e0e1f343e7868509de3b6609b860c9daf07d476ac00b030a2b62768c6b30d7a3b444f98a19142e3b4e2998d1e95ff2bfc3ed4ed18d661af429d8a251a3e288a767c3730f693b3619b8a9c9d970f7418c4ec992de1f6a763c51d09313b1632786b30d4d3b0e2a4846f08a13b0629d8ebf91ee30ea75ec64f0d093aee287852c9d730a943af46718c6e0ddc74886709d6f0f8475ac3df14fd3ace3c9832c9d630d143cf4eaf8d6e1eba756c5b106c21ec2755c0ed14ed3aa62d88c269d4f212c4194e95807e172a748ce8314513a261ad87af09121adc5114e839d4a18243038e1794de2d1c3e746719c2e0f5c74889e313ea28843388a130a6a3a9a338c9b9140a14cc16283d7145226847418d61034a226474488431226237444586710ac60fdc22f8e949d4f268451389b9068a0b143cf895111ee3a243f64e95939e0cdc18b81cd1d2919c62f387cd0fa21bac1d086710ac20bda744c6431d113a4674889e29d2f0b1447b4e919d023a4450089f7133627cc4f889b313fe1f7c0d2853b058a25c44b78917181e219447a86450c8e3a942f385c50b8603b440a88d11d4e1622748ce81140a28844dc8e910fbe28aa748c53312de3a0e51489a1034a3a4270bce830fe2278c4dc82c51d023a5c50089f7133627c44ff81a513e614ec70b891511ea23dc32286471d4a179c2e285c301d603b4408881511a23a9c2c488f112ea1f7c3ed83df0a062982753c4ff096e118c26986729d4b1f343e88ea3879e29ba70bc9f30a7623ac4b785890b16395423e80871c2e272274bce9714413a861ef8bc49d3f214441f4e9794263a5c4d04e9d8b6a1ec274dc2df03ed3a6647b896e9d2f069429a8e81140a28ac5148e9111d625bc2c4858b1caa11f404389cf1c2f0d6c19687930f2a0b7c170800d1d2e2d1c3e88e1708593a5e560845109e213bc3e64e91922a2ccc2328e909d2b0b1417a8d6500ce017c1d083a3102a1f4441985e71d193a4e40d88629d2319cc2b186eb0bce1f32746c4670ac53a0e3f88e829d131d145114e83944e278c5158e811d063a2419a83590f3e25444a78c0b164a1f7c1f083df13720b144d087db17663a444fb89f313e226040d2853b0b120bd447b850700b219147464e91930e019417a81a514413a2651389e31d123a3e4d0834513713a264dc8e8913413a363238a629d1328843cf895117660b144a78c0b12ae21e40d282f1074210ac151820b03960cc40438e8913e627c4745c53b0b153a265098a050a6a162a741ce8312e22084743c79f1d0b3a1419f8345135d3a164ca833b132d3a0e72a89ce9d0328ac5098619140939fe16583169cfb08fc3724e7b8af6110c2d24e798c6639de31a80349b3b09346ce4e7580fe39ce1e483069ce302442c74e6f9cde265c1a4897c9cdf0d0419f89789cdb0d2400882129cd7055c0b74e6988e21a2a733c299053a065a732c1ef0d5d398e1268e050dc5398670286e09cbf00cc28b8e5d8dd224441274e5b8a36145c2284e5982c202da72bc15d020d38fe32889431c7d39561ee87de9ca718dc28f863d005e05843a9869f0b49394628f87531c9f00bc31f4e4d8cbe18ee16c87968c6f18ec01886369c971da43b786e09c93152432e87969c8f05840594e4582c202e2721c6590d4d3906183830d05b2071271fc5470ca211bc264857d0dc224442f18709149538f614a80349c7727444a289ae92db25b44f1490d8ca21b8428b890c9c7338d430885769c6f11bc0064e358af604d42bb4d3585b6152c3cb49438bfa250a5d1c0ad065925b63de83a71371258e15f827112bb0994371495b888a11ac4a44941800e0b6c4a0495599f61eec37689ba929b1b34354494b874e1bb44a28bdb0f79161e2c3831a92931b84488871c928f275c006818d06552436328890d0dc61a2c487c187121d25160d28af09287173c30089110049250603b893f86120c1c13981c49263132422849118dc209ac374490f84ce070a486ca590ca211c469a490983462b9a45ec3eb1745007645e801c800b22f4002402d921200b240cc9091031236648488d8906b24c441a481b9262206a40bc931102d20564a68814914b2534452486b929a21aa428c94d10a1212e4a6884a8c9b257432648fd92ba23f2467c95d119d21fe4ae887e90d32574434484992ba212243ec95b10f921964aa886491ef258c4a148f592c623da456c9631159210e4b68842830725b40c148bf92da23d2458c8bf116123ee48688fa91e32434478450b927e142a3c7c94b0f1d23564a4878e90cb25143c7484392821e3a420c9470f1d1936487864c90732444326450b91aa142a0c1c865030500b6421802c906b2104016401d90720072419c8330039206e41a801c800b206c00248199032001240bc8170009205640a800495a3197c56848b98e4222e2604c643181138ce3cf8a2698ab201c62a4e098ca23822192c2df0649365e16f8d969b030d646c04b9985ae2e62630c65b18c12b2e32b8aca959f196c5674dcf900a373a718c36717f936ce1b18db29c5f0b746cd4e2d898e1772715c4c70dcd38a624b86ae9b5b0dc46d64e27898e1b82712c51f0a221e12289c77f0a261e1a711c4a10eb538860e58b589c3f131c32b87470dc1387626385209c3715342d04e1986722a7a4b0c9610f3d385e098860c9c2b))) (q (ReplayFast.packedGroup 6 0x8ea7b5c5ad1ed5163e2c785890082025a7b9ca5d0f793dc601c853f0b153dbe35e8b149edb068417b4f6b814e0cb45b282df05c215dc221800c9ed3066c11d4f6589c214b27aacd651dbe066c53b4f0788de15da67ec2c51dbe0bcc40d803b162f217c078484f95ee3be211cca2b058a19c41d3884f13423d8411c802719fa0d0c4c38c27140a14cc3118b170fbd33f616283a719fa1f7c4b8896f111e303c5bc88ad05e633ec1be80650aba05144c3858b184e281267ec2c5074e0524311837d140a22bc4478f0705e508e67b089a10b760b141d38f6504f633f419a83370686273c4c38c27140a14cc7aa87dd12e225bc4328b79115a190467d87bd06fa0dec2f985f50dd608dc11c881b14f6217c37180f10dce00dc28c800d05be360401a4f558e521cb45128eaf144533f616283a711623d543ee48b1858a0e9c394872d050a2894511837b0cae1adc45788b1111e25a46b289450f7a066467e8a209ecb3d844d085bb058a0e9c7b28343130e309c50285331ed22c5e4b8896f10ca2de44568cfb0f7a0dec2f985f50302095c58b4f699eca0cdc4e783a70fba2eac41a802d1076217c441801919f61ef42f985f5105e1be45108f0116290066162896512be223c43288ab06fa0dec0c0823b003206840788f6780be0bda7b2c2c5074e3d8c5d58f5592e225bc4478b79115a3c6476f8cfb06fa17cc7aa8859105d3d8e16283a7106a20ec42f8f6319f61ef42f985f5105e2c4676f82571622222a7b1c2c512ca257c44788ab1eaa0df27b0c9a1058a0e9c51383451e0628847198951129e2de44568b250f7a0dec3ee86eb046e1c7c32886e29ebf019c17b4f5d8a9a16bc7774f55858a3c64179805f01e13a4e17b856503363d1a547c539151d213e33883e107ba0f7c7aa89a1139e3a4c1a18987184e213a7adc9231081213e5028533130e273c16283a7087a28840d28f5b0be617d47ae8965111e303c43282f70c8e191402f8811109e298404b86210b153d7650287bd0df21bb44178a2510762c5435b8a231eaf12147ab4f5b834a33ec4b2891711c23caa749c9a1058a0e9c7ad898700ca0bcc44a896919f61ef42f985f5074e0b14179889310ae3a4c51086f914fa21840b38c4c9d272c5435e8c4d144a059c37a8e929eb726841d3843d14422514445889518162c944b48cfb0f7a17cc2fa86f9105e20ec6138a050a662e7e3108b9e9eb3141c2c4443d874e309c58a8a051e021af43598533144a288c244843d0be617d47ab883b105e1bd41538da09eaf18846088be6887b14cc1628cfb12ca2384607892110ca325c2b185890d3210f402f86211dd53d564d083df07c216ec51383450f3e3d4e1a282c5074e25445bc8bb3115a33ec3de8ef91aca3c6417984df0336017c417885910fa03c47a8c23b06fd116e41d845b14c13d3e4df872113793d363e887cf0e362a1a22dc82f08b620427a5c25706fd3d263238645102119c63388d9514513d063288f409e8f14dc29c88109e8b06341274ea187c23a827a1c89912de0c643ef8b5f810e2d7a7a0c7070d0d3cfe2998a109e7b239464b4f3b85be3ce6170800c9e6f153479985a91e6b18a401a4f33892e00d2798c83f10a2025c02f84650acd3cbe07385de9e5b0dec11b86e29e5711942b1878915d10a06140828904153ca614283809e4f14e402f8c7488b714dc22d85629d3f0c646fb8e9f01313c9632b86e29e4711943394f218ca21a2a58bcb17105d3c7e38387cc9e3b197c12186e29e3714cc2c54f19858a0e9403382f29e2f055c2174f1580220842773c6890d0a06147734f1390b621fc11d837f007603c2788c1cb04153c2e32786ff1e153c3e328870b0d153c3600884b09e171ac43434f03834a2bdc6b24e91834a19ca70bca410e4228ea6dbc2851079364e3e887cd1b26177a6cacea50c06181470b4d6d8bfe1f3438385ff0fa21f3413b85471b2a35b409980251582178c0238e569adb09dc2a385ff0afa13c423a8025088a35b2338c9b91d2228a44d08671144e0d1457b8f09142627d44d08efd14420d1429a8db69d6b192c5314db7858a1e7c4a88b3311ee158c32084530e0e2c0c6db868a899f14d43cf8951129e2ccc47a8b250ac617142e187df0fb603ac26785031d693bf61a28535058a06943ce895116662ecc47b8ef905ea1914323806700be20344178c7d8bd23a32338ce9113ea284c29a89a1145219c47818c7d1442309c4c380651dfa224c59f85651e13179c7524efd858a3bf24bbc8b112ed31f64d08f0911262cfc75285e718fa3c12784c1a51e060b1417a8f0780ca3c1661389869e070cd41a187b10b5e261a76ecedd0fb63c0635986bd1dff288c3908a249dfb0bcc1d08b029df71c1c3454ef9868a3b7e1628ede8abf0bd43c4855f0cdd37661ad8dd89def1c845344c87833606846434ef58b4a168c24a84910c7a00bc0fb4ef38a6e14e44064c278b5e309a2a1c5431029123e3048a6e886f10dc2474ef18a8a16b4777c0a70b453bb62a088f69dd7074c0e78a629dd31a243428ee784ea070a772cc630a593b8e1ac8ee1814e0cb276fc3a303420bc262ec70718ba3b466c487cc98bb1c6c32887cf04e609a434586e30dce11bc28c8c5c8ce319c47488a2914563b447408a270f36253c59287db0e3e194438386e10f9a1f3c5608ed89da328ac5028e811da2) (q (ReplayFast.packedGroup 6 0x288c4a88957129e195c46188791196302c190898706b224347448a13140a14ec21b88f689a3171426885ca886f0f841ef883f10a22eb42c7858b08fa110475086a70002193433086cc8643289c4d08bb31df2288c4038a25068a0b141bb8c83064229f44b18a131a5e16040088527095e10dc7864d2f944e0d14502853b0b1623dc794819b02fe34ba7c0c2c5176623d417b8069000603b425b85ca921b195c2a385ff1dba258c3cb82e105be243400649638cae151c2ff87970bba0b8416f894d89920032190c657100e253431b85450f2e0b8416f83210019253632b85470f2e0b8416f800d099238fc4a6490d9cbe132431f87c782ba178a190ce5f092a18f435386af005e055c190896308521b343e3890c929b1ba4488824f03e62532744c5ad1d113da616f8f4b8cbe1e5a798c1f30d5d3ca604588110a7a23dc22085889e3307b41954efd824e011c0404ecb824e15f2448c2c507460a9c76f8891111624f44558f4b0eb936de5a387d2990f151c2ff857918d6015c09382f30742133e53787d2874b0b141d2445b9ed20dfa04bc2c5047228a44d08a2713ea0d1422d8e550fbe1f6c1eb83e107be201c512879d0e4e1c844a8894f175a2ecc6058ef91e3229f42668b47012e019464382f4812f26845d98ef9068a3c6453e89cf14460b144c38359012e3b7450985e9099d025e41f88511666281429985890b1623dc22080971e620004326445b93420d144fa82c508b601947658eb112a22ecc17982f50742321e0d28a21190e179c7c34c879d622544599834518ea15a42308c8688b727d44d082c50472116c509861d0c3e3bf45108ecb109e3ac46db89510bd216f44568a7d175a298479487dc987b0f5c1ee89cf06b2029c61e8eee9b6f14d44d08345058a3ac44a88b33176623d447b85630c82114c383868b0332243c6b286e70dc612cc38f85c906f21f7222dc98713420d144fa82c50b763b2c4278eb108b625444ab85e7122a2ecc456893d1f021f745d58db707423e1c51081a505ea017c2ae856111ee19cc323864509be29da6dbc2c505e60df41bd805f029236da7c0c5e70c2a0f744e78807144a301c3108f831409301e5d68f8509ae29f222dc5bb130e18544d0834513ea0b14765884f1d623c9c4a88957129e22b44918a71100e289460387dd17562cb438f87291446195c22d81490c4605341c08a05063208dc2a689cf0dd21b8c7c087c51b9a177a22dc8ad1666116c530883510b6241c0788625070214cc0c088f6980f16ec4c383d707ba1f644e783591f1618842828a05014e3b741988c0714453e2e1ef83e116662eb441a8a7d120e18942998f8988c2158a7c3c7070fa50e961d28dee9f0b1f645d6875b09be29f2409c3dd14d239fc6fb8381039a204a7c0c54d014e3e042d44f838a9a029c2ee85df0b5237347c0c44b0a2a005c24d80a706b2036c20b8edc9e6f066c17a4c83858a0e946414ef592ae248c34c4edd8a9a029c19683311b2e0b840f9800d1e6e12545ad4ecb868a1e7c55c8f18909f0d144274239847226e275cc3a90f7a095c1bd4d078e523ae25d6c3e107be2982484c6f912112d661658eca8ce31e7c4a78a711a0d10f60ea8b58847328ac4d0843d047219c419b834506863b7450989cf144e261c7568bad13ea1f7c2f58ef49e0b2de467d4ef5983633ea76ec43d06860d1419b8239058a19c41f083df1426273c51389871d5a2eb44fa85eb0a6a33ec4b2895f10ca22fc59285c30b8a1f6c28180ed14c23d2476e8a209d1315140538331065a0b7c1708d279dea00325d6cdd91d0110f64d08239058a19c41d38a13087a2eb4445889511562c944b4837d0fbe16f467d4bad887a2a245d689f5058a0e9c6b28edf05e625140cc819b00ae2884693895f164a1f743ef8f0116e23a02693ca13058a0e9c1bb896d19f61bac26f85e70be220cc6bb8e81140a1f7c29d897112de2194456864106fa1a1c07686b3102a19245114bad94260b141d385eb19f625944af888f164a0bcc3ef80651e0a3a02544ca13144e2eb41d382c519f61e7c4a8894f115a2c941be85bd0fbd10f650983e107ba0f7c4e78f7f06b610f44fa8b150f6216ac7408a050a76349c510894b128a28944458e891511349e3598edd144625c42448d26887b0b141d385eb19f6259444782f3128a0194510843d130d3dfe5138af7144e2eb41d38edf144e3c0c50983df07c20ddc4b68cfb09be17c453e883714c224ac30e86fb0e4e342a67ec5450af52efe4fc872113f508e611c8a2a828b051401f80f0962309fc10848b1828e33f2446c283047508e611c85bb0ce226844fa888d177e20f616283a71202289c588896512be223c4558b2505e60df43ee87df1756045401d88b1029220f2588c2c5074e33ec3de84df162223fc08c812106fa3df6179888f115d22364fa888d177f0d141a18a271d52261a446c3dd139e0f7c1f089f5058a2404513835b162a1ec475485ab130e2814008811d12ca257c44788c9164a3b7c4a28df314423b7435986bd0c42288c5128a61091229f429384ae823b0b141d38cfb0f7a137c44688ff023a04846f98bbf018d23fe2fb881b11fd22360d08edf04ba22341094901975a0e9c1628cfb0f7a24047bdc1211ef32bdc179490189be17dc480884f00393dde2d887b096230b145884ea79d4e01a27bac17504a6) (ReplayFast.packedGroup 6 0xcdc4c389cf0b62081c77887b31d022814311811d12ca257c48b888f11562c941be837b0fba1ca47808a61144221fc0d286ed12023d24336411d874e33ec3de85e7064d026e0158e890ab20e9c162894b107a28842dd8e810b56026c67d895f16f22c947a187dd139e3c0466f409b858a179c2de8d7706fa015c7be402b8ab20e9c16287df12e225bc4478b79115a33ec3de8eb906fa0dec37586f30dda046447f8833106e0074510882f01da16fc425888311a61944432818104762034015864914461acc343819915e20d0c7c0405d8472025c4028a25145226841ee89cf06b601744fa811d0c2a1f6404d8987040625944b3893d040e116c44784371409116e2d78c3c886f27d421b88e1074e35344fa8533175a0b14749856300ce118475b44378be617d46a68eb6840f185430e862114263d7450242038c2a0f744e783a719f61ef42f585f30bea1bd45098eb71eba1884502409b87ba0f841d382c5068631cc449889510ae25a467d87bd0be617d437a883310363adc42888630c42026a08ec9f5012e0f744e783df07c20f5c11c880514520e9c4d082c5023a31cc4c3820312ca257c59287db0e3e1c9c3908bad107e288c4288207140a029c76e85af002e0cb41988d9701c21e540248d26840f303c4fa8c730a6621941038a21050b06947b38f48840f33747624203858a0e9c4d089f5023a31cc4c383dd139e0f7c1f08cfb0f7a17ac2f985f50dea20cc75b88510e4e1f6c4b8896f12e6303c456893d0406005c29282850ebe281410380a70b5e0bdc02b80e0850b12142c74203906e220c1d382c508b504761d3888b112a2c944b487db19f61ef439385f30bea1bd475b405d8472025c40283dd139e0d6c1ef8a2514520e9c4d082c5050a18543ec8e89023a33ec4b2896712be245c44788c9124224f4455847f130e16c461e87b31d0228146a685bb0c422eb402e8203144206943768e9119ae0bda101c87f058a1acc51184890d261a64324864b0406204411d82f700760dfa02ecd4d07c20e9c162894b05e62bc4510819b0d66288c21b84890d261a6402e86491dd511fe3ec83a7058a0d0c6f982f31dbe015c008847f1d6e149c379875a88ff188428284fb140a12ac2d58cce886f0f7c1f088b0823b3a243ec861507ba273c1d382c50bce04744c385b1187a15e47408057064e1ef46d08965111e0bcc10382f6864f1bb423f8a20823b1f641a1811d0c3a16f42f885ef175a224453e411d80220d0c3ec8559058a04744b28967111e24f46f98edf11fe301c29184df0eb50a1604b8559047220141ee89cf06b60f7c5128a29074e2684162828512e225bc4b9888f16f222b467d87bd0bce1bcc37a86ed1442005c19389870b621ecc78086b3144611fc50984370be2281475b882f090a14946a7887d0a16192c2e08f5088ff19442a385790aee1e5c03882df1c6d0c9e1ef83e1074e0b141a189631be62bc41798bad11fe20cc0cd80590a4a205423f8326850b0f744e783d7074e268416287db0e4e2eb44678285130e16c43d98f011442069437687bd12ca257c48b888f117e3a4433682f708a61164231878900ae15fc2bd84b70bce151c2e18a12850b26843ed87211446195c38f83430022252c5108f011d8a1aa43d9847d03e216ac7748a0508a6110c256800d118a0b846058d0106590066162895f11560dec142837d12ca223c016883514c2220c42f80190a723d1c078819b1ebd3ac6239868a97b72f6c67d4c73868631ca750cbdb05e522c67898bac88b72bc4458845a9d1315142a38e809a9f1cac2438d4f17cd367e29e85889203000401d89010475353615386f50eb934be49586fa99bb11f42c74c878a661622544c0a70b5e33724b1c34319063b7c53e4901858a0e8c7b647c78f8e177204bc097144d213e37f8684812f025c4d08345120216ec42789f51c663d841f083df1ea524067bf8a88909f15641a285bb1201025e04b8971104226847588a2690271a2c338c90f0dcd12d6487868688ab15541708796886f16b41ac80a71d12105c071432794fa20bc530880d0e4e12d4285432187ba2a7a04bc2c50472025c51489a1144e0d141908615064e261c21b8e811de216b44e78c3d0a8a19c221bc9870c2a26841a28a29058a10dc2d68af7190d10de2a38615145217fc2ef80e713420d141628a050c4618844278eb112a2253c4568a71086e204c4e74437930e28a41a28eb1129e302c4ab8923086e288c2448d4d07ae1f646d1869906b2367a21bc61512c628a2193c615086e284c740861d0c3e0c9c4e783dd14d215145138345058a0044640884f12a2255c4a78bb3119629c46418df706320c5c53080870112073453e85a9102211f422a84ac864f185421b8a130c32187c30e8a27064e288c1a2879d1a5e35365968807144934be4a88bb31906256442b830f07be20fc41a885110c6026e0b38011189a031402c809a864f151432b879705c20b7c00684950b5202bc1938c8b8d5e2af63a3890d8e9200d221bc0bb144e0d1416285470bfe17742ef8efd0af215f42298445190225444ab894f122a232c5388437144216dc00884ad08fa230c4e783dd1a9a0c62461c5a9015a193600682df157910de1a28f031d220e846454321944e26841a282c504720ddc72a87df0fb6273c1eb83e107be1c7c4038a250e4e1c843ce8bad107e)))) (q (q (ReplayFast.packedGroup 6 0x24e6233845f12711aae32b87330d55417e2c685050b1541760d1819d14ed38be1ab83eb1c5d416e0cf82c705e941661ab8330a0af0244060496980ca25a282ac0af0659414e36187b497b72f6c57850518cae1d247d9504f82b202ca826c6b9179d25a62328b3b12d1412e31685a28907004424150498c3e1f7a823c0af066541161d7806105f1410e3108be6a0830a743f7503f8a6a40f62f58c2a8ef710b4214877b101540d629d9034a0770cac197903987ea02ca4b4c1a512d21e2c574503788b219143374c21810e308281ac6190b1540ce41580128907120c25650318c321f7a817c8050f5d3be635d8ef8a05b1924815c64b102940a62ee90278a3e1b82812c74b0c5e1fd20a0c14102861f7a811c7f50ed21fc2810c359203f029c5cb501d853607da80dc29d03ed40663ff8daaa02b200480a50178a8a300a80ac3f70fdd3bee3288efaa0270b3c29c88f689f313e4294501188ae29da7d3c4651f4e31ea807c0911e3540361e0830aa01717ac3df50098a6a17ac2b250078cae1aaa802c0b91c8a057c3f84cfd8b5a33f2801c86b0355400628286929fff092c3744ffd8496100c1cf44858c4212142c44ca7994e31e27fdc6bb0f653fe63ef8bab0c493fde125839e91cb01944728c7e9bc307542448de09feb3a843de4ff383ea1aa27f8c5030b953fbe1f28319029a1f7a7f6c6f71d223fae26d87ba9fd300ec077458f875a163a7f3c3e5011a0c627f2c46309ae12a265cc80719713f8e2ff8fe18a8e15f245bc3b3103622da622c80718893f7e3218cb29fbb03840b580b89fb717cc3dd4fd9839a08ea7ebc8a106353f5629d8a5a9fa7206c45b83b09fa3126c2d44fcf8c6217725c9c1d5067e2e4c3ce4fcd87760e5a7e5c3b5072d3f2614982be9f8f0d1c55c4fc58e4e18843f04fc38246047c64b4fc18a6a31da7dfc389049d337e3108cde9f7b07a415882a09f770e9c4b04fb983ce0fcc1984fb7986e1ef27dac3e31bee1f727d9c24b0dc5198e59988f70cc6158a7d8c1a51927324c3ce4faf82c605741cd4fad82be036a433cef310ce06a27d5c6450c8e20324b4c1a508ca2ba417a878912d13ea61ba87b09b431c846d04fa78f12159a7d2c5af1f470dcc3d94fa18d4e3e7e356874903e932762998065193a32927cec465034a2ce27cdc3f11ab13e661b882309f2f0fe43f74f9588ce117c53b4f939086257a7c8c7471cb93e3e28b85e29f1b1d343f74f8b8e161c240124f8583aa192418d809310293e0e1b68f8180fa0c1a7bfc58d1a7334e434b4f7d891612345314f6f87a20f4c0124aeb8f9e1f341e883d315d53db63e787cd0d0e04dc6144f6791421e3a7b1c0fd0bc53d861cc8269073d3d7e1618643182607544898aed14e21a5418d8317029622e2711c75b163e1e7267ac1bf0d0d311e3c582f0981306fc53ac70b0e120c141848133004924e60cf8a74926f195c623491d875a1be43de44a18c8e0b1c47b42018dda190c39082010fba1f6c0a7891d09421a4c6048cf5123e248426d891516f224ec57387bd0eb6048c12f882f176e20ea13ec3550655080639086430dda25c44b78973122e24845bc893d15ce19ac5e882010f761ef43ae825f09b609f4091883089431c8432186ed09421f6c4b88973122e24f4711866a8943128439086430dda24ec49c8937122e2de45928ae70cd61eec3de87dd04be118c091891d1e3329f478c44a18e42190c376875b0eba149c250866b12262a8459289670fba1eec3de891d1e32048c12d8a7c923b1c84376828704fe2f4448e875c9ebb02345324b37874e17ac1798b370ac93d4e1b28bfc9ea31ffc6134f2982b202c278cc5051e27053c5304f0386320a1c18d44818a7a12042c64ef983d60d7c1184edf80b20b241794edd90123dba749c5790af604dc5c84e5d8f2639726fdc61d17cd367e2d2851b17e5343e2388d0e9a5f18645034d278a6a171268ec0450101340615d8782957301946408ab905e5337e39384851a3933760bc81aa994714cc6514cd78dda1d6a667c4df18e720dc6974c3d8bde17c475b4c07968a395259fcb3f11a9211622184748c4b21143124b858896145424c48939242303c4494969966e159a4b1c3df12031ca43ee48c58e322e1209fc13f02cd22c67a488f6800b001441c48938912224634987890b1120f61d587be8b830b7c78c45bd8752163e37a87bc84032f44376820115cd148e13087bc8a170ea43de44b58422083c12c82aa8957075473f447f8c96073c34a4203840626e222dc577086f1114193c4e308e90a162ef8efd0af908e679d8796840f12242544203803228aa0c0c6511bf6194434586870ed22964239411d8a6a158a04bc4811b3d01762d685788057151c2ff8578803308e404b88090472025c4028a29074e26841628a2500ba00ac4fa811d0fbe2eac3ee87290302261c1b9820312ca257c44788ab06fa052453080190b7614d474088650b5e0a145108f010f65080e3908a230cae1c7c1d387bd0dd61bb451086e31e0212d20c0c3a7058a0d0c639888b112a22ac4b4837d19f605242f58f62823b27d41d382c512e225bc4478b79115a33ec3de837d06f63ae42f585f30bea1bac37682371426206c41b8a2110be220c3288a7b0dce1304758819905ee017c2ae80f110ca009c04dc181047500ae1d382c50056185404d83350686) (q (ReplayFast.packedGroup 6 0x2b41994e678366399a8f2c2e30019478e00480b2a3c31d443fa51a982b246a28efc3930dcd47763218c7aa3b70a7c14b86e2a3b31ac435451d78bd61eea8eac4650951474e07e839c9fd30d044d744638a4e118c25441498b92170c0a48fe8a3a31d043f651cf8a2e1b828e6c0ab0019472e0af80548a1b14347b251c992de29a268dc3dd0596346a8e3c3dd05960c7a8e2c2031361470e10089bea383079c62f51bf8dd631c2463c011118d46f60f28230a37707cc35451b9964a22fc3ef87db0b860a2c2818c6ea36f132424c51b58a6631c28d9c9b1059626ba7c9cf930f753d7e4f489e51332279c7af89c6a36327940d289989c7738ec4cb51af8bca17740958106a35b007c30951ab93d21bb44f251a9809a041a8d3c9dd00ca25fa8d2c6430cd5468e4fa85eb1425468628e86e0a33f31b42f285dd233b04ac2778612a337079c195519982c2464a7c6c4071f19465e3198b94a32b057c56b5193853a00d2617c2cb185d46461749190a12707fc8614b378a6a2cda00cc2e90031327632e909297470b0c64e460f85c22e8a305c60b0042183a8c8c1ff0405430e3eb8202966f0b1459b41818dfe060200cc7d70031424e25c90c29f630d147d84c9d867232724adc44912b539ee2a48e7a9a1f1c446874f6b8a8a3daa72fc51f1cbd1cfe39f90929ccb196c73250b38cbe42ca6fac7451be93ee61ab8fb88137095c04d4ec38ca63b0a7a2c2951e89447628a911ca1ab19ec86a4fbf83263efa836c18720d93ca60268f28a09f0134827518f87ee1fec655518d87761f428abc2d5069e455a8c5c3dd1cfd462600381b91b05461e2a28796a30b2ccc650518380b20bd28c0c2dd08020caa8bfc2d5014e0d4c197517d800e02025b9c01116e633228bdc2d51b062fd400390b8a2f300240835177921e1b8a8bac6bd15f945ce1a08ce49feb0e9c7fa517180ca0ce417951658d8245928b7c07d06d20c228b6c07d0b6d45ae1d387bca2d306fc8b3c363060945962d883750f65458e1728796a2c3063c0fa515f831e1e5a2c3c587194945767eb89249d9f2024767515b8ffe3aa28acc5331ab5455e1fb832aa2ab112c72e5153830e07128a8c03900d1453e02b830ca29b09343714b1d8a9a2c726f5cb33122a37aa8a5c1e306553d7e3768f5ea2931cd4400914787e21fba54ac3cb15294516161831aa2871ffc6555141911629c473f513f87ee32aa89ec2d5152105ce32381730cd924d649a8730a2770fdc62f51398afa15fc2a285b6a26f0eec3e951358e5a1f741439126a2670e84898cc370f7d44be5928e549c330b0c70c512d801202026f5cdeb0ac544ae67487dca253377c3dd4f2b83323caa893c6430d29449616a827ca2470b746a251218de220ba88fc235046606140e4511d8896126a88dc5510f2d433629990cd0b1144660fe822a955b1bac5564893912625c288bc53b0c3231e288ac5f10bde29f24adc46f12b5444e0038106a2231bac678510f8fbe052c2c5510d8a6630aa885c5f50f7d3e262f98f889d370cb474d8330a2131bac3dd51078d0a1a2c11286caa20b1bac37051038d661eba880c6b7126d43fe2a98796a1fb1ca41f187dca1f70d5c6cd4f598a123d625cfcc0b164a2e7a552c555154943e60dc830aa1ef1cb43ee4c3392e225bc4708b791866158a5eccbd9201143d6041830aa1e713ec284875aa1e313242ee4a518d6a2942877c4470f2d43b623290e897eb0c240228d8295730d1c55c806517e943ae227849aa1d31e6c55d866ea1cf04141ce50e58f260d5c1964ca7994e1e6a871c0710b6d436e37690daa1c320143e650df889211e286ec1050bc5436e3358aa112ce1eea86cc44908e9435e19b8b2ea1ab112483a50d391ee226454f50d18a763a648184aab80a22aaa867c5e718e9433623e89369e6f0b1c79b50cb8a923c1a864c4530d09431e0e586ac9867114c61987baa18b01f42bc41dd805a21cc0ee50c38e1211b4370851d08a143061f590bf024e29aa85fc34f060d42f615e877ea1071ad484150bb8d860d7c3d74db9878236e22c3c78d0b0d0c9e52c8326a1730cbc80e832ca16f04d462c90b58012020a859c24d0dcd42ae1848305026642aa858c2d7060a42be1de83bf004942b616c865506120c143438689026613c4855c277004924d640e8934a1530b8c853c2e50019240613f8900a14b1aec59849758f761efc37983ab105d22465768c0b112123ee47d8974a143151485050a38caa1a2a850c5ab0aed427e2aa909d8aa600322a1c4f3026e00922a0c5410a85426e1e187cea1331f443e683c517bd425e29a8a5aa12b29bc1e987d0a1271ae4848c1e90d51323e37b8c8ea11f18d4846c3fb0fe1422e3fd90898ea23e5a843c1610161421616d865705b2003416a82d71cba139c222844b0d4e1abc0fa8b3521071ae438e4c2f87ba29a418b871f185d3e3e2a38f8f18d542060288e469fbf0b0c7ef503b8f2a40ea83fc133010141f6255831706320754048898a8957282425589dea0f70c240258d82a0f326e44e78b53144d41de09b812b07353d7e19b8f5ea0eb13c423a50738c321f6a838c4e309953efe1348fbea0df09a4373506d84ce093a835c465185541a61e581310fa1419e096842ea0cb04c40b75063825604225a9c33b05862d4a789c4fb1e254186183830b06d607120bdc17b03bd) (ReplayFast.packedGroup 6 0x2f1c99d535da58216929adc2d506114d668d889b0a6af276c19d89c4a6ab0d3c49f535390122c2a9a8c44309314d3e1b48306a69b13a4296534b838e09e29a4c2d518294d1e317909f0bb94d164038782a68706641155335808e4cc298ac1b504f14c2698a9309267e4cd401a53418b2a126299fc16302b631aa99ac65f23b54c2698a800b266a4c2432a8681267e00d408181630bc21304239533f85c60a6c99ec247032d4c269849335a62a4cd299dceff0fb94ce64f589dd1f8e25fa99ac00b08ee11cc32a86810042138c99a933782c6056c2f05335800e00d45de8107052e178c3ca8196a62b4c542a3865f098e1b8456485dca667080c4f65331824e041a813c517204d2fe61628bf8a65f28fc51b8a0b10471224411515fa2be1aba98ac4c726294cb607080e3025a0212995c53314094c8e4fd853314154c8690789a0a62b4c549908655204e4c8a994cadf264f0d3c182532593be14cc4ee53238062002c00385e1020e00842395321a62a00c46368007001611e401081070046178428f91f6a63f0d947c0531d90424c6e3cd8a26a633291c8748a34a62f0dac92e5315898e42ca989c2b704f14c4632d8796a61f078c0cb530d801611cc985c4e321654c2663690b2a60f22644a8879b13ae263c70c8a0ca60b0b5c77e530389ae23fa980c2d70dc61c0c70292ffa15e474a97ec159009a02e297dc6011aed4be6010802307a94bde0728dd7002d2c3e5879126a1e3154c87852f587b20f6c53052f3837e0d8c18652f187e610c2977c2bd0d7208ca806c2d72019161e47588990b0d4bb6940830a9e3f17fc78f5277804a2b7c93b51bd836246f2975c2d310854ba69408796a5cf0b6c00652e58f260c22971c64f0d4e1abc35a81f48157154405585a8a5c3193c35a92df83662b6296ec2db05b24b0296dd2390b5a431296cc5ad25aa01f42bc84ef1b123dbc96bc1bb06194b5603e8cfc9d57193c35a86a881d303a475552bb8252042a955c29b03e94a860378054a08f4a843f4c633227e1fa43f28e770c6a18cc95581f3208e1e4c16f92baa08f07cc19990470b3e3992955c2e1006a07cc8f352a1a5564a8462452aba5564b5420384091e654b5695582e10fea1a948f352a1a5421fd48f092bf1b2e4b04941800ca543101c20487e725423ccc0068659258e0ca43574b0d961a1f441e788c4a5a7029c1ac8330a5a3101c967c409006902062bd8e3501014b360538ef106ba39e4965c1e706614b261ae92c4a58f00d42489282a58b1024961c0a306614b0624a800ca57f02bc9435047a08e479c94392bda5224aee95b800ca08f10248234a518c9e294295cc3f507e63cca95bc4950d5d4ad61ab9274a5670fac1cc52b183d60d5c35c92aca55f02b494852ada32a43ea564c51f02c62b22955c0ad0aa216a2954c3f507e600d2953c86b10654a9626491faa5470b541a88d9aa54307c432d80350e9e38a294fc2d506a249d294ec1f31e6616a294dc4b90a4213a42285299879205ba94bc135010513e625684f909614a563a587f4a5270b541a8919aa523196c32c800ca51f360c041801f03892ebe1a480110f462ebc0614b0586920044582528d84da0afa945c50f09314a260dc8308a50f1d3c3a88034a50b005c2d980e0a50739e42a785a8a5030b6c93fc2d900190a3e14782bea4fb13cc402927d085e10ac0988373004a09ac6d7839aa4fb13cc138802520ee0a3438082be9bb70dc4215842d056e376a0cac6e50dc20654127527b86b22e5a93cc3fb0fdd49de03c8306a4eb07ac19745c98bd61722939cd77214204cc2788024a4df49bc2ef52718a8e31ac937c5dd01fa49b626080249a2f226c43286491a2d49ae3c886e924d324447a252678aaa0032932c5ab1a41498e1e18e00a4c340ec0f1800ca4bf1f3c3e686071edd49760d88304a4b71bb43dd4ec78d523b1c3565259900a3a0a88ac1b90d1530f64a8894f16f22c944b19115187a1c9c30e87da987b0f842de8c3d107625d288ac94f164a258c4a88b790b7a1f7c5d5861f1076298488a8974a4af1d3401a5255849200d2929c7fb1d05494631c87f4a49f1e540da83d10615493624c86aea4971d443f7524983e2078c365523ba4920f441e9923aa4931e5418592430ada23143e95247873a056c084524587da00d2921c79500fe0c2a920c3b9076e009291fc3c5247b0f0c012523b8f2200944628e68a47315145025237849a003291ac24d032d48ce1f5832aa4631224659522f8fba2eac637522d872647d2915c7370e7200d2914c2631fa5418e1ce839702b6418a913c53314b5489630085fd0049488e0d8800ca44301f409781311f021e542bc521f802a08aa90ec1290211486e1ae8ee0a43318bc3188034a42f13c4279857ca42b06fc67a8689242713c4855521195da29c4644878b0635483e4e781d51445483613b82750619482e03c83651c81482653786e2a32b0cbc35691950d51481e28c854d0bca2c742ee9205825646a2901c0450161381e0b18e06979b2f3458d52018f261ab4721829d03e91f863f08cc1224d47fe2fe85e2a3fb0d8c0e24f978e9a3e5a8fdc6e70dc20a6412751f78dc247dc37251f98e6a398437287ef23ef197c8fac297049d47ce7b78e02a3e304d418351ef900a36528f6c26314f9414e1b8880920a547ae28a844b099547a635d86a8a3cf))) (q (ReplayFast.packedGroup 6 0x31e44f850678266419aa0fc0fb001950764bb867714da5062a0dc06511bd50669b29417a80e00d2a0ac42b085e0dbc6d75413a54e06a2a08c8df024230aaa07c0351cca0032a06c0931ef94d865088a0113b6403c4c951b3a6c2271a4bbd1b312ed502e1b18308a813041c92a851f0bc1501e37082990dcd501619d834712f94fae4f28a6913a125de4bb93eb0d89500e0c98796a803500439089d51caa27a2a00c9e71caa274a9ffc6e50066093a9fed16b138139f63a68e7ca7f706bc0cb53f9805e1d4c8fc53f7805e1d4a9fac9e919f626fa9f9c74d047e1b8a9f8c10100194fbe376916aa7d7387c32b93eb086e11d49ca86e123fe1d240ae8034a7db36fc32b8e1f195618c43f28df51c7a1b8a9f5c6571c3e314c23c8c6d00461b9c3e3925523f54fa63a881e90d5d4f9e0dd8304a7cb274410089d4a7270c1c112830aa62b0b64988497792ee2dfc23b497792ee46ce2a3847692ef4e4c4bb84370f8d2f9603f807715be009498a800c92ef46cc193845327a24ef415e80210046138c23b93950bc64f4c30a80e71cae01342bc8007245647ec372864121ca08dc7a2824f006618fc2d6801517ca066411583631af24f944f58a4513ae291c4e083dd1caa0e9c4bb837aa7cb35e43cd8951129e22b459293190fbe4f1c4f18e5506fe0e9c4d7531993de29244e2912f874e0dfa5f2d319225e27ac51889d70cde2f9472a53e38b4a4f86022800ca7bf197c92a86e2a7bb0b6c02a53db8cbe090c37351f981ee04048fc8024a7b305640808333031a00329ebc1d5161d4f5603a800ca7a717749e485e2a7a310dc36487331975408e1939022a79f20043f751f99e3a00328d9c43708ea0084011880123f135e66bc91b2a79b0cac00681ed00694f2e1ee89c8a793057499a53c793da0f744ec4fdd81ca25047ee53c593da29144ec8a0f13220b2c1ee879b1cde29cc54f53c385960f746cc8a691fde3ae45d583ab1bee29fa9cac43708ea13bc2ee47eb8bfe314a193c7eb27020c9a1c1c367060d0c9e1c187eb064e13bc9e093950cee1a043598eb1244a0fc48ef4f359e6a49929e0c6bd08e90e0e3f583832703112422285530dce476c52c83930bca058c9c053bf93a20cec4dd53b5848a1b9a9d3ca01169628421c1c7eb064e13bc9d39225276a0e0c9de93950cee1ad48ef53bd8d7e11d21c1c7eb07060fb41f786cb1c3e00d29ddd0a90f2d4ee633b879687070c9c9d387eb272a1a0433b92250a8e0e0a9dbcf290b4d0e0e12287970dc61db41c153b587e21faa70ec62f0e9638729c2c7350dc5386e3158e1aa6ff0b5c9c251dfa3b6091437186e7098e1d4a715ca8707863d321c1c38f070609e23f5c32709de477c33b868123b61fac9bf8e2b0d823ac49d9c54727634ba49d453a38a8e08e29bfc00b26fe4e229c8c163006938ae1938e2b0a8e3162715c3270fd6477c33b91db274e38ac0b189430a3e3cd431f5363a7464d9c886936314214d7e2e786e1260f147c3a94e2b8fd6477c33b91db064e179c1eb8c590aea15bc2ff92251c564e2c205815f02aa4ba49d486b50d7e0adc24d87531016169c371935f04d210cc1b7930716f24e444b888210f364eb45225391a7224cec4f7539199f628a2715d1db272238ac79c8796a6bf27149af89c0a753080c4f147eba3be19dc19387eb27514ebe3ff8bb48fd7173c3f586e0a75b27ac67d89c0a7570c1418682db01054ea6193938923be19dc8ed93a70a8e18041fd87971a8e2e265c48034a713154c9c453a798b20c9a21ec33f08794e2600484c92711313e4028c4ea74b27fc2998a0ea7472774500801913654e8609a813706154e2e018938aa73f0d449ad539d95be4bca103c20714454e6e4ee932518554ca616a9328a733065c00653978ff6313a5a5cb4b19414dc61a9935aa3bf0c9c8ef81630b9e4dc49ca938114b14e56193939389de11d28efd1df064d38ae12180350cbe38aa9aac2d526a94e467b4815f02b600341708054a3bf13bc23d843708ea151c30085e50012477a9c7cadf060d4e360f586aea71700cc2055389a61217929c3c80516154e0e4028c26a6ef0aec9a2533f8f3627f46508a0ca61304ac8efc15b020d0c9e984832726ee19dc8ed91df08de4cfc9c1936f00194e0e2a38c6b0722300a8efd1df02c60c9c9bb867723b64d949c151df864e4d948ef5385a15e0c2a9bbc32726ee10dc564937aa6ef4df4193930918da4cdc86e91df26ee4e0e9bd93818a3e00d29bdc6e10dca1e441c985e2a6ef0a7c52c800ca3bf17742f0879123bd0c9e9bb933f064e19dc8ed930908de4dec8ed8e2d00194dde193867723b64c249bb937f82c64dee72f8034a6ef0c9c33b930921e24dca716c5551c5a00d29bac15b001a15542ef5373a6ca4dcc2394327a6f64c249bb933f26fa4dd400480350a3e0c9a9bad30926ee4cfc2a384370bc6041c010801f21b247ea193c32726ea11d29bec547086e17729bdc29f064e4dc29bcc9d106822622897c79b21d2253c4f289d1225e28d29bbcc6d266e4dc401a909f0bba397c28f90df26eb008c8fb5373804647ea9b8c29f1cfa47da9b7c0350a2e43762aa90dca6db291c9ab879ca6d72b7c669c2db19a54da62d485a10b5e3ca29b3c9eb148e424c4d4536589c6111423944ab939612ac4ce536393be00644da5361a64a277c652897ea6bf) (q (ReplayFast.packedGroup 6 0x8416b83b51ea643d299cd0b30019438637094070ea531b61c686e68fd70b5c2718c6d215e1a041cb8ced26fe09145254085810a49fc99c87eb21c14ce693f8085064e4f3c99c86b70d7610dc23a8021004613bc9ff92f927f21e942d887ab085610b415f802f02dd4ffe21b8475004213bc4bb86bb0a8e4fe42b987ab262224fa99cc085279e151c93f933927fe4f0421b8021004613bc9fc85ab0bba178c3e38e570c7e001c01987372811393e0198e4ea7ff02149e7927f267210dc23a8021004613bc9ff5419819210a29ffc54727f216ac2ee85e30f8e394472b863f000e4ffaa04c24f0dc94fe62a393d30af14fb60f9832aa7b34f8485c53cfa4fe11da9e2ce510dc149fe04286c1267249fc9d453b3932a33144d7534d86e6038a93fd34d08e20214340836726d62b7c93f830499df501c8148ceea69b021435986bd0cee4ce462c93ec9ebf3d7c4d8418b85aa0d549ad8797031624fa99cc085064e1ffca134d0186160c141b6808292ef1e542f187c71a8d021604289770bfe31624bbd33912ee34040428c590aea1ad4277868126994ce64bb8d01010a316433b83271b7e1d144a14d019a02021427789770d024ce435f8c590aea4d369d4936b24fe2b8299cd339144d34065138327010a316491293390e6a200468087f30a224d3299cc08512ee31642ba84ef26721b2a70dce1b1b624ec628e849aa673179c9ce879b12a22de451492858f7e208e4dc83a713c508a60518034810b4ec470f89770d6a208c11487cd0fa60e8433b83271b6e0f2c1e683cf083a138c23891fb0dce5024a0c8203000e064c6bc8ef5136202146a2928526714ec64bb882304521f4c33b93b10d7e4fb42388b46a76331543654f0d8a36126a58ccb191e194e8e8b589bca6e7015c0604f7993d200644df404d809a00325adc54d16b53bd60b08ef49e7f05642d44ef582b21782719cf3f14010f6ea0087da845325dc33b83db0a8e208c11486bf27612d965238a3d14221e6c2448ef487b725dc11486bf104619dc193936508e64dcc37086e71c96063438f876d0e6e49540c98b6507b61f1c2a68a2b099a4be471993c514552d969ec93cf066508a64bb867710463de411486b51c3e0c9c9d9936526e6506437093db1f92202c1edc42f02ae05442f0422990464e8c7bc89770cee0c9c36593ed0a8e11c4814849b27f2202c11487970ef631ac30a863f28520b6c027803516ca0ac40b7842b02220cd451385bb0f3650b44a8894f0e3e2de44568b250dc6500411b89ef149227141d383daa8531854405928105ce4f7c01a871f052610ac19a942d144d1dee0928d4684531dec114842ea7f3151c814802f27f21d4c4058c6b0dc61e5c0ab8193049e0adc217541d80f615e2814c4c720510abe11f82af04f141e692a9078a7473de441189770cee0c9c9d186cb27da0d5c238880b0ef610ac15882b7004a382c0b48f8f00694e8e4bb8677064e4e8ca04ce1f26ca4dcca0c86e705be365c9ec93cf82c21782997c2d506a20c127bcc82312ee19dc193932f1ef21ad470f93cf08e22b7c9d453cf90164d9423994190dc2008c26692f90f8e1c7c7e4854d14564f3c719c5e10c2a055c3ed843112e20cd44108e32a79f28ac40593c581ce0544218833506ca4f14513879b12a2253c5bc88ad164a29c4a044f79a65e208c4bb86810cee1b2c9f68471279e289c30a8adf0a8e0e842dd879b12a2253c5bc88ad164a50ac2bc942f0dc608dc134802502225074a00935707b735e44f78a43149227144ed931907b600ec7bc541da85235e4685941d13de290c52489db263200ec1ed542f8c2a1c7c728851f273216b43a99193002a0ac41158335285b342c515542b9af20e8402b813307aa09a4371871f283a50a63ed9356a83b342c7bc89c4a79f151c2ee85df098e4fe49e78796a813278c9e189cea7e70e9447f53eda6ca11cc9b986e10dce501c0108007281200c43a953cf8252351a9ccc54d00624fe431685dea65f25dc33b8327265e4e6456f82d5069e138c19586a10dc14cbe4bb8677064e1b2c9979399a5f24e8c239532f95be0f1c16a84e30dce47ec0c68c5ea0f31b8c8c99398a0470dec0a380f09f9f2a045114f39941232944c5482392ee4e5c4114e3d8c923d5212ec75f04ba1d6a435c9f5140a26e45c7898690470c9c41186311c7a36fc43585310f2a151c79c488d86fe22341be4f3992ee1a0433b832708a61b2c9b286e70bc208dc9ec80e71452289c3cd8951115a3ce46bc89b9225e278a79cd40b00ae237c4fa486b904618c42ef8101001a03dc7e784e3004a0c9c4bb8e3d23f21b740738dbf0d0219dc330879725d23cec36581ff058205c412882b704f20e84513879b12a222b44f1837f06fa0a0c11d888110d606ac83c4e3d8c62408a58bc03501f64fcc0124823a79e50742a38a6d12ee11c43408677064e114c2dd87970582509ca14862b0fca4d449ef86e10dc64fb42ec82370d963ce40068037009200d471e857927e60a342db802506de04440b6822b0272003c1d0932f162e291451d8823141d2c5e513879b12a22de445689cf13c60f6e2de87bd0f7e0dfc1bd84df07b6206c58b54298a8e29b492b87f4a84f1fc43f7874d24314f3e39a8327279d382e0948e0aa84b0874214541d864e507481280350e9a4f7c84f54238f2a07b4199542193f2) (ReplayFast.packedGroup 6 0x4e6e13981b7214e0e729b1c68b037249fe16b909f180546b609a80549f671ce47d9516d8b5202942dc510da23a16a279ac4c70e6e1b825adc57722da15f20e7cf612449066e41d88850555060e0cd82c7039e060a55fc02323590c9e139839a8483194c32a800c810b06040428abf09de39f430085470d6610dc12085e516b611d4004810702a248941938a7b04d20994a284b5b8302021455f84ef1cfa151c35990d9086e0904a0b4085830209041938dbf01092a3656f827888f3154c01a81030bc9021655f80850bfe13bc546847a810b06041208abf09de0c9c5468479010a00242a984450bca04ac083802502a229ec9e7826904ca512223cca8d086e11e40c08abf244a195c9da4479951a2afc2778478951b2afc19386771e6a060435a867704822afc27785e7064e114c9b284730012154c22185e5025600949e091a9020e05445ad8a5914f61c7c134826508520cd49b18cb1274e44344fe8a0d13ae27ac6508a8d14d144369cd879d129e2c945388c2f139644344e441c789de11ea0c0cabf09de071c0c0847a88f311e42a98241233d060693f9397030149fea1d927f088a154c0e38241157e13bc2f2812b0c250606a1d927f088a154c12085e500122afc0958107006219dc870943b24fe11142a982410bca002455f812b020e05440e384ef004a1a04193818114b229ec3b68269085d50ee0e38abf09de4d9412084730aa61794095867727834ed40124d59933607544e441c784820c9c0e38d592781505e6ae85e4a783090455f93c10c02151ca0b80850012111422485e5020e00c48705417957e0c9c9129417048a29ea9e0c1c70d7a10dc2a382410bca2afc27790d9278248941938a5914f6501c39b876d04d200d40a89450838f50ec0e386c4a8971cd452c5417a44a11dc3c9865f1ec24ef6082800c88ef505c9da41c7957e50ec912854704820c9c0e384450892179436482bb14f6392c1349414838f50ec55f922509de0c9c0428477277a49041228dbb038e4ee2a1dcabf064e19dc79ac46f010a3cd491286e7282f1754a2553b98576490413c4f35848a489273ec6b308f5314e35e847a8483090473e86290c56314ca1d8abf0b9e13bc23d86770d664382120cabf18a639f42e784ef0482211486c8f34a1bf269c5208a2f13d226fc4c681a506862f6a2e6d2410735090655f92250ba2173419393b908de021412090a69cfb5134318862f157e173c2778e7d289e437ca0b544f957e5134318862f0b9e19dca0b4e7da89a2afc91286310c5e173c73e8034a89b2afc277944f08f62afc912944d18a611241938a7b204e09a4132863f02ae514621787a70851513655f85d1064e5132a27d43b18a62afc2e786770d664f12a26c085289709048538f60a877314c55f85cf09de0c9c35e884521b211eca1d944b1e6b18b4a038f34a8771ff4a1d544b957e314c35e84ef08f6489486c93c10b9e0c9c52c8a7b204e392c3b682691e2e18faa23c299052a1aba99fc0d30851314e6298449157e173c2298a59204e501c38f9445006a511c99f53a7a74e291a99fc6310c2a179c51587db12e22384410933ea88f314c55f85cf0892501c81380350c62055c53d8327244a17fc1348265288e5126405842ea88f314c55f85cf0892501c813803514f64894132826902ae0c9c725842e84830b8c120839e98a72afc1938085215217442e6839f277209149128c529f931ffc2178fc90fdd5116314862d0069510e16b83b506ce51061cb828d085550ee31786310fde1d0c01a5439857a0d5c2144abf957e11242228c6ca8630ac4214821f054150be4d981a5133548f63e9846b24794f469f486cca0f3079c1504dc18a6631e2636c5530f8e40a4a0b4abf9b82021463693d1154a17742ef926f157e040c13984c7001a197c83c53d1864e0214a1c942d086e0c9c04294391b824f42636c085064e36ec636930ca8531d4c359843698db0c9c0428dbb285231b2989c3950dcd31b619380851b7631b4a174d5d9aba1b9a636d313064e02146dd8c6d1b8219dc359943b19dd4c4e19380851b7631b435e943098db37040428327262650e4a208c6d1a9250b2a20c327010a4c4ca1c942d064e0214989943b287342cc2ec8d029a931e4c2ec8d489b770b8c6dd4c6d98da138c9b7cc6d0bb2340c853839f048a092c0128133001a50e49b75429a8520032a1fd0e10bb250f68548398a8771764853839898db31b42f14d0385c6340aa1cc16100a950a631882e5020a3ff49b753139b824e540428dc124de0914340942928724c4aa14c0851b8249bc12286770dc61a04a14943b04f21db4365543b810a3704a1cc3b724dd50de0f1832b044a065aa14c085064e387c828942905c60934a1ac03502060e7aa19c3c30fa550a6a149431810a50be21b942da1ba0032a14cdc1010a50a4a15c2e3180550a66e0808527a3429c601530d954a0032985c51b0a3e1aba87ac2e30cb643d40f780349b8315540068547261a021223bc085064e0b5c23b930b09de15d491290af1b824dfa985c08508ee4c2c2b993d1086e509e86e9338a8130b5c1da931ea7ff0664a0553d18d0211c49bf53cf8d724f42985c4770a8e15e403b800d010a11dc2a383270af201fc98582d7215e1fae700802488ef31643f58476a67b44d453f50f5a67a00d23f5c681010a0c9c3f590dd08e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc52389c51792292461b854d0ca227bc91b916b0dd63c8411c4bc9817e29248d689ef246e50ec3288bc9037e0d8c34594550e123e2c3ca9281273a132409a93d29793291c4e2935726da2ab44a849478bea17cc41740bfa46e33cc73980bf114f0b54a2c40bf979239cc6798a39287e28fc39091ad06ae251c5068489017e25c44b78c0f12422de44568a810d32192c0e58e1707ae0cc40438dfc817f2f247398a39246e50fc52291ad13d628fc3908cf313820d5c4a38a0d091207fc18787dd12c6410c1f08bad106a00b4453888920520e9c16287210f7a36844b282a9111e303c490825915e20bdc6d180bf069940a632886eb0dea1bcc3458a7d036606f4088926d23f5251e679854d1792270432891ad13d62914a1f9237128e25bc5bc916b275a1bac2f38f2119de40a42609399006a476c2e094378c1e00324a3ccf30a9a39cc328830f179228e4a1f8a3f0e4248dc3ee87db07ae1854307945b1e76251ca1b800ca8b71944264941721e244662f2812b1f1539ce67991ad179227ac00c89c1069e33cc5e4943f235a27ac00c89c105aa194491b8a751e424f640e081b923f60034260802500e639ca679cbc9147250fc51f8721235a27ac522923713ae0f74534897112de25cc4908b79115a24f46de943b03fe385c0df86510d161bac7c58cf30eba044429382a30b7a1ef441b83a111120d8c97982a928aa01e413d82d9002a446270bc9eb148a28fc4e093ad0b7a19448b58bf92722137c3758119046e1b8c3738837098e220c3a9827b04752f2670b8bc905aa48dca1d945986a251560df865118121a2aa1dd43f0d95500604f800ca7b30b5434583090ca619549ec4a758cfe29d29b1c67f0e123e2c56f924980f20c32884c6490d2529362a38a4c9793385c8d6943f246e1b2c8848a3b14824f1c3908bc8a21306fc78786510d161e6c38486eb12a2253c5bc8b250f76179c884879506c63022884d24922125002924c7db221318549b1939c9c2f1e6c8d6943f0d965154a2d830f03fe194491b94611c2e0f5ca1d91090f2a154c2aa800d2492317aa1dc94f164a28ec5208a0f0e42410ca1d4e17929e2c943ee8e17058a3d3a884d237235a50fc365945528b651844a78c0b164a25445d98b79061e19441eb91090fb63d3c1ab82c5074e45ac67d8aad0dd6179c1a38f210d1606640d9821905ee00341988057013e021c2be89831e362602884c95116f207fc32886150fb24424a2e916b19f61bac2f39458a8bb26f4a2e89b4a8c319442a687971e761324a0b84511f1651842ee812b0bc951862cf945f9f725112556cbb316f245ac5568af0a8b707fc328923713da1e6c4f489e70e420c3c4a88957129e2de44918b250fba1f6c0a7861528b6277c2448a810c421a64325828703b9516e2a6879705be0b840069109a1e2505c2f39108a8ab50fc36581ff0ca246b491b8d7928aa516c3cd854d0a62385c1ee89d513a6272c68f872128bb1884a1d545b9af219443cd8951129e2de45928e17278e0f744ea89d3135e1c848b58cfb0fb61bac2f386151e42516634585dd0bbe06cc0de84c1001a03ec0124e17929e2c943ee8f4f1c2e22be4a88b7910420e9c8b586eb115d51568d68d79287e279c4f489b1138e1c8419d879d12ae253c4918b2518161f74a2a831589120c546fe545593ce50fc4f4872113620cec3ce894f164a1f741eb8a711fde43f44ab893d1a1616eca2a86eb28af43cc3125455a87e1b2c3289237220e1a2c0cc822316a60e84405842aa89f26cc19d89c8a87f48dca1f86ff0ca21a2c0e091ad0372513aa29c6511a59513e8fd84c928914e9e2a3807f274d513607d85dea89300346a0c5551a45135640e88db09a9241e40b8906999f048466748af915e25c41bd87dd046e3502a1fd1ad0d7e4ea20a1c14d028550ee244895712462ca4540869907be0f84a13c64b03b94e461d382c506f53e163258f84a6df0d141a4897a9623074c58841438286031226ac4ad095e135429453639496177a91bc67d030146b61e2867f0e123e2c91b91ad267303f4959d24122ed48de07e82d7215e4e8486ec39d0dae43728d6c3c51f161c2c3848a2701fa1bac92091ad23be437436b84c70b9a3ebc92250dda1ba178c3ca8553246e0e728efd26f0bc21e5436b839ca35b179c3cd895116f21eec8d689c3067627628d6c79d12a22de43dd8a28a2ef0b7495950e7a44a31aa715c62f23a12fb62448a0e8baf0e4426185e488ef14ac3c143c5810a175c328868b17da38ac8738f2108ee2a1c7c383c5004a1304a1344778ca209cc8ef84771f0d439e32886bf0ed245da715ce2b0f99409e17290e697db2fb40e08a869e43154ca0b45d78ca24d8c79090270bae476c9c845d7a04e438426485d70b9e13049b7943e9e4319449b18f210aa6155499c84c70bb6427c1268d030dc6476c3a94f21810a4d8c7908651282e46b499c943b0982131c12681b70dc649bc012875323b641da8d6c2e5020a4e6c55285e523be476c26084c7004a46b401a543b810a0034a0bc4c908a21b8428e90e0a79f42cc1268197098e1b8c14e8752a78330743ee53a7a44a15f29cdc105154a3d841cc85e5244a04dc2728612864f243c19381c2a4ef0d9493b53638ca21afc0429363273546b60af91aca737194479a8fb3006a1a2c081890f14f64e6c0e183ef1a05) (q (ReplayFast.packedGroup 6 0x270c8768261058a1e6c0cf853912a2137c47b89290df91cbe3218d4f0e5e27744d9879b125f0b141d38951129e2de45d988ad1fd62c9467d850b0fbe2eb475b887f0242046417b819f11191cbe3218d4f08ca43b43cd8951129e24545998b791fd62c9463d87df0df24a9493389b08a0f28b44fc8a3b137a1e6c4a88957129e24545998b7911962c9448e90290fb61f7c145892b105e24bc397850709fa4752495cc8f0f123e22493c927146627dc3cd8951129e2de45928c0b0fb61f7c38f83d71b3a37045039471001a197426489111cc21b8437480fd049651148ef492783fe1d54321932513fe0f1c4e1846521da069c0cf853909be1bf4493892b1de62f92992c79b12a2253c4fa8feb16f22ccc48a864308ca43b463d826113724a96814819f105e3bcc421926d85da159a8eeca29017e288451191dd0352190c6a7879b12a2253c59289f50fbe3fac5bc89150c8631ec37c89e324cf3adc41ec5f51079477605f8a2114461b244fa864305ae43b40cc83b522cd06a60d48a26a29f1c14a39507fa8c2179270bc5470aed310e1de81bb05ae0c12285c6f90a150f1e62193b8835302fc51081a91c0a1c143758615017e0f1c2a3922521ce177409384371fc122be8b589e2878f1e6c4a88915144647744fa41a9835202fc51041a9878e021430a88af035228a2457c547044b489487385dd0982292c7f041a98f36499c1e38c9f0c2a1b240ff895116f2089494285e713c641fc006865f0351219e48e882e835325445bc85bb144627d40d482c5123a385c4574225878e499c30a86c9044a219c83fc5550bbe177407d926c90cf0ba44a88c9f03fe06a648a8a2313ea00343218feb08ca05c463d8ae90df206a4433886d17cb504441b42258d92499c1e3895116f2327c30a85e717ca1efc16d83a120fe13040128135044a4e8283fc2db0aaa17940239392844b08941834e4b8332453a64fc00b0cba4a925f2d26712a22de42f387bf05d21eec5f283ab0dee098c4fa800d08ca20bc0b88ef318552f9637b8951166627742328569023e48a21e3c0bf14420f1c5144a8d8cba13242288c9f1cc10f1e30a9267078e02143648a8d18d62f9472580471fc1392e63590f10572007c0118085020e00348fc815b02a206bc3b4843106de41fc7f04be58a8e177487882b900462f2436e8be51fc12a3630a9267078e1b242f38a8d0f3625445bc9284995b0cec4dc4a8d8bce06ec3cd895116f232b466985e70a8e0ae465694770cba13249c48e4b282a17921e3d2670c2a28a4364879b129e29c45928951115a2de455f90f1003e0f1c546800d0aaa177c2ee80e72352040488e922b1c5a08fc3718fb90c8235e442185a9264a4cac511944f13923fac9e14a8d8cbe090c78e871f13c629a44e78f3b03c64fea1e3cabf21e21b2415c802303760f1c2aa85df020238b411f8a8c878f00341e381aea8ef32b40d7800c92533bcc49341af835e090c13c4539947627fc4e1864308ca43b43cd8c2b033e25444ab85390a6e20547798b331bd6232c494882b0ad21bf40329476a8f7004c25854758cba132448852678c2a02fc93386eb0e0a381493880fd0f36254448a8b7923be4ee451951df8dd61eec3de85e70742477a9dcca3b23ba27fa933c0bf24ce28829cdc4c12165499e36492670c2a49c4122802327721854938824528f200341db9026a4cf1b2430a879b28ea253c5929479273649bca3d824d24cd51ee3ca87910dc61b9c38f85db0fba0f5c1cf539b8c2a51e4a3d824d0496499c9cd8613098251f29cdc13501fa1794263800d23970b949cd91cb006951ee30a947928f6184c26090b30dce1e44a3ed3bd0bc951ee07e8137073a479681391e4a8f319742648f351f6611e29a1d34321d947c68f88024a5ff0b5c97f8024a8eb0ae451182450046190ca3a53b9835e4ee2a3ad24128ea27d2a3bc01309b212c2a3ac279033243b2a39c3bd057209140dd8278a1bb0b5c85790dca8e3153408282e527362e2c1cf862d28df092c01a4d9d8cbe0b8c6ce546da16636ec2609240a8d70b949cd448d8e561234349546983ee0cc2a33c1cb28cb0b541a7832aa8c70ffc1fe8034a8c342cc9de46c9817e1b22938d22524e1517681089b0a663179c91287bf048a0e845fb4bc998d643c45e48fe123f24cc2a2ccf6f0fa550fe4f1943b87563ada9ccd0af05ae4c661cc839701fa442a13fc2810fba09fc143820a9263197449851ad83a61cb4893515389be19aa3f5cadf05aa0fac86087eaa21709140124feb96f2245437b8feb2349385e3218951122a119c4a78b2512ae248c89a8b7916661f640a786930a0a385c3125029875e442a665c45319960602739c26722a5385e3118a6114fa33ce2fa8fc30f7d119e23386f70cd53086954832c979301dc7f043c59792308205fd237017e1c1c328868b078a33cc0d981bd23f62a1c6fec4c11b6d33ce91b80bf0e0e194434583c527520f2c610c1c1150e3e1a5e4c2730e0e19440dc8f6f098247ea5b2c335249239ba453c9e914d227521e2c0bf0e0e0f1205fd237179250ec45380bf179229248d689ef287e290c5238a3d246e2714162865119e61e6c4a88957129e2de445689230b7a45ac67d86eb0de6441c7908f3b16ca1c7c39287230dc608dc98c9391028e046453f4b65981628f45088b65184237f2679d1ad287e) (ReplayFast.packedGroup 6 0x24c411285df27c2130455f8613026e3902902c1b70d7a2882883ce4d05aa062c3cb90b90cba4f827adc0090161386e9e589dc9b27168488e8224992f151c2ff8d9293831c649754907866e270212ec2cb1eb63222112c5dd240a17920dbd497017e4e5c68a86cb220e06dc2a98555001a15345068795148a525c3289237147202fc0d9868b0912528c38f874b0e9a1b4c01a819722da072c4b289210d3106dea4b9237017e08948788a6d0bbe1774260825d0e9a00d408080f7036d097605f82250bba13042ef8a6d21e2525c32894b31f1603dca508034844b345436580bf220e50c43a5874d006a04ec38f85e713d62914a4b92371a2a28fc51c87d70b7608944fe8e1b141a127c29984891262325c4e093ad04ba0b144b2895f0a4a238443288910c4e2a3c3258649120d325e32892e884bb14cc4f589c1275a0b144b2896711c2219449e8c971f122a3c325864904ba29e270dd237044a386aa50c3f90fe950c6a4b8d15017e5284a1894b7806a0fec3fa54318ca248dca4f80bf07f250c20dbc00d004a06dc78745d3950e174c38793daa96b43c49f885dea96747e458b54b18e3606dc34554af83821a2a9cfc1bf273d4eae2ff93aa820f00c400484c3020e1792a56cf870bbe09cca55c1290049441e88380bf272e525a6cac7fb1b29454e26d9152a95326ec32189bca94f06ec9974e278e96389a903c51d240d52968789437957e4462886c26714f5386e70d8035157e17742ef81592219441ea4b94a3145248dc05f874b0e9a345436582252932386c24f89310f3625445bc8651006a45b434581b3001a155408085df0bce441a8b6c6eb1f161b443dd80f70bce1782883c0bf07f648dc68a86cb293219443df87bb07421bac883868b0366088c8fd8429098205a40124de9837e37a43dd4e1b817e153401a94372232126c8b68e1aa23313248789119193d08962a394990449528ea4b80bf1a2a5284a514b17a7be2c5c00654318d960ac43289237152e184c098812b026e50c421485e50dae441aa51d4910fe952863288033098e527437486e1049e064c384800b0a5e38746a2849ca93f18049128f8b1e1e099c371549d898e2442a3fcf8b28fd526e1fb87f4a93306f478754979a2a1b12a4ac4c71291524e1b181b106194e3e1b1938e952f130454b549187f2523e1fd8034a91b0adc214548b804213cc4945489880a0034a35c55528d5521e5548034a90b194479a5483838248945ad548198d63f840ad9334a8ff19448ed86e328f741b4345509b950e1c5c84d51d5898e475268ac0bf100251ec68a9219017e2004a3ec7430fdd435e16583a721ad51ee05f83fb07f200d4a3bc8011c5551ce7028f34a8c30b2c47b544f868a25120e7c5d1039d50fe532869686271a5c1898842a86f18aca0ac15f02b644342f253fb986e45aa9e1c40327733674006537da6fa4eae2a385df266a15f29d3c9b116a6271a636c65d099231b29c9c01f274d089e1b480e5044e0c32498c55312614dee037800ca69f028400653318dde20bc82d82f51de619a42b3532ba7a63f82992ca6f0c0a2a143e852ff8c0648fc3e74ec99d2e3b22975c6030f9932563218c94a54b14643a95267860a1e54708c3cb060a0c3416c83cb0fa61c34537870f1c2201cc8efc94d27a5384607e8e1125fd47761b183cb0bfe2a1c30281bb275506063e9934f00f229ba05fc0bf03021b128eac91124e1453e9069224a29732944ed50dd840228927b2c65f032d3c5e096812f060d353e5058201141d06060c08a2a99971e0c7b286e499373bcc975880c991f11f45e94be58e064e6a5e4c2e307392a360b18f16925f0a5c1cc49298bba326c2f04927924a228418e482d8bfe30123eac53313911de638b83cd0fa9157e48a8bb30abe23da3b5c363037608aa364c82d28f50bb617688de830331540c0450786ae0f1e0d49436871b278c16289b88303060451341a985be452a0c0c0bf14422f1c0c083c703521b24283879b12a2255c491838d1446255c4918951122a1f7c1eb85470c86332c5ad87790ed50e3651187df07ae2f9c1c6876ba78e283c2448d8f17a6021c0e590588a0f06040d483c70d921e6c4a889571246141c5118951122a1f7c1eb87db0e3e190c665876b14521de65f389e3125e26e23b5c5810a8e4b6c7f0807f27a638142608bc915be39ac5fd4507a44a1c140428a23244a1c143ed871f1e3a18043ef83d70a8e190c5f38a8d071a4f1c00683570c1d0e3691282510bce2de47f5943f0f7d06065e383c703521b240c08a3b0c861e6c4a88957122a248c66585070fb61f7c38f83d71b3a003408282e528e23d84912838c8a0f151c2648a8d01fa18042f141818a0e0f1c2a381a9017e1b243ed87df0e3e0f5c3cd895116f21dac0c08779071b151c15e838d1c2e16dc1b79241085203547f047798fbe0f5ca3887db0e3e2de43b58e170b5a249a1c6c703098247fc27a86e5071a1de4a0a49279b3a151c7f08efd129a178a3b5d2250e0a4cc2283c3c70a8e1b2405f914f0a0e48940108703098247fc0c08b5b0f8e13d42c092db02de1dac372937b071a2fea397c4891ce106060c084371ec63812283d14f0a0d1bf616e83eb0a73490498c4507a44a4e6497f802507264e9c86e8180878f289c0d480bf0d9207fc3aa91dd0a0e249c51085070c861cbc4ff83c713da))) (q (ReplayFast.packedGroup 6 0x3b2431f8e4122ea2bf4361825c9d9320241b3886502c605840ab8b8d086245d415e825c9c833b7458590bb0b6a482c720879128e524e649c88649c4b0b2c9184de3a8a6390263fc1bf17e91e3e3c78a26971f0d74965478fa9061e3c5118a050f1224e43218b8f0c2a2e8e5158d1f14492e3e1748a210d7a53323c2c80906e20af4712863f02c6378a276c78509da1dfa3c7ca23290628144f189f512721e3c30a8533144a3b2451549398c5e18c43ff8f9700691e3e4f182e90f1e0dcc404893904060af43618e250c7e058c96c49398c5e18c4a3e80348f1f315430a89f51746281476e82c50c2a14cc4c38a291442019474b83a70f1e210c475889511ba3c6c17b8b8f18fe022c2fa8938974728144c38a29139e0e9c5d1514ba296264aa3ec3f90ffa51f2602c5e718091e0e1378782a963002400582e6a84700d416f92d128461e5aa41c865144d4b660b584309d931c84764406780ce1592939c6f1034e2b9a4bac5bd12e9360e2a68d829f3b001c7ce46758cee19d23e5c7cb1b9d482e1e4920aa3cf0da496c45c98a6a1722860c54324e53c7e17091e6877f0efc8604c5d9e3e3172998c6f1266151062a39482a39704148e5507d869e41f25b9c34316e53e761708f9c8ceb193c33a54298a3250a293ec3ed2881457e32d915e8f971f2c93e521183aa4842905c01f2415424e1749092a93f1944a4f544387da510a5b2cb651d094dd60b19374a5c3002c97052d98a8a4b62900c00b24013fd61628ff49db7317476d53c38e9a4f0a3b5c2b70ed5060e3258182a6ef1c5c9bb512f858a44ba9c4d38921e14c5e16c9316a4e709dc9394c918cb6324296dc58125b5399e32a8e66a3ff151c8ff4f37868a3cda860c2d5218141a620b906883e707cc7994e638cbe398a3bcc8070ef14d2632a94b09c2f17fc70b5341869e4d22944c51b268142de16c9288a10315d485b4d0f8c9e343a3bdc1510ef5166e2cd9080a0e31114838454384ee150a0ebca7d105e2984406872503ae1a52a63c72314c104f609e80f0a90b1bfca4254c380762232432d1ef10c952fe3288707294b1a14a0ad4c30d0d0f163288707078a1a1a79ccf3913a5144e3c385130a59371e6e389f0a13b1fb43f88e2b0e86505283ec1bf265e3f462108234928b42b40df823504620ac40fe486590ca25140db854d0ca252943cb8ad9031200342a68053009e2e2c7e84865940a06dc4a2886506ce42b483e865128a6115484e507d93c6288c4a2886506ce41f4a5f8a250e4253544b88921036e531c24493210d31534e0df932e991b14fc64650ad837242b2a5fc1b710ca0d9c5b18a2aa0fb06dc57e8864a08713bc3424865945228144dc81b7128a52fc58a87ff1dba4ea451589e3144627d40db865108aa21942f390f115b206cc0064865858a14cc67d8c3312ca4cec82188e110ca2eb454786490c9620424bcd07d12f152fe51489e3140a288ca6991070b7628ac4fa8533139e28944dc872107ba1f744b788ad16f225c41d388290bea17cca5f54d594d2273aa69c945036e5336a6694d0a97f163c8b5882f10b221f4a5f54d18ca21bfc342868726ca19c2a67c6510dfe1a143439365038206e48fd54cd8ca21bfc34294cb8d0e4d940de81b323f5531e0df8651298d53260dc8ad8a98f485467a8ad90f2a1c2c88c54c58d0a530e9b294b3a80e52caa60c13102c952fe44d82cb1b3221941bd81450136076c8e354bd86aa1ebaa5dc34312d125168838944a8b727dc4d989fb1296266aa0ac54d282a00d24a2c945240b28a48a0ca21240a288a6c1c2d50aaa154c81d87711b052516a2d94bb066a0dc41ad8a291442278c51589b91342273c990894507ba4502a5dc1b715f552e60238127010552ce83686e6a947190c2328b3ea92f13cc2758786a8b706dc57e425d9442278c321825c996f32dc3d84f9d815a42e259fcb3f0ac508964e289ad1c663e720dbc22523de06da9d6c1b11b0508961128a229fbb0cdc1a1897c844b4eb411281b71fba1b049d45449893a1482a18c54d0bbe177488e9368a7ef0a6c0fe53eb94821c8452453d980624fda9e5c4f30e393c3e0e08f0e8c77195431d4679a7d628d233ac6790cea4f6213ec2d5005e0fd40fb827c844b08949d6d107036d462616c9188844b3f7411281b7246e3c843289237275a516c97453ad8f2a4e5e1b38a749e4319443458f2103725122975d3e1127d4816512820114553f765148fdd036e28ac883c7ff0fe21fb41fc83fb0e9600d286ec7ff18913f7611290dd1441089651181b7182e0894515492780fa0db42d88fdc844b06dc35e8a21036e089449385ab1b25249e4f181b7101208942a38c170d861af41018e411d5228144d084890c86261c4e783dd03aa3224048833d124d3cd647888d49c970d9c56f8be0997f0d0c65f4be188ca2f841608843122623745748e4b0acd2f862328307060a015c0cc8be08ee306140064225836e20240db8c170d86278c10181b7240a08944f187710c861b0c12ec9a1140a27d44e784890a6609723b8c3670d861af458582d51c8216d43c885550aa6360424e9107098e1cdc79a87710a41441e16a92a92799364e2a68d930b4539061aa9106844b06dc35e8c170d864ea42a683671c9a441c112911d0bca17740958abf1c0a071464f91fb001a011c97242258a9a39348cf85a926d2) (q (ReplayFast.packedGroup 6 0x42724a6c3f10fe1219604e85950c5621944a692ff246202742ca862b10ca4bfc4e08c539ffa00d24e0c03125b1253604e85950c5621942a689c128563ff44a693c3006925362a68c03204a0e445c5482392aa4fd22cac09d129a219431686290a9a208c7908809189e309c9d483671c9a2bf46a88595006a332c3c982db001a1324498940709e2314a665cec9127e1ce415a800d00e638147358ccb052e10c2790d1ef10464812606ca430dda28d249cc9bd138a270c8e189ba904725344118c4f12721af4a684823813a15343288797181a253441193a906ce393416d8fc9246e3c847c5867f07920c3409a91de9f9302744a68865181a1534328879710464ea47e482db1c9a0d9c31487b30b2a0034264893121c211b43418adf061a42049e94fc986ce306491b93631e41208e8f782c10ca225344328615013a0dc46eb86c10b5e00547159445056208cc11a81cb052a0a740cc86e30dd63f2441187bd12ca257c4478b2507b628044c989c51fff019417b4fc9947629244e189d913224fac9e383390f0d30368f7809d129a2194316862906b630347e48809184e00d43ccc2b507e61e627e4c03507e6183c2e0800d1d921974264935f213625dc7a5c021003e1c72606c35b013a2534432862d0c521534328879708aa0b7c6069237006a00341f984c91262167c7a54c0d981a02742a686510f2e0b7ca29835b129a21943d98ee90b2e4d94a2283f31e970cc414a8d5d853a1ba2606c09d06b625344328dd70b2e517a4a6d1ef1f9202742a68c0d129a3d2c6ae8e9d001935763168629248a51c24a6c09d0a9a3ffc74e894d0e0651e40064c0da3de481404e8fc923de1534a158d5d20fe300c172894d0c5a18a4922809d1f9247bc2a6942b1aba41fc60182e5129a18b43149241006a092c006839b09921744606494d813a15344a69430a04f0ce46644fffa8e204141f783ed171600d24a6c61301fa25342f24fc987d60b741ad809d281a183c2a68d4303223b2400647cb900a1f2c8c64c55814e0d8462a8ee09f670acc0f382329e9b1b0c725492f925e0e727a5c65d0992511439c8ffe9da702bc01a4ea1856608ca74ec2e31e9535762a68651264a1bfc9b28fb31aba51142f24e4b86ea3062715c6c106d625126d6c2dd07fa466a562c277158930fe0538c3e998713c423d4c55977a0cba606c65119de49bc2f14be5a9064ed23ccc431085604bc0b7409d813a28123c3ccc30fb9035675087be813b288c4fa809d1442190c04e8a210f32097429987871c6203545f28c4f038a008c725478781aa20243cc825d181a51f47158786981b288c4fa80d5181a027462a87550a6626e45108a2b1452273c32182c311ee210c43a8899123e244c62789a12642069419b91ad1212082c18b848d07ca066a627c8091b5930363cc825d05ba0fac29c870327360d6c196880916163b24006809f0b69035604e879904ba47bc06a87ff24623ff43c3cf4d0069035604e91ef240902763cc825d189e1e1c718836701aa3b744049443038206e4a4293250dfe3034006809d006903563c383670f32097416b83b5060e38c40e08db31da61ffc9d783f11f92035474e4ed38f0e0d9c3cc825d05ae0ed41838e31038206e41da82d720fe4c640128a4b07de0fb409a80351a2f131c84f85e28f0f345c35e8651290a1bfca6888090d7a0af477287869a2f1e6412e8d170ffe0fc47fe8f4d1b93409401a4d1793ea288c515879904ba41fc9208d1726320b943ca8dbb23e21944512800d0e42132481386eb1f1603f42f185e50bce18546734d1794561e6412e83ed07de0f5c76985331b924cec4dc89cf134200d44b882c3066e13dc68b507fa60241fa769ca2b0f3209748e982e505c61e543288ed3001a185426490270bca49be07e8f8aa3a728ac3cc825d24de194412681b32602474c9e7526f989e1e6412e8ed30c2a41fc920931907de0fb401a84c7213e49ba83fd09f20fd3b4e7698a24a6031c249cd51d39f1649048e9526f8bba179407e8612a3e3313c514502789924f146824dc98ca20fac16e835b1d921154195800d1b9251b41dc8f8a981b11b49c09398859f0b3c40a4be585ae197c12691f126021cdc01a8103073a2f9485743858a66303204ec1050aaa0b5c018809d24de0c0c8138e07070949be082855500aa39648e5409d80de027402a51f18e72092c9804ac58e3a4f2c5624385820a155416b926f28d617941c284c123e14d7e2a984c919de505ca03935f233d536e32882d7037248d2a6cc01f03822b6aa6bc36d299941fe32887090982501c8708cef26be327483f54cf8d820dac90a54cd85ae42bc8588307038201e401254898d16021434354838baa0e6aa06c2dd065544262459108a7cb024c8a253258d7a1e3a7a6c631080a1fc24e0c7f71e9a270491f52ff8fee4c9497f87cca5b310149f24ffda5b20b940828ffca7cb040c68193c3805e18c4a449347899211e296cc74d04964f0c32e92cb89921ba2918c62f204a131c3a58ad1213e4d1c2f28abf27960e4c372509b957e4f2a84cc8032136426287fc7df0fb60f5c38f8d9c9d93197487f4d4f9a9e281a720d3e513b1389604a940c9747190c712484f8d8233d212ec25d144d1e3e328884e84bb1e3c12e49398d7a533a12eca23137224e412e8a0513ea219430a853317450976404893910ca) (ReplayFast.packedGroup 6 0x1d4451144a9801a151c8718fe0812f0d4c19640418f36253c60589571246232c2448d8f012e31e42548891008202543c484fd287d21a64348a60a133070431d8ccb0ca63f8e9b5800c9c2b0adc70a4e5787e238fe40087f09c2f005c06d4c978ff6325a6b6c07d06192aee3cd8abb234913b63a18801056a13b215cc2b9046a09d43c049438ff635b23a8c751128618ac71f8e171b7e195c2a38a6d0bbe52040ad8085154938fe3a8862b1b7e250c9c485471cad250e3a286570c561e148ea94868ea31d444a18e1725fe250c6df93890e8a195c2a38a6d2902126404286a69287151c54887450cae18bc3188943255a38fc24c940f010a01247f04751a5fe151c3a88dbf2712395e9ca8dbf2902385e3a28dbf0cae4894a4e91e1291d1d4690c93230c5e18c43a886570e8a250c90c92ff172a151c7f184991c2e002426490990bc6008472b4fe3a7a247c270bc49908863f8c70b40858cfa02128f0c3f923c14c8e4009088a55b18bc31887510c9e4c8c23792ac9fc7151c944844308964f4c7f150e3a1c615da992c64f08de50ac85387969a7b05ac69e53238c6218bc5ca864f19961a248f894410386486456a81e91d554bfe2a38a911d3a3ff4172919f001a48649a352ad8c5e18c4703528f85be4c4291bc4070fe948c62a393950ade43c28cfc547233d48062f38578a33f18bc3a584c723aa179432e93bca2c7002400582e71c91453e038857a949b16c42a390c500fa0db48a785b106da293404287b28b0f25945bc8c0f0b0e39c28aec4370dca3ea621b90d50dd139f62d88fa8978318bc5e04b958ffe39f47cb80350c5e2e52848cff309121e24642508d87ee0d6c74d4ff38912075419e809122ba322273ec7ff0c624232706c7492121381e24c91f09ac32b6477481c3004611ca630c1eb06be4ab2629d1e5089647c25f5c09d1cfa02125c4d28f127d299e3a486e8820f17942ee812b020d14e604e81c70a7218c42028dbe8ea3002c01a84990ea2399229cc1c70a7224363178c528a73071c04e8785121a14e49af809d0d66195c486809d038e1e1401a81c7013a1d3c84f800d14ce35848cf490d813a071c3c28555020a2e223c2c40323c114e629c8035121a027229cc1c7013a195c0068539154a478401a45398e9e124c35341c7813a195c0e3429990122c520e3c5390532040c0b181c71a06427a0e3c539053202740e386b70c5a1e140b18103005e350c3998d031fe50a6604e8539038e1adc9228299158b318401a4299813a071c35b8539248a47c431f8495154a458c14c800c838f14e4562810302c6340c84f8539158a058c0818d03013a4c940e386b30f2e0b94918800c838f14e45628d4302c6040c6818a6b02ae0584316809d038e300c172800d09921f1c5f584430d121a147748f8b0a860dc483b84290da638325f5d3250d5a4804228837108da375c92086130b6a10a409a821b01b5071e29c8ac50c5a02740b19325006218540e3847d0932112c3e385e7157e4f2c370871f246d071e29c8ac502c6040c681809d264a1854353871f038e00341728beb1c0e1b741d087c70bce28a492dcce91455071e26481c708a133a667487daa46f28ac51487db12e225bc6078b79246e496c5104ac58a72027456285530aaa1534006890d0c7d2b168f78539013a4bfc3598ac526464d7e4868034a647027429c91ef25fe1acc562803523de1acc56286bb2616350c0fa52ffa48a47c431f849527751f564e587d50b110a6614c8beaa48b146c28f86a6a46f282c99185889cfb13c473e523189921f1c84d86e1010a1a7c4984ac5a0a21d2412586e90bb2132456291c2a39718fc96091f0838f071c3e351638c7e3ccc8f84299852a0a643545123848a1c143715099801a13244a44539813a195c84c809d0a722436263874715a1175e28c8515192114e629c9099213e24343cb85d70019426629c8be587de4912552d1f1177a2b5c3544a87925e472a486c55522c514e629c909928d6027435b8657121a1cf435384932771243604e86b7121a0b8c3998be4921b426404e946b246e381400680fd213e2d4229cc09d264a51ac552890d0a9a14e401884970b4216a42d79123016114e604e9325154a243429c854d28d6027491b909b0bba43c436893b88a731534992946b25fe14e42ef490d813a4c94a358aa5121a48c49af8a8694cf124c533535f8e8e36747628493001948c6486809d264a270429c909b246114e699292370e123e2c29c80fd20ee1e5436b85e4a64b1f2c937c8051701243604e926f12192a9632b809c921b4c949808aa51382154c486809ca64b177c0818aa5013a43c44865301900a463297fc7971a860b8c9609368950f387c543909aa4df2a943a390f1277148de4e09230a1b71e2486d5231a0a200d2486c499121a503a5f2c6a903de0634a1a4a878c0648fc543860514de09145f251f18d5a464c35351e58a32145435351df8d52147435651d3a45638143724e419c8226428e1d1e5125d3a661618e9897d70b945f5519b9b861f7a8b8c275039142760058ee8a0ff19441228f8b0dcd3f2600a82348fab1f544e54a8b8046139c5454d4f9a9e2822790c2c322e139064c5898d04022622665c68904ea1a124e9c9db1c82274a4e0c9c1020651ac681800c938300bc018934690cb0dd46eb409d813a165431588650ffa)))) (q (q (ReplayFast.packedGroup 6 0x2de447b892314e2302c324864b05a6076c392875085a716f44a3897483b70b2c6de9109191a1d4440681db07b2024c18f41d79b2a23a402085cf03da13ec4d383f71c7e1fd438f8a050f3625444ab8923144627d44a78c0b2212278c2998b79122a28a45108035144a190c09d85bd1a26119c47b8b010bea0b4c0eb44fb940a2c5c474879b12a2288c27d84fd8a6613f258bc5cf03da2b56a478dbe938306340fa49a7a59e36fa4aac74b1ad123a61f888e892872a5c30948e991d207b44e085cf1b9123a60f688e8928306140fe48238676208a486c833105e20543a880931e05242e078837e920b01bc9cf49038cb624fa474c7fb129922460df83690609208e1619226812f0b5404b47f394a207ac3be92c915a91df60f58eaa812f028c04b475190762034049905e8db334c484f463188ca43b446f819900ae4032317c46511bd18ae2328a308c4f27d42328a208b9f07b42e745d98c9e476227ec9e31442273c321946089db2b6c0de802489171d3491b425d8aaa195c37192090f8a51320f6d21903da010404e825d228509ee32b86bb1c190976020809d0cae1d34317862b05360a5c6fa91b70dd107b63158a0504f613ec7fe862b008213f412e86150e9a40546ca8ffd144628a44f18a250f3625444a78b791766302c6438f1b08fa122c04381ed17ba3ee4276896d250a26e44d086f30f7217d41a28f5484f718ac50284fb1ffa18ac02084fd04ba09ec30a8a23139e278c165879b0a6625444a788f71816192c6438e251e3513f6513862b140a13ec32b874d0c2a13f4798847d11d2321a27ec79b09f614cc32b8d950e9a3ff4318862f0c2a25444a78b791816321c78d847d010e39946fa909f052a1b8c37486eb09921764a078a29139e25b465282db2542261a27dc04113e913b6299879b129e302c01b8f71001a237c229893089531c1c7a080850d150f56215843124822b7c13b812f07a9118e1658cb2878b288c4fa8dc1140907b620381ed05be0cca159c2b320f10ef601884c7235d079e0f3913a840f26447dd897e820f50147f4897a8093012400641018372428a055c3f90e9a1fca020cb95144e12a43a88b9500821cd468a80ab020e040432886ff290a1e3ca6c8e0928962c5c87341078a8e00c40838601244a17f47028f1d0a5a1e04132826f04da29ec669800c8157010439a84a901561fd2083d0f10bba177c26080f71c0a47e2055c0410e6a1d445ca8d150156041c1fd8100820f194437f94851dca1a1c371878120da0acc4874101808251dc02080ab0ea22e5468a84a90e6a4df430085fd1c0a14b4400877c815712a472b404189521d442a3889101560ef40db80411b2639342d683c50f36255c4918207020e00c414281010bce48942b781fd08c61c7c411879b12ae248c00a84ed145e2754321876b198a269a276cd131441118e1fd8db0840f12a43a881b70a8e39341038d930b5a00540838031050a040491285fd0ade27640fe94910ed642646d889ab14661c7c66343c589521d440db85471c9a081c6c98a371476041c01882850bce48942fe856f1a264264516410789521d442a38e4d1b2600d48cb8a6d17161d2c2638107204a003430085fd0ade15c46a3949f08264e3c4a042078a8e17fca5a84ec808302ac5ca84a9077a1d440db8891192e0f1401a810102761f5c27e85bb08c61944020845328821a22020c9cf144a278c165879b12a22de42de8957119622b45028207008213ec2938627120a242c4818a7d103a25d41d5811907b20df2080c4a90a8e526c16a8f691c924ba400686d902021792231ca250f36255c465895116f215644f185bd140a288424486ed1a26118c3de83ab11fd208e3288cca878b2e5425480ab077a1d440db8a290a8e17fc1e290f1272a2d6a1dec0ab095249c41de802305ae0fc498c40ab912224344a18e1d12aa1d2c01a879b12a22de40558a28850b43c42ef849b02b22c72055c74b0ea212a46c985ad036e278c142865122da02aa142d231050a179c41142858a8e0a12055c6850d0e461c5f9846f031202ac0064f5fa1d62fcc34249559c3a1d4448684a91b2616b400a8943036e22442a3949b1b621fb41fd8415082600d43cd8a6d171625442f386010ade4c245bc947f000e07f411990df145225547af4e1d921a250c3a884a91c3a13f4514871f036e15642dd8fcea33f28145ea8a209f9f1e6c4ab892312a22ecc5bc8a0512da28941c689b9250a3f3c5ea86eb0f721bcc37a86411442438e34388ff0332048417b4e1d921a325c2548891296d325e25487510a8e29b426381070bfa12742978e1c928712a464b490d912212a4938890d07e20edc4e08dbb233e00d2486c5ff0e1e50ca448c4a90b9f1d34a5044ed8a8e17fc9d590f1272a11c4a568f4089532e545138b950ea218c431784a91a2a13b401a44a98c6218bc01a86150c562e5427e8ffd128628a43a684a90f3625445bc854711222d6c2f392250b9e1eec11f86eb0dc922462298a051b1e01040438bdd139d12a6318862f006a185431584fd1122250c514879b12a22de41fc874d13c6243425485e7293e208a486c45312b628143cd8957129e302c49184891b1e31e402080870f12273c34b81cb1e760cca254c7510c5618bc24f8931172a22443cd8943145225445bc874d0c6225b437593df09512246318890c89fb) (q (ReplayFast.packedGroup 6 0x380e1228d88877b43bc342426b87821f441de826b008217fc0e343bd87821f4491b82d7000e380c00f813520c109ae1e087cf0fa213cc91b82d720c609ac6c48025077a04d40c39060a48f0b5c1e092471b71494603f8a6ea46f0f045815231918a488633f9248a4331ffc904cf97232e423e8478034a40f0f443e751f9a05207b453e48b785ea0bc408f8263116d344619f81d5231514165f3872b0a0a1a6257ccb5d0405204e383865110251a56074888c862b253c53881d5067e255c49186950f160c5c6058314904b209468842558702366412a823a956f2be429d8c790912344430d8ab68d571ae43554d639ac61a6257fd0350c322bfa8f0c53b0c32347a5a7c6c3169d42460ea8337058602448488cb5996a45125ffc6bd17fd22c637591a48623024c18888b0a3b3007c12292089d6b15ec2778d769283250411a4ab781262adc34c86970e4a3ad28eac2d524290476886811d14392b1605280a1158a003286dc59f02c247c2858c3a1201540be2a28a909f3f0b5416c8c69258242c2526c805149927ce1b586bb0f66437c2d58a19205e27ca630c6bb05aa4a7c9578c6093e727cc2328a1d1fd2436c6ad4f1f8c9e3e7c7624e6794a212540f586b50c9e477c3be8f1f001a0b7c6cb8e671da541be277830b274215d43064c438aca2802496c543026e197434584ef088a41bc01246fb8a9211bc2be85430d1517261b18c428a032de4599853520161eec2b18263023e137400e892d166614d42b184dd08ca1bea001c003007617246938501096d2c062a28d350c761e5c692800d08de269c5804a4d8a8a16c464f8a4d25aa4314277861094bb1eec52e8e90a36f007c30851af8a6a453a866c2d905b64b0449b4ca19942237460590cca30b46144754b89927e01145c451838a2e3c0a8b6c7910aa6155400681e51d8d453e4fa91438c4e158a89dca050a6627d2719c619190d369671980411407369450189f0a24340242b3910d88ca28ca875cb7115b136965018da4a1bf1adc57e47c18fbe25c44b78c0f16f216243e08a0e890f075424387230d31134e3dd87bf09a6045c91450b182c21682786c5450b4a16840b08f0ca14706cc7a04bf397e6480a84cd23f287939f64028e7ca0f34f9c0124d9f8b5615146cf4e7d8b5615145b887b11cfa1b0435d836b06be020483c8d9f9b3e2b7283cc5ab0a8a3c345f9c03102c22fcc9324f0da40602c42bc80090c0e11d2040c5450af60204022800915ba3c342d2505f8b62152c8a7448f8f9e123c3e850258dde44827fec0a726592a2654484171dc1246e0e080249227061476348278586244c48d8a71104e22548a2820f017a0bd267cca25144633e45154fe9a34628a27edc2c3212d3f3e35d87ae9e3b195c783c6bb18c135767a28d5c9e07058431c4ee592e21f7a732c7930f2a114272bc7fb07f610b2713c54f0b4918e631c80410c7d3896279860c817f010405f4e1d8f362912501c5350a66280a6e4ca27144a28a451091a31a2537060f482b1046536c616d83069b2b00cc01782b104662ef42144d9395be4b5c0124d699a9e28426a9c0090171345627891fa9a03057c2054cd3868e0b248c1466f833252cc320866e99970d9c73a4cc7a2ca005c64fc07f06da16c491080e4992f14d450f4c8d879620143e74bc181424af25cac3751ff52d9616b8307216201fc13a8024963b194438394bf163a147434f8753223a501a58ec6510dc21b8c225911d26ca1ad43458187121e4b042a892e8962f1e4c9c64b018f2a3c1a56ac9c722d626ba3f3c18f0f2a1e4c8ef86a90e921b443e380348fcb1f943f3816494db010437481931cba47d4019802f24a1269e3288f8b0d1607040dc91fb12eb1394012495da21a327a4aaca0108ca28d2315c62b13f91dfe382895d0efd251e0e0868692871ad467a48e992fe3c844d8475188021fc22e7c2a5107513f68798d870eb507b63798fda812f06e4a444041808207b404b8d53013913eea2d89dc87b31aec64c43bda7423402142c44b0931076e19c80d4812f07b40ed8097050a481c6ca854d00820f645c58a6d0ca20ef407d894287b307b404b81db050a481c3f688011b6236542a68041098e29b455f93cb23ed0a160ed81ed12a9076e0f680970b9e00d46ca92d9162e076c1ec92d90a9a01040528b1d050a50dc24d41db812e36540f685cf006a4b6458b83fb1c7e076c1ecc0410b72364a0edd2d90a9a01040528b1d050a126c0ebcabf2796327a04bca27012e40941fb8a0503da23a46ca80970e96173c3f69025082a104c0eb81b7098e28a40ed8651293a389c37486eb20da3d148fa822d215a3a143cf8951040f2de44b641db91d2365404b81ed03ae1d2c3f6880114521e6c4a88a2309fa01044ee89c913ee27ec16586431a2623dc2f3853114d9075e0f688e91b2a025c263874b006201042e78dbf0cae387c5e08d6707ae527437486eb2916104c208841720da3d148fa9495004a1aa4755800703262d942d98017017229d43cf80e31af2253c53889cf140a2a7c103897a812f01046ca88e90b9e07b40eb81db07ee27d451480350f3625445bc8097250a25b41c689b90bce1ee48788fc71e7636044c34097a8a60d3c04b8d8283b728142e7948f008223a46ca8a2903da173c56a89f5144638fc29989e3139e00d451282cb02761e6c4a88957129e) (ReplayFast.packedGroup 6 0x238408e440b8042007c1e4807925e61c72022c3630796011449d870d14de1c3c0b6807924ee0c34a49934105ae0b6c0068c410ff61f1409c8d6f085248b40ad840b021e13245334d6f8562088c1108c5302b2036a620c433085a0ac411182211f5a314a5ccc1e9043a34f401a498fa5821abc6b78bbc92771e4c32c865b26f63052022c363127631041888b99008a0f2c1b18e27061a0c1ca49934105ae21ec00684f323ba364c0988433085a0ac411183d718a6395c7409217131d389e0228311252e42525cccb9903d64a7c95192b91f8a02b494887470d5d2e6662083111c4e3e7c2dc8b989f3f01141e5831106c642542799297061a0c1ca498d930f264b0409886ad042a10ca713c36312770b6c60a807314dd09764c9834113b50116620831106c624ec2dc804504ba2e64003800905b6154460a87970d364f8a5ccc3cb06c62e647cf8305036200349608e269f3f1e5416c935c97330f2c1b180b102be054c2148223060a1e547cf425d87960b5494f932f015a06c400692910a9e1e5a022c25d253e4a8c9a08045207109763fd8c41062224ec1e5836304ba2e64740830d060e08643c982d7131e3ea43cd894f164a302c3ed87df23661c7c1ee86af08fa1f525ccd4b91731097649d87c50ff60f2c1b192670362086484f87c5249a177426486d70da20974006524d9c9e195c3cb930b05b600d400684c90f8d2e665138e811f521e6c4a78b2518161f7c1eb8b9923663e461ee89ce9c2327541a0898c927738443e283cb06c6195c5378f9100e624ec18287970362153c006493b94de1f147c8812d00e6195c70688070ff631041e583630dd61e5416c82d705aa00349608c530d4e1c7c6b7842905464c7449d8971249a1d74453524d8eba290a6b7c1631add3e4632b8e0d14de0f2c1b1830d060e524c16b82db001a4b0462986ad02d208549264e118f8a1fec62083cb06220d8c32b8a6f1c1a3844186830729264d0416b82db001a314c0b4813902b603dc2148e81131e08547d486a90e3e3382708c3111882195c7068a6f0ff61f141b1812700e604b4930879505b20b5c16a82fd001a02d470886371d02263c7d48c5302ca0f5c61c4c538cae00d46298f90a4c329bc0968073024e195c1888c410ff60f2c1b183050f2e06c484f800d1d02113435386ad0da607ac10a839d0852263c1eb921798723ea28f4c64f24293ea64c989db142228041a080911945310635d8e6a862331046e2870d062139ae4028b66982314ec60843119882371427884f3242e2cd41b186eb1f520e841da8e6b001607940d8865b22de065c92886d323d21e5c2a3854524c200541158421081e32ac18852518d720af4116521780ee152c2be4fd186c61aec7e88b669f8b4aa49514311931e1e6c4a8894f16f22c9460587bd148228cc4ec8a1d141e29249e38fc506213ea66208363060e0c1403b81b11cd7003462085490cb21e5a6e2c3631cea2b7c83c4c419882371473592511f5139ae35a84f108ea1ae4841895b1f521a8403e80150ed5371635d8dc509ce13cc735506986c61a8c34f822b05624212735c2db05b21e543c9800d08a24b045ad4dc595be1aec35c82db05b20d8c7d4807f00fa29bc0128015056e1dac0f486a3001a399426280351b8a202c1fd8dbf1cd610a26e2c43302aa0f524c7ca47131e286c4eb89eb141a186429d8dc51ca931067d482fd05b201fc537807d00ee0d8c006921720d23102911c6d10d4d485e2788c41804a005462050698cae38343ca802309ce421422886a5002a08c27d4c65720d2488c7068fa9242e4da2911c7950a96488a9b4c363241a4e749c7871d0e6642127d4d06906c6483432b870714de3a8c3868d89182a0c34a498b650f2a0b6c006906d0afa110c7d486ad0e8e08548c98169249b04e40ad8428a0d30d8c906924d20d24da49298a6f1d461c346c49341061a04e45b282230852056c20553698d6a1ae41b1920d0cae4f2c38e84f10afa34d43ca92238a92488ca05524d8d6a1ae41b1920d0cae00cc3a481e926d24f2c38e84f10afa15242a2924ca6d3483432b870d1b1230543ca86af108a15f2834c6b90d761ad49b48363006a1d1c9c08a6f1d4641a460a8125292633b416d800d098a39729c0c6b50d720d8c90693cb0e3a4214278940b0afa4df60d8936b8a961524006536986c648340b4816b14de364c9e584f122714d8e3dd8a488d57072c355535f8d720af475dc4e10e66195c3c08ebb0d4d138639986570e061e0427086e0a68f03dc2f1533182464cc2995c1eb0d722c4a4a0c6c30b6242ec00a894104654c8e50085eb143d4c664fe85eb14352e2e5c584c70c5215342ee812b0e8e195c70f891128e629bc9e543119b1a14ec30c9031206a4abc1888a60a4d3195c39e88011a1a452428b930b24d22b2a589c65716254c264c1899d13e252ec5034d158ffe2c52132c265057d1126224800b00463452982d3d3260a178a97fc9df0596272a96cc3531dc12d7e5af8b589f2714d47c94c118c3230448184ea7833e000482d82f1023e3a9a967cf450dd1399e3be8e6703d6294456b815f065e125479d51cb8bba1f1c8e552bda44a4caa957c7db05161f7a927c3f10f953db632887070f9a1a142778f6c8adb36242b6924ea55b0d9c59e52a189e215da877c355060d09ae402826aa0c715dc2bc84f11495))) (q (ReplayFast.packedGroup 6 0x14d4a5d4b919012309c4c38c4f134226e41a181a50022288c2d58b0b01024c842298bcc97030d5c5cb4b6789de15ea5a8c3fd1fed2cf62d8836d00fa0382598c5b11f452abe172911a95272a4c7d74aa38aae4c4254dc9b915362812544cbc30fe2492c73b460b8a72284c29c860b13ea20145c08dcf14461bac29a860b100a0dc42f38dab18e228824f9c3bb2602373c40287cb0e1a376a4bbc2c3204d24ee878930c914f0d5485681bf04fa0b5485c8bef0166164c696486997b2475a251c64f18ae484c34341ad835a16bc4c380110b5e261c35981ff113621dc3aa820d139e4c8419e820f033238c44f18e7f07ba4864515420d8b5e1eac2d591890d661e9416a86751f3a45ec13e90b9001a070434085930b32114420b820d224a0a3e1478430882f3c5c0b7420d898a4aa20d6c6b303fe005c49093af14563c041b38bb5035a273c16a8675151208340e5832f065636149548305060e06e434093e10a9e124472d85a0841b1acc1b38f9d0cea0b545118a2b1e021a6453a847d041a06e4340827d001a153c22889310b42131431e420da2f639a499441ad944628ac490847f05d219840ff8017113621dc0ea8487198a1e243c5820d054a0a9c20b898700220cf41078fe710d206b220bc367167a2ed4515889b11c2293404e8fe913ea2abc5da836725ee03840b6816b082e021c0508109238e29ac4f1420d944628ac49081d50d3211f4662878b0f120d9c59e8a29176a07fc00b889b10ee2384453833d130e293404e8fe913ea24ec0cc820d0946158a49dcf5313c620a48e383a1010e0c143ca85a4914f075444d887704222a74105801107ba06644c38f5313c51f5629a90090ac63e24031805b20211f062a98b508e9309345e4472d8e5a0f7c3ee46a5939e18ae72a89e28b131924776440b82a604e2150c03503de49543a482a08563169486d85a084eb3e2c129c6870d0a07045c84223806a07d4985421d84ea071210ad24523e1071e35a91e882171e5483d40eb8cae1d149678df48107229c521404b81d61aec0859317038e012c32b84e723d6488a025c0eb02164c5c1b186bb0f66195c188821509e2012c3ca82db001a114424a85b480971c240118021262e195c83080830096348a10ac0eb02164c5c0e3827b008a0c441b19369042a0c1460482750e39085602b8fe90dd60b6c041801f0e3a2cd422989f50ad223844b28a1323ae28a20e3c6bb16ce1ffc13d8657008a0c440e3909f1a461e5c0068c5309921f1c279929726d1042e0758657008a0c441b186eb07922b7c2a183b51f16139c08589770f2e15549d6909e82171aec5b3841125460ed41d087ff1fd2042c00a8fd1033228844fa89f308ca14d42b188e315423c8a085cfe91d0228a450187bd12ca257c6078b252366042c23e86a70e3e0854674914a821716243ea8e55142103ae32b804506221bac205806f07422b7c2a183b509ce03ac35d8b671c961ffc20892a30216280c7408fe9043a1c7c353847d14561f049e387bd12ca257c6078b2513c639543ea421d9fd228a4740925a842b28446748a0e82171aec32b897722da1e5a075c06f15be139c1da854307420c44022840b1f161bac07589770dd6042c10a8223043a1ef49e989650a62238441085670f3618aa111ca4514664434111879b0f122a8a10ac6eb0216015c10e8a4514661e6c4a8891504290876375810b0f7a259448b88210f3628c410ad3ff1e4503ae1da8adf099a0e8417481ff021608543cd895112ae24545bc88ad127a1ef45208a33143a44344f68c7b1e4614d4a08878b0c8a191ca09825304b20dec1bf875d0ec203ac076828b0a4a298a10aca45143614d47cf410b93fa3edc4ff406f86c6042c0378215001a0b6492e4215842a042c226821d05fa2a4210ec2150926112c2268495021601142058f8b06220d8c375821d0e3e1d143a4869f0d4a00d4118822d01ae0adc59893cb0f8e3a04501893b18821f6c4b8896f10422de43dd879b263108761b182150216195c10e86a9060a112c249800b0cae01141b182d70dd2244472e8e2720d20ac499f421d842a112c00581e922ce0b5c72e4215821601bc188804508163e2c661865706c608543a38fa90d5e079400684c51cca0c1210ac0450cae0d8c10a86a70d5e1aec0f4821d173200d40b583fb101610ca111ca4513fe443446f421582160c44022840b1f16330c37586d10cae0d8c10a83050f2a3994974421580de015c32b81b105fa00343cb8ec90a623fa44fa8a2914be159208ec3ef072d042e32b8363061a04740b5810b157a3ea2085c11d02d60d8c022840b1b26139c7c5920d2796524c188810b00661d1c249851b210a003471690611b91042ea4983630cae00d472b8749056207a413d8a67049610ac40580411b7e042c31c92c10aa22f049ee411d86c601142058d9309ce0c347c5920d27960c4466186570dd633841588223042a088435486ad23be036c072871f0e8a1b4c7e280351dea16640af8159073628ac7f48e81023a1f6c60e93c699c30d8c6d88ce09f531a9c10c86ae9f3f28fc51893191ab5395e32b8e2714ce00d2670c3630852524c67083069c4f47d414b8d6f87de00d2670c00d07ae195c16b89771cca47d496086e90e3e1d1408e4c41948e287c5008955207924ee5228ce1149104765158fe91d021f6c9e089f512e2) (q (ReplayFast.packedGroup 6 0x1db421842b584de200c1ad819507ea48ac69741958e2a1dcc5a38bb10865033641685590ef20d6c4018b0b04de16d460282b5019a065469787150ee62d1c219419590060d6c6d5826f0d861f2c2168431168e1dcc5608194856b30141ad8559105a09bc35b86c3100632dc3e68ddb1a5e13ac74d82b5268932de4018b0b0ab216d45ef816d04de1dcc1ad85590d86005c4018cb71ad610ca697c559105a200c3e787cd1bb6103c6b94c0590062c2c13785590b6a1adc1ad86c3180a1cdc5634c05853e0a746d580cd06612b1e01a80a307ea3a6a3fcc26f0d86493c416880328fa2b1c01a87410fde15643bc87f90a2e3bb2563c803158d2e864de89a52976262a20fc82d083e27d429a8a1292f3285c29a89f891cb267c29a899a8ef3008c00f860d0ef11d8e2d085a51e1a0584901857a8cc71e343c4853b133e26144e68ff3142d107e4018e82844b200c74188031e12200c13786b71c2e2e847c986631ece1b0c20f82251d49198e25586631422301451e466387ba278a255ce1b1401107e161841f13363b344fc441f8586198c47583c4844b3b6413786c30d6e20b470b8ba11f26179c3808f67100634bc6ed84eb044a1d8c1ee841f066e26748da89a4883f32e41d082c304de1b0c00b86b709560c644728f3d010e015c4bc837301b6107c0b5922b26893e4e3808dce9ecf09bc44f88f10d6e0f125d0c26f0d86493ca3e8ba107f600d43a087f90a22145c9bb8eed8e0247da5d0c8031741385e76c8a20980b301454c482d84de1adc401882d01392b1e39a927895432a845744969936227744f28969133109be380826e80ab015400648e9938e23a44ee47639366386c3b14743806a18e43a18ac68ec727e44fb8763133534be4f38c7113b902a6054800c992f325c5004225946a280451e86430449285670b85b48f5f282430c8a16883334bc50a426f90061f343e781370832009413785128833200c3d78419292d3b6635e88031ed93ac63ff91469cef0b5c1e0900d073a011c09392468f3300bc3cc4e698dd63eda72bc2dd057e0a341cb4dab856a4bc20bec64b11ee05f434b44a98e0e194477d84a91b5538ee1e9801f0e0e3e1c77d93a117b30b645ec4e2586d249226b8c33d1a3707543c34ca58fa238943e74b2ba32e3e346b880349547024419e8d1b194909ce5958272831f063c5514e2da4423e2a1dec00b0caa532204fc09f04820ef40064c998d823262714c7011919376e3e68ed90f9d372652b8d429b6301e41a983069b5741bc3e94aeba46e1c1c43d8b0315d604dc4d34da78c9e1c1c4a14d6f80e600326b0c64f1dd23c7c6b0849326a1348ea5c830699c311f45284c81810e2bfa620c51f0c7130264028e1297ff246c1824bef94ae34925ecc2d705b647ec222800c979719445ff4bc98d8200544a24bc3825a0a46216843305220afa139c6510e0e2c0c3e68137004a09cc4968eb096af194437394b3121e48fc3058f8696ab195c35994bf1e821c1c135923f0d0a1f4c9b2860b0ce12d3635d8e4a96571c343e68ac109de204a573d1c3125e064c8534ab189324a2c5e549c58a36369a15cc1eb0d72366c93a815f232a2b34948865b200e02b404f928b002a0ae40e4823093770d7496149958016196c763494186e21eca48cc6510d0a1a1ca59890f20e2146437142e5849a19443428bc120e242ca035c6511d3a300c77482e51c6d00e606280c7007201aa44bd1df0d5a3b1c9a8909c904352cc345481194ae32ba3b3cc8112a22ecc5998065068e1bc43b388df15721e34998476780ca0d1c82d866919a60be40918f948ecb190c32381de8ec70cdc44b445d9022117453e422f8dfe1c0c70287010dd61c7c39c86d30e6e1ccc3b187650ece1b4439a803502b605544a083f5104229245198a3b132a270c4ec8a3b146605541eb8433066a225c4d5822f06e22912117c3d7146628ec4ec89c3066a225c4d5836f05862d5c18b81cb12322b9c0cc822e912f0b0c60988971539265632189d9149224944f68b5513563314491843306ce22746888a44924b0b5c1ce48218e6a1ccc3808e050dfe1b4439c8737006a1c0c4a083f502aa1d9c3b2871f0dd60f5c4928a35147a276c3218433066a26544f782cb10422d5455889ac904327bc4ed8a3d146a0f5c4e290d7135a0dc4410916a932b1ce439b8d6e924b1cd439987011c0a1bfc36887390e6e00d4381894107ea24945e1422f802a08ba492c1550ece1d9438f86eb07ae0fbc2198bc91af22f645a686eb124a45ac4dd4925866a1c7c3758b2b124a0dc49fe49258e3e1bac49286eb22d62652492c643124a4ecc1d38b2e924b247c4928bb311422a7471d4bd9866a27944e389b1165627ac1b88373236226644bf8c1303aa209a5e4c71f0dd60f5c5e493c0979b0b2c7b38e7e979305540ad85e702724cdc03f8fe8978705543b387650e3e0f5c1f78433066a2d345e18367165628e25e1c9e70dd64e8a5a6cb4d12bd25063b387650ec61c7c3758543266e0fd41d083d7179228a41e49241081a1ed45e1894127512f0e7f48bc297930e841eb8adf10421ef4514482192ca257c4108b250fba4db25e1d12b146a271451e89db143e280432182c31f252f063c88bb58dc614643734b998e8e38a2273c7910a9e153437186e909ce132a5c8c809184e261c62789a113722e4429c89f51426) (ReplayFast.packedGroup 6 0x34d431d800c854b258c152896a95cf151c264846f257904160828b950a7104165138ba100822e4408286151f161c243758bb115ce466c5154ae795ce4ce45d2ccad139d2b9e07e83a10e9201043758be302c62eec68b863f006a15345d28ae697c70e84375839b07321b5c3ca85e31777179c6724bb18dfe3e2c383804110162e8407e86eb07ae2ec41d0839b07321b5c3ca85e30bce339419a8ddc976339a45d04b959f1603f43858b9497431c1c5144b958a8e48942f184c9150f42a460141059f1603f4384810524821d22082cf8b01fa1f04854870b0e0e24ec082800d0a8604d42aa8a8697233e2c07e8709215e1d2493f41059276427c26385e5025604140128c9d00192e2e09a8d890bfe01dc133924696e70f2c43d87cf026a29ba2adc7890f76156c33540eb8cae24440754b57952a13cc3e74b558f260cbc0c890b8969b01f454a836524be48346c44b3f867e255c4a78315124629c46059211191202543c4878b1f0a3d646fb883e967b0c444a14b3780f618042bc4a4d8a92181c6c4870f27b6090c5e084ca924f01f41b685b1002e327c6758b3d02a62cdc52680b9124e0b6c2388f8118520c22526ca4d18492cde59e836d0b6233ac0a9905f25aa02e248fc07d26e121d621b895b20ea1b82247c1d510ea226448f896f04163fbc8d68505033510e62e285c3022a10e453b43c3891e0f0c5428ed0963b0fdc3f786a10e9e4b1401a4ad787e210b2567cd611daa225a050c0a125212b065f182f085631254158498f8016125478f459f86c2029c2cf8795185a295a2cfc3610b5e3bbc52984970b3e058c4c7879318a9167e307859e931f16bc52984971dde058c62a8ad705be0b844c74aafa5720fd4356821506524a72552c3c90851167e960859f1b2d25a60b18aa490cb16bc432809d12d22e2c13d8034928316ac4a04a8b9ee619ca52ecc65082a4a8a289c9870672273a0e4d1710392008c289426d8d760d7c13649a78b622e524b4c54d0b5e029482549198d760d7c947801504db3be4632826d0391203e3c9826f85b209ba0aac4330856055483242e586be3fea123c4951c85061e14d81fa8057164401585af0a8a15342a8854f14ae1e543c881870d1e309c9c183731ea2202460c920505ca005c101932d13c60294123824d006a07ec0cb867f17811dc635e8d5e8b2300ac52b879506c2164461f8016830f00ac0c38b4d144516462d785450aa20d847fe4187805615142a68c2727060dcc4048fe91452306451289b914462684359862714421bb452e402b8a8a15342a8854f14ae1e542988791130e27d450989b900ca00ac51180d513420d0ca5d8a210d662b643b881870d5a16443d687b3100a10742098a29072e165e59b89e281ab0dc42cb402b8a8a27d44dc898700ca486406a854f14ae14c4347802b05ca203c902402b81aa289490c8a2b0e4215144fa89b9130e01942a68a570a62080c4f1802b1fd228a42b288dd11c22c944b287dd0f7e0f5c1d08dba805714c44c3854513ea2684a5d802b1441203e4fa86271442159c32188dd101e210c3758dcf071923565888f188edb066456c459794ae2b3c2c88ffa85cb1b043b640d5937215342a2921901aa3b74404854f0f221af4875819911aa16442a887710d5a313c52b85930b2e277437f82e48b2f261c4d089cf26420b0c5b94593989e080a06ac8d50b26313c90c85450a6203541ad8b97238a080c2cb482d934252ec510459793ba25fc4cc94bb13c903564dc854d189e1514066853124323fa42cb80d51fba26822cbcc4f0a8a14c446a8591105a44042cb482d8d1e20b246acc4f101215342a280cd1fd248642988b0b0f5a1ec435e83351372235406aca2901aa0e9c4b4897e8b2f165c4fc48d590121eb435e8bbb105b2e4451040d59af2471410191a701a9091e12383ed073e48741cb48038f2a1e4478347f99c82264a38ac63323a1107e3a5925683274b4424b8c908057107c0c9802b100a09ca338c5a10b4a058472991cf0c7900ae0c9802b0ca203341358aeb0fee1e9c3d28b1d2312295c6018d2d0b42169416d9086832700ac3598707019a16ac2a28c5d18061fdc0c990a1010238d413589a683271acc328846f1b3e013c00682df032602c437386e3005e50a2015c707083e3d0438a86710b5615143d98c0305f6062402490a900562462338c6510e0e1a147a094bf26ca09ac33847158ca21c1c3428f4108de11b422294bf04d62d5a20fce7d0d82392c38a841f0ca600543fc87071e821a14236844516ad1fe63608e2b06d647523b6c65525bd107e360876d083d1de63608e4b002a38aa3b6c6510d822abc851800c8e2b39f43278715155e1db4970800c8edb1c541358e7d0d82182c005864f16aa1c1c2368c63151613d238ac6c1083f39f4a5f426f85aa0b6c9608fa0844b0b1446a4195891234e463c40cd819a2dfc4fa40cd9c521fe413786b7019a107c41688031c2e1c549c183731d0206546e787cd1af2179c4e78225294626f238ace171c52033420f826f0d6e1b0c76c85970e2a35e49808dcf0bce46fa38aced904de1b0c35b841f1c52165c70b864310063c2476c841f0ab2189c59f4597974228b215ac32d0656391c00381f6819b200c137835b032a1f345858559105a1adc36180cd1bb21e646ed8ac109d60ad474d8597015e166401a90650a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41453e8a611bf633042434105854e0eb46d040d987c61eec40f8ce712ce149c789893d1a9a29f205ec2c3066e346a05cc2b5017204143838075017a3fa43eb870b0dfe1bac32887ff1f2e355c8839219057e0dcc30a82db1b4a0e8420687ef0e3e036450280cf1bbe1f0a15ad2190e161c2437f82b485c339e42d040b9a432041405e870b1f161c2437f865101720ad63ff8f97057e0ad205cc5b50ffe3e5c0b68373220e0afc148843102660fec50a80350172001c72f42db9f2e2a3401a8c411cbe145c2ab8a6d0f2d0ad63ff8f9b1d6249045468c40820b04143ff8b2a820b04bc05e870b0e121c1c37f85b506c21ffc7cb83f7057e0f5205ecf8b0ca202f408291870a8a16ac16f82e11c6e38d2082c0bd0ca20b6c2d885530f2a152c2a4800d056a34543d287ab020a1fb43f7903b0166508c28b840124d50ad63a6874b25a234543d287ab056a1fc22a9c2db017a01cc38586511a861e5c7b482e1001a11bc77487a50aa61d2c368849f1d85154e53687ef098a4b4216dc0bd025f1ffc5854105805e10243f787f50f4e0ad206ec51d0dd102f63ff80bc81af2aac05a40bd80ea3e2c05e801701ae1fc43f786150e3e1d2c6208f0302ae03745028663144612249908d6281bb01ec2d880dc81b328ec50e89d91356283c24481d50a76358a06bcf8b017a01cc38587070ca20f5c8ad83f11f2e0fec01a874b0fda185428b8a6d0dd21e5c11b853101ae270c51d89d91356283c848899081af281406788eb115a26e49c889e712fe26646f089c6819f31e479c4073820a0b5c16a80730e163e2c328812f06d638ac0df8bc91bae3264360877901b2033c06b830d22ca1a24094936514da1d343a587e5006904be08282d905b600343ca80730e163e2c37f812f00fe11bc2be854302620d9c3ff8290825f041416d82d500e6154c1b6801716c615541b68f8b00f238b409792f701b61e94802455586da3e2c03c85af183203940978e2c8aa701cc1bad2190b6a4eba082d39706ce194408287970f6642b452b85b5040f34d4724800c820b1c2c384927680e7194403982d70e12535c857870700ea1c2c7c586ff0dd6332c1b387eb060e292c1cc83d71fd2462416b94cf1a4a295c7408105147a276c9b189ad132628440ea833d0b0d04160828a2880e71c1c03a8f8b0e121bfc375807300fe28ac665836715be4e743ca82d5061a331c341857d1c6a179c2d58e8106ea30741ed40bd8b5615145b8867d1c6901ce3838a290e122b7c1b3807305aa0b0438380750dfe1bac32880bd0d8219fc18680571fd2155205ecadf06ce1ecc7f487bb12ca28ac10387790b5e273c2a98057061a06644c389a1241e226c43b833d041e02f418d40738e0e01d43858f8b0e121bfc3758651299e0d9c53a90ab15be49dc1838fe900ae01cc45383750aab1eec4b288e10aa6325c62145539fd21eec4b2892111c227d44e7856520121e24472897914321c846624375949227b451d89ab13224f1c4ec82cb27d635c2103cfe91d02280c08283db186612aa082d33b1fd2307203ac70b008204140278075040e25ac2ca420780ea013c08280410e163e2c37f8651040e1acc4b58d41115e012c1b38b6d215a427c0068cb109920dd48e585b5002e391431f8157026a036a03ac04f0e1201d43268cb10aaa154c00681b9265119363838a290dfe3e2c0278075144e1bac020870705aa1e6c4a88b790f7a0e844a78b2510160d3c0428f1726760f5c21640758c9a153403a8041009e1bfc082870b0ca2350431d800d06ea185498d894f164a0f6c515464d80ea02fc02780410dfe0414513864d215a0cd43cf894f164a28ac3f3d33b1f22278a326c651009e350408280410e161bfc00684c906ea3b247288e4f1cb901d65d08a2700ea02160208a2a80eb04144f18075139e0d0419f804f0dfe02143cd43758aa64462042c6eb12a22de43de83a1130e01bc4d04075939e1bac37f81050f3e25445bc87bb0bce253c5388b25009e1c2c7c5865105960f746038a691fde2eac18b86151bee072c87883750a8e4e4c03a80851d8d0dd651289f505cf20ec16942078a9a01d632880750992446424a944501f7511c53340758ca2351431d92e6809f010438381050e161944103804f0a8e2b9c22a80750c9a29149998b91138501d63288207009e151c385810515ce115491280411f161acc3cb88af0fce0b9c07d807521ce15e497d83750c7d1936328804f0a8e1c2c0828ae708aa1bac4e789e31372289c19d8fba88ab11547b4800c809f193451386eb0e0e0414103804f13c626e4514898713ea01947fa833506860ce45b689a1139e399c2da404f8082041402793a8915f131c3a392cf23bd013e32682070e0e26e40278a2886eb3e2c07b93470bbe1b449448ec4809f010451586eb0e0e041445787090e16420c7c58651144e27d4432837525c228148b6879702da2e5430a911915b23b1c006821700da013c06d4b9592be2c944b28c0f0d4a3384643464d93721c1c3268a28972327b452493c713b20cec3cf894f164a29c43ee8e7f0e3e072c755464d8dd6041461b88ae840f1c1c08282070dd628a44f193fb1371081e37f8a25040e027451342078e0e04143858f8b0dd648945738a23008228ac51489e30e421934103896e8c9b151c3ed8a690c2a31ac07d864d139d25ae57385470ca2) (q (ReplayFast.packedGroup 6 0x44945c68f45015e2bea447c355144a28ac38f87211e02288c12386a7015a125c60e47f18b562aac3dd8965111e28944d085af130e27d43f88a13013a14e44f18c47071a26e455a83a706860bca3f8c7bb12ca23844fa853510d2158c8a78057156a114c32887f1035a1a141e48f8a955716ac2d78053234614e44f1809d151b311c10149318a9a16ac04e8beb08aa125449840538bce468c546809d0a9a2aac00a91a30a72027435d854d0bce195c13d8d45288a177ca588053031207947cc4a8d813a1aec00a836b1b82511487886571519311e32b8d45250209bc264849517d639925cdc7330dc52aae5ca8b9a86bf0d7c401928f1f9e2974136864f15552a9e553892f0bbe178c28b8034954f040c5534523875a148c6234ccb8df60704749857b060e11bc94046fb86121bec1864cc780d20004a614cc18c2e186c41f4cbb8e4e18746854487890e2a4265bc09108fa431c8e34af7a15232ba3f8c2d521dd1bee3c986fb25010c0e18183d19b120f4457b43038fe20c0c462807f07a615f4341846f25d90c0e65d8cb7142a1a2c18187d2942b195450a4cbb8fe215f465bc47128b12bde3048d89118a070457b830b195b1e4c9408c9988de1a2a57bcd890382182446285750d164d2450a42f995ee0be234dc69b1931327e9018f5b08ea15ea64cc49525d1325e32b93ba991304cc1cd4b418be220ca392c725298d2bae08490a8844b190c2328b41044909ce575827298d73f744bd833d135d318e76b88968fab17ac3ea47998d6e20241ad8799211a437480a851f1e05318629d861b011e162a280c5eb0a0103869bd940101c11a4e27790d885131a5c144869298ab0d4c7c0492790123ab452586c3124d314e2d58d50988717c46fc4715a8fa1c548474c3f8d72413415e8c250cb2362a614cc91015a0ca432c86ae984b1ae40f5900694ab29542d24ac583624942050ca550b4a168405280a1042929563c88a5514ad11de24a84971589103e56f840f08ed3086311910e983f20247574c1d85aa308260cd2a9057d056660c8159000d3066026815902112f9e4179025034e19ca395cbe70e564002364d1950655117600d84df09ae117474886c8980b11943c490e918f606940d3819f1de620ac41784df09b215a42588065002505060a0816697c71ad405f4bcb8f362dec8144bc986760b0c7f74bbd85860cec1d78def16f91dfe589877f1e892ec635c82bd173b14343c042eb8c8624545bc88f717520bac3de4b9b98c224625cac35f1ccd2e4603a845512ba1a1a22ac65708a92d464d3892696971c7c9e04b3786aa0b544d385b11d5a3e0c00b842319d5057e1aa82d503e2057a57ac2d5251e1e5c32c800c82bf0cac57a80b382be02ca57dcabd0dc92b66726800c956716c48964aab88aa43c426492450f8e18e2552cf3b1e392a369408d4494eb18845ce4a6d83322f2a526c19912ed292e2d88ece942b194c006459f8b3e304a4e1c6bd15f525fea59948892f31b04343496b8f161a4418d455f833e157c25049058bfe36da472ca6f1bf922be35994c52911229e37881a31e45209e25f91fa805314d42e285c3000603bc01484b6903f0af440083f717ba207c5cd81532531207e1fb835708551fc691d81b926d51eae2fa87a780c631d23d2c05700a91de63cf895116f217cc5a584dd0f751a767f5933c8a032ccc28090088cc70b2402f82f48abf1e243c6855e88bb3d24336866b033e1172326c6590cb64f82079c0a901e6015231fd0cb00e118d62d586388c67061c82081fa8c1f1a740f885d3a6d61e5a0cac6430329167e19e8826819f1604067459b8016314a2cac04119dd161e94092ea85c3153c17040eb8e8a03aa190c2cb064115563ca93048097437c025455385be30fa2a8ca5727c5152e2a38b3680ef01dc526448b85aa36c2243c5471b0510c668290a888130b745a842bf85aa4b62086c745197501de2e9909e801b01dc00640f981f20032079c0f3001903fe07f800c815b02b4006406d80da0032038c0710019014e029800c808f011c006405180a2003201bc03700190026004810c82130024084410f8012043a05ac0090169001e00381088163001c05840b3800e02ca06ac59f18c203541ad8e671231090615f84090c6a18cc5de824088130afc21884090483183c1208d2c881310245de443197ba0ca494a436185aa0afc96c80a722fe102420392c71cf24a7431d81f7120a003216dcf8b17810afe3ca8c1f015e1544053859b0a9e1e541fb87f50e964f3215ac5350bd21184615412586c62a9206cc033005e18e424540738c36025478d406b80ea1bfc03580d90e0e28a403586eb0e0e01d403981051fd21b0472587bb12ca23844fa898714262acc804410580d61b044a0806b00ea1bfc06cc371203228945098a23140a478451540b986e2375a035c6ff0e123e2c05c806b00e61c2c9d4835b07d64acc92081251cae10a205ec057201101ae06c80b90e0e01cc37f806b1492270c51d89d913564fac05e406b81721c1c37f80d900ea01cc37582031456041403587df12e2226c4dc8a23139e26841618ecc80d701d47c58e811d1216ac71a867d00d6278a082cfe913424f043dd8f4f12ca226c4e782c3066e2a7451140d98dfe3e2c05c807300ea044438386eb145228ac4dc89a1144a284c51189cf0e420f8c1f280d90bde) (ReplayFast.packedGroup 6 0x1ff4179834503560004478c17520451ff65bc9029074e1efc8b588ad058a157402f88f701e2051c3fe489f96f20e9c06287bf0bce45ac26f86eb0b1e22b45d982c505d2359417b8335068a0d1c09089a1103620dc419885f109a220c663855d00be23dc3fe83d70136287c9ab8c6d1e76366c8168a3c81370f7c1f0809b12151ff69c88bf91bb2026a34acb79074e001406287bf22d6137c2c788ad17660b142dd900b0be24c64500881b106e20cc4268883212612b46b282f7068e331a256cb79074e1efc2f8916b09be22b416284ad0d291fce7ba939085070e9c162837d225e0a0c7ba46958cee23da319c643140d11063289384846f1afc85e41798a2e41c434540e98d7e0af41ab8234818b01045098237008200145bc83a70f7e289c0628a210f6e3fa42f380e9066a0d1419d83471342273c4c387f307ee3dac5118a050a76312430a8ca681d30e9c5bc87bf0be215648b584df115a2ecc1628af105e6098441b88331106212c25688f70c8219dc0bc8aad08a61e744ab88cb198e2234008844101d112b62df854102ea44ba11bc3a716f2144c3df916b09be17c45d9863315e20984419884b106e220c16282f30f6e01047f480c5144215640028a270dd622b466386511dbe2ab4229847108de33ac3ce823712ae0dfc46585bf14b619dc7aa8011088311042564633874e2de428987bf0be201040028a27018a28843db8fe90bce45ac26f88ad058a0cd41a2833b068e26844e789870fe60fdc4008f6b1446289450285890dea14ec41b88f71106192c34a45138082284a062c0c5100203145bc916b0e6a1bac45687ef0a26465ca4840c596f2376a002c0c5000a2de48b588ad0efe1bac1d387bf0bce18cc3a1ca250dda288233bc261254e3372289c5130fd918ce3fe8c170e6a1fbc1eb8163272208dc372915d0a2e42843a145138fde0f5c0b193910c7208dc28b86e4800b0014097c041018b0314515400596f233ec0028513139a03140978a2b0f6e3fa42d585b1140a26143ff8e13133e424450b86b30c9e32ac883857fa48a25a2002c12f0a262ecc3db82c51e0a3fa42d585b1139e28144c3853b067223dc5788641033200145119091134201ac4bc40058a760b1447b8bb306722bc40bc81990c820e9c76f8091025e16ac330868f0d66315c2378ec70396451444f88f109020012289c0c5145604bc1d38b7906b61ffc80c910307ee1ffc3db87bf1fd216ac8838f8d027b1fbc846874b1e0504be09e80c5025e28aa0cbc237031a34ac1bd413d97660e9c16280c5017228ac6ab833505e6015c57881990ffe1eb45838041115a2de43db916b0f7e09842f384df1fd20e9441b857f0af221b433b85310f2a4dac47b863319ba065c11b837f007638f451140c58efe2ecc1d38aa510120314510813d1aca375c4d086c32176292c2894dd786860cdc4c38ead139d04f60cc81a51bae2682062caa510121dfc4568bb3074e1af476e8a4b16e2273c4c38a051b320f740488339272238645788c831dbe05d444f819910ae23c46eb90350902268440a801110ba04f40624aa596f22a946edd3ef1449376601380f0954b2de41d387bf22d6137c375877f0ab22ecc1628aa514462884512858f00321b0432889410d0e28140cc82f70242478447f4aa58efe2de48b586eb17660e9c51086b30c9e1a1c2c88b31033211bc4c38d6506860ce44d08aa5139d1dfe5bc83771bb202743bf8a210c9e45ac37588ae8eff2de49f78a2510122de49f78a251bb2027432b8dd9013a2de49f78ddb06ee45ac37587330efe1b8a6edc6b7144937665bc87b71fd233ea5cdc6571735375e82986c306e20af42d88fc89b631ae485e4dab8ca2522266ec66519b936862f88b7c9b2f0b548bf901d1dc1362e724800c9b074ef41ce4d7393b60cfc4d64d718d7202fa243c2d5069e121a6b5c2d5264d358e3e386390bb92c7e3cd8b1f0ec1358650a82749abf194403a948885a30b44421492d8e0e2c0c77d87cd125a31626a8d09f026e04cc9a384c900a908a69f682290659031e08d811f018d3526038857a943b002c32f8cea8f5f06cc0de8025283e439a20ccd6908321ebc30c82011439306e60d91d6812f194403a80971a812a6e54d89f49a83427c3cb49f387d627ca69cc46f150d34d62a485790aee01ec537923c9a5f01f46654c9f8a8a16ac93285a502c2327a68dc0710af134160ad800699df0b5c103824d15061d22675c6e30dce14642654ce1a8c60e5a047c08f0116298a3c2c033005e18e43c24beba30a321a5c8ca05139e284c4dc8931130d2e363278cf495f700341834af58f26196c32c800d12051a4e2a285ab1aee1a4c2bd498f972e413c8bb49318a760ce416190d282ab36242a1827102a91fc650a86770af5062e57a818a8dfb1fc42fe86fc8fe30b7476487f0911f4fac51d47f18a8e350c7b4893b277a10242f18f8f006a4dd46a445978d66263a2c8c6b31d79128e2d58a250fe21bb451086510946284c04e854d0a7224c45c844a3944a1fc43768a210ca226842d789870b5627d4251859113722ad46a183430b2d128e2d589f50a6a28943f886ed1442194437986f50dd628ac55585af05aa0d548c48a571a86278c44784a3144642e48bd80ad038208343428c3308da37ec3ee802502223ada251c6511a860d5416a86b309461a140e09365155e))) (q (ReplayFast.packedGroup 6 0x39541ee8b591f6a3fbc2848e9f005a00fc441825488670f2c1488433240d2366400804106ca0ed416b8b6107e22364705816b0212001c146d37b060d0996146826491e31efc0f68fd291b30ed456b48a58796133c7c3920a8703002c8fd437b86f60e0408b8144886710cc1388290913f0d5c733488d8e6a35d22a9c3b505ae253493e8e78845b0d742a940d3837e0d8c15e86bf215a08d4116888125e64cbc9fb801501a62fea440c3630d7e06fc15e8235215a0f2456d865325ca4dec00a487d8ca634b2167c2cd059d193616a81eb25460d4494f91950c9a0c1a433c24d048a03fc07a84bf0049212632b86a7292a0a144a4484791a612da40cc9cf145228841ee86ed27811fce16e8f1c8d8737b44758b3316f2402c8eb81ed1f8647b234ac5f31d191a361dd8cb88cdf03e40124669801e2d22332c51b2551173e0df83a48b7f0054632455d8e7a3f1227ed1551e7512b69be916e87bf0b7491943a585aa0f2c993437f8c2a3bc21a6c06518990bde705815885531bfc5cd42838cae322a12bc901055107262be84530cdd065e3ae84fd0b9d05d60b48138824319444a340f1801e0d145a440e985aa42fa062d2811b89026e0078c3a80d30d8c5fe4059a0fa25140258b8c80870dc440482bd0d862d3c6bf8235030a072201ec4c92151009e58c8ca8801f03145158005824203a401e8199050600144568bb316f20e9c162916b0f7e1bac13085e709be1a5401390290be204641d2806906fa44bc19a89a107ae05d415e809b142627d46b88f6b046a281400781970f3628840d589570d1a21b4465845311b213e2013cb7922d60e9c3df84df007a098445682c51036217c00c81ff0cee23dc02c8027000205d41bd837f07c203c2013c03d16f245ac13083a70f7e137c41b88831036217c45682c5111a010c0788027028e1fca0cbc261115a199444688f7110614fc29e881881d30a0c00283a7058a03a451f898d212601647e3819681d3048400c81ff01d201645bc83a70f6e1efc7f48559032e2612074c03d033203a42dd812116f20e9c8b5803d1666095c510866905ee2ae44c342f7832e260212bc559024216ec4c3819796f245ac1d387bf09be00f41308bb3058a0d1c6f988fe8243001451340e98dfe36aa034c03d16f245ac13083a70f7e137c1418bb3289e0d141d28c7280b300f45bc916b04c20e9c3df84df095a2d0201ecbb3058a0e9c17b828316f245ac3df84df024201643308c7317660b141d382f716f21efc090916b1aca031400288ad04ae3ae41bf8147007601a42f58fff01e22174452803d148e0f74074403d97660b141d382f716f21efc09088ad22d6095c1bf803b1d72051c03485eb01e2216c7ff803d0dd61a546b280c5068a268404d89870ab20f5c2f387b714563fa4636932b175a3cec511921b1eae281204dc33b139d01a65d982c5074e0bdc4568b7922d6095c1bf803b01ce3ae40a3803d00b21efc09086eb0d2a015c6b283350f6e026c1a2833b068e23dc4d080690c82211c42c80f10b76273c7f486bf032e1a1c34281b308de3cec02a9401130d026e5d982c5074e0bdc4568b7922d6095c1bf803b1d721efc0908d65018a001452389fd07ba026c0348849114603a6849834c81371a545bc916b0dd601640028651058a22b475c80c5148e0f744eb83df17660e9c17b825706fe00ec0738147007a015c6b2833501760d0c00a89a901d21afc995819703661a147d98a3908de23dc32586491e76298c02a84f7015200d201ec05917660b141d382f716f21efc090916b1aca0a0c00288ad06ee14c42ae803d0136094412b8eb906fe051c2df80f110ba212c0348347067227f450d89d70ca22b9c11c409b8cc2333a02ccbb3058a0e9c17b8b790f7e04846b2800500b2157401e809b110201a204dcb79074e1efc8b584df018a22b41628847109a216440d891d04ae3ae451a837f07c216fc078405997660b141d382f716f21efc090916b09be359400288f701360d1c02c8a310ffb3eac433409b858a23dc5bc916b17660e9c17b87bf0242137c34a8d650506031400288ad05d21ff45188a3518e60d149df82571d722684995837f145a00ec3258649102e206442f884d1106026c80580688ffb2de41d387bf024245ac26f88ad058a2474250881b106e217c4268883198e22342f587fc8d2b0a0c51241978f221e549b581b3032e4c3a141c005115a2ecc5bc83a7058a45ac3df858f09be1a542ac887d0be20a0c6b282f7103620dc4268883198e22061a38a26850721f44568b79074e03142c787bf22d6137c2f8883711060a0c2df886d058a23dc8c88cdc90fb1a542ac8b79074e1efc8b584df0b1e2ecc43e8881068a4fca440c87d113e2de48b586ed074e1efc2c788ad110121f61bb82e916f20014062916b0dd61bb41d387bf0d2a156426f858f17660b1450d8a3126ce19445f190e28d2b2de4002890b018a27f4169887d10b240a45238695074e1efc8b588ad17660b1484988f105ee157402f87fd11ee026c1be490b8d2a2de4062916b0dda163c1d387bf115a227c4858a01212622064788119225e0a0c0ba9003110123c65bc916b0dda0e9c3df84df0b1e22b4162881b106e19dc42f886d110623dc0d58283008623c2485c89f16f245ac37683a70f7e137c2c788ad17660b1481482d3106e216443e886d0506) (q (ReplayFast.packedGroup 6 0x9e433086510e0e06cc6c486070f4615d4a4c936b144633e42378a0d0c2a08fc46142799d06494c92c8b2716fe086405f8a271426278c10180150d8a01843758b230fa636242ba82b706ae08cc0e58eff14422c3c51140bf964e086400a925916fe17fc05f8f87099e1f4c08886eb144e278c4dc879b12a224544a78b2512ae24f45128279083b0d1c4c3427992c6424c77f8a211446388c3ae92730a4e20c205fce830f923a8c5a3841d079e0e84929925916fe151c05f84c123fe241459185952352080c9b3935916aa4e9a030cb7f1d062c9c92c879b137225445d986c5043200544c3834714622c8c50c811100c2320c53784cf1b120adc4f1824504f2066417a82c105860e5c1f589ce96470f34210841d223d28663cd8951122a255c49e83471976288c3908a1919c61d6c30f8a210a4e20ec939882e94631e6c4a889151446288460989a08433494c5bf8a251456032410c8a23141b2c8c92c8ce3141a28c48f08905017e286a591d25324b23a0451080bf1209086651187210cc249648cf8b23144d06ce741925916fe194438389051f0e1b2c1d083cf082210745a384711df60664a5981b3043212fc9b5857d00ae01c468e8331020e0be2593d253145515d65978575164e494c08380c91d02338c5114b2fa4a649645239357164f494c5158b7f0aea23963ce85a7929e2c943f34575a4b2289a24dc79b164e251a11fd1eb2342126a064c5451d06494c2d68b8d165e08fc6c486070bfe1f240648245276a33ac8f584c5190a348211fce830a8a2e34929913701934ea42a28b2f01921f4c2bb8579168e11ac271807128061b9a064c36f0a8a2cbc47292531d06362430387a30f920adc11f857500e2294c5a180350c7a476ca03948d23d603242d34b439a7a0fd48b14a53892236a211fc36f0a8a33f4485823f0886294c8b1423fa69e33ac11f80351cbe168a597c6510cba197c0388c171a9123962ff854b11ca4fe250ec3cb008a1f4a482c6510e0e3d04342847108de2d1c4828ceb1f0e099c6c447a38c0e36242ff82431439154e1a285528f231e442bc46358a7623da2a9c1a5168503ae88387ff16d24ebc2a986c719560fec07586348aa70d9c3ff8b61129a154c3d18eb0854b1ca4152448f834a0b0c19b82f1165e2ecc37c848e8577008c15d8245143a4d2a17bc35b172e0fac17b917698b71c9c5304433819a20141b383cb086621ec0988ca497e742845f98d769233200c48c4b079ba220c2544c44b18b501661b386c11c96005402c46ad8caa193c632413da4323e5c1fb813c8ad71acc327857f0d6634545b48b070c9e384c8448a890d5a318c0fa91611dce15ac9884c5b89224382356c64f0d66225c3568e7918b509ce62e82729a5f39948544d2b85ae3f2a017c033005e18e22abc55722bd03ae28b851b01d533ee02d905c87a704d41e983069227193c4898686953b0cf454e46a19e8a1b94350901a99bb0dc480c4ccf8c2a17847404cc7830a02ca654c8051d512fce5f98d9e81670b7c0594ca79e7602b485c427d801a09f48f14845908a327a645c06b216620821b6c5b106da2f52642cfaf0c79051e0a385c497f701f46c487c917f515b62b6936a80bb151402e4c7380fe3582632c65328022d5262ac023236d25fe03a897e84eb194413a4c17a1b2181c2bc4bfd85aa31525fdc36925ad2fe6006857897c7195c5d64bd580fa34bc85b936a975b1d1c3744b9b806600bc7034b8d8f8a507453742798fa609e46c44b4980661e5c8b091de968317fc6b14b358cae350a58ccb471f0d2bc69b592e8815718e40558034895b1e542564ae7892a3b0a571c07d06d206fc37d4adb932a4daa1b5d165002a384c1b5907d1c5526560f2899486d706fc852836b166a15cc37d4ad79bee24d248dc91b26512ae66e2836308e25152556c07f1f152a9e03f8a15295e0092552c791222a4daa410c6511041298e03d8138949705846344a3f8cbe1b9a51cc46f0d06287e9408ae294331c844ab894f127a2c94480875c942f1c7c79243ad8ca619549bd41a183420eb45a949d7836201a20e7c12311fd034606880cb0af5058e1f781630206151c26487c723fe489412285cc82c7040c0b190a921ce0fbc7b04163a152151c0b18161039e1f1c08183991ec213046818d51004926a61268f64920f3a144d4890713ad27ae2a38aa6908f06e47a94313929e302c4ab89230626163227fc5b1130d10fe1218024822f23d45bc8fe90f761efc2e285c30dea1bcc08b843f09fe007442349b7902e217a47cc9b50a7626da139cedb0d8209ca38dcdd313f118ce3038d89168e1c6c3e742598c662822107c1d500220cf447088771242083c1088dbd04b21f52269c8f912ca25c42e285c31caa134a4cfc46515d219ac130941292f312240ea8091067a32147bf88f30f163f5a4b4ca09142e262c0488afe8fc30a8c920842a883335a430c841914310c76048833d06391cbe4b88921181e1cbc5ea8988870b12241c2411d876a0472059c32f01660caa3d1c15d18810f6e1ed89eb138e27bc4f389e513d2266439093d687b71f843d18951129e245459283db147a469451a47e1947e28e451889a9148e275c39081d507ba1f8233cc6590cb64732041c7bb01061bb433c4947939e29a44f1428da5020a32485c16b014a037a12ac1590b4900fe45682cb14d2) (ReplayFast.packedGroup 6 0xa087c6c11342284c2ac87b70fb625c44b7897311c224840d68117127a40247c4856302fa26e46a6810e84a34784502402986e6156402087ff1ea2284c8d19103140628140028a2318f212241c288eb11de2fac47a892308a6115c23085c50b8605f401d81150966205c40a843919161944035885f11a209448fd8377005109061068a2b08f20d52106c5590419083e2ac8987041e26841208b951456083604e820d1425083e3aa81ff041e1acc1ad8d1509462db2107c559013a284c1068a2b041e0d5223cc55906e90d560208a130a6a15648d192190b6a001454d87ff1616273a120c041142614d42ac91a31ab628841208cdd144d090650985350ab2468c6ad8a210f3630ac4a8845318ee2de43288de91371083e1aa824122ad083629a85eb1ab6288451189870eaa1f5c77f91e1140a1154470820d0aca2ad41b380591342083c0d689cf09461eca22ac9871446478450287551dfe1f5c29a85eb1ab628844b2897123ae402c0f68cf91bf61f7437a83a107ae1154328856511ba238c4738aed10f22254a1d89e31b76295c5f78d43180626e44e782c112ee0ebc23c8677108511e65118987002231ac90788d50d3111560f685eb00ca018c75b88f0841b384c4d08c27130e17ac29a88e1041e15944e78ab517720834a5e4431a16a007c5e1442781fe0e62212cf711f5509ee0f189a8836f14e404e81b703d61aec9958f1d0cae09ec0eb859b02c215fc82c44018e5207443c3437d8d7625020c5c545031502c634d85451a4216940b080b084db0dc435d8a5d04d90d7e38f8c8106610c061ad8e15244a0d7a16cc8c70acd0a569cf90b883fb0a544e0413d827a441a0c2c18503ed06ce2008d9c816302c47ad8586821f115c17d40bf8ca6153c692409785b243e2027c7112085001630a91071d0228ac0028547017e01d46af8651021e2574a59879713c6130494087af0405001630a91071d02027429c89e3000a437c2c940058c2a441c7408539013a195c04b8005009e1acca5240058c2a441c5158e810a72278c04b89b9000a25bc512809d0cae1edc51081d707b64fbc35d895f115606dc4e78a6903661c7c0fe86a8836f200c22a41b38c2a441c740809d0d7628ac29c89e3000a25bc1d3865707ba29a40d9871f0db1025e5128615220e3a0429c89e314561edc1b381b72502025c51086ed06020e841e48adf0f7a13044af88ab06fa24a42f080311dea039c60e8d99139d0df630a91071d021edc0db9281012e28945158a210dda0c0456f84c10742027432b8d410f2e0d9c29c89e30bce426c54b8e1f29661b9c38f810b24aa20a46c089ce836f027432b853903ae1f0487880750d66467434240bf944202fc4f187d71d021edc30a8547036e195c3cb837d144a1bb4212928105aa132487889cf0bce17f41ee8b4b1291109651087d71d0202fc2a381b706fa289437689e30f6e26e400283a722d625bc4af88ab07b6269c35d8919139e0f7453481b30e3e17f442443dba186278a1bec65721be313c35b89370532458c5a48498836f278c3eb8e810c2a288c0db8201144a2bf42c940bf8fae3a0430a853924e2151c122837d144608045128809017d0df632b93bb09922eb45338478860301045158a21144a080451183670f6e185429c865703ae4a041c183050f2e015c0cc853113ea119459d8f2283af075c87842fb80be29e2149c09d0a8e378a133c50d0dc908fe8f193e083671f5c74086151e5e06ca0fed09b157e3d1450b41b39a7e0df2087c5390a8e10c460140bf82c6151c9388e9d24561c14122947508621b946c1850d0f0501865bf92591d06494c03083cb007a02fc3e2870714de1c34387807f268206cc452931f1c4a0d948f3816d14c603143ca92fd0afa036c2228221024a4e2c0ad8b41021d06ce03f86c50dd600540d9913921aa11d422184450016152410e857906c637142db823f084e08cc6ae81fc847f04e46ca8f291cba4c1c2d441b380fe490c570830d0afa15e4940833506c6109422984430b6e04e41ed8f29110d02fe030803d0796494c92c8b7f0fa6362405f8267074a28ac77f81b284330d946b640bf80c20f2c3e9856d07a23624600925316fe02fc3c992810dc61b9c38f93d9088a146401a91db055e0a4c17e82fb0af610a483285ad1d0208643ed8a2a843325c4490816fa33e288a05fc06107961f4c3038d890c12494c01e8c010f4649645bf931f1b8a02fc0b78ae12682066410c8ceb0c8208fc77f8279948e28f44c989ad13b60754582423f8366291c51e89ad1726276a10cc06116fe494c1e587d30f4618246c4931f017e05bc9a086071b8a0f4401e92590cba1b8c38f81b3148e28f451a89ad13b6190c5c941b38936289a0b7c00d0cba1b8c37393d90a3205bc01a82af05260c0421440bf87961f4c3d192531d062dfc2098c15001a197437186e723b64a9201ec3cb1d060b5c01e80bf226e362412292631cee104c5c58c14817f0b5c741870714de1c3473a807f1b8a104c8068e731b71018692c8a27017e0eec01e8b271d06494c5bf879b129e2c9403086091b12181c3e282451dfe1f741eb8bf724c617349ec8aea80c32dfc05f83bb007a44dc7c386eb14260184512403d8a8e17fc26780fd1ec600f44f540bf93722dfc5128b7f24b2494c10c8b27017e289c3cd894f164a261c1a389e30406)))) (q (q (ReplayFast.packedGroup 6 0xb549548429082e054c60e4455a6b6331c144d36b170e0a22173c96305cd10e66cb80a718320afc95c8a571cb616a2218d133060910966d7943887b3190c395869c877b0a1c34c42cd82e60b3418b438582e6077a1bac11f1fa50d5640b886285ef117c33382cf10850b964a78c0b12ae24f47ac90f31b0e388a16cc0950632053c65142d38f3e253c5cf877914fd0a76171923480970d8c025428d8dce1b8c9ec851923250a269b58bf8850b058c63690a9277a0e7c7c7946e84831cd46a542318c862f4c14481dc81f7155407d42238d6e2c4c0fe89370cae35542d581931595083e22c866a81f7132432b90f11fc2397c22180fb006904fe09f8bae841b0d2478a404b9b6606fc67a91d5242a1a2437584f10f2a0b04940939d08de111422180572972005484089450462178c50e8e4303961c7c3a2804b041e088c25589fd139226041068a00841f27644c88a4513da083c52442238446276c991899322e6291a111c869139a286c4c289e1041f0f74106c3410f0d07ee1d692e483f31d3473c41d7805a22220e1c94f14e22c944a8918b039a00fa0dbc4290eea10b20d6ca4f150d06764bc8a2c83274794142418f8cb619649bd8902830f0c3418284312501056632786b3159d051e0d28976828b1d241cc839d048a389a08ac1f903f6061c14e8d9c82270d6c1f582f7065a0cac1dc81591a0610240fb410f896e0522077c18f255503560c9849714ae30a42d440538e8a2a446df819314ad00ae8648562805300ec08a80ee800715640298373000600a460f809c8053000c404855900a6468c61380030ab200a43138a21140a001401586b71941000e51280d51426000c51587ff1f2e441c2ac91a300522884376862700a60dcc7a88b63140a001401586bb163a37ac3a2865711d649e4643822308fa155a06aca2500a6156408780d51409043e29c89e3008202744328a8c81ab156429c89e3008228ac0148a210dda189c3db85810a6645640028cdf0bea17cc06a87df0d4a3adc0db83a91342068c54540d58a661bb44b8896f122e23846078b790cd6159c21282d28053014c1b98559005203543288a2b140a001489d89c3144a000c68f8a13144614e403a88ae8057156404e8a23234600aa06ac0530b5e0dcc2ac8b6d0f6600a404e86bd1456284c0018a2480a715643db801501aa26e408781131426014c89d8539013a0d9c32b8c471a8a0f6402c86bb1b824a04a2281d680a715640898a130a72278c08780411456027451280d51372261c0a28a211ab6121c4e78053140a00142da8aa3214a2682029c09d00a6311a0a2c5590226284c04e80d513720d9c8818b6d0b6a01646234113821e289406a89b90ab2000c1ba8a2a821f03544dc8559130e1d548ba90df189e2884313809d1446268450991a30c86004429a914f167231c446e88e30332067437b88cb1c6213e424189e31936235a06ac0150ab2261c1748147035a28ac0e18a13013a14e44f1838d074e1dfc42a88990226273c76e80d51442043c4d08789197d044e1748559142614e41c689e300ca0ce47908fe716b20f7473f888b039622ac5a78d9913423134089814502ce216c43041c3828e261c03285352012043c4738edd112a273c5368976835b051c40485590082284c29a810f0ee21c542da414785d20d540a3417d9d621ffc1ad875107be2e5c28f9198828f289417489870ab228ac001820d142614e44f1838d0efe22644b78147139e035400c414786720c841ee8fe7022f258c7fc40d581aa16d4172410f802a261c021882c805728140028a98800717ac29a855900560d9c001896511c221dc464810f130e08348a7910316da1acc32790090ac646242da805708a6083c02c8c57139e3c7c4d0826f03320cf423e80110706084c25783a1076a1d6441489e2821f00ac0018965021e045c36086b31342288c0d68250821f17ac29a810e805717ac29a802b021f356c510402b821e1f5c2dd8755022e1b043598a2304a2080c2d7802b13c619440358a87151219c208bc5eb0a6a3e94502800504a2337c511864f186641cc81892af0e3e3b1423e8e330d8623ac53088f5028d043e4dc85eb0a6a15644c3820d156a356c2b288691442239c47086eb0d66193c44a89650b221a1c9429365033242cc9da897703861fcc4e740038bd61eec3768a210ca21bac3df83a10fae14d43aa8559109e0d9c4d08003130e09048c486b316da164409085b50946114c5ec8f1f070611f402b82d880070d9c2f587bb0dda288432886eb0f7e0e842ac80030b5e094451186b30b220ef4090828d17b211b493b40038f662db400182511445000e2ac809d142614d451191a30eaa3bfc087861d0006238c4b3897320123e242b187bb0f7e1f7437a811f2876045c7e982c70c962102001c559013a284c8d185350fae288c3aa8eff021e187436089a1127a248c6a680030aca21a446e88e10dd61bcc59289650fba1efc32883d7074250ec22a89e306e616bc80f8dbb2642295c34c847d0ce1000e51186c113421d5477f892308fe24f46a68559013a284c8d18535021e187430f800312de1f7408b856311c225940f687bf023e50ec22a8a7d13c60dcc530901f07c6273a08bc6c11342115c23082fb137206b44b287bf023e50ec47840038a6a2ccc5bc88f51f12158c3df8457023e20cc4178815119a) (q (ReplayFast.packedGroup 6 0x15f406786e1097e131401294c10069033e0268d9d26d60a742be85e7020a076c3c980b7048a058c854838905ae08bc2d880d71d6218dc92c8a29000a0e54509824b139e1bac36b84f31a5e00940988165006a124c03593cb189e033c4da8a09140e260c4ce81d5034a167a067c53b2252033a14ec04d1b3a4dac05b824502c6076c3c990a9071208bc2d88eb10c6e49645148005020a0e541608a130496273c235856f12b611142218a59004a313c404813903ea05a435780350a421ddc2158335140a14ec067839f11e62284990831a845f496414e846b12b629641178025101215e409887ad0ee6514214ec5771c7213cc2cd422fa4b211ac4ad8a59004a202483387730f59076e0268d9d016e058c125936b020a39242e98c030cae1b7c117839903b60a741c385770af2436427493e117e6127475883830c6e14840b28034870f49642d58a29009a367405b81630ba6195c0828e49045e0e641d0864126d6300c4e7839100aa2b647588a2b070e0e7c4da8d4f1412281c3aa8c4f07250e7e04884fe870f16ac5148005142604141c389ce872316ac5148005009a367405b81631426174c082822f0c82273c0438a6b070f28144dc82c30721076e026822f07320e846ce85d30cae19049b58c031c9202dc0b182450bce04dc6c4802503b60e1c02a8511010e3c0c3fa8a2b145200140828a13009a273c53592050eaa313c1cf89b511f223b4269439f85860e445048a070727123c4ce43918a763cd42c54387816e092c0ed8035009a36740b18245045e0e6409b802509de174c32b936b1c922b649f080710ae23ac41c18165010218da1c1c41b08461ec20edc04d1b3a02dc0b182451b1228a41178399026e00942f383a10ba61b7c32b936b1806392408289cf00620e0c02b8ad927c201c42b88eb1070e2b7429589390ff20b0c0ed43878a3615421c1d36b0efe0152117c0b7009a36742e986570dbe4dac72481630496091407c804701fe009401a8511070613ac1174383809a36742e9865726d6392402380b7048a03e40128511049603fc01a86df02c615f4274822f893a1484758863682c7092c122816324e2489401a85171f1e50b41ca8ec8816f01346ce80b7045e1e4c96590a8845f39249de839e816f01346ce80b7045e3924023839e845f08bc05b804d1b3a4dac3c982d721521ba422285770b6244b477e8c88845f013483b82bb045e29bc308422fa4822fda05bc0b7045e0aee27984e50dc908be02680b720ee496430840b7809a36749b5857d1a724572026c0b7072208bc2e986570c8239249de8a1326d6300c07c804d008e0e4c1c383d7020a273c92c8be507e20e0c20686930832313c702915d05761b944ba857c883328ac49c8d6905864342206d2591456284c1eb871f15921cdc56e84191ad224e43f1853b1d3108be05b83911c920e4c74e865f0a8e34140108ceb24b22f94206822f0e8e01ac7a5440d9d3a15141f88547145602dc509853101ce2b442598e810b9623d44b790fe816f02dc74e824d081a2f045f2440d816e1d24126865f1d3a2a145f283f107720b6c5418e0508071d1c902417d880a100c01a40b7a6d61bf40be83d7020a11d49dd80b70c8210442068f7716ea2e4223ac3f124b22f94724865d098a0e3c37486e7175a1cdc0359204816f04144e783f102fa49641f78be526d61bf48548a8727760e743208657048a1b5436f86db09ea01543bf84750d2602da23ac5b108ea38e23bfd36b0a2202dc2d88b67053914462d58eb489eb284c1eb93d527c201c4012877f0a22146c27a85710aa113d627a85730aa3154431b477f95ba14ac49c87f9126235a2295c52b28911bf616b8e49076a0e0c3a4800c82fb151c74e854717ca345c26385fd244a1794920824515920e743c9949c820b1dfc37e817d020911363fb83c2853b4dac2d88d1a851b269c48c41138cbe0a72082c10513e628a2082c44d06b60f7c08989c30efe0b7408286510ba609341464113889a0b743e08c4f1012044a3e0c44d22811ebe29080348f4742bc5b2444d8efe0d6c1ef81f126d62cd2028c44d0d46014419947879bfe00923c1c65d0daa03e41ce477f93e61dd6514800313e91dc62bb8ab30af91d660d28fb10aa60bc408f902485030a0449a47518cbe4532251cf7d0592128a391c2d51ede122c83c43ad86a60b547b7848b17fd00fe5d582cb007e000474f42958caa193c1d6940106a60a52333c7890cce237a38ac65319311b0e1e187c50d851b663e986c39c062fda35ec2c910291a6e0d2827e8d130fc46df421f892a1abc123821f284919de8458e788ce336ec6e4417b82f60dea337c7fb1a1918ce32b81eb17324aa487d90591e7602bc55e92b68b87195c1eb8be51c422e622cdc4e50dc116561dd87fb07e225343f78a931881164e3fd92088b231fec31987fb1619161e5ce86e08aff0f8c87b4575876a0b5c18591fd060d15b6400888c8aaf2f941cd4555879632e22a7ca57049a2f02094cdbb1a06057409480068a93147c9ec863c8a4b4c2c78145198a4a1c8c3ad450da5ba168227cc94f164a255c491872114ea122454094270d3112be244883b20661352255d4b92019128e29f88f689370d6416e822889330f5c594448385863ed223fc24b048a219c01a84bd098a19ba189c3130f4111e6a5c917688b3072c2824153869e) (ReplayFast.packedGroup 6 0x278c77f89b90fb604bc4b740b983f208bc2c089f50102035c51540818b5600c44f187d704aa02049c39353240a02e410142558fae00c44f18ca916623aa440482030d824812040c03113c6273c1ee85ab071a26e44c380810672367c043831902d305a444c422f83f2284c01889e313ea26e45118a0524b214ec5148005001e23ac63c41f9942600c4001853514522014511838d04e63a9451085e72945076e0188a29000613ea0bac5ab0a8a0d9c665807f16ee1fc458040b186ce2ddc2d5854516121aec0ba818b0161063e1b8801882fb28ac1ad8581134e1aec7e781eb132a0054633826d060210543be835f142505d601889e322b604141014169801e496451441638b2e1db20afc2fd1b1505462d08a4b0b4904e62a2865704de2a42099c793031d03ee26485470f8e03ea094c2d502be081a082cb3716a103fe16a893f04fa42e207ac0312751035e90c8a0481a3193c4898897173607d2065c987140a024465a806b800a013667f8a04808f16ac2a28511108a15ea018c0470eea373c02380cd04d620148c685e7009a2a1453780b700621e5c52b870f0c1604c40958531073a1b4c7588539020a3a044e7829106e62a6a018ca6f100a46340958707150a0334082879501ae1b4c1cd829f01ea032c06880310a3e147403540d18da242a402380d10ea5032e02385391426035c5378805231a04ac54286d3073603d451583d70da242a438380cb140a11f460840f58e9605f206bca6f100a4634023860b009a2a1405b90a90f960e3c5f284c50dd1034624a80cb9986399205bc7930f0501ae2d085a90b5e31a2026cdcf150a29bc3a4812b2601011e92c804d008e4dac68185471b76039c1d08129142614c405b806b145200148838a2b01a2032c85940d18dd6370c87f40cb9456001438f84b301ae172a023c0b700d61c7c0268e9d0196034485493bb01f24ef407f86db083e0e5c02385e7074228ac74080f50c0e33a451440f5a47e1842023ce9d01a2032c02393bb0f2202dc9de806b01fe107c50981050cae48ac543871f139e496412a8a2a81a3032c0268e490cba0e5406886e7088a03d483b8eca81eb032c72483950cba03443738445097e12cc74e813905ae039c3b88a13016e01ac38f85e70c2211345158e810b8e035e47d87da81a3032c7248395016e01ac38f804d0dd6034483b84f314de28a42f380050c22339c04240d19c920b5c06580d10afa15dc0938ab281a3032c724838b05ae3a7405b806b009a11ac23780d1004a09c406b8579225a2cc4a28815101ea042206bce4901960e2c02685b11b5e035c21740f5988224ea06bc7a90851034603580cb003e03d491592590e39032e035804d045e392416b80cb0da60e6c2a180d108d61732068c57d0aee04cc55940cb809a01ac1178e491d3a032c06b80d10af615f40b180cf819e0f0a068c46b01a200920b1c139142628a405b80051c9201ac38f856f0c2212fc697847d0a3a127c3a28a2b0fb625c46078ded1409035e74e804d00d608bc09c80cb1c920b5c89685b101ae058c122824b0dba00942358d2f22b614745988ea90ed21a7c3a941638cba0e6c3738ae5088a15da09cc16314f5035e1e18d35019f1f246c482450735032e026806b045e197474e80b7020a032c099813500f604b41cd82850fa6035c12586dd019e11bc2b981db1452001438f89cf145618dc0b2922b006a1d1c3ed89690e5e35a2067c04d00d608bc72480b71a5e147424f80350e8a033a065c04d00d608bc06584450dba41dc2be40cb809a01ac1178e490cba02dc3738389019604e4086841f0e96127c732856f02e904e605b8105009a01ac117865d019616c406b8e9d0dce058c5098e490712501c4e7863703f21f4c09c857d08de05a4515871f245600d43a382559ad20e7c57f41f98ade04c4697816515a5032e74e804d00d608bc32e86e702c6501c00f80b70af206b46c481310196076c31b81652456100c01a41db821a107c39a87e51a6d032e32e80b700d604146a980b50062058488383730f621ecc0728769002e1aec87040b780d6013408285451d3a02dc06581db01f208ba0edc5450b5638d4010865d08de11142218c9f280e16942d0854b05c2029428f863c819702dc2a28e9d00d6013406580250a22076c0fc822fa15233349dd41f98a8a3a7405b80cb004a14440ed85ab00d6392432e846b097e0b5c6978a53280e47fc8968495006a029456e81f902ae15247a680172699076e0238e490cba12fc98940d18f2642a422293b4819701342a285ab016e0edc122839707361e4c85493b514f6112c12a40b78a8a16ac035804d0d9e0a7436990c11a4a4eec1cd80b7004a29bc13880cb03b615ec77e8c550ba22b74068941883b716ac2a284430b42174462a40cb8b5615142bb8d7708863bf42d280cb283102de00f907720c501ae0268d9d26d602dc122816303b61e4c854838900d616ac117429d89e64a82067c63702c901ae05b81db072a0e2485482d705821e4c0268d9d02c6284c125824526d604144e792591d6228a40028637045e16c406b80cf00ae15cc8968021025a059401a84c50dc234bc23e849300d62524627829d0a7632cc51094a91fbe288a14ec9b51412281c4ce825915dd033e08281db0f2601346ce936b016e09140b190a9071208bc2d880d71d6218dc1ca824b053a))) (q (ReplayFast.packedGroup 6 0xc13c41638006379a0acc00316b504f600185b2825f000c51341298006202a08bc0030b6d041600185b881ff000c36540fb80061b1207ac0030d9903be7dc83f315f103b60578c2c80831514726804106a20b5472480ad15b20154196830702b64aea075c1930d4d01ee2d6807b1cf5035e83a857c809301243cb40858006021451340d18dd612cc0864085a292021439a8041142640542b680cd1446273c5028a2113c6190c1658ec0819b15b440087351ace49a493c863881734cbc18381b102bd02c63228647121902ae0768f48813b12241894085813a021439a86ff0ea21944370847f00820fc4400823716c238fc1938178813b09042b686510e6a1bfc37080850082145c017907128f5021637f844080eb194c223868a80db42a4213406b8dc611fc370405980da0152023cf3325c5010e0018e1c8063327401a400584960ff415940038086000c03a8059000a28ac3ff9107170615ac0754005813a273c0019259145202145098043006201640828047000a278c1ee87df12e2303c035409d8006016432b8043020a011c09440858082000c51580430062016403a8a2523de151c4f18657010a02743cb85e7244a4a04a3a84c90e3e25fc40c409d8006151c021803100b2041432b8797262a03ec94040858086000c02c8105090d02061d081991ad5016602c8a22808f016451180430162000a002c61500b2010c00183671446001451587ff0cde2dd40424005800618543eb800515ba021c01889e3008601645118105013a01d42d590a50316273c4d08987067a2d6444d8971113a24f4023920302760f741658a2514424ab451486ed0b023a241528f4316f2142c3dd90f3022e17bc2f88a7e800b00140408e80813b010c001836716de0334042c00514510166001807500b207fc34780ab0d8e010c0ba8a0500b207fc347809d017228ac0428a130ffe14ec4bc813d139d02e603a805903fe1a3c05586c7019a02e451440cd8006010c40283cb07a21f4205cc68f00ea3bfc2c08005017102ae34780750086000c1b38b691cd62ddc5158a29000a02ac77f80b991261f6a055c04300060d9c5bb8a04813b261c02c81ff0d1e01d4001804316620db436340599342016434780750086000c05c809d0156481204ec04300060d9c0208a130ffe14ec5ba8a0480b3027406b809d0d1e01d4021800306ce02ac0668b7700b205d4363405980860d9c001868f013a02ac0668b7500ea016490240cd80ea000c021899d1ad202e6360836a813b02e404e8a2a817316040558a29000a1ffc244803113c6268466e8a210c8634ec2318cd507ee273a055d259000502762c08075144a478468f8a13000a02068f78a2880eb010c4048d7f010201d44d040818006010c493898680eb020405581d5013a01d4020804322ea000c0188c531456278c1ee90df067a25e412c8bcc8157010c86f8a22813b010c4048d7f1342000c0218927130e1e3403a8041000628ac01889e301020f740218c53019a28a40028a9d11363b92040c0750086437c4048d7f0526273a03ac0430006314c50980750a76281203ac04321be288c001804318a6281403a8a2b1426010c00180cd1452314c002836721be249c4048d7f22ea445c60789710102273c07f80b30396065451040818006010c6298a2b019a28a400280310c5501d6509804321be000c49388091afe2bf48ba8c530f32273c06b853b00ea26240ce89a280eb0334514803113c6000c021892718a62bf44048d7f0f32273c16590df000a01d479c898b134a2824479833d0122228418c873519b101d60668a290006010c4938c5315fa20246bf8799139e001401889e31746035a001c00300860d9c3ba91ef1cd60f2c9c18a0313ea020435d807517c2190c511407580ea2882040c0430eea47bc219407580061dd402183671cd60f2c9188c8c8007010c1b389f5000628a406688051cd60f2c03a8c09030e19fc64640759442010c4fa8003145247bc509853507960d9c5f0864323de010c511926f0865010e03a8081008649bc07a407580ea1dd2021c04300ea020401889e300822e0c04e89cf015628a47f480031366266c19b81db17b61acc327816302b102ae040866f019602745c187ff008201d432b8745195649e4077930b015502763ff913f0101010e0408075183e35541b985b51af601d40668a290006020440489b31456027488189f70d6e1ed401889e3074e0b1400a8981008616d4555942f13360d0c560409d8062063c4f1406b80d6261a03ac0b900ea020406889a70d762e0c146926f1456273c51486570139034604080d10d6e0a6411140d1944a03444dc89a1068603d48ad898681a3268492c80d10062278c514894b1371034603a8a20819719dc33740b9a432020401889e306fa080a03ac0810062278c35980750ffe02e44a08202817301d43ff8a2b100a28a404086b31662193c01889e3013a273c502817d0405027600280810062278c72a897112de226c607800f136a25ec65b8e7080eb26e404e80810d662cc45b89103066a2c544e780311c26193c44b81cb00ea26e450989e3231628ac2c880cb14510276018816913c501d604086b3162a384c5b8864f112e3b9c237807501a1020605c8081189e010407a4081825e02e40208a2b01020272097c0b923de28a400280b9008247bc5148a2b0062) (q (ReplayFast.packedGroup 6 0x14c02345a58d6a169414f93248c1f19443a286e3021a16645c286b51bea243c0fe87151e76183a17cc6510e0e1d448ec936b1b120be233bc46f0cf642a48c342f98ca21c1c3e983a1247e11c42be805705f114565a28610858f0b1c35e440da22e281206ac5150819014e02987e901aa3cec3fa8495257e16a2332cdf50e8a079407a86a68cb71f7c3ed83d70e3e1b6227ecf6909fa1e5a32ac45b07fa06742d68efd086e05d2329c65d097e1b8231ec36b080217462e88103245518de3278d428bf71b4c12587ae88b70d7422d819c89a314ec8398619184217142b584d111fa17ea0bbc17728251816303835d0c0a15e2316c9832062264a315cb210ce518a62eb8be28c2341cc502460da0622812223c117088d182e5108abb1445111e0ba8579088e41d2302c36b09051666086874501d50c2e7248ad90615102e794840b18d115ce0f182d5065a4a4c057803503520a2400685730b322e9a301c1170af1078e2a2936b095a02ce0f180b28c031e540f18c5e8bff07c405944c78b4a131c2388d891b6d0be6345819905f113a60118021099e29bc32b83bb0a99138e7788f6b0cca33420adc3890fa60d74267870d01fa13ec28b836d17ca426206bc38906ba0f5c06b87df0c2a06741fe815b266a15f42718b19086d035e1c4835d226e2f941f6918d0826035c08b8579053a1e8c77e83fd0a2e100206bc38906ba123c0ce83fd06e20e7c07e87a309d223148be80d6886717ac52f84328bfb1e4c32f865d15f51796a5984830619178e1b586e68bc306fc6568ab88bbf0c143c987950d164d9424145dd880206740ae8d468bb71dcc3b7842a80d701ac53545d5876a13fc8288be5006a040c67645d181fa16dc73183c28b772ec437045b994ca20fc8e38851013116de1b6865d0dc116d632d8d308b67003c8e445b186d643821cec39d176a0e3a1cec7930cba0f0c1ce45af86be14422a6c4ff06d647ec200819d02ba08da1c7c245276a2f941c785cc81ef057407b815b033a52342a645ab86fa2f922d2c64f1a31167e125874d0dc5166e87e87db1e261f722cbc2b7076e37c22c5cba5025d15ee828856d0e8e2f9401a816b014a040c0b2456da0a2195c3a886e106fa0db41b58be5006a4904036456b8e52316a27fc6570e8e13fa2abc54d0dc1154637091230a9b0dac012454b8cd619cc323825f2825028605084770b4508de01a9255046d152629387608a8f1b5c26285568a870db4200453984b61ef2298c62305cd14ae389816d077206da13bc16b1a7a029413b94ab02c91486270852c8a230dac0ce44ff86fa1b8227dc0fd080113d61a289a089db193c52886b526a21a12275d3ed1da60cb2274c3c307f90b461688c9a89b3002c32c849514ae114219ec1eb20b10846008833d0421134e8a289770131132e32a8d7c8993194c2378684898f193c35a8e0e89870d746a144b3872212ca260c715001912ee658887d194d12ce1c38024893b0424003937a893704142d0448f87060dcc01a44878f9e1f341c38b46890706749e4840088ff3bf40ba44078a8220ca06ad2d10e9e1fa406a42498cb6196416a8353280249d409940518dd626e416a86570e8a1b8c23f91bb080e3cc41248051152111fe3758745021a526c5ee8e79230511d60fe81f50dc61ba4005870d0a2e1032231c79b0bd6254a22ec94f0c92302c5768ab6889f0d1c4f1800f132104ce3278132889b196c0f886c888931d7426c875e853745fc14d82be855b0df40ce40b18f1202c212bc257055911162a287628677002c19d4441858e3a9a195c495065510e62448b3e886714d4890406b8ea201aa213c6511c750a56329829484e71fec1394423803e41fa20dc5bb0c2110662dd863c881f16ec30640098b760022003c5bb000d04262dd8108881b16ec26544038b7618da200c5e314250ff62ef8a1287a34fc450943c3a77a284a1d3d41f14250e7e2618a12872b17f450943938c02284a1c8c60514250e3e2ea8a1281ef03dc50940fd81fa284a081c10314250e2e2ed8a12871317fc50943878c06284a1c1c62d14250df62638a1286e718a450943718976284a1b6c4c914250dae2608a1286cf427c509435f8a9a284a1aec54714250d6e32c800b092a3e82058c78b01610d0e26d845c86770d4c21c43398676120a10fc659043d0cde1f1840086571974544417da50205f2193c3a9287505563e2815486271044207430186b22b1a02cca5700b10bf635f84ec85c70d2462540538fd2014a079cf3b01e50b7e1a98d96858b0fcc8e040ed85be03b215cc3530e450a56940829484f70b8c13d42b3a552126a152c65d14a50a7e2a28ada8533193c59e429390023122146c659256d047616b811c850b0b74670427d869e307213cc64f15e909ce1e58b5684e3150c6ee426f8ff62d32136c79317b109ae32b8b9884b3138c224425586c6364a120c6571c1908de32b8a6683270d740c9422f849a11fa090c70b024101de03b936a8447021451541f98c9e250a0edc615010e3a2a0c5cacd0315064e053822d14ae064a0cec5dd142506562f08a12832707ac93a83310f263cec24a92b7159216a20c7c5e51425062e35c81eb184a3aac5e7844f0f260ae20c3c0a7171d0126024805480b34d3c02c417d804a35bc570938f038905e6195834f06ae080a001c003120d05d6001913882d3) (ReplayFast.packedGroup 6 0x255c43c893d12a224543db82c3179206942a9883b16a6047c45983b304b640941098761094e3a42067c3bb016a087c067858b007a0b5c07d40cf819e273a0c0c35f091e059a067c3bb016a033c01e82d7043e03ee4fa81810a6a179c83540cf8f3a253c59290fd14e202d44dc82c31792033c5028a7514c2087c4a78c0b12a21b347a48634819f26e4064879d12a227d42af894f14e22c945e490fd0f6e033c3ed821f0f3a253c5388b2517920b0c87e895117662ccc48a861d0d66019c29a8282819f255c4658951122a07fc05d87270ad620ec47e8f471056189c009906b28222f9c2f485f8816b28944e780cf1cde1e744a780b501f64ea222dc35f0cae051e3cb80f5101d03ee5388b25130e278c20a832114d2281438f80f509cd02d60678e6f016a03ec0a384130c32288451289cf13ea281429a845b07ae2cb451185c30f1618c222dc3bb1b7615820a3c0cf028e03ee05a80cf1cde00f405b8e891d0e187c30e861912a2253c5108a25139e26e44d08a0517662c9487e82c308b620ec3208758816b02d407d856708270eec16b86c503760e441c38025048a498c49284131a45159e05a80cf028f1e6c4a88bb31442273c4fa89871372051c4d040fb816a1e6c4a78b2521fe1f7c1eb80fb0ac30b5c5359263297215d205bc389037502d601e80cf1d0e253c59283bb21fe196c9b58a6f016e116c05a44fb98c20f9a026c9cf009a261a22dc0cf01ea01841ad93ba82f73bdc8c58b5905960f740bd4415939e278c77b8a2287830db40c740fb8b161e7c4a88bb301f627d20b3c2ad07fa040c01a40fb8a6a162c51089cf130e26e455a82c31992199c52d40cf8f36253c592816701f6033c51289e329aa1c7c3908a23008b0d8c1e58657008a28742db839125024f9c2ab415b93ca31ec4ee40cf82ce0f2c067879b02b6179c50e87d30dd6189c305415b92a22ccc8d789f481f7059c1b183cb019e1e6c4a78b25020a005416b83c1182a52e45b98a6b07ae105407d804502b618342ea40fb81f64fdc1194167819e162c0b3821f1af211165108a25139e024c4f1439d86be0db41958450870b0d7c0ce83fd223a4eda10fc21f03770eec0dd84cf0cfe0d9a10fc3bb07220e1c5378025048a0adc0d7839c83770eec3e984cf09f60db41be86d721522f947e641758f3625445998915144228944c3862713722ad42b487671f4d059e4fa89b9130e14d4313941a82b7056c52b8dbb03ca09ac5f2415b8cae325c3cb849502a1035e72c8054819f07fc030868f0cae06ec2c5879f129e2c942b085450f2e0b040679163144a056c06b83890a8a018432b865508b60e0c944848f157a511c7de415b8b161e7c4a78a71164a25445d98915139e162c65d90fd1fde20fc41d88711442261c4f189b91906462c8128384819f01840dd85610a8a162c3cf894f164a195c74183bb27761254222815b0f8a15bc32d82a50c2a2f942d48f29019d056e0308657037615842a283bb0f2e162c3cf895910ae253c5388b2512a2245489b84cf0dd6056c51289cf1976195c2a293bb092a0b0487e85c31fde20d4530886302ce342c38f828d043e072c096831b02ea114c510840b0112261a205cf490cd5059e08886150b52261c0b3808726e6102a0adc3bb0a8a056c32a45618b161e7c4a78b25022e02d42b0852f8712116e1ae85770af2100e21b8482816b045c03086570776116c308860d08061c7c1eb8d9d23b21b0c36c936b20c615dc2bc84cf053a41d41cd8437025a14bc22180b502ca17ea22dc3bb0712056c22d41bb80c200541b1803d143a0e246c486090c0e0adc3b581bb04aa08d42b886a3088a1e6c4a78b250ac3184430687d90d490e8e9b789a085ef0f2c8b442f38ace2f9c02f8faa85e31edc02f866305e6097c1d942839d7e298441d883f1e922f9c17b8662834f0c3c30c8c2120624abc1eb83e721f60062087c1eb256a43ec16282832552271415640738f42253c605807312a22ccc03386b314e223d45d98915058623dc2af86450162069c37882f105ea198c33983a30ac22054364885d11a2185c08740938f3e253c592896314e23fbc1ee8c0714d22d647fc856b012616142cf46cd812640d21aacc07185e18545c2819c8117004417180c302ce022c1aa46a78b1240ac47b42fb85f6199c17a44ab8e3623da1e0c3c10e9206c425544e78cae203c35386a90f2e125c0fe84e68d970b541a881c68d7706fc07f444b8ca21d1408681f90dc607f46fa844b26ca1aec5c246c996662a3c59985350ac6117c25089b70051176639985d88d8f14441fe8391004900a629a8b33005116761af859d0536123a014c8f50aca00a4693459da2fe029c0e58c8f0b5114461c3851084d3195c52b81f119221aa42ce929f01e904de38387cd160604dc32886e30dc209a46c846c590f60e441c391f28687017c1a145ed88c2115c168c2d1105d019e29a85ed00cd196632c8ab08d833ed4917450d8f2a143235ec915166623dc9368ae88a871e542a18f3a8d774a04080881089a71ad4a5f417f8a4e137c3b040018cc2114c22b8efb10720664000817f09a51ade0d28f108d6714d463e45f988ca41ac25894110a4e17e2349c69325fe3fba349c623012a328a2abca6f0aad19fe07e87488cf70934036459f9e923afa029c5ed0f4d011e328859f0e8a183c55487510a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xf400080750b16018403383da80eb1c1c0dd84b3070e08e2033c21f297e1e7c35a894f164a1052030c001007a0e240818f87168e11c41b5881280032894030800100b7080c00c89b9019e278a000c58b00b6018410189cf137226844f182c3066e1e7465d8951129e2c945388fef107620fc40e88351166217c16189f50a6a23dc000803c80c300f438380610156006432889b9019e288c1288ce3045a029c52b86151f7216a427e832b276101864dc89cf0586016c4fa858b007a1e744a8894f212e32ec5928a7121fa3fbc530883f103a216c45a800109a61052000c8511666019c5d9853505861c1c1bb913705e2179c35380290ac61864000405b807a006405a835900ea1ab43838061121e1b8c38f8bc700b502d603a8019007a1c1c32880c91d0e253c59286110c1a1c7c3ec83d70dc6243c77d8471168e1b643524075820600f202dc7db06fe184200cc05b007a006403a85cf26820e941a794b90372070405a8367096632c425d840107fa145c781802f255251a205ac05b003201d49a094b9117a00f41d281c103720d3c16a83cb0e0e19447c391fb07a6139420740758032016c01e81b5016a4ea405a870706ae02ac38384870ca200541158f8709660e441c39499037a4d942398075045f1b8487093d90a3e45e40c7422b968e0f3421085e306d63d14a59822a836b00f43838019045e0e8c10181b4845f00f402d8707015600643cd894f164a05d42f380b704533bfc3084175930e26e47e089f4816f194405b83570e0e3a947c38b47079a10441e381a9104d02de1dd83eb0ce102ae3be86330e8e13b203bc11715ce12e4031d2a909d5006602d803d0e0e1944081830300c2243c00c85e307122c62030c7071df61c542388f3b168e018454880771f0d006601e830302060e8c4dc8175003214544f1871f05f1016e5128229079602dc0558e6f0f3e253c592803d0e0e3e1c02d84130966070425492810b6e1c7c4a3405b807a08a41e58f870bce02dc0558e6f0f3e255c43c89cf130e26844fa8535185631d4229805b00c63bec0cc82b51cda2c1422b82a7039a29da114c0b70156080c737879f12a22ecc01e8707045208bc259838713c608e6328838f06fa108a117cf8703760e844744229807a1c1c05b80ab040639bc0dac987137227d44f180650a6a433c89b40b7807a0c0c05581b500c200f4743894f164a045c11480b70712181458c42298ca21c1c308871f0dc61b840eec1fd170a1aba0dac0ab1cde05d62a2803d120a1c1c4dc80190f3a278c4a783bb05f21f4c592871f1b121f6c3ee80ff048a18541eb8abd0d3e3cfc1cd40ab807a02ac17b928107964bcc0df8103084e42d2081c707098e018207bc19917e102ae2c589b9139e0b0c4c3803d0e0e1e744a88957129e2ccc5d98923164a29c487e8bc9015610545118eff0b2e087c89b8dbd197616242f38d89107e27d4547881481571c1c35a84c71e8229344fa403d944a02ac01e80f7144100f601e83a526820b541e5848b17fa29bc26781031ce605d40da8a3f09ca49da0bace7326f6071432e80230dce103c1b64173853606148bf40fb81f6054e954822882070f2c01e848b099e29bc1d29341294e0ae40d8879b070e13949bd894f0cba194c59291fb0e3e408430840f7807a02ac1d283cb01ee040c4c38a231dfe26841a48b2d161e0f5ca334103869e0b5407d92a902a64fb494640fb8cae39cc5da8629043903b652b826901da2af207bc03d01564d041d281b101ee0f2ca538199069e288c77f80fb140a325467186eb0c2a18643e983670d8e0e24a5c40fb83620b5452b87970cba1e6c24c83c681ef4a8c94f863307ea08fa055ca21015600f44dc80cf13c6080c07b879b12a2255c4a78923164a03ec5118eff0c862f443ee8e9703960f5c969913a81f71e6c4ab88cb12a22ccc48a89f50176064c89d86271d2e18bc835941106860bca07bc9b9019e278c1018359019228143cd895112ae253c4918b25181629d407b8a230c862f5c67185831d2d03de32b80fb07120d74274823915223da45a3836d0a8606743bd80f71cbe18e207dc53b0c2237b40d3871f08fa2c5a067c2dd204202d4502879b0c3214ec4a78ce3164a302c5cf81a7144502d61dd83eb117a0b746dd92631f9a092c117810301fa0f0c1b3803514de009432e86e10a3e1442055c0ab02ea27d2055ca21016a00f4187898713c626e41c68203068e424c3ce89511766320c06780ab1445033e3ce894f164a258c4ab892312a224549398643165a2f443958eb707c2077437781728157278c4c385590f6e18cc08b852f140a0d1c3ce89511766320c4a78c0b164a23d428a863509a23184055856a816b00f41f583bb1b764dac59a8060807b00f451240458596190c3968ebf202614dc2dc403d944202d4067803d0176273c4f1803f067e268407d879b13ea253c592841514d2287438f85e7008a14d483540fb9d0601845fd8a1c807f273c4f182cb007d033e05a80bb007a162c6bc803f8f3a25444a78b2514e2273c4f180cf1fde0f745348581007d033e3528a050c32111201eca25144202d406780fb0b161e6c01e895081f7033c05a879d129e2c944a88bb306ee1edc4e789a1007a26e416181a501f61c9c5db8e230dde22da01ecb33122a229401e8f530bce3cac4fa40fb8f3a253c59290fd14e2) (q (ReplayFast.packedGroup 6 0x3aea0e6c94f036a281205bc1b5141501b603680348077288451589b9008602dc09b868f0ab2268467285f10f3a25442f78b79123a20dc4448873105e29f44a78a71164a255c43c88f5176606947d881df04fe1e247d58bc917e2298401d861d1fe2342a05bc9b90d1e010c2ac879d03c2255c4a78879164a29c409b80b713421be43ce895116f2310c37b883711120aac419887314fa253c5388b2512ae21e45d981a503be082c5a98bc9039a1ee453085410c3a46e20f0c30f13721a3c02185590f3a25444ab894f16f22ecc43c8b25026e310c37c86f7106e21cc44489a103bf069413f82ab041607847368440820733dc376879d12a22de43de8123197617bc0ef8cf70bde1e744a78b2521fa29c44ab893d12a223d4376825f04b6324c3ae87890f1619147f78103107e233c7a48871096e1d9418b831b0fb23a520efc79d129e29c45928951122a29f47e9886f05960f748c58fb5059a077a00dc1230dda06ec3c586471fde040c42d887f116a23f42fb801b04760ec41ee837b16b1084e1ee8fef0d8100e60088038838733dc376879d12a22de43de8123187a17bc7e9879d12ae21e449e8951122a097c15386730ec2129c10941bb824619b48a9825f11fd00e64ac8857129e2c9453e883310c2212c0a08038836b302c592853b206241cc6108485051631ba021c043025d06be1618fef21fa040e530856b176e335a021c9f500862882072c5350d4d010e08189b9026e0394021858a820727d451089b9026e040c2c5818b89ea38bc04dc09b13c5039607289b88313154c25b803b0c3e172a033c35700cd05de212917680870d1c021879b12a2003c0abc98702ab40844f1406780ce00540f5818b07ea26ea081c9b9026e03963cf895116662ecc5bc891d02061e2c072410382061e7a09bc001145103963c4864701c904d6399856c81cb191434a82fa80271e6c4ab8923129e2c9489a872b12a22de448e88cb0912039429e853f17a61e3409a869d10761354775813110560d1c00941358c4630e40a58d8e82630ebc7bd8b7c81cb1e6c4ab8923129e2c9489a872b12a22de448e8c0b17663afc2508c2105860b247be869d0b1a08c45e281a5068a411202fc0fd1c0a1742021c04300be190c3cd8bcb12a2255c48a8b331196039460284a080bf282429984650f362f2c835862f12a217cc02f8b790ffa1af2021c001274a443451d86430d7a2544021410392a2157c072c79b12a22de448e89151796119c4178ef31d7e0b247ca82ed21d102ae055879a819f43a48d2826102ed032e16c80b081931e7c4a78c0b164a308416940b786721a6c4cb40b58f3e02ae280895081170db426c407598423cdc22b808a80cf0af435c8c66800300042aa8001010a1a349d48001016e00045bf80670aaa02d409780ab0002201c03a40b5800203244038701016a121a064c35707760fac62240b5825e00049958555019202d44fa40c996fe000205bc8070d7e3db205aca210a6a26e4511838d13c6190c112909710820bbc55040ab93ea02d405589b8816b288c3218a208157162c7ed89ce80eb121c38b8bdf09663142039c357032616fa033c8070e661c046d8405b81fa1732000c12f00ce01cc00087fb152a09cc289805b081e04c405a87d71b4a0f2c00f8291066a04d49a08af30dd6179c38380ab0f42254448a807505821e2c9d081990cda288203acb33228612aa039c00100ce09cc54a851306c601cc207800100ce2a543fd8af306c609c41fc83fb006a0fc41e583d3026a1e4ca498e5f083e1fb2039caf3152a09bc0aa4067800201cc03a80670ff603fc7b640738002019c03980b50b161e7c4a88bb30b1616444dc87fb1606165449683a11af236d205ac593000101d600080670ff61d1409b406780ea02d400080671a121fec1fb87ef0a3e1c7c4dc84f50fae2cac9298f8d1e06369418087a112ae253c4918c0b1442288c30a84f50c86449c0e5833328424c241609226816b00048c78066815719bc84587fb0a261d1432b927908ea4c2c01a40758002019c039c7fb06ae0fdc68487ef0a3e2cac7c6841f1d4a3c0c0ab8271065a43942168fbf0dce13945a340679372162c0338a2f13aa0b0c0398a370c8600043fd87d724a648246d28a5a80cf016c2c580011372144c4fa85350b26019a039c0010cde032c84587fb0e8a195c2ca9279006a146c3328e5e80cf28844e789f500e6281202dd25300030004515403d86ca05b403c80e48033086498f81890439000601e801900020f2c02d82950b9e4d041d283ad037207049bd846d06761e6c4a78b250e323e1c32984b30e3e184202dc01900020d941e580bb007a3e1c18185e700b61e6c4a88b3300c212cc78781c108a60c3402b856913e901863cd894f164a254459989cf13ea268429a833f0aca015c18382d713c61a9430c81c280b70c0c1e58f870ca21c1c8b48da7037e36cc3ca92811c4a3bec9b2846d14b2438420793d90a3e351c0c74001807a0004030806700b601d47bc87070ca201d40558487016a12cc1c887c929320adc0d7936518b20d9c11740b58e0e121c05580750ca23e1c05b8b47079a0f3c208836b0aae47ec87093d918821804156405b978e019c1878001003200f4383807500b6278c0ff80ab12c6288c77f879b19c61f744ab83d707c2248c27c8a050c4a11649694067944a) (ReplayFast.packedGroup 6 0x1b416c80370552243c785406d857a00dc16c86b10c9e1ccc17d4037825e28ac05a8203006e0b643aa89f5144626e409b89e313421e744a88957129e2de44918b2514e240a432886ff0a0201b44e793210afe2f240d0850505f220ec4178779140902d60978a2b006e0b643aa819b13ea02d43cf8951129e2c9451189b9026e281489d850104a2273c036c6510dfe01b2128c79f129e302c5928c2112a22de48148bb30afe208c29182d280db0fac036805f0e3e4acc68187db06d60d9c12840b5833600dc4fa81371372288c16c87550ca21bfc3cf894f164a29c418189cf0afe2f2405a82f98b020d7c02f8ff907ae01b439c848f03020be40a2406d80be340c37186e10aa216dc125837d077201b2181c6ff07d60bac0bb85070a9e327492042f9831e1394920421186ae0fac17592b3193a0f1a105c615028905de1f5902102ed051602f818f06da0df48548144833700dc16c813b8dfe194435f94cb0f1d00de0978a2b05f2080c01b879f13c6253c6058a23140a2684206843906ba04ec4e740998726009201bc9b914560be4101813713c60b642a285810eaa194437f8d43022a288c4e789a126421e7416181a112ae253c21e887912462c9453883e307ca141418d819b106a082c1088853033202640898715006d0be64dc82f9026d0bee37f858685f30b6417c82fb08de42a435f86ff1806132c9b542fb85b21afc3c742f98cd2278a07cc2dd07d60d5c35f852b099613249b5940100e2439402a868501f211c417e42f785ba405a179d1230f0d0bc61f58cda84e709cc72d42ef86ba04ea176c3eb05ba40848bb83971b5e099421742eb85ba2e041628ed285b300140974001800210ca166c00108350b26000844e858f00047a542b980022fb215bc001111d0ad60008874856700043fc42ab80020f52151c00113a50a8600092048517000455f428380024f1a13fc00125f109ce000895a84e300044a44129800204a2137c00113b109a6000899084c300044ff425b80022902122c001147508f60008a488477000450742398002184a0d2c0011465067e00089aa80270d7402f8013030716ac2004005800a2882009c01300be49042e68399048a42a4012836d0726100209dc01300be4aca002c03b1446000451480051372010c2ac819f1449001604280010076481409b823b137228ac002804280270e54381863c800b1e744ab8923129e2c9489a89511fd6003c321891516f208c45388bb313c6004c2a2825b026223dc1ec8837105e04ec5e488832456273c11e815707d6060c4d08357000a0f1c11c8034830706940c18b1b19a610ec406425b8f3a254400789e30c8624545bc8231129e2c944ab892310f20b0c4e7825b075e310c5be805f0bce10240c0425b8586273c00789e307d60b0489a8feb0eaa0f64419883702760b1c444922b086a0aac6ce80ad17020ccc35b89a08027004c50242518c2a063a11fc05f073224bc5f2848f06fa063a11dc03b144508e61528453116229620cfc6430f3a25445bc891d122a1bb467b82eb17521ef48a9819f0246101c0e740138402004a118c6f90f7a097c336422b8f3a253c5928957124625440fa83ab1b4107d65bc850b0c861cac7f5869d1d6e4122009c643002506be27d90308077288401d89b90a261f5c347804304561d543ce895112ae253c48a8b79176624f453881370dda07342c78c430f7a20bc1d0896d0d120fc432b87451b764dac0fa81ff1c5e06bc4e741f5934206947d88e911f56114c66980371cb603d44c386a9048e0acc3c281f4845f195c6fa93e9039639e46ea422b80760214512421f8e7620046d8403b807628aa0d7c2c303130624583875c831320dc4998df71062372c398403b944200040c48657035e07fc09b803b0eaa26e402185590dda33dc3ce895112ae253c48a8b79127a2c94538858f0f7a06ec1d781cf2606133426d8cd70ec219cc38f87290e4e0a8c12b8199129222141b6837d10763eac09d8bc9006e00d487a82a107e62b520d7ca21137200ec09b879d12a22de42c789150312010c2ac86ed19ee087c0e787bc831300ec4dc8137031228843768cf70f3a07342f8895112ae253c5bc893d164a29c42c7896d14fa38bc0d789ce83131e7465d81cd12a22de4621858f14421bb44178189134108962cd875e839b1bcc2f78ce4831323343ce8951122a253c592895710f223d40d28fb104fe40dc3c4878b1f56062441d413594e22c941ee8b5f0fbd016e30c8cfe807728ac5108135007626e409b8a250d720af40e681df0f3a33944a885e716f2016c4b641cd8f3e25445bc800f044a1ef43dd891d129e29c4592895711962454033868f008615644e78a05039e0ce426d81bb1fca1e2423e86ab0399089615e86b90dd6138427f852d1a6507861b686e8839b1e744a88915129e302c5388b2518422e7c9178a6107ce4f94205413594420734512405b826a06043818e0507da092c02d41cd840600ec4dc80430ab204dc0e681e0843f3fb44d041e18f3e25445bc87bd0f76247448a81e11d2226820f0c4db039d073637587330ada278a063c011018d00ee510803b0446290a01dc79f026e26e401d8a25057a019c35c895116f22474621894f14e22c9434781cd03be1eec3de896d0bde0e844e78a7d05860ce45e48a610b861ccc1208d9d09ee091c03641df8dd6))) (q (ReplayFast.packedGroup 6 0x25444a78b7917662c9453881550086163c4e790fd17922ef44f180e300ba27d4004856b0b361f6c711861501b101c600180710c66162a038c9b91456036c3cf8003007625444ab894f16f22ecc007893d164a29c4021858f01ca0b0c87e8bc9130e37cc071835f21fa07fc5de807113c627d4073ccaf21520db457340e58006227c4e740db94561e7c001803b113e25444ab894f16f22ecc007893d164a29c402181ff139e2f2419c8bbd00e2036a071ccbb039a29fa06dc9e300ba27d2038c58f00e10366375857a81473f5422e87a0812b1bd429c875c811b186c04a8e8a80e307b4004856b00e1019e29a82f88013163c8fc40058c460f843ef4003826e000c01b8009020e00144dc8a23144a273c4d09321130e1e7416180f1034210f44a88957129e04c45bc892314e20c6c0468089117233146de8649102a20cc37987bb09ae388a002c0030012041c0028661006e07fc03385131372288c51289cf130e1e740e682c312a2255c4a7858902622de45d9892314e2163c41b883314fa21b404d81ab19a6205204dc1d91b7a0c6c046872480cf26e401b8a2b0006002408380670f3e25444ab894f12462c945388c0b1dfe288c51289cf130e28146de82c3012243f47f3831b1b461a442514067806e28ac0ff80030012041c2c08eff144628944e78d0b0f3a2cb4161814f12a2255c4a783e302622de449e8b250b1e01c437981cd28ad002600180370012144c4dc83f700ce0e8c0028a23144a26844c3879d039a03c44a88957129e278c5bc8bb31246302c16e8c430b1e194453e882f00f6461c6018a0526d631840b88dbb0e4a0e848848edf101901ee4fa85eb02e9019e4dc8003083a00244dc851314461e744a8800f13c62e040438067140a14ec412406786ae36b41fb82eb1cf24a52004c9b9006e28ac187800300120e8c101804300f61e7c4ab894f10f22c9499d8eff1342261c5028d0b0c42188c033407b8012010c1018003074600dc0948a2b061e3bfc1ed8a231342261c685879d165a18540a78957129e21e459282ed074249045be85e70b5e32ec033c3e712020a1c1064009800610740ff803714560c3c03380371456010c00283570252000c511879d165a25441eb800f0a0e06a44f18a5705ba002410882d91c160422021c037144900261f582eb06be141c1b9839f09223b0c24d4003826e002401b8043000601ec3eb85131372288c51289cf13424c843ce81cd03420b0c21e80f112ae253c098893d10f2248c5388837063622ec0a588b907d21a646e88b11094a1d7a03dc003006e28ac4dc8eff144628944e789a12642342c3ce8b2d0586068418a814f12ae253c1f1813112462c9434c85051e32073431240438012010c4dc807b13c603c44d0407b87ee0d6481082dd230203646c081f7083e3672021c0091d1e00dc515800904060c3c05d8eff144628940ab89a11a161e745968a050c46255c31083e7127a21e44918d0703a62c442528698801304dc02189b90a2600242c58005006e01ec5118a25139e1e740e682c312a2255c4a781310b122de45d989231816163c419809b13ea017455b8a04813717ac79380e480bb16b42a2942b00ba179c67286eb0135017631f805c813706b4543805701ee1c5203dc07b1371010e09b89b90012010c01b81291456162c1b781ff1dfe288c51289cf165a1e7416183e307ae25444ab894f02622de449e8b250b1e01c426687e1089101c653e88310449010e01b8a2b0b1601c40218283048a2cb412d40718b1600dc4de89af137e26c41ee8b2c808700dc5158eff13c616cc4e7400986de00dc03887d70a2626e41fb81a9001201ec16e8dad24f63604a00841f006a19743fa84c50c2a1b84375809b008627d46d287092566039c5d085eb0f76257c45f85c4813719749b5827280f7026c09b400987ee144c1b780a720424b4c0c38507258e39e49669283088605ac0b28043223a3734004882101b6008410d827680e326e409b803714560c3c0ff809b204201b677f804f0f35019e3cf8eff009f253c592933b12ae248c3ed8a23029e289450284f909120ef201bc12f006e013c2c580671d1d013e042812f137200dc1a38987006e0cd42c584f50592013c036813d00e21bfc32886bf057a0fac2c3922b014605ac4dd80e3042e1a1a038c2c9006e162c27a813b00db03e435f82bd0ca21bfc3c784c90d0e01b4238940100e206f49b582fd1f72093c079922b04ce01ea164c037009e162c0218a2b026e1e6c4a789510eaa003c16489e7141206d417742c98f36253c60589e3081a0bba0bbc3ab0be21efa027c12f137200dc027841c80f71bfc9158780809f26e401b858b2042029c17d807b02ee0cd43aa84f5009e04dc02cc0ab13e9013e1168a57057a1afc053848f0b52013c954851d0922143c79d87810e260e9c02c404f845a295c053848f0b52447415e86bf0a0e3acc248819d006a3d7c027827682ef26e401b804300f60e8c2c5833504fe0b7416c83eb05d6141c32e922b098a39841dc817684ff0b2461d407b806e162c19a80a71de240842718cd10a364aa47708f3b00f60bec2478301006a0b3415e827f1a790bee2c58fb901de13d44d84037810a00da17cc5eb19790b661ff905485a7306c3ed42518dd633920f4c1e91d41066e4308140816b1bfc32894150f1d01b635f84ca806f) (q (ReplayFast.packedGroup 6 0xe04239414f80060414389800b15be009411c81c1055e123c1c2414b800604c400e83650ca21bfc0058149003e01e493b90b725020db48fd400b8006008c1af865106d6501c8fd848f0016040462c819c8293000c56f80250472070400185df06190506001835f069e034c0a087110292462425d41498006008416a8295053630640b982df1b02123c1b8868b0016444c62c81948283000c1a7835f265206e425d41318f3a253c592801d02621f9c079c00305aa0d3c73a811901e504c6001801d129e29c44f180d3026204ee4e79321231504c600180d30a8a0b541a78e7512361c4c01184710202329c26484bf054a1a8495494648233000c1b181bf0df601fc7c585e0820f17ac80591d70a6a098c07184dd185503e6696800281ef12d428281d681e703fc13a40f180060d942d68bd481cf179c128401d803a04da072c79f14e60c82068c0c9139500765108a23003a28aa040c6ed175202043de404780060d741ca836b09060724184401d93c6011c068879d12a22ccc5bc89150c8608c44ab8923129e2c9489a8a0513ea44ec00e40d18f3a254448a894f164a190c5bc823112ae248c465800304560d74321872b226a3fac1008a05000a1a7440e83ab11b62df429485e702b212246f2408d87ae4aa43ef86150559011e068808d008e160412289e3047a0694130826f0c860b2c3ce8951129e23dc29a80c987ba0b2c5928a711caa3ed45d580c881c7010c8058375201103465108a2b14461e7c4a78a71164a255c491808d0b02190c89a872b13c603444e786a5059603267f78624811b04dc5108a2b01921e744a8894f008e278c5118b790a1624547f58643011a08ac38f8eff13ea036c3758e05234a156c088845f05a1036e001834f05aa16dc653865f0dc21b8c1be818d255205e2064ca2b0542288402389e31446000c3ce82bd12ae248c16a82c504560d7c2ce848f13ea126c001864306a211f434b801503964d0a023c047026e03244f18a2b0f3a253c5388a2301b3268468889ce8193278c0648a21145603461158a228193011c2a2800306c628ac51080030ab203241d083ab0bfa1e5c1608a230f3a25445bc850b129e29c4592895712460f647f789ce81931e744a88b790a1622b45be87bd09be273c47f81191b3102e6001807d25b60e4c1ca8254808f011c09b408d80061e744a78b2505aa2c3c3ee81cb07ae05e2023c0470a8a01d203dc00302e6247a03ac00305aa3da4724800d26a9011e001835105aa019c4f18047074202e2033c00305aa37141628065872a123c2d740478f3a2df44a88957129e17c44918b25144628ac0fa8a2080870ba4001403b87ee43ea01bc3b71c01000e001812e804f282c4c6805b13a9007667980c8801f1bd415387bd04be39b2004c6f30a4e339426d8026800704dc00180090a2626e400e80370b161e7c4a88b79001e310c01d80430b1e273c4f189870586019c03289f4807700244dc80370b160074001879f12a2003c5bc803b0a26278c4c3806713ea15140238af70dd619dc57389610f760e842f3847f0a8d01c63dd805d8bd627d201bc01d001226e4001803709ea38bc13f40378a2600ec3cf8951001e278c4c382dd00ce1d144fa81b300534dac657401d801226e42898003006e162c02e879f12a2253c5998b7911ea003c6058c430086163c4e789e3140a0b0c29d81cd003a20bc4698859011a01944fa90090bd630ac014814908ae185c25b40658d1e2814289879f129e302c0e6808d105e14ec5388957127a00ec3eb8065134201c40cb82e515ad01c6375860e80cb1f5c34781ff0b4a1bac0c4405d800600dc2c5803b001226e4289879f12a22ccc5bc8bb311ea003c62180430b1e273c4f1805d039a27d441790090a6a17ac42c814901a21eea01bc003001226e41fb9047006e13d40f590fb067a4b243c992870a4a526a01bc0030012411c4dc85130f3e25444a7800f1816278c502927b03b61a22004c9b90012162c0c58002801326e403880370f3e256442b894f181629c4592895117662de451580d900ca28944e78987140a163c16190fd179229d402d8df3106a2984431800914fa05044fa86f320ae0d743dd8057022e4802032c071006e1e7c4ac885701b22544007894f18162c945d98b791666000c01d8a2b00f628944f189871342281416e8a7501c6036c4fa913b10d640a4032807481c7302c59280030a76069a06dc64f0985036603880370f3e253c5388b2512ae232c49e895117662de451580bb01b2036c51289cf134228142c782c321fa2f245de8a75106a2984426800914fa1bcc3dd84db09ae05fc2588209040a0bd48a8914481b701c43cf8951001e253c6058003007628ac1ac89e3140a2e5c1ef808703e240d41b3863681b301c401b879f12a2003c4a78a71164a255c49e8b79000628ac0ff807b144a273c502858f058643f45e48a75026200b4530888914fa095c379854880f738bc4f1407180e2080c03d858b09ea51741d1407b93721e7c06c8003007601c41018a2b12a2253c4ac8b7917662c94538885700f6010c2c789cf13c6261c4d090fd17922ef407180db13ea00240cd834c81b70d7c073407b81b201c44a88b79000600ec10189e301b60bdc03d40db80e2080c4f180370252000c17683a116fa1ef42f386eb20a2060206cc071040628ac3cf80030076) (ReplayFast.packedGroup 6 0xe7405a856f02a104b6661808b25d10126289800b009206a40be87a112a2253c5bc8b2503561bac702812d037604443d089511666256442b894f181629c45bc89150f7a06dc4f78a35140226b44c98a1113b60ea44958c7b0022403c0a180b0836f1e843aa81b3929e29c4592800b0d1e273c0d689e2825b000c3818adf1c0a1bac00b851305aa0d3c09e8a2b0f7600f42f385ff06ce0c1c046812d036d06ae024800b02fa1ccc32b86e10dc602a40ee417d80060124005865706c64cac35c82bd0446138456f879f12a22de49af86eb1c0a1c143dd81ab002a4bbc8de8f4515960db40be41ab8006179c3cf894f14e22c940058e250362273c4f1836706a906a60018733026a06a4702807f0726482c22341a98006195c0b086e30b6e39cc9408ae100fe10fc006413580061ccc32b83110b75012600580490352144c3ce8951122a2ccc0d581b30dd6381467281110376278c09a8a35140226b44c98c7b0be63e9c791864519f504d63ce894f06be04d20ddd20b000506ce001800b06be1ccc32b85b725d106b61658212826b273c08281348357000c3ce894f164a0d7c289865705aa0d3c05486eb0e06339456f85e7145602342ed8c3509d502a6001834f05aa02a427f81528093000c1af87330cae1ae439f85b5126e091c7999281239a0f4402441a980060d7c399865703363934578828d048e0db435c81fd159502de05b8a42833744f4001417983fa2fa207dc79d129e302c538895116f2278c51285bd039a1d0c67285f1139e01344c38a0514fa0b2c0bc40c380060d3c16a80fb0609023e3ce895116f21ef448a895910ae253c5388b2519ca006c068918b033629d44be899713a22c7c4b181bb0c561914104808f0185006e021879d129e29c45928957127a2544456891513d2271c4f290fd0035026e04d8a00834f27748d591d6834328ac4f18c3d1449066e4c680e513a9062600183670362042a0b0c35d0cae008c1ca854c8153000c1a782d509fe4aa413e946527da13ac82781f1006a0d9c05481610781061e1ae807482ff000c32794d882f3185c97a8a9e81671e7c5bd80708147281451580e5139d02763268002813717ac67b402b80060d44059400b826e00ac0bf800b0a261e744a8894f16662de404d8a23144a278c4c389f50b7a17ac29a87ab185617b432587d4813700ac0bf879d129e29c44ab893d12a22de404d800b0a26288c51289e3130e16f40e6809d139e0b2c2c480a32472061c67285190be229f497a8319011205e20c3c0030dd6046460180ff09924a0204ec00305aa0d3c04e8e7508e2246a04ec00305aa0d3c73a8f8b154a300a04dc02b02fe002c289879d12a2255c4a7891516f2248c53889e30102288c5128a21130e273c0e685bd0c8633dc16585f1108629f4419809b0a8102060018a23144a0204510402b826e02740c3817f0016144c07f879d12a22ccc5bc818900e21bac4fa86510bd614d40154197815627ea04fc0030a2601c43758365215a0b5404f8bdc831305fc0c380ff013a002c28980f113c605044e782cb144628940518a048283000c1b290ad26d6050204ec17f0016144c3ce895116f2062c001800b02fe061c2898365031202740cad15717ba000c03e832526a9061e001879d12a22de41b4800b0a26061c0df8ae303f601c4375868b08a6002c289903f13e9061e001817f0f3a25445bc83690016144c0c3809d0312062e3a18070813b28845118643140a02744e74189800601f42d692db25aa242c27790d9083e0ad20c3c00306d20b541fb8bdd1b02079c0d49401006a4a5432e8e5e82ff02140054179859639fc7ae831882e7000c1a98360813b14ec04e415787561f0a005c00b026d04061af865101f1002e0058a2a816b000c1b685e4803b000c12986bb0d15002e05a800b13c61e7c4a78b2526760f744e782290006002c05a8129003a0d3c0ba891b0ca23e2c0a7836b0dc2040485b93d91ca213bc99a8194816b002c4f1801d016a1e7c4a78b251816183430883dd0fb2273c1e280030f3e253c59286110c1a1f644a888f505aa0d3c73a8713123613342388aa502b2179c5be83790b8e140c1934155800611c423786811fc502d600180b50f3a253c592801d13c6535438f86510dfe16dc37086e325020dac3cb836706ba04041218154816b000c1a7801d01a6002c0988017027a02d433a86ff029646240b2801f079247ec074836d1add052e001803d0006246c38982d506d61b846c0922a816b002c00e813101690386001834f215a0a5401e871312361a1423680e082770d9ca29413180060d3c16a835d1cea246c238839502b1002e00e89e30f3a253c5928131001604a499d83d71f2202be00182d5069e05d448d802328ca3b8c5ae80af17ea105c0df828e8017002c098879d13c6007400180d3129e29c44a88b79166604ec001834f00e21bac069814b2312329c0ab83c901d202f605e89f482af000c85a89f5216203a20a5c003069e0b5415f8c1902e61cdc1898304801704c400e800b02522394001834f029646240ab817580060d3c16a801f07923c5ca69829082cb000c0abc91b029f008c3288f8b06d647ea0a5c00306be050614a80f88017000c098801d13c605041af879d129e29c40a58651029e1bfc005801f02aa04048fd836d250235bc1d38055010e2d644e74155a6ca)))) (q (q (ReplayFast.packedGroup 6 0xca40d8921e811f000c16a82c5091e0d7c02b917f014e08b42d484910a3a4dec02a83a704aa008c7a282bb0b5d015e0018ed304f9012e0018363038d00260048136809303bc247804880331ae415e8073003100a601485ff26d500a6001834f001b09e407c400b80063e2c1e4864f0d6a01bc02540098086003400580090052144c05986eb00a2112c001402981961e7c4a78a71164a255c49e8951115a2de40048a2b0252068401486eb0f7a278c51283a912c63e2c0ba89cf1caa29a48c58b5907ba0b2c879814d107e15ac438885b10fe05ec7ec837a8053032c006879f034228ac4a78b2512a222b4004800b00ae278c4e7808f0052261a047c00306ca07e40948a2b0c9e023c1d080c9003e05b414840c9800613fc1b281f90292008c0a7836b052205ac11b408f93c6273c53483dd05961c7c79640578196002c3cf81a10151009e0138a4280530394064401b800615f42bc868108de287a006c0030012002c14c879d12a225645bc8857001a006c3758ce50f7a179c2f885ef1342278c1d083a91036218c02b809726d615f451c85788037000c006800900160a643ce895910ae25445bc8029003633943de85e70be217bc4d089e307420ea440d886300ae025c9b581550af9015e001805700fa261c09f82e28037000c021808f0012002c14c864f00a204343a286e3003607f45c28df4811f0034065808e8053000c004800b0c9e1a1c26481b9250200a2006c0030012002c1ae80d119ca179c066800d0cfa2ab42be400d80060334065800900161e740688ce512a22de43de83a10bce00346398096801b000c00684f108de1a0c7f1400d80060d7414c80770afa05641ad800c819b0024066800a81a31bac06640778006144c094835d05aa0d3c0ba891b072a0a242be807d00ee0032066c00306ba058406680990c76055204cc00306ba3c3c55380990af90336001835d0c9e1a1c34284c904a604840dc826d001a0e4c40892770c05032e004809b001503161eb87df26c102d6001834f05aa028400b86b10c9e03840a98c35027902c6021879d12a22ccc5be83750ad1028600186b10c9e07e402581bf11023894389409b8d6205fc1548f450bb1024e2f8815680b3000c188821e8093000c1a782d5065e2d742d483f503e500ae00186b9053e0d8c96a92db0b5a01f427780a11216436492284188033000c2ae8c3e80130024005865700321e744a88b79009200ac07a809300b2166437580708127000c00c802b01ea0124005865700b21d142cc86a901d60ad4935827109e6056202cc019011e0022015c0190f3a25445bc80090316000c024800b0032002432b8311005601643a2810d0dc603ec5c284ad27d23ea45488fbf043101660058049005607fc00c879d129e29c4592800900b228ac3ce8c3d0086002c34789e50206271a047c1a10f3900ae001831105aa3f141628dc50e8e008c25e86e520da093c48f802a8093000c00c800b0f3a25445bc80090cae012407a880f0126023c3a291870d5205e4038408f8006002c00c804901ea203c049879d12a22de4004809b011e069a049c0030cae0d3c22680ed155e2d7427580930159026e001800b0092006407a813881271d1c123404980321e744a88b79001201240c5408f8f3a253c5388b250012016461e809b14690126001800b0c66151432b879d129e29c40249187262a2bc41608495045e273a024c019001618cc024405980161a3c52180b513d101263ce894f14e22c94004800b0d1e28ac4f18c3d0169006600c800b019a1d54004868f0f3a253c01fca05036a28aa00cc0190eaa016400440198006002c066875500321c0c7028adf00fe03a401f8a2a8033002c00c8733003500fe0d9879c8037000c2a28657262a44f43718af103fa0a3200cc6570d720af461a85211a65002628980490f3a253c6058a7112a22de448a800b0d1e031401f86eb0f7a1eec1d081230bce034407a8009003202c404983a9148628d450089551422276c0f680ca8033000c32b82d5069e11341b3821d061a120c36880ea8013000c068851300921e744a88b79007e1bac3de83a10f76002c2ac835d0032066c00d83a9039e023c52189ad0012264a047c00300921e744a88b79007e1bac3dd80c501a21ef41d0801900160d740cd855900360ea40e784db099a048c98180f50bce253c5388b2512ae24f432b868f016a1d6c38f82b504e215f41b68b8500ae003480381710396023a00dc513003627ba068c0030086144c024879d12a22de401f86eb0f76179c3de812307422454062894f00161a3c0ff8363062201bc0c480d1025a024c5218a35140225540f6854a825b010c3dd87bd024627a44ee89e503da043e232854a81a3000c16a92a307ea043a065c66b0596032a049ca71164a034400280b514ea0b9c4fb89c90596024a05ac1ad13a902c63ce89511666253c6058a71164a2de448a89ef13d227748d589c713be27940ad89990d2607b467988a7016100fe2898049018a002c054803e8147000c940836d016a0f242ee403f9456278c051803e81071c7c2f38082818b000c024800b0cae0d7c062812d00060c4422d40c580060d7c00580490cae051c001800b06be012432b80c502864ba20a8c00306be195c97441438a260e7412c847a818b000c1b180a906be144c32b80b902c21e5c56f80c5092a) (q (ReplayFast.packedGroup 6 0x2de40948a2b01fe4cec4f183dd139e0a545fe81752222094a006c00300020014004833501ea01f400b807b00060b5422693548017010c708806700324de43cd86ed1a2625447db85f50be624540874005800600040068005001607e2002c0050012011c002802b009204dc000879b001a002419a81a100590126000879b129e2c944a88b79026e28ac4f189cf07ba39545d58a25140a14c44fa402d800601f425680030622195c0b08dc504aa0e4c051402b800a00240238137000600040048335001a00ac3cd895116f200140d0835f005a01243758cf100dd01261b580230cae253c592895116f2153404186e0805b11ec04581508057000c2a2807d0b5a4b6c96a80ad121613bc3c992810a1a2b7c12a8495042a05b41134005800600340008a2b00120cd416a86cb25464ad41eb80050f36253c59287dd0e3e00ac2ff8137144a288430683671a26179c046402ba57230a2002c003008600040068a2b1f8a13dc18781ff001202ec0c9834b11521e6c4a789e3144a2c944b1802d000a2812006c009001a00ac023404585460d04159402b800600340008129145607fc0048335061e005ca69817515be00ac08b801d0f36462402782b70342053a00ec003273e078c50a8471053a0072015c003002e06fc006800105aa04a45158009066a00ac082879b015e042c5fa894f07ae168c5928b6a80570004079400d800228ac00685a70f3500360008a2b03fe0c3c006806c802f0004150400d80060b540008a2b00120cd477083d70f36253c59287dd056e068404740018002003400ac07b00110006004800d008e0034000804500120cd400a813d00060af435c935f1c0a01e40b6812501be09046804015826a0112000c009001a01ec0018009001a005c00c804501424de419a802b057a1ae400a81df03d208d40cc8135020a019c024803500aa295496e800080ab295c8e686790561012661a864121d900060828a5702c6295424784951e6600040ae87a4803309bc1a08268802f011400b822300061ae400483350056012486680188093029423b934f159a390a00cc009066a00ac00c81368057000c0f28ac480330af435c81df003200ac12080348057295c0158495048e16a438f861507060b4c4fa402b80064dec02a83d1005330dc03840198d721cf424b8c22802f028401580b8801b28ac022809b026e011400680290012032c0018019008a003401482d50eaa002419a824902a604f400b873d007a1e6c4a880b3009230e403183670bae3982031c0030c2a00a400b813d05aa054c39e824900c6175c03a4063800600f416a8d8102a609249aa80030c2a4dec99a8493073e4a6c11c8cce8093000c16a8009066a054c12483d728ca2d740f8940106ce124c1cf8451198602a2014c00305aa1ae40f592b1057a1574612809d1b0a196200cc00305aa011400483351cea0064687891a80330114006800900320cd4014800300320b5419a8e7502a6360403e891f26aa39cc2eb91d2801b01143aa8009066a003403980630e7a125c6488a5701a608f44f780cd1402029c055804880c7000c16a806281a701140398009066a032c00182d51dc236048bf80a707ae07c461c8a570c2a4a72039c6b9057a01ca006c003066a151400c800c81a3067c1a482688033000c1888018808b011409b40cf93460d244c440cd935a0d244c9406793920d044c0404580ce01140048d730f36253c5118a7101b2278a022c00300ce01143aa81ff01a60324515879b129e2c944ab8923119602ec5118a21139e1a94502816f226a363428484ae8193011c0044067808a019c515879b129e302c2068a2280cf28ac001804500120cd4064813100ce462409d800280cf011403380c9026204f400b8009066a1ab40a540c980ce01143cd8951129e302c592895712462de40c3913b13ea288c51089e3140a308441e850b07b1019e001804500120cd40698a23144228ac4f18a050f3625444ab894f16f2248c592850b000a0f6441e89f500ce000c16a81e31b8a0e5408b815908061152033c00305aa078c48f8dc503620e540ac846b011a50045ae40458012019c022807b93420cfc4e740458006019c3aa800901a6011c022879b12a22de405589f5000616040048335247202b42d690c500fa4b543c985e7121610dc3dd922b12221bac1364047939e0d044c340458006010c02380d303fe019c4f1858101761e6c4a88957129e24545bc8923164a29c451189f51442189c51589cf0d4a190c3958feb107a0114067899f07ba05340ec831e80eb063c0ce812b1cc1011e001835f01a6019c4f18009066a02e43cd825d12a2253c48a8b25002a011c72680750e3e535203ac00325020db43c982bd1cba078437089111aba0a5c38182ab0ede08ca023c0031cea371470283950b5e011c30a8e5513a1019e3aa800900ce01d43cd8951019601ec059c50113e901d603389e300120cd4059810100060d7c16a807501920d7c1b9873706fa036c156818f02563812065c9a10692261a064c27d2552015c2e08b888167000c1af8067053645fc0538c1905be123c0c8818d0b52447406e40678006278c069879b12a2255c4a78b7912462c940338a2102ee288c0fa8a2a815b000c2d68dc5218a13bc96a40678006002416a82c500ae0af419a835f091e019c04781050b42168c24883c7015a) (ReplayFast.packedGroup 6 0x66000801906ce017c00b804f003600c40a291770076185473783d70f3a30e44a789cf135a28f44c98a1114e2075418e404f80020034026801f13e9013600b801b00020114737879d129e302c0278001008a0134034407f806201dc1f7867a809b005c0268a050c3228aa034c00100663924018801706ba017c00c8145011e035a027c01b002e00040228e6f009e2df400b8e6f0f3a2684000837719ca288437b805112b2215c0638986809f00040068017008a39bc3ce8951122a15642f785f11442268451589871446242401c404580620bc47398078803701a400d89f5003e144a00dc069003627d43cd894f164a302c00f80450541007e3cd895116f217ac00f87ba808b000400b802b0062062402f814522ee00ec30a80c48037000400d806913ea013c231800100c6005c0068181008a2eea031c3ed049601fa027c06913ea013c00fc5350bd600041bb879b226230ac4a8826309ba007a027c001001a1d0a00dc02b006200cc00d82d900c60bac1f5804f0a0e45dc52b8dad054a0424277818080df281c02d89d080d300040408069012601bc04640a18c3e0f943ef409f8086266a045c0330cae1d143a885d280c30d7c045402d872a0e4c030802d00490276019835d0f2d010e02181c28137010c0814039808600e2001c5d50005025e185800280d701ac001409382be000a047cad9000502362ba8002811730c40014087838e000a041c0bf000502064eb800280ff34ac001407d81d2000a03dc097000501a6034800280f335ac0014077823a000a03accef000501ce5b0800280e309d4001406f8b92000a036d4db0005019e0218fd280c71fac0014061a6fe000a02cd2ed000501568c4800280a3010c914404f877e000a024cdb30005011e676800280830d3c001403d80fe000a01dca6b000500ce16b800280630ed4001402f85fe000a016c1c1000500ae1b1800280470d44001402180060b5c328811529b6081a00ec00300320d9c69440198006017c00c401b800606c413d4019849a1d2432f90af0e06178a00bc00300020b5c1da8365003253344238891060e00849bd80170a2623645b083f1021234ac0b582650851005e09b8003002e006c00083b505ae0064448940906ca02ec515812900ba00ac030401b80060d9400082d7076a0064183884726f65334448802306ce04a4148927d02d600c200cc0010032006c016801d026d00b60018365076a144c5b083f11a5639cc132830d085201e40b5849c803b000c00c801b000250243cd8951122a2ccc5bc89f514420074001804300020ddc49582a10baa1bac7db87bb1e46048c7e981a3134100ae0018365076a0fac215826505e1006e09b8003000250244fa801900360074289401f96662de4071401d832e17ac29a800106ee1e6c615895108c22ccc5bc80e30dea475a00dc00300320004a04879b12a22de400e818b0035007600c82a08037000c1da806f0ba9006609b80178006000446c9409002b27d43aa80ab000600041da805f14d61d2451583d706ce082c61c400d80060d7c1da82d7047d002626080028003002400680cb026e0024006807b0086005c00a800d0002144c00c80290f3601444a880ff16f2027a00cc003001a000400a81730a26005c02e915705aa002419a80b5052600bc0c28430802f000c00a800d0002002419a807d216e01ec001936b01e201f45ee9157052a007c0a0940108e2006c27284510d4607dc019849e802b04dc00a8017003100560068001002a0654001400d826e000c0008513001a017400e879b12a22ccc5bc87bf074202f4979401d826e005c00680198002144c3a18028801b046400680c90006000400e805903fe12b400c81370f3625445bc89150002144c4f18a251442000c02186ed1a263edc04985e70bde0564229854a803b0074004800d008d007600b800d0002144c00c813714461e6c4a78c0b1442254448a895712461d0c3218a25139e28141078ab68033000c256807d0002002419a85ad25b64b5405684ef25022b7c12a8443043205b401e82e104420fe42144017810a0002006c0030002002419a82d517ba003400b8c7f003204da00bc0030002003440f8009066a0fdc16a803b1cea371400b939f003a28542b88573022d005e00182d50002455c0e58bdd010e00ec289801700320694122823b0c8614ec15c8f7e80330004006800305aa00ec40f879b12a224545bc8080802f000c0208000801b010c0008009061e07fc28980bb0696228c00680170f3625445bc89e3026e065c02e80710b7a1efc37983ab14f9005e00182d500762b8c3cd8951122a2de40408136801b000c16a81e71b0200d41fb88010e821fba002c99b06922602000c79b0006002419a8001000a003400b80191cde4624094817501a206840b24019800a005409b8019002e007c00080170f36068438480a8803f000c16a891b003e49da00cc003002e0a540008a2b025205d448d8a250f3600644f18f8b187a16c200cc4f7000228ac006879b12a2253c5bc8b252676278c1f082e713e9005e0028009019604dc0018009000200143cd807b05aa0cd41508153026606841be8747220a3edc1d080c2801b001400480cb026e000c0048335000a0004006807d0df6070485b879b0342005c03d800305aa01dc2389276802f000c0008005001a1e6c4a78b2512a2))) (q (ReplayFast.packedGroup 5 0x8600280010092006c004879d12ae24f44a88b79002e156407f807113423bfc5128987022202540e680388037002400c801b0ab20d7c002865100021e744a88b7906ee012403181150302123c03685e7051633945be86eb04c628940f6805101620444229839d004a0f0c1b5818e80370004031801b13e9007e4cd89c9002e26043ce894f14e2255c4918d59172636f434c8649102a02244b5401b800206042f38ce50dd6001400b8065005a420404c40198032006c002401da48200cc023839701fa442a00dc0010092003200cc005002b005c000803305ee0054601870914ae490402a806d064636ea005c0010062005c23c807c801300240008755000a02ac00e4009801600244fa401580c6194407c854f00ad00260028009002700040248021001b00040318031002e01e402083eb22ee061482783308013001437f80170f3a000402480310eaa253c5928957124621e400682f7134204540368009139e483c511857f0142004407b400982d2066438a800900b1002e00b8986800f14d40294005826e001c01b8004800f000400280190016144c019865701161d142e982c71b3a01d4202800680170214002c00b0026005c00a801b003e001450089f7013e27ea00dc0230002006400a879b129e302c4a88b790056006c01dc03106ce09343a48dbb07162f8c5f2402b800200c400b8041131d008e00c80610001002e0058017003200543cd8951129e302c5bc800113ea00ac717801f0312006e000801700c6000c37587bb0bce059c89d861515862812005c001002a005c00c89f5003e006c0ff801300c6000c00580e70301006e00c80010066008c0f58dad05b209ac01a4015802600643478017000200cc1bb902f002a006c01d802f1cde00f43ce8ce5135a264c5088a4312a2255c4a785f10bde14ec5bc893d10f2302c7db82e518c2019c12f8281012900be0008033205e195c00b85d3049a07c42ff8629022600bc142403d8026006434780171cde1e744a78c0b004e00f40378988807b005c73780430136265a01dc01300321a3c00b800106ee30343cd894f164a302c05b86ed019e26245038cbb00b641cc39481ae8037000400c8657006602042e940158002006432b809c80270054000875500321a3c00b80330cae1ccc09a80451cde1e744a7902f00361bac67285e7007e004a00dd12300d61d445f2808d007a0bca00cc019003600de0008017006600c403983f1297200dc6dd808c8037006c0008019006600c41f88dbb006e4dac0e2809680330a84026804f0032005c00083770f36007c4ab894f130228044fb871b13f227c44918b251816123489a805b035d) (q (ReplayFast.packedGroup 4 0x5c0008049001639ba003c003066a001400b80010066001c043802f1cdd001e0018005002e00040248e6f002a0032001c003000a0024009800f002e264c000879d129e302c538895116f20ddc0158019004e07340088a012016118c00380508023004c50880171326000401589db012214ec8a58033009626b400e83d709020c7454f81d1059e3302001c0030011003e00280090026000400b879d129e302c4a88b7916660ddc01580190006009c0e6800f0046005c4f8898100b62722007c00900060014009879d129e302c000802b002e00640138cbb039a00cc0258b2512ae232c43c895116f219842ac801d07ae18b43ee87df20621ca430f899d103a00440078039118211a42f8875719c90076018864f0066006e6dd85d280070004002803b00061bac3848f8b19ca007407e85e703050066019804b0c9e0aa435886ff0e6607f43c780030dc2401c7048a5901a9004e0008033102232bc036824d03de01dc01a803105b61d24093807a801328ac0008005003200cc00d8c03004200243ce894f1816005c01381cd12a22de459983770092004c00f8023a016475c13180e280430d9c03680490229006e00d801900121e744a88b7916660014000837700920084083801f8f3a253c59289fb13f227245df8cbb165a43f41f2801f107d) (ReplayFast.packedGroup 2 0x25e04dc002800d00121e744ac885712a22de459980030a26001c0cb81cd000a1944000800b07e2005c1bb802900ba1bac37a8b7d00a201ac071811b023e107c4c089c9018201fc0418dc6801b0014000800307e2194401980310035001e0428003826e001c00180050013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h96 h100 h112 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3299 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4122,Z952,Z952⟩,Z1573,Z2362⟩,⟨⟨(R Z468 u66 66),Z3521,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1120 7),(R u36 Z1748 36),Z2583⟩,⟨⟨Z619,Z3749,Z619,Z619⟩,Z1309,(R u7 Z1973 7),(R u117 Z2781 117)⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),Z2170,Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,(R (R Z4140 u48 48) u112 112),Z989,Z989⟩,(R u96 Z1628 96),Z2399⟩,⟨⟨Z504,Z3579,Z504,Z504⟩,Z1158,(R u36 Z1800 36),Z2627⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1350,Z2005,Z2811⟩,⟨⟨Z856,(R (R Z4040 u48 48) u112 112),Z856,Z856⟩,Z1481,(R Z2217 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z4163,Z1035,Z1035⟩,(R u1 Z1656 1),Z2488⟩,⟨⟨(R Z550 u44 44),Z3641,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1216,(R u117 Z1886 117),Z2688⟩,⟨⟨(R u7 Z694 7),Z3833,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u57 Z2081 57),Z2840⟩,⟨⟨Z889,Z4060,Z889,Z889⟩,Z1514,Z2285,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z433,Z3470,Z433,Z433⟩,(R u6 Z1076 6),(R u36 Z1704 36),Z2541⟩,⟨⟨Z577,Z3710,Z577,Z577⟩,(R u121 Z1258 121),(R u70 Z1935 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,Z2135,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4081,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1550,(R Z2326 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z3308 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4126,Z963,Z963⟩,Z1579,Z2374⟩,⟨⟨Z477,Z3550,Z477,Z477⟩,(R u7 Z1129 7),(R u36 Z1754 36),(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R u117 Z2785 117)⟩,⟨⟨(R u65 Z826 65),Z4025,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1459,(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,(R (R Z4145 u48 48) u112 112),Z995,Z995⟩,(R u96 Z1634 96),Z2419⟩,⟨⟨Z512,Z3586,Z512,Z512⟩,(R (R Z1184 u8 8) u32 32),(R (R (R u36 Z1820 36) u44 44) u52 52),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3813,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R (R Z2035 u8 8) u48 48),Z2815⟩,⟨⟨(R Z866 u2 2),Z4045,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1490,(R Z2222 u123 123),Z3097⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u117 Z1043 117),Z4167,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨Z554,Z3654,Z554,Z554⟩,(R u57 Z1226 57),(R u117 Z1895 117),(R Z2697 u100 100)⟩,⟨⟨(R u7 Z701 7),Z3840,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R u121 Z2098 121),(R u117 Z2845 117)⟩,⟨⟨(R Z896 u66 66),Z4066,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u96 Z1519 96),(R Z2301 u61 61),Z3200⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3489,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u70 Z1091 70),(R Z1718 u2 2),Z2560⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,Z1269,(R u70 Z1944 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u96 Z768 96),Z3879,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1415,(R (R Z2143 u44 44) u58 58),Z2890⟩,⟨⟨Z931,Z4086,Z931,Z931⟩,(R Z1558 u32 32),Z2334,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3319,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z976 u52 52),Z4131,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1617 96),(R Z2379 u112 112)⟩,⟨⟨Z484,Z3568,Z484,Z484⟩,(R u71 Z1144 71),Z1783,Z2610⟩,⟨⟨Z633,Z3774,Z633,Z633⟩,Z1334,(R u71 Z1993 71),Z2791⟩,⟨⟨(R u65 Z834 65),Z4030,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1466,Z2198,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,(R u96 Z1638 96),Z2424⟩,⟨⟨(R Z521 u67 67),Z3596,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u96 Z1194 96),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2674⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),Z2064,(R Z2832 u53 53)⟩,⟨⟨Z873,Z4049,Z873,Z873⟩,(R Z1502 u32 32),Z2265,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3425,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1057,Z1687,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z563,Z3665,Z563,Z563⟩,(R u57 Z1234 57),(R u6 Z1914 6),(R u117 Z2729 117)⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u121 Z2106 121),Z2850⟩,⟨⟨Z903,Z4070,Z903,Z903⟩,Z1525,Z2306,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z3501,Z451,Z451⟩,(R u70 Z1099 70),Z1736,(R Z2566 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3722,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2766⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,(R u96 Z1419 96),Z2156,Z2897⟩,⟨⟨Z939,Z4113,Z939,Z939⟩,(R u96 Z1564 96),Z2339,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3325,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z4136,Z981,Z981⟩,(R u96 Z1624 96),Z2394⟩,⟨⟨(R Z496 u3 3),Z3574,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1152 71),(R (R Z1794 u67 67) u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3780,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2796⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,(R Z1477 u125 125),Z2205,Z3052⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1006,Z4155,Z1006,Z1006⟩,(R u1 Z1647 1),(R Z2430 u112 112)⟩,⟨⟨(R Z526 u67 67),Z3610,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1202,Z1879,Z2680⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,Z1378,(R u57 Z2074 57),(R u117 Z2836 117)⟩,⟨⟨Z880,(R (R Z4055 u48 48) u112 112),Z880,Z880⟩,(R u96 Z1510 96),(R (R Z2275 u100 100) u112 112),Z3178⟩⟩,⟨⟨⟨Z424,Z3441,Z424,Z424⟩,(R u6 Z1069 6),(R u36 Z1696 36),(R u121 Z2528 121)⟩,⟨⟨Z571,Z3694,Z571,Z571⟩,(R u121 Z1251 121),(R u6 Z1921 6),(R u117 Z2738 117)⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1407 96),Z2117,Z2869⟩,⟨⟨Z913,Z4075,Z913,Z913⟩,Z1545,Z2317,Z3231⟩⟩,⟨⟨⟨Z459,Z3512,Z459,Z459⟩,Z1105,(R Z1744 u66 66),Z2571⟩,⟨⟨Z612,Z3737,Z612,Z612⟩,(R Z1295 u58 58),(R u7 Z1965 7),Z2771⟩,⟨⟨(R u1 Z802 1),Z4015,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1431,(R Z2166 u122 122),Z2902⟩,⟨⟨(R Z948 u67 67),Z4117,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u96 Z1569 96),(R Z2353 u48 48),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3301,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z4123,Z953,Z953⟩,Z1575,Z2363⟩,⟨⟨(R Z469 u66 66),Z3524,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1124 7),(R u36 Z1749 36),Z2586⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,Z1312,(R u7 Z1974 7),(R u117 Z2782 117)⟩,⟨⟨Z814,Z4022,Z814,Z814⟩,Z1455,Z2181,Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,(R (R Z4141 u48 48) u112 112),Z990,Z990⟩,(R u96 Z1629 96),Z2401⟩,⟨⟨Z506,Z3582,Z506,Z506⟩,Z1163,(R u36 Z1803 36),Z2630⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,Z2014,Z2812⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,Z1486,(R Z2219 u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1037 117),Z4164,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨(R Z551 u44 44),Z3645,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1220 57),Z1889,Z2691⟩,⟨⟨(R u7 Z695 7),Z3835,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R u57 Z2083 57),Z2841⟩,⟨⟨(R Z892 u66 66),Z4061,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1516,(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z434,Z3472,Z434,Z434⟩,(R u6 Z1077 6),(R u36 Z1705 36),Z2547⟩,⟨⟨Z578,Z3712,Z578,Z578⟩,(R u121 Z1260 121),(R u70 Z1938 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1412 96),(R (R Z2138 u44 44) u58 58),Z2886⟩,⟨⟨Z926,(R (R Z4082 u48 48) u112 112),Z926,Z926⟩,Z1552,(R Z2327 u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3311 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),Z4128,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1586,(R Z2376 u112 112)⟩,⟨⟨Z478,Z3563,Z478,Z478⟩,(R u7 Z1130 7),Z1760,(R Z2592 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3757,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),Z1979,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z828 65),Z4026,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1460,(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3351,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,(R (R Z4146 u48 48) u112 112),Z998,Z998⟩,(R u96 Z1635 96),Z2420⟩,⟨⟨Z513,Z3589,Z513,Z513⟩,(R (R Z1187 u8 8) u32 32),(R (R u36 Z1822 36) u52 52),Z2643⟩,⟨⟨(R u70 Z668 70),Z3816,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1370 u123 123),Z2040,Z2823⟩,⟨⟨(R Z868 u2 2),Z4046,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1491,Z2252,Z3098⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3415,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u117 Z1045 117),(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z556,Z3656,Z556,Z556⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R Z2698 u100 100)⟩,⟨⟨(R u7 Z703 7),Z3841,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1396 u32 32),(R u121 Z2100 121),(R u117 Z2846 117)⟩,⟨⟨Z898,Z4067,Z898,Z898⟩,(R u96 Z1520 96),(R Z2302 u61 61),Z3204⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3491,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u70 Z1093 70),Z1724,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,Z1274,(R u70 Z1946 70),Z2753⟩,⟨⟨(R u96 Z771 96),Z3880,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1416,Z2145,Z2891⟩,⟨⟨Z933,Z4087,Z933,Z933⟩,(R u96 Z1561 96),Z2335,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3320,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),(R (R Z4132 u48 48) u112 112),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1620 96),(R Z2381 u112 112)⟩,⟨⟨Z490,Z3569,Z490,Z490⟩,(R u71 Z1146 71),Z1784,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R u71 Z1994 71),Z2792⟩,⟨⟨(R u65 Z835 65),Z4031,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1468,Z2200,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,(R u96 Z1639 96),Z2425⟩,⟨⟨(R Z522 u67 67),Z3598,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1196,Z1852,Z2675⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1374 u123 123),(R u57 Z2067 57),(R u117 Z2833 117)⟩,⟨⟨Z875,Z4052,Z875,Z875⟩,(R Z1505 u32 32),(R (R Z2270 u100 100) u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3427,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1063 6),Z1693,(R u121 Z2522 121)⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,(R u57 Z1235 57),(R u6 Z1915 6),(R u117 Z2730 117)⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R u121 Z2107 121),Z2857⟩,⟨⟨Z905,Z4071,Z905,Z905⟩,Z1526,Z2307,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z3505,Z453,Z453⟩,(R u70 Z1100 70),(R (R Z1741 u66 66) u100 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z607,Z3724,Z607,Z607⟩,(R Z1292 u58 58),(R u70 Z1951 70),Z2767⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1420 96),Z2158,Z2898⟩,⟨⟨Z942,Z4114,Z942,Z942⟩,(R u96 Z1565 96),Z2346,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3327,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z4137,Z983,Z983⟩,(R u96 Z1625 96),Z2395⟩,⟨⟨(R Z500 u3 3),Z3575,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u71 Z1153 71),(R (R Z1795 u67 67) u100 100),Z2623⟩,⟨⟨(R u6 Z647 6),Z3783,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2797⟩,⟨⟨Z847,Z4037,Z847,Z847⟩,(R Z1478 u125 125),Z2209,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4156,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1649 1),(R Z2431 u112 112)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,(R u96 Z1204 96),Z1880,Z2682⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,Z1379,(R u57 Z2076 57),Z2837⟩,⟨⟨Z882,Z4056,Z882,Z882⟩,(R u96 Z1511 96),Z2276,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z425,Z3443,Z425,Z425⟩,(R u6 Z1071 6),Z1698,(R u121 Z2529 121)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R u117 Z2739 117)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1408 96),Z2122,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z916,Z4076,Z916,Z916⟩,Z1546,Z2320,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z460,Z3515,Z460,Z460⟩,Z1110,(R (R Z1745 u66 66) u100 100),Z2573⟩,⟨⟨Z613,Z3739,Z613,Z613⟩,Z1297,(R u7 Z1967 7),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z804 1),Z4016,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1450 u61 61),(R Z2167 u122 122),Z2903⟩,⟨⟨(R Z949 u67 67),Z4119,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u96 Z1570 96),(R Z2355 u48 48),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u96 Z3303 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z957,(R (R Z4124 u48 48) u112 112),Z957,Z957⟩,Z1576,Z2365⟩,⟨⟨(R Z472 u66 66),Z3545,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1126 7),(R u36 Z1751 36),(R Z2588 u122 122)⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R u117 Z2783 117)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,Z2183,Z2910⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3337,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z992,(R (R Z4143 u48 48) u112 112),Z992,Z992⟩,(R u96 Z1632 96),(R Z2404 u48 48)⟩,⟨⟨Z507,Z3583,Z507,Z507⟩,Z1170,(R u36 Z1806 36),Z2639⟩,⟨⟨(R u70 Z661 70),Z3792,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1356,(R u36 Z2017 36),Z2813⟩,⟨⟨Z860,Z4042,Z860,Z860⟩,Z1487,(R Z2220 u123 123),Z3095⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1039 117),Z4165,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨(R Z552 u44 44),Z3652,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1223 57),(R u117 Z1890 117),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R u121 Z2093 121),(R u117 Z2843 117)⟩,⟨⟨(R Z894 u66 66),Z4062,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1517,(R Z2299 u61 61),Z3198⟩⟩,⟨⟨⟨Z437,Z3477,Z437,Z437⟩,(R u70 Z1086 70),(R u36 Z1707 36),Z2548⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,(R u121 Z1261 121),(R u70 Z1940 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,(R u96 Z1413 96),(R (R Z2140 u44 44) u58 58),Z2887⟩,⟨⟨Z928,Z4083,Z928,Z928⟩,Z1553,(R Z2328 u125 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3317,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z974 u52 52),Z4129,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1614 96),(R Z2377 u112 112)⟩,⟨⟨Z480,Z3564,Z480,Z480⟩,(R u71 Z1139 71),Z1763,(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3763,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1988 71),(R u117 Z2787 117)⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3352,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z999,Z4147,Z999,Z999⟩,(R u96 Z1636 96),Z2421⟩,⟨⟨Z516,Z3591,Z516,Z516⟩,(R (R Z1189 u8 8) u32 32),(R (R (R u36 Z1823 36) u44 44) u52 52),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1371 u123 123),(R (R (R Z2059 u72 72) u100 100) u112 112),Z2824⟩,⟨⟨(R Z870 u2 2),Z4047,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1499,Z2253,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u117 Z1048 117),(R u65 Z1681 65),(R Z2511 u53 53)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,(R u57 Z1231 57),Z1905,(R Z2699 u100 100)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1400 u32 32),(R u121 Z2102 121),(R u117 Z2847 117)⟩,⟨⟨Z900,Z4068,Z900,Z900⟩,(R u96 Z1522 96),Z2303,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z3495,Z448,Z448⟩,(R u70 Z1095 70),Z1725,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,Z1277,(R u70 Z1947 70),Z2764⟩,⟨⟨(R u96 Z777 96),Z3881,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1417,Z2150,Z2892⟩,⟨⟨Z935,Z4088,Z935,Z935⟩,(R u96 Z1562 96),Z2336,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3321,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z978,Z4133,Z978,Z978⟩,(R u96 Z1622 96),Z2382⟩,⟨⟨Z493,Z3570,Z493,Z493⟩,(R u71 Z1148 71),Z1786,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u71 Z1997 71),Z2793⟩,⟨⟨(R u65 Z837 65),Z4032,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1471,Z2201,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3376,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1003,Z4152,Z1003,Z1003⟩,Z1640,Z2427⟩,⟨⟨(R Z524 u67 67),Z3599,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u96 Z1198 96),Z1863,Z2677⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u57 Z2070 57),(R u117 Z2834 117)⟩,⟨⟨Z876,Z4053,Z876,Z876⟩,(R u96 Z1508 96),(R (R Z2271 u100 100) u112 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z417,Z3433,Z417,Z417⟩,(R u6 Z1065 6),(R u36 Z1694 36),(R u121 Z2523 121)⟩,⟨⟨Z566,Z3684,Z566,Z566⟩,(R u121 Z1246 121),(R u6 Z1918 6),(R u117 Z2733 117)⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u121 Z2109 121),Z2859⟩,⟨⟨Z907,Z4073,Z907,Z907⟩,Z1532,Z2311,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z454,Z3509,Z454,Z454⟩,(R u70 Z1102 70),(R (R Z1742 u66 66) u100 100),Z2568⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,(R Z1293 u58 58),Z1952,Z2768⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,Z2161,Z2900⟩,⟨⟨(R Z945 u67 67),(R (R Z4115 u48 48) u112 112),(R Z945 u67 67),(R Z945 u67 67)⟩,(R u96 Z1566 96),Z2348,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3328,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z984,Z4138,Z984,Z984⟩,(R u96 Z1626 96),Z2396⟩,⟨⟨Z501,Z3577,Z501,Z501⟩,(R u71 Z1155 71),(R (R Z1796 u67 67) u100 100),Z2624⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2805⟩,⟨⟨Z849,Z4038,Z849,Z849⟩,(R Z1479 u125 125),Z2211,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4157,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1650 1),(R Z2432 u112 112)⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,(R u96 Z1207 96),(R u117 Z1881 117),Z2684⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,(R u57 Z2078 57),Z2838⟩,⟨⟨Z884,Z4057,Z884,Z884⟩,Z1512,Z2280,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z427,Z3445,Z427,Z427⟩,(R u6 Z1073 6),Z1699,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,(R u121 Z1255 121),(R u6 Z1924 6),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,Z2124,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z919 u3 3),Z4079,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1547,(R Z2323 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z463,Z3517,Z463,Z463⟩,(R u7 Z1116 7),Z1746,Z2579⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,Z1303,(R u7 Z1968 7),(R Z2777 u53 53)⟩,⟨⟨(R u1 Z806 1),Z4017,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1451 u61 61),(R Z2168 u122 122),Z2906⟩,⟨⟨(R Z950 u67 67),Z4120,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1571,Z2360,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3305 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4125,Z962,Z962⟩,Z1578,Z2372⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,(R u7 Z1127 7),(R u36 Z1752 36),(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3754,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R u117 Z2784 117)⟩,⟨⟨(R u65 Z824 65),(R (R Z4024 u48 48) u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,Z2185,Z2911⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,(R (R Z4144 u48 48) u112 112),Z993,Z993⟩,(R u96 Z1633 96),(R Z2406 u48 48)⟩,⟨⟨Z510,Z3585,Z510,Z510⟩,Z1176,(R u36 Z1812 36),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3810,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1362,(R u36 Z2023 36),Z2814⟩,⟨⟨Z863,Z4044,Z863,Z863⟩,Z1488,(R Z2221 u123 123),Z3096⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4166,Z1041,Z1041⟩,(R u65 Z1675 65),(R u57 Z2497 57)⟩,⟨⟨(R Z553 u44 44),Z3653,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1225 57),(R u117 Z1892 117),(R Z2696 u100 100)⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R u121 Z2096 121),(R u117 Z2844 117)⟩,⟨⟨(R Z895 u66 66),Z4063,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u96 Z1518 96),(R Z2300 u61 61),Z3199⟩⟩,⟨⟨⟨Z440,Z3488,Z440,Z440⟩,(R u70 Z1089 70),Z1710,Z2551⟩,⟨⟨Z580,Z3715,Z580,Z580⟩,Z1263,(R u70 Z1941 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z3877,(R (R (R Z763 u8 8) u32 32) u48 48),(R (R (R Z763 u8 8) u32 32) u48 48)⟩,(R u96 Z1414 96),(R (R Z2141 u44 44) u58 58),Z2889⟩,⟨⟨Z929,Z4084,Z929,Z929⟩,(R Z1555 u32 32),Z2329,Z3246⟩⟩⟩,⟨⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨(R Z975 u52 52),Z4130,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1615 96),(R Z2378 u112 112)⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,(R u71 Z1142 71),(R Z1772 u3 3),Z2594⟩,⟨⟨(R Z632 u69 69),Z3767,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1322,(R u71 Z1991 71),(R u117 Z2788 117)⟩,⟨⟨(R u65 Z832 65),Z4029,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1465,(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4149,Z1000,Z1000⟩,(R u96 Z1637 96),Z2422⟩,⟨⟨Z519,Z3593,Z519,Z519⟩,(R u96 Z1191 96),(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3818,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1372 u123 123),(R (R (R Z2063 u72 72) u100 100) u112 112),(R Z2829 u53 53)⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,Z1500,Z2259,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3424,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1051 u69 69),(R u65 Z1682 65),(R u121 Z2516 121)⟩,⟨⟨Z562,Z3663,Z562,Z562⟩,(R u57 Z1232 57),(R u6 Z1912 6),(R u117 Z2727 117)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1402 96),(R u121 Z2104 121),Z2849⟩,⟨⟨Z902,(R (R Z4069 u48 48) u112 112),Z902,Z902⟩,(R u96 Z1523 96),Z2304,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z3500,Z450,Z450⟩,(R u70 Z1097 70),Z1727,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1283,(R u70 Z1949 70),Z2765⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3882,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R u96 Z1418 96),Z2154,Z2896⟩,⟨⟨Z937,Z4089,Z937,Z937⟩,(R u96 Z1563 96),Z2337,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3323,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z980,Z4134,Z980,Z980⟩,(R u96 Z1623 96),Z2393⟩,⟨⟨(R Z495 u3 3),Z3572,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1150 71),Z1789,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3778,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2794⟩,⟨⟨Z840,Z4033,Z840,Z840⟩,(R Z1476 u125 125),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z368,Z3378,Z368,Z368⟩,⟨Z1004,Z4154,Z1004,Z1004⟩,(R u1 Z1644 1),(R Z2429 u112 112)⟩,⟨⟨(R Z525 u67 67),Z3602,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u96 Z1200 96),(R (R Z1875 u5 5) u53 53),Z2678⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1377,(R u57 Z2072 57),(R u117 Z2835 117)⟩,⟨⟨Z878,Z4054,Z878,Z878⟩,(R u96 Z1509 96),(R (R Z2274 u100 100) u112 112),Z3158⟩⟩,⟨⟨⟨Z421,Z3437,Z421,Z421⟩,(R u6 Z1067 6),(R u36 Z1695 36),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z568,Z3689,Z568,Z568⟩,(R u121 Z1249 121),(R u6 Z1920 6),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1406 96),Z2112,Z2862⟩,⟨⟨Z911,Z4074,Z911,Z911⟩,Z1534,Z2313,Z3211⟩⟩,⟨⟨⟨Z457,Z3510,Z457,Z457⟩,(R u70 Z1103 70),(R (R Z1743 u66 66) u100 100),Z2570⟩,⟨⟨Z610,Z3735,Z610,Z610⟩,(R Z1294 u58 58),Z1958,Z2770⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R Z2164 u122 122),Z2901⟩,⟨⟨(R Z947 u67 67),Z4116,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u96 Z1567 96),(R Z2351 u48 48),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4139,Z986,Z986⟩,(R u96 Z1627 96),Z2398⟩,⟨⟨Z503,Z3578,Z503,Z503⟩,(R u71 Z1156 71),(R (R Z1797 u67 67) u100 100),Z2626⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2806⟩,⟨⟨Z854,Z4039,Z854,Z854⟩,(R Z1480 u125 125),Z2214,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1034 117),Z4162,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1653 1),(R Z2433 u112 112)⟩,⟨⟨Z530,Z3620,Z530,Z530⟩,(R Z1212 u72 72),(R u117 Z1884 117),Z2686⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u57 Z2080 57),Z2839⟩,⟨⟨Z886,Z4059,Z886,Z886⟩,Z1513,Z2283,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3446,Z431,Z431⟩,(R u6 Z1074 6),Z1701,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,(R u121 Z1257 121),(R u6 Z1925 6),(R u117 Z2745 117)⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,Z2126,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z921 u3 3),Z4080,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1549,(R Z2325 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z466,Z3519,Z466,Z466⟩,(R u7 Z1118 7),(R u36 Z1747 36),Z2580⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,Z1306,(R u7 Z1971 7),(R u117 Z2780 117)⟩,⟨⟨(R u1 Z808 1),Z4018,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1453 u61 61),(R Z2169 u122 122),Z2907⟩,⟨⟨Z951,Z4121,Z951,Z951⟩,Z1572,Z2361,(R u96 Z3297 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
