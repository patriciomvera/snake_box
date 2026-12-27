import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754200363224) (lf 286739) (lf 286739)) (node (lf 57728185999397) (lf 3424633) (lf 57728185999397) (lf 57728185999397)) (lf 35738356260921) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 9482770506747171700928) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 1572928) (lf 4228243495) (lf 4228243495)) (lf 125358017388738) (lf 9371954918371161129118)) (node (node (lf 981886983818403986) (lf 3195173) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 130857454854342)) (node (node (lf 1008911880453079196) (lf 3162451) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 855786745484361882) (lf 121510330785989) (lf 69826438291535))) (node (node (node (lf 147339658756124) (lf 1711436586065690684) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160357) (lf 3408255) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 139103322218653)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 16040714439) (lf 66528037642341)) (node (node (lf 801734203301724323) (lf 3490139) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723570810909) (lf 1540282755446358038) (lf 17114718415))) (node (node (node (lf 5570207763) (lf 1720444884831944766) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 131951596797976) (lf 11745468587) (lf 11745468587)) (lf 1597507) (lf 53332690001951)) (node (node (lf 10330428900450345582600) (lf 3211535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 123159329751244) (lf 136905372803301)) (node (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 119311441764505) (lf 141303419363561))) (node (node (node (lf 1220629) (lf 141304358969569) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 945866985711370435) (lf 123710025195679)) (node (node (lf 32437673615379) (lf 3424537) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (lf 5436448843) (lf 15571132580)) (node (node (lf 53330676293661) (lf 3227975) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124558541550600218) (lf 14698586323) (lf 68727060930661)) (node (node (lf 1324114368627269666) (lf 3309935) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732417495893935505438) (lf 12765570287405265141786) (lf 811091)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 89464347790445215167578120) (lf 3539321) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738222010401) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 9482761497348356702400) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1835104) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 53332689952801)) (node (node (lf 4093878299) (lf 3227943) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995749) (lf 136354877866086) (lf 103915996995749) (lf 103915996995749)) (lf 7449731147) (lf 130857387475110)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 121510599237781) (lf 16175194343))) (node (node (node (lf 13691617436) (lf 17181941948) (lf 13691617436) (lf 13691617436)) (node (lf 6789194545579406164104) (lf 3539327) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 8265136760400524181660)) (node (node (lf 117657945956498) (lf 3383707) (lf 117657945956498) (lf 117657945956498)) (node (lf 62126769446957) (lf 138550948364346) (lf 62126769446957) (lf 62126769446957)) (lf 126458200178887) (lf 141302345474265)) (node (node (lf 1302559) (lf 3473717) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 53331750412365) (lf 66527500738601)) (node (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 122610110882003) (lf 9372026984762097385646))) (node (node (node (lf 3422773267) (lf 141304358756543) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 101715631349909) (lf 3326223) (lf 101715631349909) (lf 101715631349909)) (node (lf 864788446912544936) (lf 126458065109076) (lf 864788446912544936) (lf 864788446912544936)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 12819095707) (lf 3408193) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 1728595) (lf 1117024664621465828)) (node (node (lf 125906229469349) (lf 3359079) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 46732801122323) (lf 141304358772929) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 105565196386356) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 10404368998033204142098) (lf 3162395) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 1892455)) (node (node (lf 10625756967207516225564) (lf 3424585) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 105016045559963) (lf 14430134467) (lf 68727060930605)) (node (node (lf 127005338427555) (lf 3457393) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 104576584825607806998102042) (lf 1728691)))) (node (node (node (node (lf 1122313) (lf 8523833435) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 3391869) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779502624) (lf 139103053766869)) (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226795) (lf 2031736) (lf 12819226795) (lf 12819226795)) (lf 6912860231) (lf 1585320401457250336)) (node (node (lf 10478020867438799962132) (lf 3457321) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (lf 14027448523) (lf 7047274597)) (node (node (lf 6644129827) (lf 3359063) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 8117540287063797563540) (lf 140203907735783))) (node (node (node (lf 148439304618014) (lf 140754468700348) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123400) (lf 102264782405656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 9298167940976408625308)) (node (node (lf 18143619768341) (lf 3260681) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333678124) (lf 119859653066816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 7047094343) (lf 141302345474209)) (node (node (lf 6375612447) (lf 3391803) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 6510223437) (lf 7584161833)) (node (node (lf 55528894341157) (lf 3473761) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 122609976533143) (lf 62129856946225))) (node (node (node (lf 12013707411) (lf 140754602934462) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3195157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (lf 13758980291) (lf 59930162520133)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (lf 1116998273120665752) (lf 5704933395) (lf 1117024664621465768)) (node (node (lf 1026919682362613922) (lf 3506535) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 1117015867454570708) (lf 1153054011731804336))) (node (node (node (lf 46732801187861) (lf 141304224686305) (lf 46732801187861) (lf 46732801187861)) (node (lf 846773498580123812) (lf 123157382692916) (lf 846773498580123812) (lf 846773498580123812)) (lf 6778691653) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 3490077) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 125359358771296) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 13208364209916567371846)) (node (node (lf 123705863954585) (lf 3162443) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276715) (lf 8043744303020015894674) (lf 13429788193594314162220)) (node (node (lf 126455515504802) (lf 3391859) (lf 126455515504802) (lf 126455515504802)) (lf 140200551866543) (lf 121510733439179) (lf 206716307046456)))) (node (node (node (node (lf 1376393) (lf 68727732019261) (lf 1376393) (lf 1376393)) (node (lf 128105521160359) (lf 3506557) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 3293443) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 12027736550504854511682) (lf 123710025212065)) (node (node (lf 14832345243) (lf 3260715) (lf 14832345243) (lf 14832345243)) (node (lf 828761849185206420) (lf 139654889193596) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 62129454243881)) (node (node (lf 12013838499) (lf 3490135) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 990910679573102740) (lf 140203907735727))) (node (node (node (lf 13825851550) (lf 69827243532351) (lf 13825851550) (lf 13825851550)) (node (lf 1342097980676988962) (lf 119856968712216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545760) (lf 69825498701915)) (node (node (lf 31338296188937) (lf 3260685) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849709) (lf 131954281152576) (lf 132503030849709) (lf 132503030849709)) (lf 1477237857751449668) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3178813) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 12396716473473078771788) (lf 128108608659625)) (node (node (lf 95119098552483) (lf 3195235) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 999917878962077846) (lf 13577312605488510992432))) (node (node (node (lf 14161207443) (lf 141304359002353) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 105785658223678075989245982)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 14698537163) (lf 13134550210374361710628)) (node (node (lf 53328528793625) (lf 3227973) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 6107586627) (lf 1949866)) (node (node (lf 56627600613411) (lf 3309933) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 1117015867454554264) (lf 1153054011328954544))) (node (node (node (lf 86321931657363) (lf 141303956250817) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 120409073901723) (lf 3277089) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 138553498501216) (lf 33538661720085) (lf 33538661720085)) (lf 990906280989769924) (lf 131407277777095)) (node (node (lf 123708011454621) (lf 3342667) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844221098) (lf 186922681647124) (lf 62129856897103)) (node (node (lf 31339370061861) (lf 3539315) (lf 31339370061861) (lf 31339370061861)) (lf 1144019871287689374) (lf 122610245001371) (lf 141303956185305))))) (node (node (node (node (node (lf 548883) (lf 140754200363192) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 3449251) (lf 57727112224777) (lf 57727112224777)) (lf 35738356260897) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 9482770506747171569856) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 1736788) (lf 7449468967) (lf 7449468967)) (lf 125358554259650) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 130857454854310)) (node (node (lf 1008911880453079192) (lf 3277139) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1548349) (lf 121510330785941) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 208915598770236) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 3441023) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744817) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (lf 117661570228418) (lf 123710025113761)) (node (node (lf 14832345237) (lf 3375413) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 16040845519) (lf 7584161893)) (node (node (lf 1351717) (lf 3162463) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 1540278906820018198) (lf 17114718383))) (node (node (node (lf 1812127763) (lf 1720444884026638398) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 119860995244116) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 6913040483)) (node (node (lf 12819112095) (lf 3309887) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 131955422773452) (lf 132506789388457)) (node (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 136904298930391) (lf 132507192074449))) (node (node (node (lf 29138736029715) (lf 141304358969537) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 123710025162959)) (node (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (lf 5167996997) (lf 127558718357668)) (node (node (lf 53330676293657) (lf 3342663) (lf 53330676293657) (lf 53330676293657)) (lf 94905178115550791936065562) (lf 14295916739) (lf 62129722662989)) (node (node (lf 96218610196643) (lf 3375473) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719620923932702) (lf 12765696389844703002650) (lf 811059)))) (node (node (node (node (lf 1597587) (lf 8523849851) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 3187075) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738221944865) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3162371) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 1867876) (lf 12819243183) (lf 12819243183)) (lf 5839052867) (lf 193520556818512)) (node (node (lf 2214830101) (lf 3309863) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (lf 6375989319) (lf 1908841)) (node (node (lf 2885984291) (lf 3473749) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 119311307415701) (lf 17114734831))) (node (node (node (lf 385055) (lf 140754468700348) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 92369177608216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 117658348617879) (lf 3178761) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446953) (lf 139650460008506) (lf 62126769446953) (lf 62126769446953)) (lf 5436399685) (lf 123709890961569)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 6510223439) (lf 7047258153)) (node (node (lf 29140078370853) (lf 3375457) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 119311441748167) (lf 1974385))) (node (node (node (lf 82814444134824463330082835) (lf 140203773386943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452195) (lf 1376296) (lf 11745452195) (lf 11745452195)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 119307817394325) (lf 3490067) (lf 119307817394325) (lf 119307817394325)) (node (lf 1080961229026328744) (lf 131955623329876) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 14966579355) (lf 3440961) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 5839167571) (lf 9150666052579048063144)) (node (node (lf 125906229502117) (lf 3408231) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 29139004497941) (lf 141304224751857) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3195163) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286643) (lf 136354072559706) (lf 33538930286643) (lf 33538930286643)) (lf 7315497029) (lf 57731273482311)) (node (node (lf 106113677910173) (lf 3457353) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648939) (lf 14430134419) (lf 68726792429645)) (node (node (lf 95668787273890) (lf 3482023) (lf 95668787273890) (lf 95668787273890)) (lf 140200686117051) (lf 122610379350227) (lf 1720498)))) (node (node (node (node (lf 2751668233) (lf 8523833403) (lf 2751668233) (lf 2751668233)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238511067168) (lf 121510733455517)) (node (node (lf 954862087519273109) (lf 3227907) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452267) (lf 2064508) (lf 16040452267) (lf 16040452267)) (lf 6912925767) (lf 193520556703776)) (node (node (lf 10805813403) (lf 3162411) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 57731273498665)) (node (node (lf 87650737709102135901454371) (lf 3408215) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 990910679573217428) (lf 132507192058063))) (node (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 105563317338136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 1826911)) (node (node (lf 13745439023113) (lf 3178765) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124835161333661736) (lf 123158187999296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 5436399625) (lf 141302345441489)) (node (node (lf 2080595991) (lf 3440955) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 7583965261) (lf 8121032745)) (node (node (lf 10773132750418941878306) (lf 3490145) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021037) (lf 999917878962176198) (lf 62129856716849))) (node (node (node (lf 14161191059) (lf 1153061708313116862) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 14698520779) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 6107619411) (lf 1117024664621449384)) (node (node (lf 1026919682631049378) (lf 3178861) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244527) (lf 1008925627905638552) (lf 1085498367650955440))) (node (node (node (lf 10182836931263069331474) (lf 141304224686273) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3178785) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 126458870415456) (lf 33538930286629) (lf 33538930286629)) (lf 14027432133) (lf 13208364209916567371814)) (node (node (lf 123708011454623) (lf 3195211) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276699) (lf 1744981) (lf 13429788191944442740780)) (node (node (lf 1384489) (lf 3424627) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 121510733373595) (lf 25233924152)))) (node (node (node (node (lf 368669) (lf 208915598884972) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 3539325) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389105) (lf 139103322218709)) (node (node (lf 1252017190694215698) (lf 3326211) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3309867) (lf 10805813397) (lf 10805813397)) (lf 846776247694688404) (lf 14966972619) (lf 8121032807)) (node (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 1761367) (lf 17114718439))) (node (node (node (lf 1204243) (lf 69826438225983) (lf 1204243) (lf 1204243)) (node (lf 1342104577880981547) (lf 123155503644696) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595480224) (lf 53332690034719)) (node (node (lf 10330428900450345598996) (lf 3293453) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 136352327729216) (lf 106114751783081) (lf 106114751783081)) (lf 1477237857080344584) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 3277117) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 123709085573325) (lf 136905372803303)) (node (node (lf 99517145063587) (lf 3228003) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 999917328870719638) (lf 13577312605488510795824))) (node (node (node (lf 12013756563) (lf 141304359002337) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 14698504387) (lf 13134568226422339960868)) (node (node (lf 53330676293663) (lf 3342661) (lf 53330676293663) (lf 53330676293663)) (lf 94902964506261946789871642) (lf 6107586579) (lf 15973564586)) (node (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956063) (lf 1794139) (lf 1007715))) (node (node (node (lf 99516071190675) (lf 141303956119745) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 120409073868947) (lf 3293473) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 139653010145376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 131407277777063)) (node (node (lf 123708011454617) (lf 3178833) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844221082) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 26940786647049) (lf 3252619) (lf 26940786647049) (lf 26940786647049)) (lf 1144019871287591070) (lf 120410684874907) (lf 141303956185273))))) (node (node (node (node (node (lf 548899) (lf 140754200232120) (lf 548899) (lf 548899)) (node (lf 57728186064937) (lf 3473785) (lf 57728186064937) (lf 57728186064937)) (lf 35738356228129) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 9482770506746634698944) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 1753174) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839618) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740197) (lf 139653278580836) (lf 101716973740197) (lf 101716973740197)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 1008911880453062808) (lf 3375445) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738222026805) (lf 117112149942421) (lf 13503521126143398363182))) (node (node (node (lf 1679517) (lf 141304224522429) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 3473791) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 139103053717661)) (node (node (lf 118208171532435) (lf 3514795) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 131953878499386) (lf 35737416605737) (lf 35737416605737)) (lf 126457663250626) (lf 141302345490593)) (node (node (lf 14832607389) (lf 3391797) (lf 14832607389) (lf 14832607389)) (lf 66524816023605) (lf 8781650092566125297862) (lf 62129454227497)) (node (node (lf 29139809902627) (lf 3211615) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 1540282755446259734) (lf 140203773452495))) (node (node (node (lf 3422740499) (lf 141304358887647) (lf 3422740499) (lf 3422740499)) (node (lf 11611234467) (lf 138548666662936) (lf 11611234467) (lf 11611234467)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 101715094462613) (lf 3260687) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 6778806339)) (node (node (lf 14966595743) (lf 3350935) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 131956429430990) (lf 136904835899561)) (node (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 123709622509721) (lf 132507192074417))) (node (node (node (lf 46730922074131) (lf 141304358904033) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 1474612) (lf 11879686315) (lf 11879686315)) (lf 5704818755) (lf 140202833862871)) (node (node (lf 50031738707987) (lf 3490073) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 15369535652)) (node (node (lf 10625612834976808796184) (lf 3375433) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 94905178124557991190806554) (lf 14295916691) (lf 62129722662957)) (node (node (lf 127004935774371) (lf 3408241) (lf 127004935774371) (lf 127004935774371)) (lf 11732696719070832476190) (lf 12765696389844702937114) (lf 679987)))) (node (node (node (node (lf 1597603) (lf 8389615707) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 3219847) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568176) (lf 123709890977949)) (node (node (lf 810733705035423890) (lf 3187075) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040468655) (lf 1884262) (lf 16040468655) (lf 16040468655)) (lf 6912794691) (lf 193520556818464)) (node (node (lf 4093911069) (lf 3375401) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 62129454243941)) (node (node (lf 6644080675) (lf 3490133) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 121510330671253) (lf 16175194319))) (node (node (node (lf 647199) (lf 140754468700348) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 98966247473176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 9298167940976811278492)) (node (node (lf 117658348609682) (lf 3211529) (lf 117658348609682) (lf 117658348609682)) (node (lf 11215908654132681343016) (lf 116561118134336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7047012421) (lf 141302345474257)) (node (node (lf 2214846487) (lf 3522869) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 7583965263) (lf 8121098345)) (node (node (lf 55528357437477) (lf 3408225) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 122610110881991) (lf 62129856946281))) (node (node (node (lf 10134659219) (lf 140754603065566) (lf 10134659219) (lf 10134659219)) (node (lf 12550791339) (lf 102265856147496) (lf 12550791339) (lf 12550791339)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 119307280490633) (lf 3522835) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080969475564880044) (lf 136353669906516) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 13893214411) (lf 13060754226330580041762)) (node (node (lf 12819095703) (lf 3473729) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764056) (lf 6107603027) (lf 1080992019110461608)) (node (node (lf 810742502202319010) (lf 3424615) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 136903762026649) (lf 132506789224625))) (node (node (node (lf 46731190542357) (lf 141304224751841) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 5704884293) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 138553095848026) (lf 33538661834789) (lf 33538661834789)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 123705863954589) (lf 3490121) (lf 123705863954589) (lf 123705863954589)) (lf 103916399648923) (lf 14698569923) (lf 68726792429613)) (node (node (lf 126455112851618) (lf 3506545) (lf 126455112851618) (lf 126455112851618)) (lf 140200686117039) (lf 122610379350219) (lf 2039929)))) (node (node (node (node (lf 145138219417609) (lf 8255135803) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716705222823) (lf 3441021) (lf 101716705222823) (lf 101716705222823)) (lf 11806208974138999439392) (lf 139103053766861)) (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 2080894) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 123710025212113)) (node (node (lf 10537361557) (lf 3195179) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571364) (lf 138555109113976) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966989007) (lf 66528037642343)) (node (node (lf 11208532131) (lf 3424599) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 972894631594852500) (lf 132507192058031))) (node (node (node (lf 1695903) (lf 69827243663455) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 18143619768329) (lf 3195149) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318524526761) (lf 125357211287616) (lf 97318524526761) (lf 97318524526761)) (lf 7047094341) (lf 123709622460577)) (node (node (lf 4228112411) (lf 3506491) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 62128917192781) (lf 132506789404901)) (node (node (lf 10773348923201055662114) (lf 3514795) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021021) (lf 999917878962176150) (lf 62129722499121))) (node (node (node (lf 10403111059) (lf 140203706269886) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 123159664394326) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3391811) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 5839151171) (lf 16040681643)) (node (node (lf 1026919682631073957) (lf 3195245) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244511) (lf 1117012018962530456) (lf 1153054011731607728))) (node (node (node (lf 10182981046451145187346) (lf 141304224555201) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 11953940565911115702338) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3211553) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 131956428636256) (lf 33538930286613) (lf 33538930286613)) (lf 14832771277) (lf 13208337187768711561254)) (node (node (lf 106113677893785) (lf 3244363) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 46734814781461) (lf 1957999)) (node (node (lf 26940786663461) (lf 3473779) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 122610245066955) (lf 206716307046456)))) (node (node (node (node (lf 630813) (lf 1711436586065690684) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 3359103) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 123709890928797)) (node (node (lf 1252047977422446610) (lf 3350935) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 141302345490649)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (lf 846777897163456660) (lf 16040714443) (lf 66527500754985)) (node (node (lf 12013854883) (lf 3391835) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 52232641372183) (lf 16040911055))) (node (node (node (lf 1543675923) (lf 1720444884832075870) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 125354526933016) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 53332690001999)) (node (node (lf 10330428896601853558792) (lf 3326221) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849705) (lf 138551351017536) (lf 132503030849705) (lf 132503030849705)) (lf 1477237857751449608) (lf 9445746397716005126304)) (node (node (lf 6375858207) (lf 3162431) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 132506252353743) (lf 132506789404841)) (node (node (lf 125905424130211) (lf 3309923) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 123709622509781) (lf 13577312605488242360368))) (node (node (node (lf 14161240211) (lf 141304359002305) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (lf 981897982156300482) (lf 128108474179749)) (node (node (lf 35736342732825) (lf 3162439) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665770) (lf 102157552558725185994768402) (lf 1654954)) (node (node (lf 56628003266595) (lf 3162479) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 52232909905947) (lf 1007699))) (node (node (node (lf 117108257235091) (lf 141303419248833) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 837756402579759250) (lf 3359011) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 128108608413863)) (node (node (lf 864779649745649816) (lf 3211601) (lf 864779649745649816) (lf 864779649745649816)) (lf 855787295844155546) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 57727649128485) (lf 3375481) (lf 57727649128485) (lf 57727649128485)) (lf 1144019321196232862) (lf 999920078253867210) (lf 141303956054201))))) (node (node (node (node (node (lf 141841429446674) (lf 136904768684216) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356162593) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 9482770504547611443392) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 1785946) (lf 11879702699) (lf 11879702699)) (lf 125358554316997) (lf 1843297)) (node (node (lf 1946378261) (lf 3211559) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 131956831289446) (lf 101716973740181) (lf 101716973740181)) (lf 6375989323) (lf 127558852591782)) (node (node (lf 1335331) (lf 3391829) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 121510599237829) (lf 13503584177088541343790))) (node (node (node (lf 1679533) (lf 17181941980) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 3506559) (lf 128105521160329) (lf 128105521160329)) (lf 106115557171377) (lf 9298167940976811344076)) (node (node (lf 86871620378770) (lf 3547567) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695672361) (lf 136351925076026) (lf 62125695672361) (lf 62125695672361)) (lf 126458200121538) (lf 123709890961617)) (node (node (lf 8117414157133615939732) (lf 3424565) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 1712209) (lf 8121032805)) (node (node (lf 55528088969251) (lf 3318163) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 12617996332616565440534) (lf 140203773452463))) (node (node (node (lf 5570224147) (lf 141304358887615) (lf 5570224147) (lf 5570224147)) (node (lf 12550774955) (lf 139648178307096) (lf 12550774955) (lf 12550774955)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 101715631349911) (lf 3293455) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 125358553464916) (lf 132504104607913) (lf 132504104607913)) (lf 1486237360290627659) (lf 6778806307)) (node (node (lf 10671579287) (lf 3375425) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 131956429430988) (lf 136905372803241)) (node (node (lf 125905692598437) (lf 3506533) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 136903762043033) (lf 132507191877809))) (node (node (node (lf 29139004465171) (lf 141304358904001) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 102266661453876) (lf 11611234469) (lf 11611234469)) (lf 6778560579) (lf 123710025162911)) (node (node (lf 10404224882845128286226) (lf 3522841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 837768498751226002) (lf 126458467762266) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 10625756950164884652056) (lf 3408201) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559979) (lf 14698602707) (lf 68727060930637)) (node (node (lf 127005338443943) (lf 3441009) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 12765696388194831515674) (lf 1666398938913718322)))) (node (node (node (node (lf 13020446866) (lf 8389615675) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678565896) (lf 3375485) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568160) (lf 121510733455565)) (node (node (lf 954848893111279762) (lf 3195139) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11745452199) (lf 1966192) (lf 11745452199) (lf 11745452199)) (lf 5839118407) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3424553) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 66527500755045)) (node (node (lf 3422871587) (lf 3539285) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 990910679573217476) (lf 16175194287))) (node (node (node (lf 647215) (lf 16980345020) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 1245208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 3227913) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 117660629778496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 4765294601) (lf 123709890896033)) (node (node (lf 4228128799) (lf 3359035) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 62128917192783) (lf 66528037642281)) (node (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 122609976631495) (lf 62129856946257))) (node (node (node (lf 10403094675) (lf 140754603065534) (lf 10403094675) (lf 10403094675)) (node (lf 12550758563) (lf 105564391079976) (lf 12550758563) (lf 12550758563)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 3178773) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080969475564880040) (lf 138552693194836) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 120410282221763) (lf 1876069)) (node (node (lf 14966579351) (lf 3506497) (lf 14966579351) (lf 14966579351)) (lf 1116994424494424216) (lf 5704933443) (lf 1117020816129425576)) (node (node (lf 1026915284316102818) (lf 3457383) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 136904298930329) (lf 1153054011731804368))) (node (node (node (lf 46732801155093) (lf 141304224751809) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 119858847760436) (lf 12684992677) (lf 12684992677)) (lf 6778626117) (lf 140202699612375)) (node (node (lf 102814874558611) (lf 3277083) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 139652607492186) (lf 33538661834773) (lf 33538661834773)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 106113677910169) (lf 3539273) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 14698569875) (lf 13429734148748914294828)) (node (node (lf 126455515512999) (lf 3359091) (lf 126455515512999) (lf 126455515512999)) (lf 140200686117023) (lf 122610379350171) (lf 25233924200)))) (node (node (node (node (lf 1245321) (lf 2072701) (lf 1245321) (lf 1245321)) (node (lf 97318121824393) (lf 3473789) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 12684861595) (lf 3244331) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571348) (lf 139654620758136) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040730831) (lf 7584161895)) (node (node (lf 11476967587) (lf 3473751) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 990909030104334484) (lf 140203907735759))) (node (node (node (lf 1695919) (lf 69827243663423) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 117657945423896) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595545776) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3244301) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (lf 5436383241) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 3522875) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 7584096337) (lf 136904835916005)) (node (node (lf 10773348927599370608674) (lf 3539297) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115557138605) (lf 972895731106496662) (lf 13577312605488510992464))) (node (node (node (lf 12013723795) (lf 141304359002361) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 123156577386536) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 105785658228184424664121374)) (node (node (lf 7969822186296669536392) (lf 3293461) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 13893198019) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3178821) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 5839151123) (lf 1949898)) (node (node (lf 1368103) (lf 3244397) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 1117015867454570648) (lf 9445818464106941382832))) (node (node (node (lf 10182981059645553156114) (lf 141303956250849) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 120407194820755) (lf 3244321) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 136354475212896) (lf 31339638464533) (lf 31339638464533)) (lf 14832738501) (lf 13208364209916567142438)) (node (node (lf 123705863938201) (lf 3260747) (lf 123705863938201) (lf 123705863938201)) (lf 102816351084699) (lf 186922681647172) (lf 69826572574823)) (node (node (lf 22542605918217) (lf 3506547) (lf 22542605918217) (lf 22542605918217)) (lf 1144019871287689390) (lf 122610245066907) (lf 206716307046456)))) (node (node (node (node (lf 630829) (lf 208915598884924) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 3383707) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 139103322218701)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 14832378013) (lf 3211569) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 14966972615) (lf 7047274537)) (node (node (lf 12013887651) (lf 3440987) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 1540282755446358086) (lf 16040911023))) (node (node (node (lf 1812111379) (lf 1720444884832075838) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 69825498701911)) (node (node (lf 10330428900450345598984) (lf 3162383) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607919) (lf 139650862661696) (lf 132504104607919) (lf 132504104607919)) (lf 1477237857751433224) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 3211583) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 132506252353741) (lf 136904835915945)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 136903762043093) (lf 13577312604388730732592))) (node (node (node (lf 7748434236364146507923) (lf 141304358969585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 14161633475) (lf 140202833862875)) (node (node (lf 50031738724379) (lf 3326231) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 15571132612)) (node (node (lf 53328528777241) (lf 3211591) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550665754) (lf 14430150867) (lf 15973564586)) (node (node (lf 1324083581899038754) (lf 3285391) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216705567) (lf 12765696389844703002698) (lf 1007667))) (node (node (node (lf 99516339626131) (lf 9482770506747171700960) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 1523770) (lf 7449468971) (lf 7449468971)) (lf 116561924366530) (lf 9371954918371161194654)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 131956697071716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 1008894837821505688) (lf 3342673) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 846779546229620890) (lf 186922681532436) (lf 69826572574767)) (node (node (lf 31338833158153) (lf 3408249) (lf 31338833158153) (lf 31338833158153)) (lf 1581121) (lf 999920078253867162) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x307269dc6c30f122c2269cc53f0fb134de02b80a6983b0efc60e4d3589e61b7a699c79503d21c0a698cd310c3e209a698c8271052188460e4d2f976e1372680c4a11a0134b627b847e9a57003424f8d298e02349e383879503d5349627b84849a333464398872314b1348e3ca87d69a432b5c3868ad89a3f1cac5824d199a322bfa68ec82710520ef45bc4d1b864e004c0604d198e56297268bc7110e56296a68ac141029a10ea5bcc61716f1344e1dd8316988317046204d118cc61ada5d6c7951759343e16384369a1b0c943f94d0b97421fba684c89f135a1a32683c9ff0fdd34165118d03990a1fba4b5c9eb12d5228e25d896b114628143f74d018f261c0267fc73d0fa533f631a868c99f730244ff4cf9931a22963f888a5140d33de137802899eb0cfc4024cf3981215fa678cbfd141d33be2e38806984b1ddc6124ced8f162e9a675c8a9143a328a674c399103d339e31f8ca319cb2f842cf4ce394062652670ca1f1321337e29b898911421a2a66ec2ab041d336e5e589be928300c41f088c513be250266cc4930de1335e308882e99ab07243a186e099a7236450588f2991f14046474cd1866a31ba61bc335186d268e50589a2999f0b741d28314999b0cd41638434919326a444ec031113a2322665c4130f661a42664c5370d21331e4e48a1f12c933162a986350bc5330e07d86049913159c6444c95992a15fa660c987142626b265fc8a112d132f622a84a4997714dc25f4cb9876220ba65bc0fb070132d63c0883c921f280c4874cb3995a207a658cc13178d32be3218842995b2d044934cab96822622654c7770d861bc2653c6c30de9329636187770e1a1bca651c63f1081328633b8c9f8f4a213264ec83d19372ff44d54c9989fa131264bc295007132564c48693114322844d74c938e762002648c9251291323e281883c991b0ce4402492594262492645c71b0fe9322632d85b4990f259c4e0ca13138123964da88e498032ce43bb8c00990b22845004c83923a23a650588e899032804501894a98ff05441fd4c7d9082143c41f4c7b85ba0dea460c03101d22304475ca0d11d531e63b0870d178931de638892298eb167c286883c98e71df441e4c71915228744204c6f858e10f2636c3b106f531ae18986e498d31e5c29e87d498cf11f40144c658a9615ea631c389103d2446451891098c31f9c4918a1f13dd317e33684d90c09317623b858e98b71cfc62cc3431005315e3c8884e98ab188c4134c538fea314640f8c4f93fe31365098a109897170c624c87b1001311e2df8806988b18cc4204c438672200a620c55f0b6d30fe1f58b4e987b18e44204c3b8cca16d25f2cbe5041530e633885ba986f0b1c21f4c2d8ac230b261acc2305f530ce4fe87f298630e141ae4c2f89b61812616c6070bfd24b6453892c9857170c5ea4c298f3200e2613cc21130d30964548a1d107d308e4928c21913e307e4ff87f2983b0ef40144c1b97fe1fca60cc7f513fe284c49282fe982f22944c64c1590de2012609c57b138b27144f5898a98230bfc607c98d181b26d44954c0b92ce30265098986980f0cf44034c05972624a2601c8711051300641f8bff93fa2ff650f8a1c97f71bc45fccbcb13f92fde5d087f497eb280450189e697e719bc2dd4bf1912e03a25f7c4910de12fb64b589eb14092fae4468913047124264fd8908925f22a44974be9915227f43fa4be597ca24425f3c737100125b6452896c97cb228c50287f497c7125c2cf850f0de12f864ca8a0314452f7e19c8bdd90f2200a4b0c9fb12c12f5e0188bd711812f6e24984ba97b3154c32384970b3d2f5e448891504712e7e3fa8919973e249244bc8ef112e246411c4bd590ee20025e9c85d17a30eec4144bcf93be24625e6c2d3071e0bea5e5ca1f13912f2627b8028978f11c436c4bc58d861b5a5e1c8611783173c4024bbf88fa162c5dec31b17770ee45dcc3b700512ede2788826976b157c2df85b4976714845d44bb1849e1d7a5d7c1e50e7e1c1a5d6c79300712eae3c4875e97530a6401c4ba790be21321b6c7e906da17fa5d2c3f307e200e25d1c79710b221325d0c9c1173f284c4ff49cf93d6273a5cec2fb1737068c3724b9987e619e442a4b9781f617fa5cac3e906f52e4e45189c497231f745c7c4710aed2e0e5c18990971b21144144b8b8cea2e263398038970f223c0034b8580d215e25c1c8a913092e0637286df0e8a07325bfc8a91322167a5abc00703622d5a5bec56f16f715b40074b798c2a00a25bbcb6f07012dd61da8b73876600a25b8c37f16df0b8c5b6c2e5001d2dae42b885096d3134c0144b678f462d963d0803896c723045b0c021116b224445a4b5f9116001a5aec4db0eb92d6e0388b59800e2d5e010888b141622ca5aac7210dad2d4e4e486f096a3136433985fc969f0b741d2837a969b1d845a5c39910392d2626a8460968f001c018888f141a23025a2c8c100612d0e40d8b419142285259fc9ef143e27f259ec4570ead2cee2b4856b001d2ce638a87f0966f1c843f84b3583760c62599c0890b292cc65478a8d165f1c543f74b2d83921b8a595ca750e2a29da593cb27163d2ca61928a80964f2c840e48b2595022c8e1978a4a96430c7c18a8b1f95020c945324b1d963a2c04584870d161d2c7658e8afd0e2a2bfa58ec70f0e422c1a58dc1150051) (ReplayFast.packedGroup 6 0x1ad43ec49eb8a6e378c73749e993d227ac4d84eff828a10f277ecc4d13253bee24485b29d833b043db4ef99016207277bc6c3158d3bd6456888f911e001a779c2ad116b008445a891e92b327ec4ac4ef1849a0de2777c3ab1051265650189950b413bb60cb81d29dd706740cd83789dd3203440d4ee78346075c1154a119426284440e4ee584ce0de2771c79b10a9374e31c8dd29dc3093c1bc4edf85ba0de276ec1a305f53b6e0e48cce9db319bc42a4ed7853a3b560eb82289da7159c3f54ed1827e044c0bf4bf997f21fba762cec50de13b3e3a288029d9b1d8440e4ecb8ec23b0a764c4d708c13b1e2a98ac29d8b1f842d14ec38f723b0640e8ebf989a279275ec031117e22aa75dc2ad1d7300c445f891c92bb282c4ae4eb78f362b2275ac83f1d670f5c5404eb1976e00a2757c6110d1a18d453743f9829a05445da43f787f200cc1fb4ead8e36124c3f78d970b493aae50a89af1caa207a754c65310813a9e3ef87e31ca620fa752ca5715ea2bec54f82ab07ae1032751c4a30a2614843e94ea18fbe30d274fc6250c4600a2310c61f0c4200a274ec025004e0f1274dc70f0fe22fe437a4e9986320c54090808e9a8b1b0c6a24e978e8e361a4f8c9f10fcd3a56255868a9d2706f43704e8f8aee302c25d4c87990e12ea73dce8f10be1e2c4278ba51cf53a463cc83f1109d3a3e33b8ba29d1b0a540f54e8b95322a74744c54d171d3a1e13683c49d0b0a2c3e84e7b90be213c42686770cf2370c3328e7b07ea3a0e14587d49d030b4c53f4e7f86422a0273ec55f0b7e164a73dc54109ea209a6e1c3ed007130160d78c051b8539e60a685ba917f282c45f4c05980a0bea66dc6f119b61b52684c7e71a12167a4eeca0b13b92646018809b118a277c46e48a99152264273bc2d305f527162bb89c50db139d638684710972302c2bb4e7390ae2132738c85f100139be4058d789cdb202c40d4e6b85561efa734c3110dc5399e2f887ea9ccb1d84238881b1cc732ac2bb4989940626221bbc3770fd539863cd884c8b3b167425e49c39406270a470ca0311c1394e7298a249cbf218c4024e5d90f2324a72dc879191939663f285789caf202c3b08ca91bca206a4b4ca0312d13956086868c97f71b0c5fd4e53939e1bc2728c05b01f9393e5f684b89c9b002c24f80a70b75353e36187611a9d392e3ba87589c9311c42bf4e4787a2104a722c5371c87058c3494dd39022374a720c4931c7f167c3788be9939e265a4e4cbe9139138f65ff883c943b28744204e3b8ec2206c50a8a03140238e639087ee9c6f07943814e3598c6313c3f84e338eea1d5a718c38318a138be3ba883e9c5b0b743f54e2b8e6e1c0a714c6391b7d389e3de8e2593d627a2711c4931c4314dc25c4e1f8e5a38763f78cfb0aed386e2a986351b5d386617087ea9c2f157c2d94c0d83921ce4371498d931a303417e4e1587ae20fa709c9ff0fe93846509823512620d72707c77709263836672883c8ae3002400685709c171ce436f48c3918600c2704c4930b45381e5fd87ee9c0b313c3f74e0389c61312700c7350dbd25c65058971098937de3968df71b7528765f48a1c9bff112c2624dfd99361a326fdc32b0fe537e60b1868d1bef22843fb49b3936a26ca6facc4f104537ce3f484db16ba0ddc3024df18ec21b526f7c80f071e207a631c80f18c537b667089aa9bd71c2c3f74c219842284244fc89f1422206a6f4c7750fa9379e59b8761168537965e58a0e9bc71edc6f0ca1d143e278a6efc7a90ead377604480da9bb733c440f4dd999e220f26ebcb430fe137563bb87151ba7341441e4dd182c60e646e7c68d103e373662689ac9b1b12246c64dc580c237126e5c775109d3726041831a8807100c3464dc7869602241a84dc588c616526e1c1af178937062e38cf4915322a44fe87ee9b7f1cb46dd88a10fdd36f603782fe9b7714dc3454db99446273650189cc9b6f06bc17d8c05178d36d60378db3984e15e26d8c3310fe536be2498dad8a6e167c4c888a913561a2a6d5c48916fd34264c98a1313e1261e68489869b53152c2498da788e2167c5c185769b4b0cc40b187f30d1a22864508a009b470e0c40f4da1855608326cfc991115236764d5868c9b37058c3464d99866636526cbcce113f9365639987f4914b22944cc4d9385561ee26c8c7750fa5363e2a585769b1b1dd43784d8b8ade03f26c4c7751099361e19e88029b0b152c2bc4d839a161b5a6c0cba10dad2cfe3f38b3f0fe935fe1eb8c3c9afb21644144d7b90b2209a4a8ca29081e229e45389509af318fc41e4d7790422d065a089c29aeb14dc3db4d738a6e1efa6b8c70f0fdd35be24986f49adb11bc36a4d6b88ce122c25d4d698aaa22326b3c871104d35962a7855116b1358e39d886b1005223e506888e970f058c20a4891912211ac5c34d6182c22d8e5b1803096a7124c29b87b713c6287c5a94d5f80d60bf2632c06f18c935760eb86f29ab70c946acc2d3070a0bea459c8b30041355e31986bc96872d0c5004d558a96354e03785789aa31c9c6a7c4710da92d7e60986d4911b22345af4d4d8926167a6a5c7ef00de35265038c170af1351e03782fc9a8b11c436a89c50aed317e2b38c5e93c300c43c288c7134e27826a1ca0b12e10f2622b84ef09090f1e1e48023078d35062b085fe9a7f21cc69ec82918aa)) (q (ReplayFast.packedGroup 6 0x270c67188fd13321b1436389758bc6177c072889312ea3fc42cf4fcb9fe63ebc7fb8ad715c22b4c420854d1f953ff61a288049fef3fcc543854b1fee2bc458288411ff7288c513898919c63fe64d98e958aee3a542cf4ff78a963fdc53e8fcb10813fde7fb884115f61f9c5314ff78a963f2e7e58a229fc721447d78fe31d172aac5508a9b1fee30247454ff795322a7c54e854d1f66264c4d68a210b3e1684345868d108220f427f812d050a22e44778ff50bc6267c4c48e8a9feb04b4021810501cd3f8e7f98fe314c93fce409881515dd3f8e7f18a829fe31414262872b08de139436d4fe39fc62a2a7f7c3dd07ae3f1a7f6c59f0b421414255868b13562ff44208feb87ba26427f1ca871fc6292a7f4c99b14413f8e7d78a8515121f9e2a68fe3132626b42d0868b0d1a04b43f38321064e334c2f1899f1f9726245c74cd3825a037c072816519a6026a3f3c1af0a9a1f9c36286c7171e26144c78953125a178c2ef8e7701be03942708fca8fcf06bc2a682d311fa25543f3899f182e24b42f185df1b0a27d473b80df09c201bc1c58fe782ca3f9644d88f89fc715347ef4fe182ca13144bb88f89fbf30245c74fdd85a63024492899b05fe39dc36286c700e201a41c5888d11663f6e23985769fb313147ebc89312e93f5631a8a9a9fa720545434fd194de18d45364fb993fe3ee27e7cac5158618d45604fcd8f362bca7e0c6c51f813f2e1c58b589f9323cc0b24fc78a9a1a2c3468c8f117223e40b281050216178c2bc8989133d3f162ef86c5098931de1eb8c7713e93f0e4758b449f831b1c5a34fbf8aa616827decfbd065e0c945244fbd949e0ca45344fbb944632147dcc7f31f6f292c1948a649f6b3ecc7c449f5870a27d27d9c81310222a727d8c8131f113ebe7d78fb115c6192456a4fb18c7218fc5694faf95f62b8431a8aee9f5b09043ad4fab8b2a11542db4fa98cee3e9e33c80389f4b2bdc5878a430d1a1a2c0af81591f4714d42978b629f43022c1dc83169f3f292c1998a2e9f3b0ccc009820e9f3705140bf4f9980523e5e23e86e49f2b0a4c14b81a09f2707a43844f91849e1d627c7c51b0ead3e3628f851b08c102ae0a780aa9f17058c3474f8994fe3e1e75988409f0b052c07e4f838a6e004c25e4f818cf6148c3408033029e1ea437c85b69eff148c3d4867f80661a0a33dc67f006a19ea7bec7c10ead3dee407880b15553de62b187ea9eef0b7c3f54f75862e0c7416f81ce9ee7292c1968a2e9ee3136c3ab4f6f851e00e27b6ca8b141a29927b5c00d033e13743af4f699ec2206a7b3cf650c5a163a7b2c5950246163a7b1c2e10aca1faa7b0c80d101e2a727afc2cb1ebb09943ac4a0380120b845014f4f901e37bc40d876114e539363a9870299530e3c4078761141a32b440e4c058eb2287e37289d5832e2752509c72f0fe128360d78bcc941717b43ab4a03810627ee18c831704de073a4fcc12d117d27de2b084db09a617b4240858e93eb0b4c19089f3835e0bea4f8c56108f627be26d846093bf058c196841493ab099c0e649bd967a11f426e8756937706b45e249b98e2630124dac8751a61269e2b48e4c93431c346544945850e3d3a010c9450041001e4a2800691bf251446f4031934e00c244cc9a7113123ee4d388fa91af269c46b48b993be22e244dc9df113522564ef889492ef277c4bb48b193be22c2465c9fb1195224e4fd8892920727ec48148d393f6234a457c9fb115d1b3650686cc933b28344ea4973941a25ca48aca0d12292406506890091a3283446848c59416231249eca0b1279244e505891291b3282c46c48fd940623f24cdca1313e1114e50984529333284c4ce4931942624c2478ca1f11e1064e50f819292a7287c4cd404b92a6012a49bc953126d239e4a988e6822326d408848bd936a22f24c1c9b5134126064da89988fcf27e43f3495593ee1f9a47ec9f30fcd23c64f787e6919b27d43f346cd93721b32465c9bb0d99231e4de86cc8abb260c2ae48c593021572229c95508a5064e47e8192822323c4088404b919a012a45ec8cb009500c64638030917323140184021917a008245bc8b70041226e45c8020800f226c00348999132001a44ac895000d224e44980069caf1c3472b4db78e5636da66dc6c319b535163888d449a9f1c5c6a74f5b90e6347274dc6c31d353d663a28c5898db0b746364f57901620fa776c2671dd93d564378eee9ea70ce46674edb866a3b6a7a8c745100d222e36186c90d96001c0da888b141623fa7a7c26505993d360b18323081d3d2e09286311e93009c1e74f4789b217f27a2c4d90eb93d0e25087089e831af435b817b0ba93cfe26c87569e7b148c28a87d69e771f4428b87d89e7313643ce87569e6f13642924c9b9cde326c3484f299e521fca79ac1d709121c1a799cc1b1cdd3cc617d89279406249a500ca0314021fca797c1c70dc13cb608984389e571d5c27786de9e5328444ff4f2782960dea792c55315813c8e29f86bc9e43091c1bc48bf917e00c278fc4cd0ead3c762498ec49e3713dc3724f198cca214278bc5270d213c5625e84bf088611d2789c3a1103d3c4632288409e1f01ac1d082fc9e1b00e4784cb6f1e113c2e0cb83789e1303d41bd48bb8042269c45d4f078c923c162a9859e9e071f8436a4d039a06279a780c7e906f503d607a800e9bc7) (ReplayFast.packedGroup 6 0x2a4a812c8a71451113e7d7844f15f62b84577855320421b84413882904de3a7a811c52b16c540863a08737162636bc586501d99c226ac6dd444f889e2992752c737092629d2227cfaf1fe60d4c2278a571a7a2acc1eb8385064221045118a29124e229c73b8ea519d7068c675501b85560c842065013868a2022227cfaf150a0b4c2b98ff3089e295469e8ab107ae0c841c28ca32023288c5108a29124e24c4453900f85fa0d7c7a6840f020a00fc095900d81d201d4757c8d311d9113e16985531d5e34f452783d7070a328c5118a211452338c47e8931114e167c2d0835d06be3d34227819101c603948015009944220f2757c55305a615cc75783d706420e146518a23144228a44938ce311fa24c44538e7705fa167c2d0835f1e9a069401e844f01be40227f1c52109453abe2a98fe31d5e1d0436f900d1926161c413500d8e821b7c2318e8b09261c7c2cf8997130225ac51384b9107a3fc629387750f9d3f8e75b8fdd944e3f664d98dba9d6f3f744204eaf9a7a2ae2745cd3d156d33ae3a086e091971cdc38048c788961b3c7d78ff3118e2bb457c8a7b162a2b7c5308b190aa60b4c19487f313fe27f4492899913362ff446548c79fe6231c53e8a7114f229b469e8a691f7a33aa463c6cf1f5e3fcc1698e8b162e298c5708aef0652154c3f989ff13fa24944cd8ce10b3e16842278fe3070a356c17e81a5007a226424988c69d173ebc7f98e8b15ba294c1948c1b10820f5c8074e8b9f5e3fcc7458a5f1f763fc2745cfaf1d6e3fcc7458a23190a3f64757901515d53f6680a8af69d5f288c64290151452229c7578931124a0b4c2b9901907ae0c841c28f4d05fa0d7c1ae8e77081a037c072818b03560a7c5f5c07517d6233a7dcc56308f61182745cff31d5e266449286cf10820f5c80c900b10820f5c74588cb865221041eb83dd07be20f43f087f313fa281c67089b30b3e168422786ed0a1a3f6446181a511953ade1698ff31d6e297c52a855313363ee275bc2d31fe63abc4cd855315d60ca43f989fd17fa21041eb900a9d5f27fc510884107ae406a4bac5130a81112e2258a8a8a0b0a843de444b8cf60d4c2828faf1fe625d42258aed15f229ec58a8adf14c22c642a99015035e31dc809444b9f5e3fcc225901115c1112e7d78ff31d6e29f45248a7114f229bc39485531d5e1fbc6e989ff13fa26644cd8ce117fa0b6416d859f0b422104286813907ba0d6446185e90896224a75bcfaf1fe63adc80e900d15dd407e1ef83dd16c54076169855311e227f480e8b17202a298a80eca4b05a6154c4cd8a2110820f5c47889fd2037405480ccd3d1575405619487f29d6f3adc7d78ff320324054806d00d14a9406658b8a631fc6405e4fa89191a19405680a8a5f1a7a3ef45278ceb8fe60f5c67589fca02b1f840d78c771a7a2aec19487f3202727fc4fe8a07124a26646708bfd1366167c2d08fd910813ade7d78ff31d6d25d67d78ff312ea2b8456f901194a629b463b900f9a7a2aba4bacff312ea2bbc52a8a6f15da403663b900b9a7a2ac2804c075112a23527e9c73b10053ade57d8eb714ad25d67f989751fa5401e4498917047125d64ba8a649d5f154c36286c71a7a29a41eb8ca31442289c4cc89b3104e3abc74f85df0d16178c0b0825309c23ed60728b5892eb154c7f982d312ea298c5308fb5133628847f8c84107ae34f45274fb585a615cc36286c71a7a293c1eb83851946288c5108a29124e24c4453835f1e9a037c0728a2b111a1734467880500ea0c7c17e497585a6154c7f981af1f6a25d458c8ff1194525d6169855312ea23c44cd8923144227d44208fe292eb06bc2a9882712ea21047f18e9f13ea248c414895304d2177c802c4c10eb925d636386c50aa6288c51089c319c626644ba5003911e236c04d4fff8b9a3ff27fcc8d3116d3f6609c83dd107a143445c88f90bc61a3406f8fd89f6b2a4c7da892513ea3f747f1cd3d157d3f7669e8eb29fb30d540b283271ced3ed65108a9506a634f47da4fd395f62be452b8a711d6f31dc745cd3d156514167f183d11d16141453f497791de25dc26245059d6e14127e6caf115ae18d45724eb7950a2a243f3c635150d14167e985050fce2b1c5808a5915e229cc56b8cd38652152c3f989ff13fa281c6048ce11ff125c6800868a8fcf1f9c5288ac3158229ac566855305a60ca43f989ff13363adc42647e78fce2b745298ad314da0ca40d7854d19a51f9e2a589710fce292453c87291f971fbc7ef89fe8fcf152c3f38a5515d606bc1948cd38fe63f744ff47e785a6152c3f38a5f1f9623c44aa89ab13fa26044c1868d1a1a37ec2d08cd30bc53f2e3f38fcd109925c652b8af714e20ca416987f313fe266c7e5884c8a0b3ffc5638b0315e229cc56b8ae51ce60b4c2a58971181226644cd85790aee177c228806909c614142cf8ce113561a2c27e8fd88a0b15dc271857900d211442828fd892e3152c1698993135a167c345900311e22614800495792e2255a801c68b09fe113c800898512a6178c2ef80e509c23f6680186cb1fb1400e3cd8afca00312ac2bb4fff9ffe2a0a75bc6c31d6d3ffe5428a87151229943f38a4a9f9b1b0c3cd8a5a9f971b0c7e64e8b9f963a2a7fbc2d313353a2e7d78e8a9f973ebc7f98fcb15a22b1c5288ac3158229ac42081af0aa60b4c7f8ca231442))) (q (q (ReplayFast.packedGroup 6 0x39da834c1af0db540ae0c6902b1525403e51488a7144224c4511892705a60f5c1c2900ea05740ac819cff315a140ae16985db1fe6294480886330c8a190c31f8ac10ace209c30a8b792066347455683d7070a41a4815883f12962524493893105fa0d7c1ae803f20db041c835c27f118141a61c282d31446288451489271262229c81ac2fd06be10347a6840f007e041414f807511a6230a819c31f064e20142e38a34a05720a41c18c1d04da2ab41eb840d1e9a20fc1558a350eea2b2c2e387d512ea16ca808c2d30bb6347455683d7070a0c848088840a01b00fc8064ff38c22209a0c6c18d14c937163c48700831b0634544468f926e28a2225caf30eee2bd20c6ca9505a637142258ff314961a3c194902b0c7219143218ac315da1fcc4ff89fd140e30244928bfd136640cc5a288c3117e23cc81a899b20ce354c2bb8579089201c40348b611126139c0c686931ab60592833c3291ff70b4c7fd503595860ca4169854f0aa2224c0d28d5b05fe39dc038806f071605945b090318a621a4a815ca4b065240ac3f989fd140e2ff44d9883d206a40c4576506585fe15d63f085750db140d642083d707ba0f7c8108fc6a057292c1948acf206a1fca347ca931fe61a3c75b902aa0bb171c40088050e6e1d041a28ae715d2411e3bb8eb4a0670f74818883ea0573fcc81950218a9a0b4c193806f1aa626144c78953125a178c1aa82fc98230c9c46bc06f1822354a347ca27136628844cc8a2313120b4c1a988d7159a2bac2a6863911fa354c2f185df01be039407184c10d1e2c048108829104e1d740928269052618a412884f7032e1b92347c45118ee1b1c447800711ea25e40b2868f09c2326246bca251c4a288c46b86390c8a190c561902b15ca411c38587370e822b9c57487770a6e1edc3de825d05560a844148ab1117e30744e984df0ee5411e493898905a6200440185c7063e28e403782ff05fa06940d5838d1aa615fc831846d116540ae5118927131227d482348d7944e26cc46b8ac320ba2b9481587411b762ba2831c54f0aa2223282eca23131231dc823cab1208e1f846a98a391ffb171c7fe5047835e288c4e1872b178d235e51389b31446262482388d720ba15346a990610b8e1a2c51e853720561d045205061900a2a0482fc345145d4176563902b0e82402a46bca29114e28844cc89311446249c16983d7070a0c847a6835f1cee0bf41ae840d01be03940d281ab053e08e448d891711ae01d42a685df11fa11444495059956a1cdc55b504794462624823831f064e20142e390539d1228d2823c1af2033288c49390191ced402e6dd8aca9b8b3fcc8238dc515f22bc48058a70a08709dc45f500b85a6295c57d8d3d15660f5c4fa8385124624bc5fe835d107e08d47254dc59b8a2992745c55b112528761eb832f1439371654a904708963fcc1698a4b1d160ca46e28b0315ca18e469e8ab507ae0e144208a231452249c64288a705f6410c3f84dc586521ca43f889ff124a27d46e2863920162bb26e2c1af06520b4c39487f113fe249417d89f5140e26cc4fe8bfd140a24442af884107a20d548298aed157a371419482d305f60e0c2e08a451f3a0a7421d905782aa1a326e2c9991b8a1f842f15053835e0ca449282fb20330e0c4144fab8ee200844ed4e8b95163fcc75b8c771d161c2c392905720aa414a75bc639150d3a2e7f9905915263fcc63b90191fe631dc74581af05a616fc82a8c93100a3eac75b505b888612627d5c31f0b7e157c49282ff00c239f42ca86230902003422a8fab1c2e053c7c086810e1200dc0f55059952631dc80c86c3035e0b4c2af85bf100a0c7c6e28eb794423ada82bcb1520ab16fc4005053957634fc58750518026058c05f4dc59382249436c8dc505fd413e2ac899aa09b0594349504b83b607645a350498b82163a71ece3d0fe1411e2278a92a08b14c4345504383fa1032820cd350a8140fe52f901b161d40f6155840ca07730744184ffb871606ac17d4fef841e08340c481e093bf0aac4ef444f889e334e74f8826918f156c2ac80e3168d113e414826f04d21b943ac875d08f61474697444b8896113c4638a9292e3152c7fd48c79f5e231c4b88b1715f6298c5708ad119a629f24b8c8c71f5e3fcc4b88ac115ba294c5698a6d15aa153419487f313fe27f45038c0913322ff44d985790bc6210403780e31fdd25c64638faf1fe625c48155039998215da5bfcb7f13f940de4d9868a92e31c2c81c8971206e2bda81cc70b15d640de3f7903593fa2ff481949718e1625c4819c83d20631dd481049718aa6288c513898919c632144d9859f0fde25c456650218eae209c4148bb72051231e7d788c715f62b84568854b204240aa463cfaf1fe6231c56a902b0e821cdc56d8ad9205f1ddc64e8dba918f3ebc7f988c7205540b623181a30dc540ae41388290dbe13dc814c1250c51409e5198d5315593a960f58dad832a1b82463c741118e29ac5388ea514ee152c6d648c78e6e1d044638ac315d22b9c7f6c54b1c1d231e39b87410aa6231c57a8e0f15e5231e2a98741118e35344c989811812289c420883d07ae1ddc7f68d5315953fb64c08ce1144e26ac420883d07be0f743bb8fc71595231e2a987370e822b245838dbb135e26b44c48ce3133215e42bb85e30bbe01bc03480e31fd9113e22588c7089e) (ReplayFast.packedGroup 6 0x283c5fe8fc9a12a1a3445f810b1f91448688480632239447e2af8594a23b18e484a868b168a2d8444784e10ab2177a88dc70b0dc1446631c910ea22f138434541338266010c074509da13a2a5288ac139025e02fa889c13d0c7a2d12885c6c30e261b62874c13521d109f613e8238a13b42745444933924e24ca860cc2305f94276860818d213a442c5255111925225ac25c510b86a63dec541910b063e0ca4193910d221f4374420510d8c7e2a4487e8804a217442c83cc2d3071e41e2885c5db05a60e3c6f78a15141e249c4978bfd1cee3fec17e835f06ba20fc42081a5007e09fc3228bf0a0f33c4c50a8a0f124e24bc83c51099e2632b4787506b8c861914169838f1bde28545078927125e2ff417e835f06ba20fc031906a9ff33fe403a509da13a292a845d08b1431441e0c58257047143fe2d2859f008e026a84ec353031a3dec84e90ff07ae0c9c18f83dd07be0f4440b83531d6628bc868863f1bde283c50c8bfd1366430a882c03d0aae1682881cb61212a2d12880c8b921e623540008074a1ff06341a98f7b218a427287ac1ab0601434e2958690a13b42742ed90f921a60e3c169892705fa3c3c73b81a51ff637bc5078a19125e2ff44d983dd07be0b4c1c790f4a1f7069411c50d3924e0e3c16982fd0bb637bc50c89b321f6042c346863f21a543f62df85cd146d43ee6f78a191366283c5fe892f07ba0f7c84a838f124e39dc0d282d305fa3fec87950f9942a37ba84ecdef142a321484e50f787ba0f7c169838f0c8643ca87ad09521e741d45a250db87ae0f741ef90daa1e339dc7fd90ef834a2d62876c5570086168286dc7f313fe24947fd8b61168a190c86d50eb88f6163a874c2d31ff60bf444d803f21cf23bc0744005800200142ae50db944626bc47a90db168943966119066a1b7323c0b28690a1832a540c683531ef6430486d8a88a1c70b4c50a8a0f124e23f4497835f06ba064411c801b035603a4870c0690601437e63e90dda192288286dcdef141e2ff442086430c8a20fc1c782d3125e0d7413f835f142a249c4c485db170a22e45a288ef01d201c41808579031642c286cc0710601225e86c81a5112d4366169903305fa01a407450d780e2431e1808579034a42c25c2c551170943061a9818d1ef6431c8608a8898eb194463a50d58ca2339465a50c194963acc86083271bde28bc50c89b3142a338c4c490d10c7e3a562a58e94a1a728bc75990d19ffa2a12863ca4b218e2bdc867c329219b1fcc865c9ff219331346f750c7a18243161948a90a1871a3441e868b02aa140c21c843d117e09b447983cd02060592860cdef143226cc5078bfd142a249c4c483dd07be0b4c1c78e7720663fec17e81a500d211a484ac643212911a645f8469168906360c68a64a17f3e8c34550bd94ee1ddc53a50bb80da030285cc8bf168a42e48588db2a17301b40328469916611a44474891a16e23c436c82d9112142de36386c5111d42d631f907e831b2a240c68a92a167354c858c54f0aa2223a856c92b182e24a45c990a8a14b066c1284feb87be3faa80cc8951ab540463f989ff124a3fec8198a07136627f45fe8813034a225485283df07ba20ec84b418da02206348569018a15f09bc5bc50ad90262a5280cd019152942161c29084a157152c570498d931a36120fbc1f70de9425e84b81650d1940c616987f313fe249417f806f1ff640cc50389b313fa2ff45028911107e21043228643215622fc47988b302ca40c2855c27b05061ccc10350a988e21cac2bb87e1178d428e13d8283040d42863f989ff1812428a44ac7f313fa2ff442086430c8a20fc4ff8925206624c460481a505a6428444a854f0aee429e224899a912b225444988ef118603a413f8364905b20b42ff838301ba0d7a852c7f313fe249481989fd17fa302441e883f0c8a190c1ee90a3917e230c4598469112642862a880691b6511a62a784690aed427e6428932a13b1fcc548509b8aee426623186e4a12f23cc45f9095991e1a2a80cca4b20320c8468e8a80a033347480c83531052209c30b83c504d2392a36dc4710db5424e5fe8f88a11f1ddc55b5087956a41643a08777157140668439019211d42460378e48a10f421c847cd1d1d69421e52590870c86191468e8a23124e40cc51089310356069416985db211e0f745a28829070641d417e508f9446249c8198a21126206ac0d282d30bb620a41c182fd06be0d7403480e911de2f3c5408a29114e103414f8238a10f421c1ef883d1a3a28a4453907d1501421e8438d1d1d6542363db81fd0f75421e2ed8a4b107a288c51089311452229c843892720660b4c414838305fa0d7c034806f01d223a447981651bf9422e4d9868ca1131ee43db82a11f45421e493903305a60f5c1c2840d1cee0bf41af835d053e0a940d2806917e142160378f4d19220bf2841c00f210309143ac507f8a96168283ec38502b6103a819c2d3071a40ae03882fca0230634808881320662c62808c18d20564044549507b828a10ea83cc2fd020e0d7a83bc013041941d6475891504720d8c01f80e8a0e7004c25f50718e6a1b8281ac9ff1412249449888a7206940468198ff320222b32837c7630a6a1eda808ca510652404432286430fe6209c4ff8a0916f2249449888a7206a2ab41de8828a06b0b4c1eb838520692e7e0d78729173e)) (q (ReplayFast.packedGroup 6 0x249c4988ffb05fa39dc1af835d007e041c0d28bf0a287204c7c3513da0e612f4232849897d744f45f58a929b6b0c9c6af8ffb16c12fae2b98895031a21bc4358db52286288c5108a29124e229c5f5914722930f5c80dc3852035451e4378a80a28b1b0c47e4beb9262204c1698ab907ae0e14190840f081a0bf473b835f06ba3fec0b0829f007e2faa8a1c81322860f5c75b8840a287063444a886f10260d4c55891418c723e226bfc81315d235fc55c513f87ae21026dac18d112a21bc6da8a29114e449c5404db5864e21ac4378eb310260b4c420883f18fa18e43228ab115d20e148938db50efe252c45c892711de357c17e806301d144f6549913d0bb622542b98813031a21bc89f900f107d44fe0c6889510de176c2b988130eea44fc8a0900fa01e2a028a0c5610c222104651863321fa17f46a085930b1e13bc22b901100fa420c58d513f831a22544378a810c22176c2b98813201e36d442080dd0c66350287ac2d3071643d289ec18d112a2a4c4378eb29f4b3e942fe489595223edc8668894a2771b9489cc9d50eb944d64ea86e09f7701c46c24895912a3eec5484beb834a2faa7f2c68d0d1604b40b285351fc9449e1eb90fb870a3d32807c8130642403a44ac8951511436e05f80630139416e06f85e2912b225454845e9933217a244ac8951525413600984ba912b22545254fa58296180a44ac895031a0ca482d904d031a22547d250bf82ca42e645c88f8a0b73e941948dfb13fe24946af8a0713664394409905b108142262608756a0b70f741ef90bea06b30744175011822a013c0464fa5902640444204895912a2a426dac2d3070a3d341af8931129122565498db506561fcc4ff8a051c4a24c431c8633112a204c169818d206a29543088d4101ba3e94321864507ba0f5c41d8031149e24844398a5d0a6e1cb43db87bd04ba0ab281acdb506561fcc4ff89251abe28144b5863f0c86191431c88950ae6204c0c690e5211220fc85c9035156221cc574872f0eee1dfc7d188c312c2004c25e905b097d42e6498863310260b4c3088d4101ba3e92859c0f1001d4226872832b0fe627fc4928a0512d638940c6832b1abe20ec1ee86430c8a404439791251f4642245b0906789d641ca80cca8110e62a3a6dacdb51129404654788731d6536d631c818d150e2a4c31986111a8203745258329202a27fc4928a07136624c487286430c8a15cc40982d3206a36d47d2c35f1c070e0c4174db58c86191440983dd224a22e447c8a81122a0b4c4398a8f22560e3473b8c11a1f60d8a44aca8910260b4c0c69019112a210441e83df07ba0f5c6088a6114aa297c5288a4f0a9a21cc52e877d224a25cc701832b1b693046409884107ae0f741ef9011064e3e94409884120423042808c81310820f5c8088acf159a2ab419488731596413639787f113fe281c49289b320ce204c42083dd07be20f43be88b911f20f5c169904d1f920e3417e5011902621041eb83dd07be20f41699127162a2bac55d8873161e1df48928fc792e6380e2a68fc7135e26b44c488fd133215dc2ef84491c05225631c86450c8629545768ac315d622548729015225a404450383dd07ae26cc45c8ab111f221cc0b28ae91f461a4a826c1651f461a4280cc5db031a40645488a4b150642cc89350199496406454185db15222256321864521720f7444a50199506176c548912d209a4046194901513fe24944099019202141361949015140e26cc64286430c8a204c1ee83d71d662a4c43988bf21b62a3c4798535209942ce409884107ae0f741ef832718223e965678acd155a37ec872887313fe281c56589251366357c85f4c11864e204c42083d707ba0f7c41e82d3226a2c5455d8873161e1df489288eb1f4a0e2c0d58ffb1822248c2a890b1125e08dc1b1801b01d13e96193806f015e3e944d78989124e42cc89bc1a505fd44d64098dfb2172281c4d990949abf0b4c1c68d5ea2670b4c842512fa25e0d7244ac06f064e204c1698dfb13fe249444a82fea26323844d750b980de0c9c1698dfb21ca27fc604892505fe069485c512f846a1d62893c81310820f5c1ee83df225a405450389b3212d40c645f9126a0230ca44099011206144b619487f3123240ca872c32921c944ae7d1904ca25322fc7d1912791e6413275ac8131d6914163bf8504a24b0f7c1ee8b44a24714ac24784bca243323c28684bca21b1db44dd50c387ae28320c6c18d14c9427642083dd07be207c40d868b212a0e442748b62a0bb0d741b082db01d13f0650a8a0f12a6178c2ef80e506b214247e088fc9fc313b42a04a0d8712058c207418d831a2a52261c4c30bbd11466dd8b12831b292c84e818d08a22a241a98f7b22322a1a228ca89141a0c9c1908329063e42741a9818d1ef611448868def143226cc5078bfd07ba0f7c1e8881706a6430c759445187ba0f7c1e883531ef6205c6f78a15141e28644a98bfd13662a1c31c883d08a2430c55644518c7226241ef82d30a9a23f42ef85e30a12114406f85770d1a1a2c2738fe0941b292c544909d06a606347bd91212232432c3f98aeb125a446483c8a0d15ca417451c906b221d417688c8def141e2ff4651905d15a54486890892d925a286c6f7512187ae0f741ef82d3071e39dc7fd82fd034a2a1c31c8def141e28644a98bfd136644846f78a191366) (q (ReplayFast.packedGroup 6 0x8da8c0d18122fd466e81f8a92919b2e4c466519988e22a2a8cbc81307ba46563bf883ea32725b4495519188da12e28c7c61b231b157c2c951838c16209a86cc3bd0c41082e107820b04ee0ac281fc9b521710e36169838d21b12876239876320d108de50e823723062aec1eb903ea307284c50488a71d66460a8c5c46d0aed462609b8bd6846f461440982d3161e2ae41eb83850e661fc44ff89fd124a24c45fe8ffb046e356a50ed18510260d4c50e91871576284c84989fca30f204c1eb917f204a210250ec813161e2ae43998a1ca0cf134c2a1459d9abe004c7fd88130ca61944833883f0efe22e45a288f91b6a05a4299859d017d419e41d901f0a66419c3db518586520c8455d5183a2fe2a0281fd03f070a46064a58949128e249c4988bfd1ff639dc11bc35f046e0d728bfc385207945f655889f515c940fe55d8385207d45ee24991798de21f842cf5177838200a28bac73b100d45ce19690c2a2e3459c8b7d16b116645b63b3881aa2d70e4c40f5169935e3aac82288b2a2cf0e448b2c7691039458e671898920fe02c46c25161917e230c48e89091fde0ac412e83911039457e106820b04b20ac28aec32d02c6104a8adc6cb03b21bca89ad1350eb145662c7915788ae13bc24051558bfe40442cb50b9a17229928a9d08b1bdd454624984b8a29f22bc45b51478a6e124c2cf913da28e12e288ec68b02621a4a78dcf1b223944ae29a84eb0f6d44860d19098a23b1b9437087c1167a11fa88cc54d0aed442633680388917122c5e750f582c21a3246cc8d9111a122c87f50e98d862c32871c5c10b25438613c820ca173063454a50798ac218442c9506ba172059a608c92705f906360c68a88926b06bc87090b6912f22ec48d838f05a6304244ac7670f6d08de63e883f034a04dc13f8bd6831b292c44b838f112a204c169818d126a08dc88c8a831bde283c4978bfd06be210463e883f026e403a810ca0f17fa20fc807c2d3141e24bc1ae827f06be2854493803111722d1448d88ef21c6154485880e9034a43627e4c47f0dc908de11b8eb29cff0c9c6a3423790f239fc8108a830c722a3c169838f1bde28544938a0f125e262432183dd07be204c89288c311d6431c034807101d20d8c7e482372162224c47e900d889215da7e4cdef07be01c432183dd117223e450c89b307ae44aa656ccad05f939fe73f8fc91bde28644d98813141e2ff441e82d3071e2854493896913122a0c8068071060208040ff81a5102644842bc90b12249403640983d707ba0f7c84b4fc99bde28644d98a0f17fa28541c782d3124e0bf440983d707ba0f7c7e44e7f87ba0f7c1c7881305a60c9c8848def142a283c50c8927125e254c5fe89b3179a0bf47fd883d034a01bc0318acb0efa449488e907498232f348748c10926b225c1c7881305a615cc49a900f0c721914759906b1cfe41e46f78a15141e249c49782fd201a0d7a86ec55f0ac23eba835c81305a60c9c884863920d5403e2b988131d66446480788409ca71e042488e5319692f3e2aa859e926b225444b818d126a18e45438879179e437454786430c8a18e41c7881305a637bc50a8a0f124e24bc5fe835f06ba20fc3bf80311172246c47790f501d2006c0838239034a0c0287ac001007e43d411c512983f21ef286ec63f21fa158432186450c660ffc1a9883b20be2a3c6f78a17143238944d990f721f2437408191290ec22a1470b8bb5100e28bc54580a301421cdc07e8c5f0c0a136c25251298c7e43f487b8d74a1f30a9c3b487b8a1ef1c2c40350dd87ba44a25e7c6450c7221e41c7881305a60c9c8848a8f204237bc50a8a0f124e24bc17e8bcd1ff60d7c1ae8063034a03a44778bcf17fa20fc3bf8238a0430c9c40982d322120e3c6f78a15141e249c49782fd179a3fec0d28639102643da49ac89721ba44f4409883d0efa21041ee83df112a225c49a818d21f20ffc1c78def142a283c50c8927125e26cc810513d831a225443c8a8ea1f321e489e90dd102643e4420514d9b7637346f750f987ba0f7c40982d3064e442487c89271ff63e8c8a5cdef1b9a1a2a89ec81305a60c9c884838f15d244646f783df07ba28545078a19124e254c5fe89b305fa2f347fd8063034a447249ac895031a225c49a90dd227927664ec876ea28f33844b2513d9026210441e887907fe2a3c3be8def142a283c50c8927125e26cc1ee83df071e204c810d125122a4084346913380360b4c085810518220c02810d0bf0d1924d644b90dd112a225c0c688790bb624d2802c5bf1f8f1cdc4034935902620f44208a8f0efa24b41938bcd034a3fec1c782d305fa0f741ef8813221244947d19075206e24d25f5c3232265225e5258895031a2fac44b8a929aff152c2cf4bf1802644f244bc81305a621bc435889717e235fc1eb838506420aac206894b1292251c493893117fa0bf473b8ffb06be210441f8c7d020e069409b86390efe43ca6bfcaad156218e47ee863910260b4c420883d07be0f74810877d1f8e2d125f8c81305a62b2c5748ab91afe18e42a683d7070a2884498899906ba177c11a9004912f176c5f88a23144228a449888a7112e45245404897924e204c1698acb15720f5c1c2832120fa103473b835f06ba3fec14f889697e3176c40982d3151e450c3228a8107ae0e1419082ab107e10343bf894b1292) (ReplayFast.packedGroup 6 0x42e42618acf10e20f5c6988aac89872a4c256c87108d3186c4134449858a1f52102c06714950806883835c83f701bc6fd81f992320bf20c8c77d091e3832088c72d0fdd030e2a585a11b2e1fca033c0c321721a1c5eb8067151e04440c885cf0b92170c169838f102607e41938a35146e08043298649204107e6169838f102607e41008def142a283c493892f17fa39fc1af883f146e04dc324900e83f307ec8648204832307e418f8321064e11241c7881305a606440d787250ec2207450a8a0f1386249c4978bfd0dae0d7c8cb8c7d026e24d45a2419183f20c7c190832708920e3c40982d31bde28545078989125e2ff41ae835f232e20fc63e81370eee403c5a2854d11fa064480686cc88930e3c40982d3219228848cb883f18fa11240d787250ec2207450a8a0f1386249c49786d706020d741af81910d8a04dc01f8b46889328bc5418209210e201a102c94922f907e61c7881305a607e46f78a15141e249c4978bfd179a3fec1ae835f232e06948c441f99026437a088ca8f00ce0e3c1698687107604442e785c90b8608141938a35040237bc8928731142a285c5078989124e38944978bfd21f207e4863876721890816169838f07ae07ec100892d04090e3603780bc840b0f741ef838f05a640cc5e682fd1ff606940348def195611a2100c6510a16140451b8731002639fc8c984bc83f728d456087311bde285450b8a0f11c2249c4b48e2517fa1672088c067151e07ec1c78def142a249c5078bfd125e285c7128a19095a0f74409868703f21d9c3b482010c9a449480f891500e244cc06f811084031a1c2568def142a285c7128a0f125e2ff40fc87690ece249c193883b040a19442618200840b112475941f9871e249c4c4883b1026081464791250986153444b87311d8643e40fc838d16c1225e273857689870f7c1ee889d13520b4c1c78927107644944c488130caa152c47e84c3071e1cc487c90468987007c4ca44ad90760f741c7881305a637bc50a8a17141e249c712892f17fa40cc5e682fd1ff6069403484ad211a1d9c80f864d112d12b64c483dd07be204c6478468840734dc3f541fb951e019c0fd8327063e20ec319838f05a62a0c87b8def142a285c50789271c4a2ff42568649150e467c3038061060207e43de85271d6621ec35b41fb80ce20ec1eb83dd07be2a3c1c7881305a61a1c5418def142a283c4938bfd179a0bf4030919f150e19343249125117e22e447988dd095a36d4787876702d207ec10144ad9d6a1126517887b21a1080e47090da83f7080c0fd8ec2847311ec007420990f63ffa033c81300ce173c2e485c30412443c169838f1bde2854507892717fa2a0c73f8449146d08261c7881305a629045658adb064e39fc037854b2346004c4948923125623c450a8a231222338460b8841107a167c2bd83df07ba0f5c376850d095a4582033c813221e2a3c6f780671026283c5fe883d0efa0b4c1c78a15124e270c1ee83df168a08240d787250ec224d436b42099bde204c5078bfd107a1ddc11c91870985019e4098a0f17fa20f43be877704720c9c1ee83df230e0e3c2618761142a270c39281af0dae1f84507892f142e38947e089c30e4a06bc36b86c720d2249c1698301121e2d1446190b71212019c0f09101054e1efc25b820889870c9c18f9061100e21ec82c423987ba0f7c1c7881305a637bc50a8a0f124e24bc4a98bfd179a0bf47fd883d034a1df45a2891504720d8c083803f16c241d444788c7098540868108deea18b01c480f4201a03e0e341009128a08f449416990d7203d265647582d3003a139c2be806920ea03a40c88362840b1edc10287ba889324b42a58813107a1ddc3be84491bde01a450a8feb1329276645d89d897af030c54790c517ae2a42224d125071e204c1698301034a06bc6f78a15131223f42be84490d9940fe50789530bbd24de49b8a1a9a8f039406f807497af432c50940c38186292a50ec2a30819251e0bd86ba91230c8c6a342378a962942061c23710260b4c85c919b207e030c5888abd07ae0e14190918081870b4c4368a8f0186173c2e485c3230643cc5578ac1146e0e14190917d192239fa061ca8f10da18cc409918321e62f5c4a38929124624945c9895317fa25248cb917d15622abc823864d0c9e2ad45a281af0e4a25cc0618aad0a9a2874448800301ca309626285e6818721b430d918f176a309406186baa2fb0f5c8bf504790da2f9c8c18bd7128e248c5fe8813208e2ada612c86d0c36463c5da86bb009a046c0464bd7863e20124a3c86d184a193c3268ffb10260b4c54083d7070a45fc73b8949128e06944988bfd06ba465c5eb4c2590262ac48be83d722fe2f9c4a38c2515cd43ce40982d30ca619443248ab107ae0e14190917f129625244a3892712622ff473b82fd1ff60d7c8cb81a5020e43ca8d3ce7d0b2a18648d2c4550901467e2b086070b2523264648654a337466c8cf51a38026152c037832705a62624470892711fa15ec05e82ff1abe3fec2368449012e43ba8d0c45b0a32128a8cfca8f1502461e1909186a33b2734671917aa33708dc85c903fa07e2a4a84fcc0f0af540fe43d8d30846f204c169823714be297481f8a4f1f7a0f5c1c28c1b107e1dd43ac82350e5a0d7484f87f0a07f08dc81f8a60a30b199c3318038846f466c8c2881305a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14c74c52a185522d8a5e7c443179d4a7e092811906f94a76408864910794a6e4378d3ca53313bc26e51dd84d247726d8c3311b614a5e134875ca52b0f0474f529384ce0942948c11f02fd4a3e08c80fe9ff714047fd528d862e0c6c19e81cea36746cc4a6528b8c7e1a2a944c85b104d4a1e1cc882296af11cc2358b56a50b1b0c0d689bb25064a12940c5a30a1616824ddcbc513764a02942d04b168a081c12e8b60a507076c85186f2835b06b4940c1a716b149fe0d482d505fd33ee67d857a982701bc609527d8e8e202293dc74717a924b64968bcca4f31e7c8e752778f36213a91dc01320e648ec25d5275903a1f6c36b509f828e03fa609c72b08e2304c84f5273892649c62a986350b3d49be33885b4a4db0264325907ea4d71c4c249847120994976009925c93730e1416989b8a4d3193c420406b874201ac18152678ca232d2932c439086a1f2c43f52618aa6498284fc1af213e1f8c5e3526388ce1b1436c52618c92168292fc1630175497624684baa4b748343f28d52a4b30f6c5b152579022192442052558aa618d42d0525390c6200a928c86f1005493e2fe924d8a461d5a925c7a10ce62152924c12f02622102923c8550f822142761c2ab07323b0a922cc4d1291490e407881ca48305cc35c523d850248f291fc18f03120bea91ec277081948ee27f8538a47311945ac51b588e246d46a847b58f6a105291bc3b1063548d6406881ea46721ac649523190ee324a917c2ab245b14dc3de522b872a0bec914c2590819012e034804aa44f1e2c444511f8b82447a912c73d0e05453e8a78014a447142c378522192923134674521f849a1d7a90ec29907f5486e12683f1070148661cc840ca1df06ac877502b872e40aa90bc7f31903320420752158ca2123c2cf5213828202b2908c73f100d483e4208c7d119148361cc806f05fa24ac4938c17142a15e43ee8ce8a4171d1c1a452098ec2208a856c06f2159427e0d7872b213d481e656881ca40b42c45a2520383d61c0a900c1eb0e1147fe01f80e6a2cb0e7c8b251fd8c2247ee2b08596a3f318e440888410bc60f4406e837a9a1f21cc68751f58a9a47d249dc89b12760e8a8fbc6750bf945c64079170a3eb01bc83051f391e227f28f8c3a506f147be14682caa0fb0f5483e51ed90260f7c78841fb865607ea8f5c54d0af132be3be8caea3d3104c086840ca3cf139c6c751e5a3c6103c0858d84a3c7043c6c251e18efa190c41e51df835242c28eec36b04a106463288190a3b7079c15d829aa3b3197c42851d78c6a36ea8eac8751055474e702881ca3a306c41ca82faa39f09343ac4e1590263852368cc4d103630244cd86d10aed47360af8692a397202c67451c982f610f26c0c729035e36043f851c782a2052c1be51c5812a05540684db182c6103c4a58c851b61470e2e191c190f6323247fd06311fe06ca8dfc0a3030146f636286c7111942b60d790ad05fd427e2388bc705fe1f8484f51bb8b8e46e61a38804a36f202c3bb8ec2a36b1f842bd51b39c4a35ca607c06f0a96303a8d8c6bd0ff21ae28d7c1af0e4a0aac86b894b081946b606d80d7028206026d7c54b1b5d46ae0b189871aa946a66dd89af135a338c626859f0fba206a8d1c6f523370264825519380e24636239846b16b146266c486f6a30f23c4507518182920fd28bfc14503013ec631f8fb0a2fb1db41cd8822a2c316f48c6513381120c5a5f4cbe90de944b666384bca253125424b8b46a21f0f041e18028979320a441383c107862f22883c829104e1b840928cf699a70ecc66951018a9a354a87bc37b04d20e02879c1c90dc14396155872f0f79437e1cc8321035e435a4f2c9c113c9436e3b0881aa1af270c49386d721a31f8c17d50cf8ac2467c30390110bfe27dc30150c7828a05f2466c8cd0da9431636382d511f92d5e0d48b569caf0e7c3b6881c913f1b1c16a899a8957395c255880b0ec2227c4f2508d8b7a163a255c7770e1a1b0c40587610f6e12ac843c6d520eb2e4c50b881aa0c30e3c17e8c0f981e15e282cc337199d411e33b87a510a940864318ffca01f051c053500d8a163fee09e8b449e1f3c4c3ef8f0e9fd7018c16b82fc9f830e64191892713860c0c17d806b00c61f8c16a86d70db21dac3b6846716b138362c98595024a319a5dccfa1177137ee39487f09b6b193465a44c39b6a130a5cfc329173d36d68678a909a631e243814d2f858a344630e86190051323e29e8d10932b16dc28f8cbc91b30afc01c48978a4232f2261c2052172130c5498eb310ee34c2261c2052172130c44b8a9307ae23644ca4bd788fa380246cc87107060f5c1ef82d3065240548728b9f13fe27f44928ce105f60bf40d28bd7225a01bc0348c8f156a28f41de8c1d0b8a05ec31084df0a7e2b5c35e88b30c662362647c32905a60e0c80a89ff124a0bf45eb806900de0bec0d189fd19c20f5c4099071191e2adc51985c5155e152c24990d51fd6168a647c871077a300e310882697af0f5c6b3861b0c3e307455648c78c922b5a261c3d7040a42e426188c7162a265655d88711a61231e44b8a9305a60ca41c181fb173e0f5c4638871156a28f41de8c1d02f6188449ac53f0d81231e43883531ace187c3058125183a0f14134826f0dca1d743ac851d08ae34ba44bcc0315251b362a685e28b3b013404644c3840a) (ReplayFast.packedGroup 6 0x149c3e7542f8c7e36a29bcd3790d1550b62888fe0a857152c7325429813e003aa13c173007150962a186b6a84738943dc5421a172299aa0fc2650591507635187d4a83701240735163a2c61a32a0ccf031359505e70a8cf1266550562e185b2a82709bc1bc54118ca6210409c85a6a81f33c489f540d97fa254c420883d0bbe0a1428489e0a8171364a04c4db0945501e23884930e22336aa02c54b1a89500e31a868aa8032a840d78a4c9edb3db452553ff8642292a9fec14d07e94fee30285fd023203f29fcc0230c614fde552876115414fd602a80fca7bf21449ef884c9c431c8c2388e20a7e72a640378a30a7e31b0c37887130e1a29725adc54f03522d6a9f7c3c90c0a17f408c84f70c614fb60b189871aa5497e037832324bd4fae09083cea7d319dc9f3c7a110994f963d1884ea27b152c386849308e214dc89e8d4ca7c72fac52253e1851608c29efc14d17654f76430884ca7170a5c01c53319502483451750018fc24002963c399258d130e17484c280cf07cc03350758e2241d2856c327215941862a690609f630ffc7d84205906608120c6c2e9031918ae2af93308c4f189c012862aa207202c88152c787424b1a261c1f30985279639189e4a35f0c848d740679066019a63bc81318ed4be6391938aa0c30b4c830420585d208120c6c8330319132626492f8a3eb0b4c8fa4d81865236026fcc3311bf144fe409913e93730c844dc520d864648328b5c80f22d5459e4079166a0b7205482d53db8a463e3a7cec7331f394e9e40793a6a21b1c4c88652cb8f2a4b2a6dac8111b694f663cd8708a31f16f48c750a5851e42929b0c51926c147760cf91dca527065c949500f80aa403a9ebc79b0eb120ae1d5882aa7ab1f6c41e4c27984e15da9e9c00903863a629e8c4a303d61c1a9e7c4590abe11fa9e6cc8502214f2e31f8493097245e44b253c985c61faa9e3c491168935860ad8d60a78b157c3f553c38c721a2a9e0cc091b1d4efe03182fea6bb46549ae53bd864a0e647508ce8a777004c196820ea773165c18587ea88bf117c26e53b7801202329dacc211cd94ece3a08bde8ae315c43f553b1901e0e3c90353af88f6165a9d6c64319694eae04493a986760c629d3c38f10394e960e4833506294e8e0ce81eaa74307ac9cfc19d0fd54e760ca81eaa71f4e3c251539b90f2404a9ccc8631ffd41d63619074a72f065c0e7539580c20c7293ac08906352fce2b38bf297ef0e640d790df142a2fdc93a4f03981227047814ef5802a01a477a53938f16219c9c8c3eb109d3c0e7818576a71f00340f5538d9332177a9c5c471210d4e2636381890dad4e1e030938587060c5a9c1c7831eae0a049b54e319c621fba9c0c00b01194dfe7fe80a6a6fb376c41f537b8e56004c1968163055614dc34889af1362243c4b48e25041e41cc3698d72a6f3373473653778b9a45d29bac92506054dce2398e1ca6e309741318414a6df13a4349536d84b60aba869c64321a54dae36186f2a4b70c8c92d536983460c529b3c32f1bf54d963b288b2a6c708cc118819503a54d8622d84a4a6bf15ac3f5535d8efe1ef29adc0510fd54d662e58ddca6af0a0c5a253558aa619246a65353801203f29a8c841027216823d6c80b130a30244c48bfd13fe285441e87ef0f5a39b29a7c54b1c394d361ce881ea697037463d52a185464a829a4c76905521ee29a3c6df0dca08843a85345a112177a9a1c73710054d061fd819b07014cfe2b687ea9e530e6c3b48f28a67b026432985a098eb33845fe8c74972f15bc5cb533b83860c6a66ec73100260cb466e53399446262499bd3090aed4cd665591eaa667203c1c4881ca6631fa42b5808f06354cbe280850f0f6d4cb626d85fca65711643f553298e4e11c45d0532782b21a32992c25d08192e863f78ba10db14c8e07d837ea64307c4114531f80fa175a843c761210d4c764e686f0a637273c5128e6e9c83152c7205319a48a103a98bc1631bf94c5607d860293cb14dc23887b713ca1b526dccdb9107d41d62388d450daa1f7483a53138aa63fa492b53118912371289bc2d5226d4c3e6708bfd242a1df4986c7dd10794c2e2b190eaa613118c36f530781b2036c02680aca60b02242c953038db24c063f182fea5ff116c3ab52fd80624bee48581dea5f311e43ab852108c14bde16e8a8125eb0e2453f52f3858e1f42978c3b11dbd4bbe51488a708194bb6005808ea5d7093c3ae52e985ba0c54973c3ad075e00a2972c24d0f461d62971c03925c309341bc82990eb14b7e0a88038a5bb03e401c519584f2465296dc73f180d468e5e58ce122f2167c2d287810fc215542ab91a2a2f32f2c6709178a5b3157c2df858e9d17156474552d785ba44ca96ac11301fd4b4e4cc88110bbe1b344208509026a00fc08382851172230c5a288ef112642dc07382d913354b464138621259f0ecc41452cd9386249c86886d8a5971cf4964c1e70e0535b63b58d6c82d705ac01452c7871e0e7c1f0893d11654b16822868b0d1a14ac0868b62a587217465092bd258300e433c92bf87de214295ec85d25771e9c1f6884ea573218c62d52b7829e029a95ac873058e1f62959cc21103d4ac616f82e1001d4abe41f8c7d249209ec5a252ad89d62762955c07121ea33046c252a98a6a4a2a953c12101194a9640a899a96bf11c45af52a38632)) (q (ReplayFast.packedGroup 6 0x106c3ea55cb866e44caae4cfbd0fed571e58b8e1d15a1571619e94f2ab870cf418a55c196322b7c31f8af8ab5756ac56b55bf95e618fc56c55bd96262b6c31f8af4ab774094a7a55b995f62b446d78b0cab6f124c58355b595c2363c56855b389b24baaad8cadd0c7e2bdaad7cd05108156b641788270756221aad5c63f15e156a618a831b0676023aad3c4ef25d556964ff95a38fde2a42ad0c3b50051567e279847eab3b19c401c559b805256662698756a8a74b9ca295597829a051c1c05595828e015405655938926152c25c896d12a90f3601280270799564606d8f510031511e43e944693931c3c4e4936aa65b15b4996558f83920cd418e558d85be0b8c53e838f1555562e1958c8aab130564346813b017d24d643e8934ab0f1d846c14b5b978e2e142bf8b5b0aed56161e08828a46f0b7491b5583a5620c6a860c59700c24302ac0c7d50f9e0a1c1328743059155fe6c785770a9a2b4a6fec029177637f2abec2db11e155ee70b8a84aaf34ac43f5557780c2036aaa4c1e52a9155d638087090e7207aa052c56b014a16eaab9c7391d2555c617082df2a9955be4b59309097155b67bb800eaad71704ab180890b2613dc74f910f2ad3071418e5567814600e28a7c16102c6453aab2d4c90b824c121f2c94307c9558e044911ea9572a0419294ff29562992ab0c7390e053ed606f8fb4a07b0cbc81e54ab88c611c454194c9011252aaaafc8592529398e2388e628ee700844ed8772aabb491480d555b94c229145888f8315f155661c793a7126e0d7aaabc8e901cd55562ca8f650119554e34e86970b1d554601c849b2a35553e5f58a3ea44b1e44912506180de2a5c8308abcaa9b127c007554b8732103aaa4c7390e0d551e0098f14aa8b127c38455438a4605445d442a5a4520a9410750bb82ba42eaaa0c79f0f3a00e2481c903116d54fe3c8886710a554f626d9472aa77128401c409d807a0272a9cc72f14b554de4448850a9ef0e2450694f7129154d6a648592aa6708c4117826b059954c63d08854aa5f00a423e858eaa57009408d952aaa5b0474092952b8a861ae2a94cc4d1dd12f96199801317c94e166269385103d549e13582caaa4b144c25155238b9634442c9552183860c62a8fcc4f18c5547600c85d101ad546e7d485690b7551963309464aa331e3c15e87d2aa2f0b7c00751e78a9634228c8d1e7232154561f7884e9bfb021418b44038c7e202ca8a881f1bfa1fcc4fe8a0717fa26cc2018ca29bfb18fc20084091bfa328aa8ac80b0c7e28545078a19190a2ff44d987f31946101434655138f9609c2a88c54d1b655436a8685feaa1f15846a0950d8bfa03cc5b4550b9016285467455098ade003aa83c40d19220beaa82c5bf1c2d540e1d98f20aa03216c78c54ff945e53f61988a80a18f1b0486386b6a52b20a494a8826a07311c481c9402a9f70d941b082d905b60e4c1c88b58a9f3313463154f7989a52e2a7ac2ab22b953ce0dd831498c327d43618c60a9e31d847364fe38e063f8c38354ef83861b928b7c81513fe27f46268bfd232e53bc8b7877d0c9a20f28b7c3df22ce20548b754ef93fa2ff48cb89ff189a459c40a884118fa193c8b7c8bf22dd53b6291866b29d71e8c01c424b849600e2a74c61b2511539e0a886691b85539642e8d3ca9c71fa40df83c1063553863d3884ea9bf537c1e083c31f31537e3f4831b0b0620baa6ec24f0701536e3e486baa9b30dfc0a480fea9af0ea41d380288b031b9423e858129ab2dd441754d390b235eca68c82907663a7aa67c4630b315336127800e9b8f0c546e3831aa99721c496854c98abe2a12a63c4931a11531641f8c7d13c14c961319324a453097c91454c381fe00a40a483b304860de2a60c523007152fe3c694bd8f1e00e2a5dc78d007152e62ed8f61103d52dea5b8a590e3a2bf2a5bc70f0e52296aa5ac26312754a3e1bf837902924a3aa59c70f03622f1413182faa9631b0c38786d4a95f283c5fe83ff1f0e2a52a56c6130c1e00a2a55c5c10b2952a60dd800ea94f022408e811f22661fa42c954a5864a2ce20e9c26f03a5528e08b80fea9430c8c7f5549f8cea00e2a4ec6bb0d7e13d42a1549b8cca3c6442683f3176616cc2dc856b014d526660d9256a92f09bca4ac1250795524e04283371ee90da61da83b306d200a45bc84d30c01524628e948f8ace18145f985fd291b04649fa548b951a2a445978a8ea913521c2da855f0ad6023aa43c04d014d3c9e0a88f26a90b1c1c3809483852e07aa61dc5c3187552062408596a8ff183c301547d96fa51eea3c8b19101a2bbaa3cc80b10222bb2a3bcaeb10222c5aa3ac7f5152151ce3ae875705260942a38c29104a151be4138a8728db18548878828a8d7048c18b546990de3472986c9cf144a27444c087770c7e4c346a6527d868621e493e54678a32116c26e546589a600a430680ed0bfd518e39f8702a8c30b8c007545f8f4e2152a2ec70f28b715347e553f5828e4fd2a2cc6c31aa151360a8944ca8af1cd438154558e4e11c425c545381e60dfaa28c2470eb1513e03e80a101a951360a485fea89721f4979544985521032a23c17b0d7d47fe2f385df026e47faa22c08100bd510e33494418f2e2132a1fc23504e150f60eb936aa8770fbc6e15439858a10faa1bc0a5001d50d650a89891b1d50ce0a6805ea863) (ReplayFast.packedGroup 6 0x9143ae56f181da03dc84156efa1722a9c5548aab1f7a3dec71e4d79957e2abc55995fb1af15bb61208038add75b640145083a10600a2b74c5fd2da2180ab73d1570e9e5b963c48756adc713dc24056e1844e491ab6fc7d5050e507ab6ec051001d5b6eb118592adb3020400756d795be353458556d586c659c454956d39d022992b68c14b2c1d5b3e7cf87f096532ca4532521381b6280c90980d6ad9b2a841eb8ab4ad97455c24084f70bf95b267d88adead8f2aa41eb8abcad8b0afc3ea56c386720c5a661ccc3001d44268849504ad2b1d042404227844e5304b4a56c185220a2c13856bf8c0a046431854c188ae15b43ae95f5167a0dd4302815129812e261f88b88ad7b091c3ae56bb95a2596c57056b98a4a00e2b5bc80b152537c65828b131be22c62b5ac74309015a5611396950ac25ace5b787eaad63403c2dc4f378ce61e8479b56af81f6003ab56c2472ca31e2c3ac55d38cde574ab27c2dd2ca157beafa82470eb21d7426c87a8ab674bac00755a5829a00e2967d2cf16f1089ead984f72bde1b74afa82272c9e56943a28fc90ac2181cb55d5792cf5593eb279658ab4b56ccad285611a595696ad982272bea5a5430395a502a20ff2b54d62f15c15a9e2f687570a461ea2b3ac5871a59569611395ef2bea56cc1e8870b1a5a161c308966107fa0534abc967b0e721d0c25285b92cea569462696a7144632143f7969b16295a9eb528aa915563decafc56a59bde2a4ab51ce6f153559d653e8a792bf65822113d5ef2bea1b74ad984f72d46596411387410e8a3f242b086130c2252b43f582d12af259d41f78db0aceb0f441e382cf04e208d45328a7f1526203cb3896751bdd5a8e2f6884b0ead089ead99659044e5a863038d2cad3b1d74122800ead372a9c6f78a78ad33318c5564f45862a0c74170808e844f56ccb2c8f452bde57d4b4a85610c2616342c38611295a5a64b4d969d044e0fbc6d887eaad3f31443f74db19ca25a4a113c3d10e160fd49fe8db10286034c11380d4ad3b57d41e8870b0ea200643c587570eb2136413296170faa219c6d8834b27fa035ab4dcf390e721fac3cd961b27461c22b4cd5b32cb25a54b4bc5612af159662b69658ad2b34b4ad956938c0a136401c4f45abea56cc2b387eb2cb234b42c394ad0b6a053402b8f45001d596600584db2cb15a465318a7d1cfe291a805d00b15895a3e3068028acbb2624642965cad1b048c092831aacc300d4b30568b9776563ab44c29910995a1e7288604ad0b58d485c96839532574470e441d883a107c35f56818342003ab3fca9915a20814535567d90ba3472b2dccf91b1d57bead9965b0bda57bc0a883fd02a22e22b2dd65b2b653d161228f45007159ee85c8a7eacf3203c71d56779ec6003ab3ac93706b959ceafa83f49b6359cc5548af9157a2c5453d8a45070a36c2b39d673153e2a5c5188aa714ce0e646d85673901e59c440f8c4d2b4959c61c7838914d159be02f800eacdb3ef47b98abaacd7203c53f56699542318c55a5475990a51d2b2dc4f72cb6121ab33cbbb062d3a0e14c8e82acb715848ab965b0901599643c8448acc71fbc4ff8c4d103e2be455e8db11489598601b83fcacbf21bc7fe565d8fde2b346c78adcacb7002cb2cd6550c09595e5678adf269e2c52b2ac119029203f2b29d63f001d5946973831aac8b2e5cb2255b3abea56ccb27c1512c9b4f6c01c55b3abea56cc996964bac92003c7a3c56f1e8e00e2b24c1492c8f003c2b785feac8358e4b20847eac8b4cb400756438ac2455c2fe5641804e51cab1fc0390a364c562b79314ac7b2eec6e4c2e11b9155661699558ac7716ec2d985c7201d58e6277845708fd58de3f79635954e2c5c1028a78ac672a9c53c82d306bd58c65548b19040a29eab17ca9b040a29b2b16c2d3070a0d7ab15d0b9155558a601b83f4ac4f220c3ea8748ac4b50045334cdb8926336ab11c083001d5886b078592ac3f1a6c34e87d4ac3b2a8455a8b0514b22bc451e9173a2e644fab0dc455094546be1cc91aeac330cec18b561789e61502900c73f24012ca65948a90ac2b19cc5be85fcac2721cc3ea5611822e4fd2b07c04f2b9d583602a900f2b9e036ab05cb412665582668295f8ac0f009401383caac032ad41cc8a72abcf06fc13855b3ab66579cb009605abea00e2b01c5ad094558060a881491a8157c61558ab4a2e740948b955e7ab660034af395f10dba580401c80f902a21804269847eac030b8c14a8249034157fe1f98038abfb53fc3f855e7ab66579aafdcf7b10262aa2afcc841107e56f43bb95beabef2a9c54c81fb146157d614c95f385221d62af8d5b3079257a401c95ef85321d5aaf6c87d0fa957ae45394f4abcf0034241847f0dba009427795e72bd305440a48600abcf002401c8c9701fa0a4430187e90341573e08a80fcab6700d4ad980372b9e0ff2af2d0b9155135be5708d6f1619573eae7856116a1228e5878b0715b6124c45155e3a73e1c22ae7c4d92b9d578652d8aa3156e406c53a55df99f61fbaaeec0d701b2046c04855db95e62a8c55b8a7521f628faaeccaa5157229dc57a8beb1481575e2a58a84abab2b2c2a58adaaba7159c2d955cfab6600dc01a95cf07f956e6adc8ae0aba32a6c2a58a98ab9f56cc01a800d0012573c07e802508fd573e3398600ab9b3edc3f8441b883e))) (q (q (ReplayFast.packedGroup 6 0x170480785baac131fac9588a912c125b22bbdc5612482150cb8a87eb25625decbc2c0510072164c34f9776aef715841738039033e0674b7a828d04e23dbc01480872a455c5644097150b961adab8ec561006a5a04b8e972b1a8255e4319977b2d932ca4b64524f89b2493abc1c2412f030adc138577d84960682926c4d924995826ae087ef13fa2ff47bd977d2b7e56f4b0487771af20f5cbbfca9f0c7e2a6abbec7ef13fe31345558c63157d5dee57b8b09162e2c3c56e85370eee4f2abbcca7d064a2afa847d08f15715ddeb9f85f9024e00a412082b504e15c564408d410d7a044cb8a5775ab8e2a4c54895fb2d3d5dbe451870b2edd5dce8748a94aee35cec0fc8a7caedf2a441c187ef2ed727fc62697451525584632d85bd2c215d0eb1c847f2c821d5c3ae973f004a0024ba180350f515da608b8e50ad931fdc4fe8bfd2e622aa457c8abd2d922c62b98cf7b2e615d6ea918350ae8b3dec40f57319f122a52b08c5670bfe58442dc571d8ace00d4b9586710bfd5a0692086612e5617fa920c4d90cba17f28a3c75927165a02727c661248122c65568d8f155d228e7278f85114620bc1c18827251235ecb3e86dd044e118c38585db16a25d1431986750cde2114b0d87eb2dea1d5c3ac971d05a213bc11a894504d2443c01490a5001e040c01d847f0ea215cc0f98f6f015e451c3ee8a8f15222ca43fb8a0512d622c403a81f92daa29b2458ca0512d627fc49888cf11aa23a445880152ed20d8c1ae813501d1451e8a38b07161e2b6c6a68b291149451eb988af71612451c56e573196525cc2ba2ce4f16a2228c41792891af659f411384630e1617fc77185fd022e13bc9fa910f094a2fcc5488b29151e5cc6bb587f6adc32a7c7118aa2adab29c47118a749edf005c1a682289c9f393c7c286dd044e492c7b787570bea21527b7d75b0071393e45192890ace35ec11384630e1619d47718a9116632cc4502896b2ebe2a3a65dc7bd04ba1eda451c2271ede19d4b708ee3114615243f485610ace15bc4288855001e1dd465d88691c9d09f61b1827d06bd393e7c286dd08c61c2c23f87512c720094b0381f30eba1804ad4823501ba2a44b698b31164e27fc5028931139e393c5548b0b15be5b543ed8cd89c9f28144e78e2513fe24c449296d31506577c7278a8f2e62299c5518a9719b201a41cc934911164342b98c80f2da9393e54d96f914d932ee4448f850dba118c385847f0ea258e4012875d0c024fd411a80dd027e32ec58a8b1115f22c2c7278ade9977174465d8af716122b745668b0f181714dc2498d8f181612e265dc7ef13fe28146048c4d126225ac65d96d32e6247dcb7c8d8f15315be640796f8a3ef37bc54d4cbb866a5d149e9806101b2577c0088acb19762b12451cf6f0cea17fc07b800f01da47dc2778029044e5b840a38ee3006a118c38587eb10a255e43a884a517e6228c4348a9315221fbc4ff9759989a5c7e53f880f2ce2207a451c88911465c7ab98ca6d1b1e29aab70c6752dc13dbe7c297590ac211f47b7865f1a822d44b98803901e25c94014576787322a5a878c78b10a5393e3f785370926393a7b7d0f12eb215845a88f850dba089c231870b0fd65d4444497670cde2114b0d96f50eb25c743a8800f00a200e47b78593050e175c1a0822911470044451976d95221fbcbb5ca0512d65d7abb4ccbb153d5d7e5448a850a6e5d7abb3c56116a25d4aba8c8512ea2213abb2c7ef092645e44fe50f19f0a1e2cbac856116a25bd43a186dd044e1c2c3f592471db2213c3198867001e00ec17080392e4a2a4c7cc8103152257347de89ff13fa281c4928ce113662a145258a7f1512299424590452ce243c2796c1171e595d8ea8b834aaec33534546575fa2a22a32bacc2272eb2492c01c87a32dea2df2baecac91a9a2b02badc7e91f2a2df2b9ad6f521665cd2baccb512e9d5d5e03795deaeab29fc407881eaea753ac42a57518f462e2aba7d6392e9b5cfc01c4903886e10ec1a08ed08367240c0d951f3a3e61fbaaf8d5f114b15d2e01c8f93001d07e60fc87f0ae93455cb74574784d21d62b84c35113f53e16b848f84ae8b0cd418c574381fa092c29186008d1f2b1c3478aceae835cfc26996f50eb20904b75573f8eae0a4c3ae573d865628ba874ca8d0eee2a3a6f8cb0521d237c2b9dd5fb1c795ce62f680392e6f1e8c7d6573580525cceb928038ae6300e43d196f5001d5cbe0dc81a0ae5b2aa475a8b18ae5700cc3d496f0ae3700cc3d44f859f0a5c6c3a457299046207c40793f6ae4f2a946f78a76ae4b1e8cb91c2410eb15c8607b800eae3f0b040cf81b9033a09c42158228ae373ce4b8d915709025b2c3ab947f0f3e052c01c571d9dc63ce493b8675108a4f647b78758ae373ce469284850792009c3ae8fa5049651cab8cc7a703ce1c22b8bc1c506295c5644086bd027e05f2b89ca8b2e2312ac547570f89562ae2b86c31704420c6a347cacb09562b221b0ceb32286204c3478360ae17443cb3d4f859f0a5c262b08482ae0f581c18d831500c20c7cb838aa72bbe2a62b83ceb528eb51d45114f85adc63e12b82c2670eb15c0eb768758ae03455c7d256ff8116020c5dd80292bce003a7c2d6e72d6a009401384ef2d96180c7c2800928e55bf653f83632df70e3c53256f9871e0d8ab7bc04d001d5bd61258758ade7) (ReplayFast.packedGroup 6 0x49969328a90ad03318c6788e14a4cb07dc12b967509ee3e1436e822708c61c2c69687510c261634a56860703e6094c43f96812d160ffc160926507065da45548b1916162c4457c87771b7e14dc32186450fde28144fe8e2517fa1ef48cb8ebaaed31c2c7bd969ea4cb499421b834102fe3e6c01a8d152d4b12942dc568bad161fbc4ff89fd189a2ff4b708aa916322c2c5888abd2d431ddc70a568b952a57ec958831b275209a4afe8c85142a288c3ac8da30eea5cb2b40c7ef2d0227fc502968b189a25acb088f7b103e5c9cb508a9b2d4a29b2b40c7ef13fe2814626896b139e5844b4095832dc15d8eb7e8a7cae833ef43f889ff189a58c4b70cf7b103e59c45558a6723962a5ab0bd2b117794546a8f87eea1572ab49a78aae83ef2a4411382572cea3e148558d2d2c6652b42c686dd08c61c2c8a8874303ee1e2c433844910a61454b0b41f795261fbc50289cf12d627fc62696812dc25c2c3ed880f149a2a8c5338a971536124c9de81f709755c2e40f967114ce33a454b56e186360c741709762a2a3089c12b96751f0a42ac69696330b1a13dc231870b22a21d42b19d5d31db214842525151ac665a2c3f789ff140a31344b589cf2c225c9c8a896a12dab2a6c6f78a6cad435b541c796e0a2a3547440f88230f5e203c551915115355a061c182691c965472b19c8892ea158465858adf1622388c57c55f7ace25d9c533551d903e1f6c4078aa319b22a6a855d6a104ad228ea1a8c6291172a946318ab88d472a0c9a78a84877f003c2b7957884af2a4412b8f391f0a1ce439a88a30d46209c41783830e16222c443903507760ef41df842b09de11f4a39875d2e9e42e4004819f2da642ac53380911da65474afb488b905e0e0c4138875111611f48878a951d8b3ef4b1b87f11412229c53f820514d229241eb903c911758e43ab8775152a1fbc4fe8bfd0b4f3ad453f42579f0a228c3518827105e0e0c231870b2e1607cc3a197430ac211f4927910f183a129444396111d8a2a9c5848b17161e29e455d8add10261ddc16983d7092638545118a21124e338c4e6893119b258cc1ae87e101ba17fc319869d0b4e41e402180610602095c4454ec58ac2209c4178c1d110e5a0492784a52c22443c0f983831d8a5d0497dcaa3154a299c54b8a9b00721ddca52849304e628144fe9179139e19443298cd90dee00c436592faae831584413882f183a221cb40910f2e572ca43f887eb13fa5da45fe85ff0c66450a847c813227e423c41e4ec595562c4c5868ae114fa5de455f849305a61fc450081f9140a27f44a5806112d6273c6709079097612e42e58a47016e02cc20a87b31d895c2e413882f0ea221c47be84ef2e155c1e70a8a68addf1f3421e56ab8b964c12b51c51f09492fb63f78bed20e559062b3865b0bf958de552820514ed015602a800eac3f42e454f4c398ace30e2ae3ce4f2b8d56c655183d7156d42ae0a790aaa97b56c458b50ab828e1802727d0ab15a122c6874883c8d47228c7c286dd044e22c43a18e4f0ac211f492796a32c3e52f43ac96f52c82350435185612d551a8e43e86a2ac3f5a8c7c28e4f0ac2493c45188b10dba58dcb0b961ead473e14727856108fa228c458874322a65aaab0fd4bd11065822351d61f089209a416286a30875587e12896eb057e587c2c956378ac2493ca5e9636ac8342ccb768f98ac6f158492796f50eb200e40079741050e09042c9961f1f3203c46a05609ab021d62ac6cd791c2a2aa4b518a9ea2a719846a096f1027e1f043e186bc9c9f3e14458874311461b7411384630e1658e423f96410eae1d747be84f30eea1f143c6824b033e3e94ac685490ace393cb048fa50a920e0cbba4e4fab8e5c1c85c977f2ddd22c64518f850dba089c385976f22a61ce479c88b108fa58dc38587391e72150c72785612ee21d64b7a8039051e5cacba087091a82580c2c957718f3e00e2b98c12700515cae85980292f0600e2b8ed63d001d58de3858f8511465dbc8a987391e72089c45885612d56158438586611a8203dc00787eb2af258dc4ff8c4d2e565c5653f96fd840a2992727ce4f2c6e58c44fe8bfd2cf65c5431997309c9f4ac46e348b188c658e423f96412e9e1d5c3ae96f309e61dd48f78235033e22c4727887f2c1310ec0a2813f0c01393e7d285671c9e19840b985d50c0210d406e83372da658dcb1889ff1ef624c4b7e48b19f4a159c2a495c715222c9c3f889ff13fa30245fe88b11c2a29faac6c6610c0204fc35e515391465dbc7c286dd044e118c38587512e86158423e924f2c125c74ac6887f24ca05543f596fb1a8218ccbb882e100720aec21b831f15225dcc8a957718c6621fc95882e72dea00e43ba828d086e0c7c5489153ae762aac58c8afb22a629f2b7dc1131ca149969328225087556362b0924f2c125c74b7d8d410fd65e142b087eb0c66493c95882e72dea00e43ba828d2f0600a40bc9777086a018418f8a9105a25cecbb8958d16315beeb07968b15221fbc4ff8c4d15265d14b7d8a7eae572c64ac69744ae3b158492780332d025cac3d4887f1a821d643f58145033e0944160843aac135c74bbd84a52c121a0cb6492b12f0e014402b80392eee31040c157878ac20b9c01c819f033a5bd414682711ede00a42e080870b255b262b087eaac131294b8e977b0ac23504b0785932c12)) (q (ReplayFast.packedGroup 6 0x89cbe257cba28e17b459e875b048e3492be4d1470bda5cfcbdc578fa3de3f648a385ed0e6e5e3cbe3cf7f0ead5f1669297bfaf822db487b578f9fb21cdc8f791470bda5e128f7cfd9228e17b427b82270e82469424391ef2f1e4426338973f221147be42f91eeaf1f451c7ec874109ee121c3038611295a16342c3874700325a5439d85ed0c66089c3858b3d16ba49347be87750f8a091c1348683029e0514069843b152a5ceeac68a23144e338c4e689b3150a5aec8bd868d2f1e2adab5dcaf9153e503c55955c785260a3c38454afa1be28527ecd7bf001a451c2f6863309ee089c231870b167a2d74926973f0eea5ee4ace80390cea05147ec94af28e6008c13482650c62571cb2ec4630e1620a44438435063e5974b5d8b16acbb2a44b4188131c79571e7be8828a95f19d4319824716f2571cb2b880b107a59745114fd9af7e451c2f6973f249a00e433a81452f722cf43ba8b5d0c66089c385858d295a1844123826904ca099ca57887f08765f0c18e8a95063e57ec7c4973b144e2bdc7ec8b0ea95f5efc8a385ed2e7e493401c86750c222d74a56826704ca09a4123959d0b1a051459e87750c66089c3858f7d0f1210ecbe1831d063e46768ce8b152e762c628cecf7b233a2aac55f94af18c546767c4973b14462c248ce8adcaf875f0c58a8a7b16322af4192973aaf873decb708a15141e32145fe87ef107a2c5abe0c2e304860e02bdfd1471a4a2dbcbdec5eb0fd55edebdb8a7aaf771724a6d559d8cda5672bdcc65d2f3d5ede5678a61160642b452257b585ba0e9419c97b386f20a1c21b57b1857e10eaa6dd4db0d712dce417847716e5451e8a38457249d5ebeb8c8752adaf27f467096d6af5b4b9c1bc57a98a963532927c56d1f4a493cba657a790be3a42bb9c7a90e6e455a1bbc3770eb9451ebb98d25044e451cbd382271a4a451cbd6979b044e3494bd49146af5b4bac2fc94dc9dc30b8c7705653aca65dd2bd5d77b2f5317e45b7837aaf4f5dd427796538bf25374bba85f916da0e04b298247029e003c014812100bd594ebba85f907020934b295775aeea180aa6ec2e329b95e9633a82e501f6486cb1f5147aee6349411385fd0bfe543426c82472f4a091c07c8b9706da09bc8a357a596de0de2b62c79910ce5b12bd1c3b3105d5e8617287eaaf3f198401c579d96da1faabcdd315001d5e6628f85230e115e5e109829a9e8321f47a05795aec22a12bc7c163147d5dce2b7800f1a4a089c97587e90bf65372772cd25044e0b74bb9978f09ee1634a5692e71dca593abc9c1bb27515e4616e83a52b955e3ebb98d252f1e162cbc891572ef15e4636e847d2c9d5b9e39e96e6af1f5dcc2b085930106003c69297730ac2089c2c9808b2b4e0b749738f2100515dce6969772af1b49e401c578ba7062d8abc4c0f90cc21802bc3c78b2b355e1632e977b8eae5cfc3d457739a4a089cbb99779a62a56cabbbc6012eeb0dbc3ae577385ba13bc1e492e70dba0de463d964f048e2c6aba7ce9d090134960fb974f22ae3494240467f806e19fabb7c5612dd2164abb5c4ab15415d3e0fb8482ae872c1458c8b0d16261b0c7bd9086ae83229c80dca8f1496406c5405617840a29fa0fbd61703ee1d143a082cf2d2f2994b45ca7f040a2a526efd73f249e377ab0bd69703ee1cdc3a082cf1a5a5d0a646c5cf23810b3e0fb8c8d059e1cdc8ab84810906349601284f70ac23bec3f54c8d83ee215c7f98827105213dc6928b7904de3f22167c22703ee32341679616aceb06bc496563da9d6213ab0bc56122ae1204b6584f70cea19ccb7480390b261e8c3fc884eaabb2bf452d8ab713ea29d2a8bc1990fd547be42786750ce630a2888cf772c450b3e0fb8227059e218cba842cf83ee32342b087eb0e8a1d0436e822723de0f1c88894ad059e5bcc173805b0c0a19d43399732859f17b442a87a30eaa0b3c138511183ee32342b087410e8a1fac113825723de118c385955d05a21584b19859300c244445268aa9153e2a8c5528a6715362a5c24985370732545a888ca93151e4444546555d8ff25d42888d67100c22a241688a65150a444452784930a6e49969ff9264a2232a0419082fd092614dc88855178642499688882fca3df3d8ca8b4c8d991a120a4dcc761137132360fb8227191a218c42886750ce65d3a646c70b08c6089c0fb82570e8234b4b1c86dd1f92009477d87eb0ace1d142b78c8d181615248f74c0b953e2a8c54c8aa518162a6a8f7d1ef0aee2a0a8f7c98b131225ac50a961123b3203cb854c8d804e00947c2960710c60ce4646884f06323a6406591ef08793e1618d8315067e023a77dc7e90c063e94728425790c247620fbc25703ee184469641f784ae13dc7c286dd03ee1cd439c8d2d0ac2163430392651df62a9caae963d217155765878b17154e297c58a8abb07ae55e4b4d955d14f14056453901a9df749947c281f70e6a095c69686070b1a158439c967509ee1b74231870b2d16585c85c962b149a2a7c5528a67202a14dc6df8a050c6618fc4b58a9b1df612e2b45c7350e721c2cb4b9740a4cb07dc12b82271dc61e6c50541f783ee095c27b8f850dba1c2c93287431a5a1634b458a90ac7b58f4a8b8bbca81f503c631568b8c0e5a2cb0b967aad175a2c85c87ef155227fcbb4cc4d2dc15a2e958831b06320e0c18f976b0fe1) (q (ReplayFast.packedGroup 6 0x5ec278dc39f103d3b962c785970112175a6bcc783117d34960e5964e998f43dca5649a7917e247415841a59a820df413794ac8327069416a81d9032524de01393f88d47112401443cf84de0f3a2f5c53d08390b3e137837c844f07442f582271dc60744167873f0032451c27b91090c26158439b91570bd6181435193f50b1a161c240800b01fa04fc06987eb05a203748d295050c0e1844a56873b044e2cf45ae8775046a09a413297cd2c3a56f4ae08f7b2bca35e45108c4d10361d84b3446a383a20b3c8a384f72212158439b91570bd65efa167c1d10bd6089c77182ce890f2eec13843c98ada00e407c8604859f451c167861109ee121c8a382cf0c22182c0e883c91a4a115430b856d0bd6115c30293f5001603f461c813f006600345bc84f7044e118c38587350e725a1488795750eea2d74132965d0d4652f21e4d147059e2de43088936859f07442f5914709ee089c38582cf234a0f24692800b0ada115c302811927ea03f4014813f18722cf45ae96e70eea09a413289a70c0e21fc21d8a952b1a288c5138c8513661fbc5878af7297a36ea4d3c4630e16269a1e4d147044e0f24a568cc708ae3b92663c3c916d6451a1e4c2cf228e13dc1e442cfa28e089cbe482ce96d75af4a5642cf8bd6451c27b84630e1658e423f800b0ada11543028119059e4fd407e8c39134f1a8c54847c58b6617144d341f789ee121a0e8d14709ee07440fb8486890b2aec1cc8a7887930f24242856d0bd64fbc30682ce83ef17ac11387c503ee2dac78d41f78f8a331c0fb84570ada07442f5914709ee089c78d82572d7d3f6601a814129393c6e8a384f70bd6074466381f70ada115c3e28fd90016181408c973a8f8b331c0fb845508ae07442f5914708c61c2c3e2860b1e36523ca9b976d2f813c6e66381f70016451c3e2861708ae15b42f5860501fa00d4bbd81d1228e1f1466381f70dba2de478d8b5d22a309a441448a39d662a523e2ccc703ee115422b856d001607442f5914709ee089c302811901fa00a4318813f0f8a523c5ae826904ca228c434843a9147118c385965722a22b345538abb11462b723e2ccc703ee115c2b685eb0c0a002c8a3811901fa00d4bbd8cc703ee115c2b685eb0c0a002c8a3811901fa04fc0e884f70052115436e822708c61c2c78d8b3d16ba1dd43e2826908765a0cb2b9151162e2a9cb408abaad0704649fa85baa2a35a0c8a890aaaf832c3c56595d51c395be629b8ac4ac234b9c16e8f84998f17ac8a384f7044e331c01480f3024a0dec3f482e305ca47be3028cf189b6003a663c1d1126f58e4b5e42cfad7a00a20e8c5eb228e13dc11384630e1615842c386130b1a52b4308860703a233c4428924710aa1fec43187752f964694a8291ef059e002c22b86050fd61d3406e93f501fa0b4409f80d516ba005c11a826904ca099c18e822903ae24dc56f8b0b16065ad46639610926f5be4be08b07156e29d45518399126e4822be0c6c326d6272c4e08c4d0daa5ca440c970aadf329cc5509669126f24dcb7c57bf86ee1812bd6c1c5063133c62f5914719e2184c2b091ef1a4a002c22b86052e7703f401a977aa3df451c11394ad23de091c5ae5695ac9e0b7413397ac99e307443a091570ac217ac30280dd228e13dc8d295050e8e0064b4a86070c2252b42c686130b0e089c3858b3d16ba5cfcb5e87750f1a1f1411a826904ce00e49fa813f2f9a034c678831b2f7e2be456f8b190c7e5ceabdfc2d119e24bdcaf256b58d8633626bcd58d2f8635e2af2cf7b2e8a283c5fe892f2b1a0d8c5554cf1abca58ac7bd970b19e256320e8c1d12d6a1d22b96cadf19b22c2aa9bc78b167907460e891470bd613dc113847b1a4a5ad43038611295a091cb5e85f316da54dab5ac22703a217ac92341d183a25f2c3a4519daf7e5af20e8c1d10ac217ac8a3858709ee46748d285b2a33b07448a394ad0b0e15842f5847b1a4a5af49b085b283a3451c30897cb0c0e52b42c6870b03a25ad43a78457167a2d74b5e877504d2099cbe0831d063e0cec8ce94bd2bfa27fc4fe8c4d17fa5cb4ac68d791ef6207cbe1c38915555f06be194bd0fde27fc4fe8c4d17fa5b84ac68b18ad6b451c11397c49dcb091cbe041d1a28e5f2c30394ad0ac217ac11381d108ae18143a782c516ba3df4134890283a35f2c8a394ad09ee089c6928ee52d6a535c1238ee103a25aeabe5d147044e5f2623d97c59a4a47be8f797c1a95a1d74bdfc5f32f7d5aee16294d704e147be12394aca2131cdc2434fd98e82121a2f5c5eb2d7619b43378fd923de451c2f684f7090e1cdcbbd45eba28e3f64b5d85ed09ee17ac8d29108af1f29745888aff154a29dc52081af064e24b25b6d4d706f917ae8a394ad0bde17ac1138b6c9c4f2b6c56a8a53155e36ec29b82ab1c4e26c2ba6ca9f153236bc55156bba28e5aec33a86730bda5d32b9cd4ad0cea19ccb9c4b6d8fd611ec69297c116d95aee8a384f72d761844bc78486ad77451c27b978f090e5f248a394ad2f8a3f64be5873f003216342c3978f23de18cc1138b3d16ba49343ba824704d20994341814f028a034cbe6961dac3a2c4c57d8b05157e298c9bd8a46ac3b56345108a27189a26ccafd96bb2c3a5f3e6dd8b10ac3b587440d93f70ec2503c55c57cd88761fec21a57cbaf92451ca5691ef1efe5f2abe2d1470bde) (ReplayFast.packedGroup 6 0xeb41619854b0bb18cc3e094512c3a616e9968b9730b353343ac585785ba607c973985500525874079932d06fe093c148964907f5615612381c504e1614e7c8983ab0a3159c07d82e516ee317c1c08671309f093401c584da5d63b8426994d6b0970b945bb57f587b25fd2c24c9272a15611e3c084970de16106886876d308159761f3965cb08b4bacb5758438ed65cacc20cb411cd960fe8868b413029543ea56950eabcf0914af3583d834a1d3ac1dccf10ead60e66d28a44b06f27fc50289fd189a601c4e78bfd302a4e0cc0955cf9a824cb480a91fb2de2573ac1ad2e705ba0f44c0e5833a8a252b2c18c07d001d60be85c8aa0a07721cc81d55a1b03a540cad0582da21e20bac15c06f02cd60a68b5901eb04f0e4c80f5825809e0c6ac11c2870eb560863c782bf07ce507421d581fa5ce0b74c0ec37b06f203ccc07581b989a601cbfa58199eb62ada8f4c83f0f062d1445f8b61123a0abc8f450a3940e26cc4ff89c102c64dbc34984e7296109e68518f5704f20a041035817844e6032c0ac76d07363be2c09c80b0c8619145a2934d16c160460ed878326d5603e1238028b01b134c30484f8b01727fcc04cc4d2699601e62698058ed639b2c01c6c313fe2704b9589fd17fa28144e79383189a302441d813d0de2142cc00c80b2fe62322bffd7fd048e0ecc5ae9323001e0b8c770958d2d060dfc0a48038affb2de4a8657fb8c16359abfcc4d309f14e5e1339396afef39b4755909d296a207abfad34d24b15fce3298b4516c25fb68f1881eae5711cc3b586d4a94b058434950af827e3b16089817c9a3b14fc01444c3865e0cc451541a59d8a130c0e890af1a3a21d40d286e52f5658ac0e381bd16f251cc97dc4d3206942be7628b17161a130c0e88abf215e2c4c0d286e51556068cbd58a7d294a246648c8d5aa02b020c8fd4ec58986074485781a5253e1b947628b09161e2a9c3bb9015037a071c007947316f215bc269882f104e40d401488871576048408b8e1523f617fc5118acd0c66196c67197a915b940565538a5f202a26d4bfb90b8a02b2a9c5878abb2fda38541eb97f31452405453c4ec583a2130c37290af253e06943858ec503e607240de81c728e62de4269882f104e40d444384d30052045c26c8b79001e15bca3285ff0cb65cac97d4ec583a2130c37290af034a1c2c76297f52fef0eec0e58b79105d5fd64da967a9d8b5fb41c18ec52fe709bc0e1910f2fe3134ca3957ef953238545565707ae0e299abf6c82f1052182c44357eb863e5f947cf57e9951e292c81e8a80a15f130c0e881a5215e1b94bd5c1cb03862de4a39882f09a6443a857c4c303a21b94bd58827215e20a2bf3c7690ece1b945b081bd038e040c5b494728987130c54857e5810a0c72bf0c6c90de12cce2b08b3289875f8426181d10ea25f8e0e486e4afc31c2cbf087ef13fe31345498def14c95f860d28a7e89872a540e884c30dca072c0d281c328e65f7e26d83beae771584045973aafb703c42ff44c389862a424bfc89d12fe5f6a261c1a50e86074438584c2afbb0e3c169835ca1c30ca41998a2c980b076c87044c3abf657344fe8bfd14fe301441f8a4b09862992602c77518095f6e25d84bd09ce14e20aec15d16c55f662b086072d5551861bf932328c15f5e1f38038afab5adc45857d38eee2a32be8d4ad1a815f366a697cb8a962a0abe4cefd19d15f16b1f8b96af8719cca2057c189262b7abdfc37309aa18128cec7970fa9069611381a50dca4fe496797ab253e46745bc882f076a00a4bbcc4d32ef1467613795ef233a20babd5c7430f8227543ac52cfa59e209a991c2e526454fe665c81cb16f14a7e2b697bc834b069494f924d27f2594eafa92dea7f34934bbd84db0bea17b426996532f554a7e0d2929f0ada15bcad984d90bf62df412794dd0eb257d43d4529f844e069437297bd27f256ccbdf84d309b2093c0e087592a1a00a43d495f5253d4fe617280fb16ee2e5c30295ef2bea134c26c802927f200e2bdfc227001e5ef626d84610eae5ec6290977aaedb4bac12781a109b21d6414b87a89bd732146f5573ba95a165ab5fc56d0bfe17f407984cf00512dde07d8b9721ee0dec30294ad2c3a04942788630834b069454a42cf93aa0b3c0e641a5834a1d0c1138b7705ba1b940e596bf1e4e0ebc973959b09a61f0cbde84f89bfb0cdc6fe4b77ad06563450f8b5d0eba17e401c815116ed06960d28a90a7f305349fc41a5844e069437281c32e5b0b74b73cb7d0fd55afeb41968fab1a00e29fcc12300bd0696b41958d0e86089c38593f90349451e1e88775228d06963f781a50dc95a163ba9080834b27543ac875d0eea451c1e88039034a03e43f48380a28f27f45fe8a05139e20fc7ab87db2e59069626989d5007203e48a385ff034a4a7c31856838f1e473ab0ec6092d1d4fe63a182270e161fbc4fe8bfd2c3a4fe2a23c5c5288d5876ac686e513aa1d643ba878f2c3a0f447ab8a92acbb0fa401c561d93aa4b740d253f98e161fbc4fe8bfd0e86089c9fc86e52c3a2a4ab2bc5bb01461762b0ec5672b1a27543ac875d0eea1e3c2698f5707a200e407c85ff06fa2db47a55413a82607329fcc7ef13fa2ff49fc8a92abcb4d842dd558d89b21e343ab53f98ace1b944ea87590eba1dd428e878f1eae0f4401c914781f20b3ca32510987ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb4113980d0052490400795cf0f821f0c35b86bd02ee1752ae7d58d05be06ecb7a816d29b652c62ea8085275142ae63190ab08e22ab2953c4710d86601c9c18651174252c413097f2a483587499685672c824904a328f6f801e38c601c878f2de9121e43e8c36861f089c2ba95fb0c660694c1e870b05860c3c5818aa11c6256ac3f789ff189a121c7a39563002e07146d1966930be5e0c19a9320890f06945508b03090e3d1a718caa10e161fbc4ff89fd189a2ff47188f479bde29ca718cf4715420b0c718932d1ede5a1455a4e319b4659a443e96bb186d0c3e1878a9297f7136c2308d8d0ead0c3e0d286330aea38c47a38227307a1c2c5fd8d41061e4a9c02791faa54f350499682c30046009c11380fd001e5bc40a4813f30be1f041e3843d06824a9c8fd5153a2a6207a187c5610bfa4cb416180272b9e071477287750eaa47ecab187ef04e20c3c00b8a0513fa5bfc11489cf17fa615a5fdc1a50c6615d47188f4704a657ecc1e870b17f61fbc4ff8a0513fa31344e78bfd2e8a454e736876b28a6190c32291531bde0e4cbc58a74a8a72a7c6f78a70a2a7299ca298aa297f71c2c0e287ef13fe31346d18dc9034a3d1c2b082c3044e1c2c6d1980109b65964230958d1efa18143ab84890952240c3ba956328b22fecafe4f478ac2009c3038c2d265a454cb0794809c6315d43198e3115261c2cc1e87ef13fe313449b932d2bf6589c007856f0bfe03dca5f97231e8d6176aeb8a82ac4f0b0c6d1985e890f24dc996983d0586009c0d281c530ba15bc2ff85fd01ee1364a5f8f470a8209042439626b0bb57ecc00cda330c138c62ba8633307a38c4c2e825303e61eac38587ef13fa2ff44eb8aa9265a3dbc55e9685b0023854b42800eb0bb38c42ba983d30ba18ccc008633265a0b0cc32887d001e4204ac687c30f1e509c35e5865878e6186007985f83720914138585d8c661c2c7b7985d0fdd3dbe0e282c30046009c19a887d17763dbca849783063a3d1c047585d93fa2ff450289cf0c664cb43859801001e091416f90812e5e1dd4c2bc1d71eae4dacad858018ade17fc92080f7007252fcb914e3184a615d4afd983d03e61eac3858e3113ae3814c0049d796162b3c53d86c308e24ca43f78e1d035227fc50285510a9e224c8318c091e0625ac4eb88ab0afe1dc40379864b04b005425f5801858618cc38585db2dc25d1443e83830fde27fc50289fd139e2ff4c0084db2cb25634b9f942708756006b7082c32d76302416196e110fa5d141c195090d0e18cc385843b087e0f441108f5718fa5e0cb6983fd2cc21dd40948d15094a57b435385b930022b645648a751aaa28fac00c6c32706266cae888c91bde152c53556bb82e61abca5f95ecaa130d040bd843e9c631c2c70285db0e1660f40f985752bf6094c34382e928c207141618da304e20904ac68e30a8c32c2c5678aa90d8611c499487ef269e38744ff8a050fca24c44e788ff0312062c9b5883b0a1e1e0c1b28137119138c601c81291ede516471887eea8b32a8c6318ab69edf21f40b98c369c6338c4b4c8a989c6328144e789fd17fa4e0c4ff8c091cda1dacc00980318f9330e170982496ef2c2ca2c8ace8aeb18cc0d2983d0e1661bc2ba8b0310162ddca87985514e61fbc4ff8c4d1c612dde0d285751606202cc1e863330de089c38587ef13fe31345bb8a731ede56ac40f8567070638c4a869461049e09346615461a8c24c8cc2e8630a28f134c9754e31804e38c27b7c9ff189a2c0cc37980d1ede58748a380289edf202cc378e31848e33a440f8f6f15692dde581880b0c6661bcc2a8b772b56207c2b383832a1a619c127824d001e03ec3028c5f2866134c091802896ef089cc06985f0f9621f4c2b45758c6661bcc1e870b0aea38c4a87824730aa2ddc5858a7510161fbc4ff8c4d004e33a440f8ab71edf0e0cc3096ba96ef18cca879855048e009c5bb81b905c64204b9796bb30d92dde319950f30aa0b0c12380270ac261bc00780fb05ca2ddc9918605074e09bc26c88830a823a0ca19807d03e23dbaa29cf132f1538c62b086330c0e30b492080f930d515d6385983d0c6638c43f789ff138230246268a05139e15d44fe8bfd30de514ca8685672b8261d41279508b0eb1fa43ac875d0eea17ec7ab987387a20e02a29c63330de514c127824d2a12330ec39863109a6330ac39c12301e6181426c800f28670b945bb94330071514e319986f28c2514c318546181e60494a305871a8a650f2c37c4db2b1a5a0c1e4546ba8d600a2c33d43d2646617626995b2a8a7134c3ae543d85ba514c0144575926e61549968b97287a2b245858a7508e22e442bb881f0afe0be42ba543d848e003c17190812e5e1dd4a1e4e319c622a328a3cb972a1a03cc0078567228d38c6113980d0c6660f4385985d30be38c4b0e8029265a2e5ca8680f30ace1fbc0079147849e53748a387589c631b0cc06824705862d74c338e30b0db1dd40eb8b29139161aeb4180389c63091c5ae8e30b0cf535cc314e319c62619ac34c5f12d79619e12981f3159e2af453d932908e2618c19287ef035238741c189ff140a1f9483189251e0625ac81581fb115622ccc32c01509d212fa718c80b1c62618e1389861a64606e4007585f844e6034c2a92e70052617c0bc8c36b01b14fcc06585fb0ae087c11292e8b0ab) (ReplayFast.packedGroup 6 0x158484654b194f6181c34387ab107a210465a87750f060f445bb85bd0b9652c43f78adf148a2af44ff8a0513fa124c756832b07b624944b58ce10b3e25fc02388c3091602cc93f8892af17181c0e895a90e16202c41e88410eea0f445bb87ef13fe52c4626978b14c95fde24984bcaf17472c54049d7b0aa275ab13d4d7303952c6163887d29ae10ec35a81790d45275e01481d12e750c3e1878a908f0b11c436189c1189a2f1cb958e571e2606a445988b71a86418c263899b05ae224c2468452861f05b40d2983d03e61eac385830f0f0a589c54587850d86275ca588a9914d6432c3f754b18d8657ec729847126521fbc4ff89fd13823024626980717fa3544420876d29625e2c533478595fa2b245858a7510161fbc4ff8a0513fa27046048c4d12d62ff472b8f13107a210414297f7116627743c2850d0a065152bfbcd6d0fc2462ab13c70b2c4e2c0c563880b0fde27f45fe8ce1107a21043ba83d11f225ea456b98513075589e0f987ab0e161b0cb1389d7959e29ec99481b113ad589e38596270fde27fc50289fd140e32144e78bfd13664e0c541880b17fa210465a9807189a30244e086c308e24ca46a88261303652c4bfb8a70ac4f202c38595a90fde27fc50289fd139e2ff49c18cb5107a21043ba8a8307a22704c038c4d1812202c361847126523544130981b296229a416394d710fa57b43ac843b0a7a0934a1354b19e2606a4459906311e25186178857a861f05b40d2983d0f561c2ca3095fb29622c2c5818acf061e2aa43618e5326521fbc13089fd140e2ff44d9884107a25b1c8929627133a2be48228770a9635184afd816d034a60f4385980329622a8c3f789ff13fa281c6268bfd136615d441e884107a20a14ad883df2c4e2bcc9629744b0070ba43858aa10fde27fc4fe8a07190a31345fe89b3108244fc1e896cd2c4e2bc4c00d0452fed589ead495cea9635184afd82e902da1c2c3618e5329621fbc4ff8a0513fa281c6428c4d300e273c5fe89b327062104b138a992fe715d4c1456279082601c62689c10d8635443b6981b2fee5e2c54f54b1a8c257ec0b6983d0e1656a4a588029020634143618e53107a21043c183d12b9e589c54c913f1559589e36187ef13fe2704c038d510eda407cb1354b19a0a094cafd86c31ca620f4420878307a252c4b1387ef13fe3134c03978ba03e5a161c99744ac4f2a5c3f7981b13fd52c616194b0ab9f0b1c19a887d177610daad4c53f302d52c619a83b710fa10daa30c1a50e1652c45818acf0fde27fc6048b910e160694a588acf0fde281c4d989fd17fa2c0c1878b0b0d864ca4130816d0f56394c41e94610f062be4822877113a622fca7dd2490d1952c6c1e985502da202c38587ef13fa2ff441e88410eea0f44c0f80252b35518638587ef13fa2ff40e88841301a60d2873c4710d86610c83a876d28c235e450a8a0f138626244e6892f21cd518623886c3144628844e18989139a24c4873cbc721ce15da0b6c16d1521439e40588ff0a9e06240c5936b1076143ca7d813721cd2d6e23886c30c861914c21907528c21db450a89c313122d6aa30c80b0d86395c78988b3117e1e0c8a989cb144249069b58281107d454e23889c118122d6a6b2c57f0aee01c46b24d799016190c322916b305222cc6bc883e9e8f091cc314d0bb08a18125bbc5610b1d05c60b8960e96d30eb40e282dd062915d63b683911df10c3e6858b7682db15d4319830f2a7a05b42b094ad24825f420b6c575034a2da45508b030e161fbc4ff8c4d1e8e2da42ba830f2a7a18ccc1e81a502da56ac2b391530bfe49062fe84d3005203b407897db001d454ec1e81a50e161fbc4ff8c4d160659a419a95fb103e0e0c8a982e12f15454ea9e800f03760c7409195a882db089cc06961d005205b4ae7800e82db06ec16f97db02da03b4a6d85ff0ace52c25b4c30f044e15d4afd8633307a07cc3d5870b22a62da45858acf0d864ca43f789ff13822ddc130924105d2275a920cacf16161b0c99487ef13fe27045bb8261140a273c49884711552176c9208af90c86191470e90e78fca154447f818903164dac41d878306ca0d7445c810921cd49065678b0b0d864ca413085db0d0e51828a9c561215752b4be885fd09a62c6c8fd4b698e161fbc2ba830f2bf61c2c4ff8a0513fa31344e78bfd16d242ac40f8e6d04c6454a855d53d044e18ccc06961d0052573c081868713fa2ff450289cf13fe18cc38590ab001e5f6c07685ff0a92159c92082d311e24a9e3618a8ca483313460489c114ea29ac9538a6ca15727f45fe8a05139e27fc62685db1532299c551800f1cae601c9c197db1166600c0948c7d117d2da618785750c6660f49209685215615bc2ff85fd01e22da2855c70b2bf60ba4b13863313fe3134385953d2bf6207c1c1800f03760b7cad497db01da17fc2b38315066a42aabedd58d1c61589e4ff8c4d15322a8c83a9627103d5a16c1e85752bf60c3c4ff8c4d2a7a18ccb42881f05c20e0cbc5d78b09a600a4b7fc1232dfe5a32bc5c2e10ade1814027970cadff088418b539583464e52a9ec00d2a795a162ba95fb13fe313440f983d0706003c0dd82df2d1a56a616f81bb2b5159068318e1cac4f1dac4ff8c0915322a7c5518471306e15fc08794b4a483089c319980d2c3a00a492095cf8ade5f6a920c6332c3a)) (q (ReplayFast.packedGroup 6 0x21cc4185205916647a6831957d1119477e0e7819730e105b60b68a9486c7000416c818b06ba0d8c1ea80e8a2a30b8c1bf507b82a241ea832d65d06f540ee148837aa01b132c27c4d8b857e1e3ca0e4cf38bfa362c300499d847e0de246ed37513fd23563c78fac91a3535c1f3843a905b2704492906513351b66004808e8a1733cc4ff4365866a0714114416d95220d940b6983d034a1c2c28586d9105a2a843f789fd17fa2352416c2270ee2535401280272ff21f0cacd477196f217b4b5e46d98e1620b436c8771154634148ef4771844e1c2c65c8a750fde27fc4fe8c0917fa23443ef8b91159234fc4178ab723f60e0c192806103f11b66385882d044e1b642b08d3f105e209c8fd83830f9204843f789fd17fa5fe4c1680290766275c7c487df102643041928a968db31c2c4ce86d90fba204c8a846d9933a1c2c4168227201a23743f789fd17fa1b6454c913f20762ab236cd82d0fde27f45fe883d0eea3cfc3f789fd17fa20f43c18cb50d8627fc40b87ab0ee204a436c8b44a01b1c2c4168d66933b1b0c385882d044e1fbc4ff8a0513fa30244e78bfd19c223443ee899d2eba159c33897db23d240343c7959ca3d3134c5fd979aa01b1d5c26d800f2c7e09345ba9322933b2e44468c227107a21043ba83d111a2568446ec4d309f21f2441348d18eb20dac417482d96f218442f687ef13fe27f45038c0917fa26ccb5e882d10823d6c46e95b08a170d940b6983d034a1c2c28588d115fa2b1c3f789fd17fa3384bd48ad70ace5ffc55088d5a27e4032468c50b0e16235446887ef13fa2ff44ce8aa323bf44fcc0c48d18e16142c46a97fb11a21f74409899d22a33f2c54c499d904e1f04c2d48d18fde27f46708bfd13fe1b0c46a883d0eea23442a485670eae20bcbae899b09a6443cbd48471265229b4178c2f12bbd23463f789fd17fa20f43ba985b265a17fc2fe84d309b260b4b788a830ee315043f789fd17fa210441e87830eea32d450389b30d8627fc4e088170f56454489286d991a226743b88a711e8e11c436c51518072354499482bd04c2584c8a848d5951a1fbc50389b313fa2ff44ff8c0911aa20b446ec60b16f2094c40b87ab107a210465a87831eb6454489f9125156623745565151953e2a5c82290f524b10d961b28a908db327044cd91df0db10d960d2816d307a0d9454550ff81ba58b2806cf5b156915761c2832508190d9631983650a17089c2b086111a8217f4417932d104e47ec26987c116365bc41d9960e86cb1c2c113850b06ca5fecadf43658e161fbc50289cf06ca1f7441a96b51f962b021b2c6c32ff61c2c3f789ff06ca15742a48827105e266c3e08f7d0eb2134c134982d00520ed47a3863f15360b4c5364f47953e0b4c538455d8fde1b0c4fe8bfd140a273c31988170f5617f42ae84d3107e1bc49b596b5305a2a0c1408a6d15aa4ca480681b111bb23444ce8f4686cb5fec113870b16f20d942f88f7d22a21d721b2c3650c7e2b14238934e91ab2de4c3488dc8a1718cc2b3850b0c2235042fe858f23f6134c2e0982d2021142e54686330fde27fc604856711ba142c416c81317222a62285c5670d861fbc50289cf13fa2ff42cd97fb06ca142c2aec6330bfa134c26c8541305a17fc06e932d0fde1b0c46e89ff138224c440b87ab0eea20ec28787832de21574322882d2652354413088b9113a2d1446a89db1e8d20b62ff80dd153229ac169962d105a21cc55647718fde27fc4e086c3265235441308f468abb2a7c53880392c5a0af4b098ab286cb1fbc31986c311ba28144e789fd17fa2fec1b2850b907e1bc49b5813d0502142c5418471265238740c4920486cb2de416186c30bb61dd441d850f0f0642041b2864516f2094c36187ef140a27fc4e0896b13fa205c3d585db117222745a288d513b63d1c54c800f007643fc53582d311e21574233848d0daa12e42988770a1ff2de412986151412229c4fe8bfd03e61eac88781c505c23d6c18a8aad063e0cec8f490a314693d1e36187ef140a27fc4e08a07136625ac60484712652354470e857f0ee21544858801d0a624dbc0d484bf016e01ca1b2c7ef13fe24c454f8ac5119211c499481371c3a068c3f2835f06ca0e0ca1f48ddb0de5ff41d982c31e8d0c3e24994ad04a60c3c5118a21144e338c4e68c4d136645ec2d297450d1a1e0c09692c4861f124c40586c31ca620f442091ed0f060c3c45c8993135a2374822868d21fe057c80f430f938231346b697f282db2a440d28a8b0e16341418795fb02da1c2c3f78a8d152632d44ff8c4d1082601cbf98a7ea1972a7c8658a70a11b432c53f49d794ce44fc534430f8e163414549908d13ae0c3c0b6983d0e16202c41e88410eea0f443f789ff140a32144e7983303a2600cb6b8a8d101620f43ba8841189a60cc7c882850d8632d498a8e5728895b5e2b082c72f162ddc2eb834129ae10d406591faa88b202ca229169117e0f6c09c8ead155d51168e58ab2a62b0f442b096d714da03ec17293151d5a43dc2698095288a00a2c01c80b107a1dd442083d130663e44c28800f09b64cb490f959caf17134ca3f84f90eb60dbc3e48902adaf15845fd800e93af0c3cc1e82dd30aa275ca5684d325d64c54a58cf79001d4236187816d307a1c2cad489d71a0a074484695a90e165e2c58594b10fde1f74b6b508d8c0e) (ReplayFast.packedGroup 6 0x1e2c972986f0eb2563412780392cc70fccb04c00f1af715bcc254c29973200e250fc859259d02060b697a50ce619d432f808110b235ec6be8b790c2a09b42a08c290fa902060b697a50cbe020433a8673143e1e2cb31973b0eb25bd4b0484492d8a094250fc16d2f4a02043a181d10e16219c3e0865f0cde19d433987590eae5bd426d85f50bda613c3f789ff13fa00e46268ce104825e1cc3d8a1eb09f3b9450f57dd827e583abe2c1cb295a3b92bd2c16d248e02040e8973902d95e5e0a183f4ae731e2cb21568f901e5f72b25cd4123f60524b075643abea574e3ac92930dc94c765c5879907e2614cbd282e5198d481698e8a1483171b0c407881f142a270cb958a0f125e26242388bc720ea15dc2bf876d0fca153c1af835d020e062c90255138712203c498912e810302045484cc78bde331aa1ecafd158e5ea456b53bd95462a6cae88d4ca4872b24b5a8ac09edf00d401b879707ea214a6acc66f198705340a495e50c09320e0bc86bc97b727fc6268bdb18d359c49214bdb93fa33844ff8c4d1546299c54b8a9b30fa2d2a3e4d6430f950206040984f02da1e2c0408867287a31a411396630f921f2c32f816d10ce1e2c3a7973b058e1f523e5c5610bfe583c2cb47c982da219cb31878b0c0e184cb9d86a2810305b404087c90cea197c33996630f161d3c2a087d5057a00e23e4c16d310202066348227198605b43c588590f923dbc1e3874f17b619cc33a88492fb65ce492797f90072003c3e58029010247ea3e5c7cb2a260904bcb4bdb9ede1f246348561044e05b43c58bdb265a17fcbfc95d297b705b442c8bdb15252fee0748c83055d2f6e385816d1986089c63488651ede1d3c0f9878b295a42046ac968f006a094c3f789ff189a28244538a05139e25ac4e0856128a65164b34970b101e1b0c6b693bd14ce2a5c5fd9287064a003c25286d3248e0f44aa580a5229e2f6c54d53bd901e4ef26accc69295a1c2c7b78cc302da1fbc4ff892510b20f1ca8981a316525d6455e8aa91ab229eaa89c2412a25574eb78960f23f53dbe634856102da574ca56950d2f4a493c5a886751edd31a60b6878b0e9e592c43382c70faa598c634973bb10219cc2a05663804a598a634c78b10ce197c634943b10a55ab6b5697c4ac9705b43c5964b0e9e61b4c4086730cea00e415e87d51fc21504120973ab1031e2c426586d82da1e2cb25865f1099592ec368cc302da1c2c42c87ef13fe27f46268ce12c96491c319866f30f2620458597a9159d6206a2c987fae1661f63ee8d4ca49f136c927564b8e16330c0b688650fde27fc4928c4d181261b442c83c70f92089c3c5884930fa5fe4996964b2fb6420401a96f102860534bc384a5024e2ca4b698bf300c261e46c28acf14d62a64b3882fcac9705b4424986d10b22194c3e95f52c9561f63c589371cce51c43ac586d82da1e2cc36987d2f26214ac3ec3f107e65a3ac36d86d0f161d641268b8b248d61b61f988492fb661bcc33c00f2f4315bcbd0584fa72605b2be2cb791af54ef653393bd152d399e3ac8757033e399abc9c6750ce61e2cbaad84f0eb15cee0129786ad5b1e2c3ac82691af9592e996964b248d574eb56816c9987330c38582270e9e1fbcae996ff80465ceaae9c16d2ba6598e0139786aba700a416198550f1661b4ae98383152627fc6269754aba707148408271048207c4ae9831b05c260eaae9c0890106005c0078229060e3de274cc68d30ed330ec33816d0f165bfc74c8867287a5f6c3a782c70faa330c012854116fa2d42a1ec3ef0cea214a4f7c56d13dd370ea8a8dc3109d3a66b7f986702da61b4385943d2f8a008ca9e958d0e9e12943f789ff13fa28246268ce1114e5e4c2ec95d330f6002416f81bb2fb619d474c9247063e0f44b318acf158a2ab454c8a0d1469598e3f789ff189a61e46048d8500c20c6c1c19662b0f7003c03f987aaf27008ca9e986d010a61ec16f9792b0f742cc0078b7d05c217fc02f86330cde0254c3c907f0b4a124c564587995be2abc6318a9aacc71fbc4ff8c4d1812598c5c8987caf8b5bfc0b6874f19875e1c3c59081038a56343ac87572e4a09a426d800f0ade330c01c86750bfd50f6b7f816d0f160b74c3c8025004603ccc0f943d24360fcc3ab824f2f8a33c2c3cc16d2f0e61543a756ff82da5bfcc36c85928d95bfec33893702da1d3cc3c953d30da0494c3d82df2dfd61f6b348b02b0f7049400782e12dfd61e616e986d024a5bfac3bcab318c62a7ac3ac07b001d61b649b9786b0cf05b43c5865f10ca21329b5c9cf1c4a1dec9b582770f7161967f2907ea23b1dec3d7911d16892d5e0348b56b0c71d8c6b258618fca40aac2dc6c3178a2d5c36a41a58a9640220b6c1a502da1d22c2bc887104d6116c1b800eb07b299c1958a30b06f091c9915835851e066c0f85009902640247fbc8131fed60ce050800eb0531854413581b84de09b411458198d86360a15ac945056a1d64c0bc75d300714743d44f45838a3d12a36d46d104d5ffe00797fb81f6614462f965cab0f1d843f78e3b2b0e27fc3ee8c09189a15e417c8822af173b84007575d89562bd2b6bc24f03415a863b38e6cac7f046c08e8316aafb28c451996a1148151165188a3318c629129bacacb09562b3a03acadb09562b7a020c04100e93f863ea8fe10eb54c562a88072a4b3))) (q (q (ReplayFast.packedGroup 6 0x59a450a8a19131225a467189b30af212f42d1869300c2004404a80b302aa034451e4ed7901e0cf482f941122e63b5aa1aca151386353aa08cadb15821d8483a5213ac16353a8b9c471286a61b276bcac515962ab429b876109264ccc50a8a17138625a44e68e2518f212f46538d730346004476b511394fe2a2c407830f1da205ac38586c3152a417c5418a8f0ec22a041c49333312e285450c8a1b138626cc453972b150a1b0c4e186d508d6152c47e82db05b2292c54489bb111e0aac87a81612226104282fc86310a2627c4264ed1861e5c4a5dcd76b15490f2e1e58aff158e2bc4ad58daf15ad0f2e419807526ea12acade8da8861f2a340b58ced152a2a4c0b58ced07965eec3c2830f0e8e1d0453f801921722e3c5428a4b145e2a04544863f22e52e3e044833f0b9a484a187c16b0e822a2c0b583cb061e1e162df98a4861f29fc0b5887907965eec67687470e8242e419c8fff150a280c2b0870b151218fc187932d1a821f242fe800f1da2052426982df177210e21e5c16b315a05ac5c798a70e8233b4afd87470e161b0c3c283cb20be2a64ae8962524d711c44e2505f8e8e417cb3886c319da49ac2a596d311fa2854b70526b94a62abc536832105a636da82fca5114d62ab4c2489f4879729fc0b58747171e629c67695fb0f0a1c2c5428eb30d8621dc67695fb15065f2cc5187750796292c632c4931d661b0c517926b12ce25944b78a81138230245fe8bcb19c2229c7b9983f1ada4794a0898b087970cfc2e798b7079618340bb86ba8f0b1b0c0b598a72b521d1c00c870b0bb6319454d8a4d1532574424990d52dde299c3c28967132649ac2d18a31012a417c0bd85cf01b15bbe19c8bbb196131960b598a72b521c2cc5c96d32dde2a1436187470e162a0c238854b317623c4c5e898518ca2922b77c8770e8e00641a2817b0b9e036435f9307029a5bbac5ec47124d64f044b358bb945a28ac16981af11e226fc5e340918c1a0242c5cc33917762a14c5bd7cb0d862a0c658c47119620b4447889bf130a2f1c9ca857a996311c418b831500c2068c65858af832a003ac21cab52b56503abe6d7cd07120f5c673818b1581339e2498ce6af9b2ab4a178aae971f05acc5798431af233b4afd8b8e9af32a6c54c942f153d2e3e5448d792f9a1d1c544870b316e1d1c3618a8922d615d438589c1171e35b4c5c82369af31b0c544870b139627444e789c1189a26cc5128d6d1af15f3650a8ce32f9a2a12c5bca21316d5f3631f97ccb16f45ac2ba8e6d0ed662da11bc23714a562e6c5b8a2319c662c432297cd150962de8f68a4b31631b0cc0898b1316b12445b14b8f98122e3c541584382d61d0467687470e16610cc5287ff0b8e62cc85c8a9714ce589451896e11f822852c59c567316562962b398a50b69610e0b5874119da57ec3a3870b07fe62d485c8a4d15322a7c533962530836104361984308e22d6c8a98bc7138a394c4d689cb1442270c3f2868d3022210475590ad025e42fac5ac567067262ce7bb98b326c217f449b9472b167159c7bb93ef0b7658ec4f7948d0bfe5bdc26989370c6204947ba58b18de21e045b14d79a2d615d46bc909cb15f05acc56c741151562ae0b180c0b153285477c57dd8016029abddc5610c0e30b42e497bb2fba164ac53c5c30ace3224c52c5b326c25232c51cdb919b162862388cdab13f1e84a1d4cf999f23612c4ec53f177552362fe948d0c09626e0e38270a0071b2c80156f396f217c4b795899a65a5c842ff4b578af201c45ab416b82d62a42c4bc2a30ef63b2ac4ac1c10dc9614e0e586e498d731ac41757e7905e1b9413783c4ac8f18443e555c9806a002c26a80fd0c091d2e41785ff04de045c014416b82d60204b23874b02da59f40e886e503465eac38595c914fe2a044ff89252fcd591e0b5816d30a60744c43967d0dca2de4a9e81c9037a20bc1e281172c8d624e4ff8c0931232a0c5328d53145d623eacc982cb11b29cc3618a74b11717c43ab543f85a6356c1c2855d03460d7414e943eafcf356c5325629806a58a2b2bc869257d05ae040816b0ea154763d08f3ea8cb5874a3285fc82d705acc2981d1310e5874996951d0ade003c0de86e4ac670744b19551d82da05acc2981d1310e5874a8e85fd28ca53acb19d64310a954760e880370f42574aa48c52129214f1e99690ab926e54f210fc26716b905aec29988b152607440b687a10f4602043a890ab310e58cc38587ef140a273c4ff8c4d0eea4f1c01c86e503925c2c0b683ef03a202043a898870e1654741c193470dca06f410f9473086a134c0b553c7a78e04a401c563382da159c01c8d592a7a1294b2b9632a1571584c4390aaa78f1f6c4078a8915462a943f78537140a38944e787bd0f6e1bc437982772fce4f1ac45c16d1e7e6234040985302da0744c45588da8762152c45c8892c86214ab82d4ad2e0a1b92c44c9f12ff25bc2c43c1c70dc9621642882990ace35645d9949100714a06940865687971d6413483cab1074c1cc3ec143029a0362b35d66b30f759a4c36c81b103e4fdc3b083891571614e0408748b09f1d845475667866a599ac25cb0715fa2a8c3b0880f10355e965479679acf22a2abc9c10f12755e1e5838f4f15455cee1608434ad8b3d3c53f555987de00e250fc80f2ab10206548816d0102287cbc9808102da) (ReplayFast.packedGroup 6 0x2bf452d8a752b7e31dc55b5173956a2a845398b05158e2bc451e83d717d5401e8b9900715462b2453a8af3147e2adcad88beaa2e729f45688abf15f6291c8a9c4710a6e01bc0b18c94a00f2a0c00b87770f5611c4414981b03ae32944e589cf181228942bf970700de55f26c4c98912d2338c4d9857b200e12fa66dc6c30eee36248b99183238a336c3b2876308e214dc9e58a9b1c2a454c51051c59daa29b266dccdb22e5460ea088ad499b71b0c23889e519b62b528b9cac1158a4c3492150b5a1722a8a82fca73040a2c1280dcadb2b7a56dc8f34f458d8642e4a108a99149a58945188471215a1f944e24d79861e05ac3a6886b23063564c17962b217235e26acc30f02d61c2c6ac8f451dae2a32803d0b50d22018400891c49fdb21b48c14ed79dae51b4a34886d1aee2a8458295ab158e2b5c4098fec9aef2a543bb9007153635dc54f50078eee3ad451189cd248625a4238975e9e8b05ac19e830f2426629430a861716f2171c8878f449daf303c5474ed58c7e44f26d8d7f9305936263bb8aaf156635de98696b49ab305ac187874d181f21aca3648cd959250ac58543cb8e8a0812187ca8d15260c3c0b583cb119a35640e88c0f0ac21d143f58a651aee36c43fc88511b1229fa6d8c5610b1e1654a5680510dca07041734d8987a237bcba08a1a9aef158443188512c960fb41f786131b61303e549830f079623346ac8c0f02d6074453f874504ae218442687a114ca0a64bb583f502861b94a4e81a30b9e292c4968d5d864e28ba607ca93061e05ac1e588cd1ab25b4c3a28a8f14ca29fc1c78ba902d6417c5448a831bde285450c8a1b1312249c4d988a70a6e1a4c0aa8a4b1cfe28bc00c8c0f0ff61fe406d80611b0a2a12607c85107a2406a466c8cd02d6629c6ac816b07961d14b3d48cd82d60f2c3a281d11ab22334768967a919b05ac1e587451ab20c3cb188d5902d60f2c3a28019061e23346078d77152a585c6ae4c0fada6362453f967f181e5aa26c4d76314cd35de43d85cf02f60d14a4e8035260d35765338a7d217a5a045344c0f871e0814b488c0f148d2336b1590b90be25aa454f863f2e990f2e0b583cb0f0a2a4c5458d8902d60f2c6bb830f0e9a35645428a7f101e5b4c3b086c3119a1c2c6ae8c69142a285c4e688fd26d615542ab96b5142a270c63c870b141e24bc3ba884d10aa1fec1e88ed52d1e06a40d890069abb2334385886327320d0c428884d002e0fbc3ba87c9252252b47a782c1142a10fc4e68d5d30353b5650a89c318f2068c50b8e25139a25a43b086c314e214dc6b98493097a0a7437a80111da936261878a8e9aef05ac1e5830f1aee2c445818b1915be124c4d0930d15f207447684d77861e302e8898a8a919b15843038ed12e021f221e5c3cb17520f2c0b5830f0e1623345818acf15be3b5c4308d892821233654583cb02d63564187870b1aee23343b0917315362a642388c0b27ba336a8b9d1731505233656d88cd15954f763ba93dc9aef0f2c82f816a9a9f35dc6a74a11901e29ac921838f1422272aa1ac1af064224b28b9c761286a31a2466caa5101e45ca1e5c3cb1ab20c3c0b5870b24266124b69870b151e3dec54586c309561d845688e4f08e22332909c5670bfe17f49b0963a8be358dc58943cb9ab20c3c0b5870b2f5a0f2cc53921306865eb41e5870b061e35640b598a7242617c4c3658b7852a07c2909d21331465c44c58cb110eee2c62b88d7111771628e57f87771609484ec518bb92dc2283c5fe8a8b1d6a484c58958ad8c0a1d5c02d80fd2e3700d4b8d586d82d60c3cb0e82c110f61fac40285cf0d56005c21f843d303657d4c3681f08be358742b7856d0be25a72c51cb03159e504456f55e58d862a2a1e5c16b061e24dc1e598a50ffe5792c50caa9159e2c6457c8a45157a29ecb638beaabcb62942e380172a7a159c3f5986d001e51cc02b95e4b0db067c0cc8e67033a1d7428e8229051a1ea2c24cb1116062b3c58c8adf0eee50421e5c3cb16063b5c56743cb9ef60f2c5898ad1160a50ac57057ad861e356454a96372c172a4c2558a8a9ab305ac6ac856103a26124bd6960b03a23564c2994acb0936124b0557ad8b1e592c3fc8850ac17582c6ac822702d61e1419e85612dfe61b4ab6901505c2020cbd694acb0db27bcae484a8ac670ce472f4dc99b92003a768c5610c0e17242c74d59b0da05ac6ac81d12c66629c430884d0f423b42b19d633313f159c9e39578ac6761b46ac96330f420744768c4a913de3b44372512da25a1bc2c4bc51109da150a9e9c2df27a561b66ac9849861e5d0e0e886e5253e3b460e183be9ab32a4c7688ba92e862a2a5d4c56702d662943fc8851109a35649f48ba8af975bdc4fd5743861e1c2c54784ab2e8611c456857bb84d609b418d4ed19da22a4aa08c4712d6a4f044e54ed195163b440b5830f0e165044430884d0eea1e8c3d0976b151e1d846f28b9331422a6a5c9c7611a9e11c45c98cdb142e4ccc5574de58ec22a6455692431bca4ccabb5d65700715c4654792138ec212ac5689213157d5bbe012802709a61824a328cf2ac170c3c3a65411861e444a5dccbb91555444eb888a949daf2be456f854b162239d624985371ce93b465498ed1061e05ac38591131dae2a64550847118153b5e19e8a951dae2bfc5638af115ae124c2a5853720be)) (q (ReplayFast.packedGroup 6 0x2a14929816b03165d7c541916321d22a7a8b1ca8d02d6062caeb975f1506494cbb19163015e0ffc3bb9741144628845138ce3189a26ccbb58a889ad3155c6b4576ba2ce18fc8b59864a2c72a34bb187772e82288c51389b3145e2a2431f9162aec743a457a525382d6575cb88833924a62a52bafc16b2bae2f7cb88575d89ee1b7aba1d743161943a62a5933921d239baba1d0b903e62bec7278ad114fa2c4c6f78a15131225a447e8d55170a1b24365888d1156005429b87172fed5d067378a88ae23062c0b5968fad1e5c02b83c5cf2d513b1635e8ec50c015c0636f86e12c7244e2b54c347101126361c282d300de0c8c4c655d7abae2a4ab48c6df0dc258e40e581c328e55a3e36f86e12c72071c0de9472abc358e436f55d794fe2a0c0c5816b150a2a046318a15131252569848d8ea80f070c3705405ac724dd6b9f95d6a04b1c5c249880f2e1655bc50b5013868e200a759d3391f1137968498a0e98cb2b145608aad15a229ac51a83d7224e40946514bb9ac5221525c9c1270286060a508c1990dc1062e549818b02d62844625818b142236dc6328567282a170c2da8bb917262bf455a8b0531465a026dbc5670b8616d46db941497732a8c5dc8db790c24f7a5c9ca8d031631947598a110316170c6f24a119516062c5c9887b18ca28445518a9927ee2ee49ba8a9a942328445464d4f90f6173c8094a1183162e4c6328711101e21ec0b58a8f09561d8454a884d0eea310ca028a11071e353a5c9ca8b1b6e31940c58b9315464fdc5dc8a9b10c24dd64268775280d2e4e5468c6503162e4c4309710972736dc6328a8f09561c3454a884d0eea2e4a889c86110013ace43091129bcb05ac4004db798ca062c5648ac715964dd43868ad110c221343ba8de498cb062c0b58877292a0c7c5418c6506720d0c1a28c4b15165b4c7598db72ba2299c52695c1146136de36195e114da36dc52955e1901e564a759cad914ea296caec8a3e98cb062c43b816b18ca170c4004c6594fe2a34545818b292a578454286c3101e2a0c43b816b0a96319419f96d31d6531962a5880f10ee05ac7388c64abc3062ca4a8a8302d62a1443b880f0b9e152c6768c65952a564cb69833d14961c4463255d98a9657061938c129bc70b1c1188233032a074c6f1843eab271b0c2a58eb39336272c7595495831605ac43b8802a5f328544938f6c83172a4c5458a8d14fe1b0c541818b101e4be4547418b99da062a661c567198600e29b4caf915e22bccbae8afa8317062c54650e7a5f21f8473241a596322b7cae081a483172a4c0c58c0a9fe34dd45634c119822542a0c5c18b15112f762a5913f17533fdc510418b9752062c5ee8b0b161a56c4a2c8f7b141e2ff4651921315b12f760c592132bb22ea65d48bdd06860d146bccd7921693ace36184710e225ad47f8959297bb05ac5ee4a0d809e0454047418b951a2a24af098a52bc224dc0c588790b8e3acc55090e7141a299a873d53d1f0f159cabc4eb3abc2171c0c588790bb63e1c8b98a0d1d6642e453e8a7b14d207cc38890e7281d3e1e54a8a8b1526062c43c8937292a57843fe95fb2d1e159cb4881f30d860ba42ed871121ce3e1c7bb953d1446003c4e182e126d22f1ab48c18b0ffa62cab47d5e10b8e062c3fe88790f562b3c5638ad1155a28d41c48c63281e0f5cb4098b302c61c4450a8a1b0a1e19143c181f31386229c45f8411123a0abc12e8259178958ee894859eabc3062c43c95d9abb229faaebd2930eb95046169920ca7c729b453d95d714d13566c2187112f9928365068a9915562aa454b8a312bf65c2c5adccab24b528367598a0d16322af4b6393e2941b0b4c7bd970b142a2624506920d0e22291c5ad940e941b4244519418b82d63564401831f282220042e3818b15462c2c5868af3156e56c451f9459248a28320c5c18b14fd3ace5678ad1146a2ab453596e1248a449a0c5ca83152a2a4c5458eb30e222a041c4818aa82329fc54494112bb32a54aec8a93308650bc54255d9959e2b445608aad2baf18fca07541195462c2c58695bf281e2ada921ca95150a50bc5454d5982d6356416383432486049408f843ea48718c47a2c4f50fb136de1c78db69af342e455087111e893566b3d8ba982d62f7a187c71f14b105ae0b5830f175215847f986110ff2089c2c74ba9861e05ac6ac954f02d62ea46ac830f10ae20a40e88d7897d72a6c5608ad5155e2fac51b4ba9861e35645d491838c164a225d4c30f02d6356473987750e16490c3a38ba9151a50448c18a8aaafb2a6cae88e74a3072a0c8c195d71cea2a12aaed55d155d504656d8acb28222bfaaaec54b1ce9501653a8a6b14e650145365243a4861d32aa7c857104d4f76af08c912ab94f2e1558a8b035e541a9b5d5d91595490e18796ad1ab1401e42b946c9ab305ac1878fed061e05ac6ac81d11aee62943fc8829104e35e65bc826f0dc935dea3487410e8a1c2c6bb85f1216a58ac3bb90b91536293454f8a97092618fc29b82ab22f2278c3de4d778e825d0a6acc16b061e3fb46ac830f02d635dc6bc8747242662945bc87ff0ff2171ca348a8f200e45ca8e2cac914ea2bccaa78ab69af33564b3d4d779ab20c3c0b5870b1af21d1c54696d320362a2ca348d76a0372a945898b0715962bfc40986c3203535e66ac830f0e9a35e47ad8aa3161a) (q (ReplayFast.packedGroup 6 0x1d14a024cdb960a336c57f4d59931a1b0c3f087db05d235648b19417305d356617490b90e8e5a3c5818b051ab22bc24c6c6730cea4f9433a8673131a215c01c8d218f4657d4427498d950618cc53f8a8515262a243f087db05d25c2c8a58a151312338c800859e834b2a34bd6863305d226346909673034a2a6c5708adb10261ddc41e8a21189a5b54a348ade834b069453f47bbae9a2a920d2ca832ce63484a3487bb31620692b39c6750ce64f964318039211f0fb49f24d2194fe3d6c5418a850f762a4a5eec6730cea00e45d4c3ed1353217c3cc884e931b29fcbd697b5150626a431982e9131a2f745d48adb15c22fac6904ba98a962ea457d8b13227a2c145f5cd7728092ea65d4908e931b5eb4bda8a83135218cc33a898d150a2fac2a58a9310ae3b3c0c584931c7e1dd4b39884e97d72a3c544913d15152636bd689a90cea19cc54197c510ae0ba44c68beb00720f449f2498d931a2a02be6c323145d26364c68a2eaf8b2af456f898d14893b3e1a38eceaf6b29fcbd68a83135218cc17497b521721d1c8428bdd957a2b7c5ee8b18af6b5eb4339867510be00e43cc884f2f670a2c1488fe0a2c721ac3a09162a82f1d1c842501390d61d1c80949a9935229fa8c3cb8530b526a65418a850f77152c8c346ed8016003417346578e8e1f42280c6cb0d92203c2a597b30ed20aa48b38a15142e283c6718e25125e1bb42d1859f0a02195c3bb94168a03143c28087ba8caf04ec32b89a5135223ac44e813307a658b2376c6eb0dda4d22bd9c80f070a0b4c2a58ce9142a283c4c48ce3125e2e1444988ed122e09f409980e9026e16821eac3d52c595eb602d8a90aee73f6cbb18b612ed701c42bc57638eca06c45e252d38a9a4b4a4ddc713137557e641995f8a9ef0d4ca7b4bf786422fdaa61c00929854c4e408931288d321b423447c58ad21f125f2c73317c9524e1dc9492ad6b1c44b5a556b867655aab01c54d2c05012e16b804a889f3fcc227575f8f3649dc650884d0cf25812ac2c8711807561460156538f36218442686692ca6213a942c71325095036408940cae83202cbfa4de390fa378ab88c5612f8950ce07d9432a073152c81c4bf78e522fdaa61d4c3020152aea558a84a61f194498750d5892e43523e2c49f0f895bee28e9772ac1b0f9cbd9552b828e5832a0ec1232a551a96352941ca927008ca4953838e1e4e0a92ec71f24b9019e174806683bb1b2c0ee4d8b8d4a362ab4ac3e72f6959663899810acaf5fac7db5649804e5a52b1dc1512c9130f64088c3caad7157cab55603901a179aafdc00d2909523e337948ea7630b4c9d8404b8aa2012a7d8c3531f61576e3d19858ab8b19acb2b436585820d920c9c6cb032556c6b2c932c971305445c4556585be5712aaec59b2ac951fe2b0947ea89f1704a275137865244da6dbc65b1b6d2dde3088b76aa9f147cb01552185be54829eec8332bf54dae09f96faa5ab04fc96a529988ae4a62922cb6111662d140ee888ca30f0b4c40791871bdd1a263de8689082547161ea815b242d45ce297868aa2a7056c344963aa0371904804c15b0d1907763bd81dd0de536263bd923d0de5330e3bc8b4498cb0f643c1884291ff33a46278d0c80b7016c66192451fda23fc63285671eee36241df48ff82d6016c9228fed18ca330ca3498a5280a171c8b9955d26d623fc54c8a9f152e28c48a98a669deb01bc76bc47119293ad64d98e429b13159c99684db1da6185cc5648ffa48a016ca34816b1fda330c63298a50b8e55749b5940522e6484c45190b916f207cc12991c52da6204c3bb86c30e1a3ad451189c31312273447e8ca5150611c45e386d503121d8c6b288fe98cb330c02d9469248a05acaae940518ca3bd476b8aa315922bcc56c95b12b7e2bf440990090a6e152cafc872308e20cfc5118d89144d3b5e922805b28d2330caae816b280a3194a348ef50e2e3b5a804d24500b651a4aae93dd1deb2a9458388132a9d319663280af2036348466d8aa315922bcc53a95b12b7e2bf4409854b00ce57e429b84710e46288c4c4896919c643142bd84bf09163bd266dcd210eee336c56395ab14e6152c7078aa10fb6402266dc71119b5406e80d8a76a80b1b7ca0286e0a7bb2a34542877727b931968b996d314fe204c4518c652bf22fac5118a290a9623f445386c32bb54dae9b58aa4aafb5eac370555d99862a52aa7caf5154a575456d8ab907ae339a9eeceb5144e26cc544863f27971a3451781631501348656c8d2119b62b5a80dcaa505a6406a9b5cab907ae4daa922c05b02d6421643588270c1618545bc882904da39d63ec8f3b0a81330e02d885728da016c0b58857248a330c401831f10a20f44a34954f0c2a182c4148383220e42141a38a8f14ca2a0c73a8aa3154255f454f4e75ada64f74aae8e752796294aaaecab52aba2aca73ac54b2796296473a8a56a10b29fcb69908515012fae5f58a6ca48b5ab402d5163b052441a842ca8314ca2a248428a2e80b7458cc53805aa187318c92290c29987213442893e90f46330aaebc71f14c150462b385b50fd61b8402b8199001d4f1ea088ad083171c7c38b8a5c80b7016cc4f916280b7458c0c5816b0ace4f1c3f586e103320b9c2b3805b00ae317c25285baa8232afc53e8b1915565044523516382d6575cb88916324a721ec62151639526) (ReplayFast.packedGroup 6 0x5d0e54180751312363c23196a9151d5c3ea0b8a40adab3b3c42f8a8ead9b118cb54c7410dbd52968b18a8ea85f0fcc42850c5a49650bc01c4ebf8ece14d43db8ebf250d01d6532807515153b560af868c9adf26bc4f387bd080e191432194a52541101e51189e7135e101c3484075950a01d454644079086101c3de40759512431454180751daa35ba9abd4a516c135be361854b0e1a44f4b47863d0c82259c4b289c118122f2cbb98d6f26ae5ad2b47c4931c4143168628a8e80eb01d43f685012bb7215c9674075a18a1fb4280807514ea29cc53d8a77095656e453e4075a18a576c03a9673961649f458c56638072582e1f9942eabb71fb428095b996ae53365d2942f293f00e46f8cdf105ca03ec90d5495806619d41e49662a85f00cc33a80f91af6537400783c989b60f226f8c7a3049a576c6ecc4db0ebd2d5e339924b09b21e84466cbb116fa18141ba875a8d1f53740074075a6d22d5c405868f00ea2bf455a95ab314637648e54075901601d456c88cd160d01d6a17807496af2c345688e4f157e2c1458983990ec21c344118a15138626246f88b5718f143163f68501218a51b643592cea7d70b9479390f727d6017a862ca6515262a14541946d152a202c8628ab52b5633a450a8ce32879431640590c5156e33a450a898908e2363a862d0c51511454e41e87751f214316540863f0a96202c6748a15141e28644c48ce3218a2ff44d98b8518ca1a2c8a9868ca8db1fb42809417af4e217cbe1949f19d94f9601980f90bfe18142788f4b0c620dfc0919433249b136ca664e7f80b6197c9268a8d28d239fa9f1c07515ad3fc67f88ad0a49b016c32e833910f619846c5c039057e1e3c6c5843f177656a43e851f7977610fa690cd2114fd479e3a290f2a2972a047f4cc631525378e3a096909a432a345328d21150a016c32f8de31eff203c4098b189eb75c3c55a4e7f951e582c54a4de39506016c32f8633114647dc54a4d2190da51b2605cc0929292fae0e4940713192f76bd5957d03a21b924c6c233045e0a240f847bb8bda5cdc5bc450195222a344c69469152626342808beb00b63dfc33f8c0b249a5decae98b3d0eb2134c9498fc88a0314044c687bb17ba1b0c9d98a8a97bb016c3198a7514ce29b45358a7117ba36bc53b47bb951a016c3198d211bc639fc3dd8a9a9cff51a45498a85101e2fac02d8de30c662a0c2a58e7f1c1e2a3a73fd5b91625378e9d98a8317d635de9218a889a43016c3198a6714da29ac2a58bdd14ee2fac53e881322952faeb39805a97bb2f7485c87471dfd26365468a7f1bc61b0c2808d2117d626346bb8a8a931b016c3f087db0c662a0c4c688a31eb62acc6738abe97d739fc5f5988c9a43016c31986730cea3484803805b0c662a145418a811eb72a4c3ed8389103e285467197a89a4329b45358a7114d200e41398f5b14f6215c6904f5b8d961f843ed8389103e285450c898919c626cc6c2907f0b3e406c01e91289bc72a3453f8de3150935de6bb957c9bc7140402d8a831bc6479c7f48f5b1efe19fcb53988e9fd3152c3198a7d2da6204c7f489d6a4fb5c4c54951e79eb6215c874d46d14c93d6e02d8de30c663d6a845c54b101e318c50a8a191312338c47e89b31b1e36145e782db05b243d4346888d02c6233c0394f5b9eb62b5456d98791fdb37346dd4f5b95123cf66d78a8e9dfb058c8454de380b618cc6f18efd181e29f4536881313ae152c8744efd8c662a4c540940f152939fe53e93e314e1378e02d86750ce6217c3c5884f2f660fd24b8c87d057e1e3c3e8450195220696bd681a51eb629fc32f865d0cc218cc2808a8d28d21f8c3618a83152a378c4b893e5040925c636187e10fb625c456b4de385d23bf479e801705d22c0c56b8a3d071e5ea44c989251cfe378c52c45019fda14024b8ce0f15fd140632f86330a022c3455b940f161514062ed86330d0e197c4b887db0cba0ba436191e70a02081493e93e58e8a1b7cb1c977a8a0325c43ed8ae116262afc58c97a90a0260244c951e7a3ce3cf493ed6cd15ae47de4208be12f51479e79e8b049eb75eb40d2865f0c663d6c5648ad915462c342a58ff71442479c8fb9469161547de5648ad90a962a8c1c78b0d10260b4c4788a0f2e89479e89f8ab6a1ab1d1cb544f5baf5a069432f865d0cc218cc7ad8a9b2ba22aac01c90d528d22a6454d82e927ba124cb6991e6a1ab2aac54c85db1fda2a5c13993dd09265ea48f390d51326338c16a82d71812288c8c5884107b622745a28979111e131c2328452a2971ddc41e90e994465b4c47e4f5b834a3fb4bd68a930c66203c54182d31eb62a1277ecd4f02f60d142e78efc9eb7152ca634efd8e8e00649834de38e8e336e1a18de324f926365708aaf281e2b7a32bc2bd0cad25c65568ad1281e2b3a0d2d7ad034a2a343ed863305d21b0c4c68cdb28d23bf454d8a99153e2aac5508971107a1ddc5528f3d8e825a3a77ec6c3131a336c79e87db0c663bf45708adb15be1ddc6ec91f69dfb1f6c3f0898d19b61b0c79e82e921722a0c3f186331dfa1d1487497431eb6383c57a50e98fc21f6c58c8e0f16213d6e17490e92e853cf67ad863305d23bf43a08eff21713bf6581943d071e3bf4ba24eff90f20d0c1638f3d0d06054477f4cdb99b629fa6acc6e125261d6266dc98d05d2356485c86c319b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d42b397fb279261bc0074377aeda3a6403a856706ee19b433893c92aed0dde1bb976d00ea159c9e4908486ef01d4bb6856727920ddc68587eb05ca3c74338866d1d325f5c03a976d0ace4f241bb8d0b0fd60b9478e86710cda3a64a6b8039049a003c1be84db0bde377a78ec0750ace3c74909576da8d23a62abbc03907ce0934c2893c796ba003a8f7c3e7049a0df2842c0750ace4fbc74c929f2ffd3c7631880f323dd3a66842805b0c663c7403a93c7181e5db46f18019152a5f142e3833f27ba3e2451389b314423134511898915262a0cb348e9908e20554abb857eaf8b4f747c48a27136628846268a8115262a24bdad44502c63a62bb6cf1d278e303c03a908500b619c433686330e8e2a549ee8a891f12289c4d9976ca78f01d4842805b0c663c74bda93c72cf65da63a395b8a78f4f1cc5093dd1f125da451057b580ea421402d86710cda3c74435882716f217b446a8038a07740ec1bf57a9a792003a90fc4db2b3a1e3c90f572d8fb21f3c14682c8a10b01d4b968a95210a3c74bd48a8300ea0ddca368a892f6e2a047b997b4af6f2b3c52297b714f62c0c53097bd8fca5702bd4cf1d28da01d4bd4866d0ce261aabdac80b2f6a2adc5278ab514d21c440d79840af6b202c5458a4b14ca5c3c68b8471035e0e649668a14af5301d42e38567242616cc2da893726c2028ca5f86052ef303ccacd5085952a01d4b969084aedb1a2c293951900715cb616e8ed2ae270af411850859e3a2a0c03a87472b7242145498a81145e29945adcb5b23953d2e2b385b30b6a4d847a543778ace5aa4b1c968306ee5674302570f95265a566748a649e3b2a545448f1d00b618cc92f8a27136636ec5475673867e33baadcc34719dd4b8ec258b0aa4bf450c53f4beb8e8a0cf45f5418b83162c1c3988a5a8dcf071c373524394ca2a04544925f145d3d2e80786049e3b01d42b38e2d2486205c03a8f4b1e3a003c2b393c89e970b947a5525b8ace16cc9b085fc9e3b3c74921881724b53d2ec2880fb18be56e407d8c5f0ace2e5c9f28f4b25c5581640b880b1bb65f52aebc28d046156e63389604a48701d454985670ee31fac17182e5001e493c3b88df29e3b3c7403a85670fd60b941718d0b001e136c6ef863101e6317cbbd5163a2c65af203ac075150932b6656881e813f4e5c1bc407580ea1fb42809417151a2a0c544809f2485401eba68a2298b321e43a38c5880eb01d43f6850128d256e404f807528d2401c8a3ca952e262a32803d673013f01d43f6850128d2575c7a98339228e21e4b4a81cb03865634b549007001e027c01c55d780ea451c3a0958d2e0221e43a082c720821f628a3c07528d21fb428095b915062a3454a95d71511342e8a38d0aabaf5c3c03a87ed0a025cb41e8984d00ea5c3cb9683d10fda140468594d7303a0b94aeb800eae5b152c6734d0b96fa342ab87d70f10162a52b87c07528d22a4aaebc4db2f8e37caae1d495007153060e495c280eb01d4542500788f25304c0f40758fda140403a90072bae51ae16e824f2d061d643c6803901f20dfc8a392e681575adc41e409f81f615bc16e8035013e02ac18993231e4e51aa055c0fb0ade017c0559432813f01ec04f805ea45b2afc0b18a46a00f48b403a87ed0a02401cadc56d5afaa2a52b53c3b1308a2de465c522d8fda140403a82dd2bae48b4bb64ff19fe22b22916c7ed0a0201d491695d7037606fc8ef55d78fda1404b968074a8d703ec2b782dd2a1a35ec302836709a651aa92dc56d09b6377cbde973f2d4e4fba916d25b0fda140403a922d2b71529616e81c32dad4fe60e586e0a4b71fb42808075245a0b7492d87412b1a5aa4b4186e10386072c9fc981f25ce00a4a6083fb1e4e003c2b7807f28654fe6269847909ee5e6a92dc0750fda1404916925a9a17134cb9f977b1bbe5a9c2648d0aa7ab0b7497392e9062e072c0428028a4b72a4c5418a8d15122a54547880b0a9618fc707522da7f2483637282270dc101d603a8a849e3b3c74967882516f2091cb5e95ef22c717cc1be4f1d905e493cbbc8b749c831c5c916407580ea2a3225ac6730cea527a03ac7ed0a0201d425a87750eae1d64b1c8247049e2e0225aca8300ea1fb42808f1d144612d45598e41157a39bcadc8abea18b37c48624e419566458caed8ab9157e18fc41e87db0e2e390225aca890fda140425a95db2b7112d603a84b515063c7451189e7241a2a5473795d727a948368b194a5031614dc9ea87bd0556298a5c1cb19241a291a4e8c719149512d653280751e3a26bc54189d10e2e12d43a296d50ba639c454744b58a96400c6a68b831b1e12d4345520da41a46463ef8ce893a301d45418f1d144628544f387ed0a025f14bda95db13a226145e597e093a3576c249854b2ed65f844e8896d13022a4c8c897a924b618f432097ad2e1d5f8666c87e3145e483454957c58fda1404bda95db1d9e217cbf0898517965f12bf0c54b2ed6124cbe289d112da26048c897a90c7a190454797ad8a6e5eb2be2ccd90fb633a454957b5952a4f5631f93d51c815eb695087bc9e3b2a0478e8a88aee71254bf057439312355278eca831e3a338cbd490038c7e2a5278ecf1d14c93e0e2498f829e3b1fb428095db15265d0c5418a890e2e26245c28d8f24b6152c67189cd2ec2190466c8f1d08ca400aba6c9893121) (ReplayFast.packedGroup 6 0x1dd404983d11df22a4a5f3d84f151502460a1814d07a2016c5f38019215e173c7cd809101a542be8578ef9952a202c41f8a21151e313477c924d8ec22a2a049c05b0ace024a8b1c567001a362e25187008d1f1a3c6c5500da7923d265be805b2f1a378cbce436d804a3d221b4c36900b60db4780c4d90f3a2ec26bdc037006a0fea690c24306fd0db61b6836916fa5e843f597bf001d0da61b6965d00b6403439b873f1a420b8c006800906d2093c78085671af603e41bf8f910df60684137987103a93c06171805b1e025e32806c36d1a420da402d8bb301f20fa417183d1049e0dfc3ae84d325ce3e443ba8a952d6e20fc5108c4d2e1e2a02049c00d0012024a780ce2d27c934865be836d1a4203ec1ba93c69a430da41b686050bfe13c426d86312bea048c7804bb39a16325c5d9870286d30db469082e30fd60da4b79882e9a435e845bd97a11a421faa761c45b001d2d2624e8b489d4f21bc62d482b90de20aa1b6c36d1e72016a6f9cad114fa298c52395c116090db61b6805b0d1e5e326c5d7711f2135ee2518d79aee25d2a1b6c36d1a9f18545ba8b79048e458a1b6c36d0fd256842699777105d0db63f5836d105d34866f9800e9a2f2b1c56b8b052b5635fa685c70727161c025f3c4a3175e003a12bc05b0e6e2f9c2e98ecf01261b7c23c82568127128c04986e099b7147428c8700996f1c0c290870684af11fcb0d95fa812762bc3834075867e2f0a02dc0750126197c02d825710c221343c7c7a1174906963ba8ec4812701d4049865b00b6159c32d94150b86496c9b081a48caf342c52245fb82861afa241c7191d8510861728cb6861f115c00741a5ad7a5872049c0750fda17ec43b8093034a016c6908a650cba198419c8d8a8127024c2fd807510ee0c3c1f483e700725ee43c684830a7a19743eb82c50842587435e430f8bf60c3c3c78656813f345c04f4657a39e0c3e2fd807529960c3a241c53d10ee5994113961d0d7a05e48068028861f5ee4ac6868f0071047643b874719b65c1c00b409f861e2bf2049c0930bf61e3c8e780938cae353c2fd8075299621dcbdc848301260b746bc87c31d4e0fec6bd811d0c121834973809f2c213a9e11387c3006a1a3c254814328d656a44f791b125ce003cc1b961c812701d42fd94cb2f72120c43b8ea71af21f0c1fd8035028646c435f8de30c1a58742e7809330d24f24780d433001d35e603a97b91d4e0fec6bc8b972f1249343ac4ea780ea17eca6597b9267e17ec32b8ea71e023d741644f0180ea3c0429e80389e0301d443b87d4823b04742e786b69d4f17ec03a94cb2f721a3a241cd4f0bf601d47808ea707f6378ca3584832c76003cc06961d25ce60da753c0750bf621dc78082dd0cae532c75387d1267f1a3ca5d4f018cae17ec03a88771e020d2440150af95be2b3c5818a7b14c257645224f018bf601d443b85cf10013b16405937c9d4f0b24132826d06f1195e2fd80750cae19743308039057a1d1c43b88010d361f6273fd61d2d7d195e2fd8e7f00ea21dc3c786569cff01d42fd88770e8e5c1c73f83fb007214f408e961d05863cea73fc0750bf639fc6f180750bf621dc3a38d4f2996200c75382c3043a0854b0e9465172e5e24b1d87e9249a0682753c07507a221dc3e88775152a21dc5428a9315062a34545880b2b26124c3888ea69cff532c3474d4f8bf601d46a786610cba61aa08ec6bd215e05f42ff811d1e01353e03a85fb1a9e21dcb54963930de34b423f853f0d6e173c7624d4f80ea532cb548de30d1e58e469695e88bf701d43f685fb034a34845328d4f1cfd3d7e5508aa315562a942558aa89a9f01d43f681a51a42299419c887b00b6198432e8d4f002e4f4c5f5933f1ebe57d421b9495851a4f8e14387589ebf0ff43d48f5f086d4cfe5dd83b72fe1487e15b88d09a9f353c1a2817b0b9e4c1c3a280188bf701d42fd97850bea136cb5952138b9e46e43a68800a0cf009c5c045fb80ea0ddc2fd8f1c9fc34f8c56c4d0b947e29042558a3c8bf701d42fd9067242613646858fe10fd25974b135213a65a2e5cad950679a16587412395ef2d7a17cc5b64f5bac3a54322fdc07506ee17ec78e4e999eb62ada2fdc07506ee17ecb0e98692d7a57bc9e484db2c1117ee5cb932d1fc23a642fd95b29d333f843f48d0b265a11fc74c90672bea0fea842d249081d419ea6e981f21ee2e027f0d32d172e5ea27cdc143006a57a483386b89e3b2a5493e8a8c9d3300d401987a91bc63e44c33468f9bc603e46bd868e9bc700cc01a83c89bbf0d1c7a84d79a8a258721bbc86d259d0dce1f5885080eb01d41bb866f00b6159caed93c91be2570c2b387eb24960dcc62f45ef806a5252228cf4f2e4d0dde74c807506ee016c338866d0ace17bc228887918b23ff46bc83391eee00e46ef82e1001e136cb9f4ddfa67e27ec3c782bf001e01fc7cd8fe1052210f2228ce9928d217bc1bb805b0c664da45498f7b08a24b8c40d927d0be32c4c3b08b0488a3283c50c8bfd136622c422845ef86ee3a642f78c591bc61d04b8045ef80ea3a641bb805b0c6651a42b387eb0bde17c41708f770cda003c26d977a8be358ac2f893dd2c3e3f7445845ef9d320ddc02d807506863d443a285c7002e567415d8231051e0a5c3ac4377aeda3a6403a856706ee17bc90f97a90ce219b4beb98508bdf)) (q (ReplayFast.packedGroup 6 0x212c0b5801716a628449328b8902923d3679797d0971358a42b083f5192e405414587fd045a071cbe894ad2c4128464f88ec102d6458c2b08349100e1fac89a87a30f4200e417385ff0b0e1b7a173c0f714220b9a4f8d1630ac23ddc4f8924b09524cfa4f8cf630ac23ddcb1484a913e2003a5a9c84b10c2217c54780171d8205ac8b1856117ce2e247a688550eea477c9438033259e5b2c9a08a9b15462a8438b8b52a6835b4c407838918d228544938a652f9a481c5e68061034616543fe9533273e2632967c00b001a0b9c7bc52879d8249969259752a3bf05ac19e91df10aa05ac925920380724e2caeb4f4d97ce0f4490192871436229c53283991e9a28ba901c16b0ac20cf480a91df806654cc7bb81f0a02b58a41fa8c9727c13b06425885f10ae21848b1866f108a3b045498a81202a2a224dcca8f14fe2a3454589b91495431603e8594a02b29fc1c490149667173419f8b33044e201a80ac5cd0ac22a345478a850e2e14dc24990151bbe1fac50582d1260a163c2c98a6508c6018493250158c662dec5454ec1909621842b0916310ae19cc33a884514161fac7b881832dea1d5c26985f90cea19cc01c83bf001e5c941e380512e612e26547818b15161d8453f93331512285c71285371cd6292a425cb89109537b66f686909097480c8b185611fe640544258851109a05ac1e887750f46200440183f50b920c7c0a486050bfe5f4454987550b0e1b7c8628ab715722a5c5598ab50e1a203cb3885370ec23b02862c3c7218a0a7413881a323be59a4b938761250d477eb698a15124e477c53250c5a18a25244a68c4d1c4a5e1cb34972728a61d843888d72a18b4864532484b8ce619d4b1e91630cea212caf983f496a71b0c5a94b89a59e43143c78b89109940569a090152ea14d063379885109940568b196290ac23ddc2549015267f27c4b3b50158ac24054ad89578a02b15847bb91630cea212c1fa829114164b244f79015001d480ea0b8ced0cbe1e2c42797c322c65ecc901528798d24a1c53352c9a2ae1d7a95fc5cd2371496e19e8b68a4072e9c427867507e9477e1cc82faa35319cc64f516390c6458c84780390ce64f9a7c1c7191f05458e4318675257d42be3cf92c8a01b128c6854fdf8dc21b7c0e6802708fd3e6e43688009f27336c22d8d0a9dff1e7c3af4b498c0a17f408c95c881f7016c04880fb0cea0fcc7714217801a00e425187a71f2503ee04880fb0ce6527a07dc09100b63c0407d8eff201a085a0c0d63f0301085e02d8737042e03ec02d80911e0200e4048805b0f4a2df40078b491ce64fba07dc05b01223c042b780fb2d253c061f8945e9dff3bfc01c8f0100b53bfe048805b001e17dc5d9945f007117de3d2849d0e01085e048965300b5024604885f70cc2016c10b873b04ae19c477f815101f200cc3c494dd24053be669980389a2f0afc3e84217812217dc07c815129ba2df404885f702a203e4a6e805b042e1fac1728ef8842f024412b85f702a203e4a6e8145029e19c4330805b1a2e1fac172800f09b63e9410b84550dbd085e7aa87072bf611841a184791ea2535c31885d3086a048c10b80d09a2f02442fb867104ae3d5433080350c663e6c24484a308b61d5c3ba8d169f3702442fb86610ce2095c0a880f929ba016c7aa814f0c661c043ba8a831f36003c172805f1e4e01841c190af1bb62b8457d8fdf162542be5888adf15f23f7e66f8d849bb7202c6ed883c9a2f2a0c8578d1716222c0c57c8e21197f32fc6dd4d17901620f45118a2119c631347ef94f11a2d42be5708afb16262c645828b7b8ec246a22fbc09100b62dec2b6856f0ace17dc0078f010d0517de2fb85670ada1fa402d865d215e2df25bdc05b24f22dec806cf0100712dee02d809116f6403493c803924f21cfc210500d86d2342c713868296f7016c32e978c884307acbcc42578122016c12b873b06d21084699803901f2458a210c05b0122095c39d836928da2df4716878928a2566c0798421201a60ea3b8ca8530ba167a210cbb3084200e21b4c51f0a461c0212bc09100b60da412b800d05c61fac76985f723bd095ebd08b7b0ee2095a7efcadb2baa167a12bc3690122016c12b87e90ada159c2fb8fdf23bf42bc8b1c15129b942be01c824907020a642518f929fbf2df412bd3c900b638b41b4809104ae49e401c80f9201a3be600784db0eae089c37c89ee9c4f127cb59425786d2024402d8ef9110a389c3f582e51fbe19c412b4fdf8d0655346854e279df20da4048805b1c4e1a0c6858bb330a25532713cef91c5a024407c900d001e136c3ab8775110a200440186710c662a0c7cd84890ba60d1c68c8e270a96167c5458fdf132540360a7815127d53e6e26d89ef03ee3e927a4c81f0ec2580277cc05b06d202443308bb308425e7a73fc5cf1bbd10863cf824d0ebe1084678468f851a0a2438143778d361a844004293851e0a4c38143698122016c01b97990a3e148c380873f274200dc01a87e916fa17dc9a0409180b63ce41b4805b01221cec3c48dc528a23d6c73f85670945024602d8f49001200349e48567094602446bc40938f3e5d2a048c05b06d23d2404993c90ace1cdc39f83770d1e093c171800d001203e41bf83831f221dd437d809103420eb48ef409380b60da41bb8f490d1e093c171900d176603e41bf838322c6) (ReplayFast.packedGroup 6 0x15843089647265a5b2c23e874b0dc1017e02f80fd05ce12d45c5888b161e020440c488b85ce12d432f8af70a6e03f45848717171637c4553866f15ba124c139805f29ca2c543198561111612e48a6846314f23b94a5685ed2e6d222e4b3896512d631346709179136245c42d2877913f21a422fcd167274e22dc3b0895908e912d602f82e701fa19d433984b50102206401c44b58cea19cc01c866f0cbe0b9c2fc87a3096a03f42b092651dca52b42f68fac896b17e438d86750ce600e4319866f0cbe017c25a8113111603f43f789ff189a1e8c89a916321065c14228516388c62cc2841c0fd0cde19cc25489ef0cbe0b9c3d186752dea420a89ac7ef140e26cc865ca9f1b762a92445c7ef140e26ccbe78af88bf3197c07e863322c50d2e3f2835e80bf0b9c339865f11161e2c07e808100be2e2c98e9287162a4aec33786750696493cbed96768697020458485f915ba124c254834b226917e638f871114be2c0415e8363a0821f4a1a5c46301020d2c50b969a869725ac25c852727c61f4a02fc6730cea2f6c38d87ef00722f6c38d82e70cde28144b585610cea03f444591df08c60d2c5ed83630f160204bed800f05c2020c542863309263ab425c80950a4e017c3e985f930452f6e07e8a8c86c703f4173865f111619cc3c580812576493a1a5d1df08c619cc32f888b0f1603f4173808125764a1c33786750c6612d4927834b06c600e4540871b0fde28144b58a09114e281c4d989ff124a31345ed8273219641148e28a9b14da45ac6ad832504c241f45b08b450a56124425c51c58e361fbc4fe8ce113fe3134c3f50cba1961fba1b1caf9157a2b7c01c8aa914f61c6c2498ead04e63434192838505a607e450291c5007a25ac25c84bb0a5602cc4c8434b8bb62adc56c8af314ea2c2c551834b267e343440789ff13fa281c6428eab2fb624944988ce11366003c6ad848b208a00ec13088b311d20d8c446533f956e29d45858bdb1a19477e339865f11161e2c07e82e701024aec337867523bd4aeea56860f0bda15043ad91fb84ca1f4a8efc4a9226b27bcbed9083801e27de2b0913523f5222e1738a910cbe18cc07e89f7096a2a3438d91df0fde27fc62698771b7e222a4fbc611104e12d4308865f0cde18cc07e82e72576134c84185d716ee41e44fb882f044e0484614508381fa18cc337865f108a12d495d84d309b6458c841926588c64992841d1fd00fa021c84152bb8c221584b7491fd08c6458c932c71b1661458e5798dbf160d43ee0e2822c928f172c4a3500d95fa2b5c38d8cd89ee3149c6c84d17803203420e0c1c10dc130a6014882f04de1b825fbc15b2541282e044831c90331e644338d16869729d41c78b0a822721747f940fd81fa19bc7718a0b2b62044c1a58c290e6a5ce42c39410869703f4baf811310ce1584ac688650cde5ab47718a0b2b620f443cd82e72d963dc4a56860f0a821d6484095f504ca003c01c87d31ec6050c385873d0696513cb36881916022c5452f8aa72cea29e240cc7ef13fe282462688a7288a40345fb970b14ca203c40c94011d41403657c8aa9157a43ec53d4f71ac963b8a089c0fd141619bc6148607022530a6771856116a217fcb258149044e2eca505c79b0cde3c0479f8c2881fb158407e86070cbe30b45a8932d1dc605242518217992e4f6207ec79b01fa085c7b8970502265634b0d8a0a9ee3458c10b8ee32b621e6c2b08b512c96128c505c2270e01085e2b087eb0f3619cc33a8a0b24ca3dc4251974b044e01448fd40fd8f36458c2b080fd1dc656c4b6582172b1a128c9ec8701192e0a5439e81490eb25f4412281ea842f3b8cb2581138f36213477182e70c223cfc0899559111103f63cd916305ce19cc33a8b8b1416085c95d92cb267e03f4806533f8f364cfc26d84a326fb4f649a0c28f0eb14cfe77f8f7d052249da10bc6730cea085c3cd8b8b05ce4cfc251800b30754cfebd78d0aa63f53fc3f94f938e462c022c8cfbd03f1044e3d3945f109a0fb444440fd803215840058f930e025ba430184550b2203f4aca8ee50696175c08980d0a04714c481152bb90ce4aea5fbcc69152e2a845268bf714cd4a1e42c8ff2a4cb1b7c23d900ca3bf2c446df8af8a2c71e6c6f88b8b1e7e57fc7715135a63e163a6dbc47b2d6533c62a087d28f0b535c1bc42e785ce458c2b08cf11b6e19bc5da95050942127c9ef885710be1e6c3f58ee325620fe464b8bb328c61cdc5498a8f0e161e145404cf185ce458c2b0879b079244d4339867519e200e4b0d95c711964b2289ac79b1dc63d34ad884a327b21c04af18295240133c61e482e70ac21fac3cd86730cea282c10b85972dd2014467843c98ac21fac9e48df105ca54740078b8b0791403633986752019437e16e964f075a099c1bf502582c628f280ac45b0e013d363d28bb89d83217c7e94b898f222e9a5a9c163146128461908a2a9097270c63c42e79096215c1738561279217be2f78df12a3a00e24dcc537135a1a4a3c2ca8914ca2a2c52585370ec2437c4f38e6a85cf3b043c28a7f05ce3b040b585cd100e0d1c425886122c6217c42b8b3314ca2a4c54489b9151e2a3429b9025150926e64dc8a8085cf3b043c282e693e31c9484342e79096215c54991631502212c4308a891d8205ac2b08b5313e228445c487eb05ce3d325c4cec122c6))) (q (q (ReplayFast.packedGroup 6 0x50243af40818cde2a145ed8df10bde1404b3e87a30c662a2427f8867057e02043e844ff87fe09cc5498a7f101e522c058c9ff13fa281c6428c0919c226cc7558d851afe41fc345868d09fe02c22f7ca910cde2a143d185ef0fde1fcc38590af05263edc3af85f509b655e22f7cc2d17b5140602f866f0bde1dc43198df10a022a0c5428a8114fe2a345c38b2b0fde1fcc375832517992cae59589fe970f35fc4c98b2b989a3fa2411c715151d1eee54f8aa5155243d46c7901b0d1603f47d18b870ed2208a3b8d6ad1be219bc02f85ef0a021e8c33a86730ee21c2c58e957d0dc25bd4b928b2b03462df45bc87eb105e0b441c18b1f18691dc65ed85ef15021dc43378a8500be18cc33782731be214043f789fd19c229fc50488a713fe24943d18a89151a125c6e487bb311d372683f96d3163e29941c281fb05fa41f488289908ee3017c319866f1be214043f789fd19c21dc26b4cb250fe517be54887a31ad21fbc38590af05261c0c2f7875f03d25f7a6b4cbdb0cde2a14616c9fd19c21e8c3198d7f09124df25edc05f15052f365448a93211629fa058c12d016242fa5c3d0f520362d261cd8b6296631c6c57949f98e3627de3938afc93df14dc2478d7317ee1a424acd6f9159520665628d8515a91f2e16287d08f9310ec06484368dc752dc3f845ef9f7a1fca2a3c70f1515139e3b08a76896b2a7c5188b87152d0f263b086c3240a206a173c03509b24fea0e0d73d14c9044e0e3822a81fb139c34540f79d3a20ba052ca89145e62ac540405f85ce2a4402f8561014a181c6168b51265a17f426980f70f161b8cb9a40f78226017c0528607265a30b407e8561079205ac25a946501ee070400744b58ac202943038b5129d602942b0805f0c0e17f46168b5109a64cb4b9a43c980be0294303856116a230b46f892dc82271584052860700be4cb4616811301ee003c7bb805f014a15843038b510bfa134c2a18c2d022604fc35c85cb265a5b2c4fc411380be02942b08607079212d2052c05f01fa0b9c052878b0102044c2f785472b1a1b7c9fc8f2b2a6e5cd4be845ef8ac200d437194ad0c1e42042a087d304ca09b41358b5d1b91044e052878b01fa0b9c04081130bde017c2b08547006a1b8ca56860f0a8247ec3ac46e3a65a17f42ff84d32de117beac690410dc21d643e99293057a27522a3c0a52b1a0294089805f0f925ccca5644b5a65a5b2c3e5411380be1e2ca28950e814b017c07e82e70ac2206405285ef02d6044cc528f770b8212d45ed86e30a8e00d422894ad0b0e07c44f787750dbe1c6c3f789ff189a5ca401a8a0512d6389400b857313ee203c631839310362a3c1298e3b0ece2ad45788a3d116e0d9429b89592a8e29624f7ced9109a0fbc44446e380be03f40b585611eee12d4549454780be03f40b585611eee12d4c5282e700724fa45a88c5f0f4213645a4924b001e2224309860f0b0e16247289705083e599c50144b58ac21844c4c84b4822703f408985458e362a32089c0a505ce017c2f780fd02d6044c2a28b3108c65c443714545951e59e453f411385ce017c05285ef01fa05ac54985610c2255f499696cb1dc9029640c805f01fa17bc0b581130a8a62942e085470eea1e8401c8a8d0e361fbc4ff8a05189a249471289cf014a27ba228d32d0bfe12940a38bf2814b1e843ba80fd00be05ac4fb80a508a127e62b0915493ef2a7c55285370f6e02949fb49ef8e3604a453d8af916222aa4522832b1abe17e458180a58dbe1b849e28cbd08f60664052800e8bf314dc65d8e410d86272483786f104ee62d22a3c54501fa17bc02f98a50b82005c4fc811302d620642b08ed9109a2a341f78423083e1c6c01c87ef16a2317c26c89ff140a161cb2a948f189a25acb218009091207c4118978f2d8a556a2a2c9f907fe17bc08980fd00be05ac40c88330a8e15143ba803917b61c6c3f78a0513de1c6c3f78a0512d6273c094877502d615cc2ed85f913ed196656a96b515e117e638d87ef13fe3134a2997270fde27fc626916b140e26cc50289cf12d63894492853722ce1edc8b887610ece268c5b088f50bf214dcab786e1092612440d18a6d0cb22f34348832b02c917e656b8a7309265dcc2fc84b893ef1dd454f8a9b154a124cb5a853709724c2455049ef939e2be456f8b1109265ad429b956f160515162f7854705ce044c07e805f10322a3401c8a930e361fbc502896b13fe3134b6984a90a8a29fc4078def14ee29b4538853722e2124c25c846313de5c147a749ef93de29b42b085ff13ee6224007988d030e35a44cd454780be03f42b08b5109b22d2430784a70a8e3cda4fcc5ef0226017c07e82e7111227e43d08fad1d7e2144ad8814d094a30e275fc0fd0bde27e4546871b0fde27fc6268fad02521dd484191d90fde28144e78e2513fe313454f8a9b154a299c54b913519b23afc31e87db1e265eb2841c5ef02262a4a7d6c81916ca27e62f7811305ce222402f884c822703f402f816b0ac218442ff81130bfa12d426980ed313200a441781c10706455c3f582d1163e430453245ef80be543c4fc8fad07d60e9c77085ee9f5b017ca8789f910320b9c444805f2a1e27e47d687a12cc53eb602f885307e63cfc01c49f98c225e8a445c8bf22e1206640c9725295920663d18033006e017c2b0932d0bfa17fc2699734896b) (ReplayFast.packedGroup 6 0x3984229816b07ea131c070908f2b8a00e2263c0810cbe159c78c821b007205340a48bf326c21812229d4cd07eb460c0404133810221a40998035006e2d5c1fa924a826702044328b79151e0204432886910b6533432f816b00be176c07085670266523426d8a93150229fc54683890e2a131c01c87a31db20f4464b828b29f225244ff97e908a62ce2263c0a32a3e57f2229c31f163e53fc11580a1295104ce040865f19122fcc354932d09490386343883315262a145408a7f151a617440783890e2a2cbc4ff8a0513fa31344e78ce12666459c8b8916d269a1d846a18a8b01c21f8c16d82d917c6223426384950dbe118c22940e19346244c474893113361b24365888d04fa04cc87680e125012de60408865151e0204432886910b6533432f8ee307a21e6c5498a8114fe0e2408889ff14123134a8988a726665b4cbf4876115162d4639c90f2926f04ac082906a919b293c1998a3284375a2478c40e9ace2299a040c0e90102017c02d879b109a218c771821b01f62f348c093fd119a159c2ff85b5126e1fe43814937926e42943ac48cd80be03a4040805b0f3603ec77195b1179a233425193d90e024804595c19b0eb1233602f80fb00b646a44318f4c88a31cfc6c343b3ad1a3e12173c45b0945086e02f80e900b602043cd8e7281e33abc03940e995220204074821b08a252441d9856700be317c5a882e701e2353a3b8cacf159638ec56345478e6a1c02228cb5701d10efe55b922f14b50ece074821b01022f3462f924b172e59f48c0435b88c615fa074c21b01d202045e680392c160d6c1d9805f0bb262921d9d60b0ace017c0518bf308a242ac252435b81022f3410d8567007203a4b058ee32b620fbcabc8bdc81d302045e6821b00720ecc074835b2b6205342528bf286b702045e6821b076603a40b5805f280a03a404096ad163a017c10d967d179a0ecc01c835b291e30e426d809501463e1cafe8a0711ca490c541435b81d25ab458e821b1db21dd42448a8d2bca381a074c081179a086c1d996ad0ace00e4094805f0bb63b8c3cd975f07a256c41f7814d289a2fcc5bc8615104a399c244875908fe3b4cabc9643001e08d41688b1f00761fcc4ff8a05140e28246048925126225ac4d988a715060efc4d48771119a03a453b854715fd03a63f98a09114e27fc4928a0512d638944988c0904a63afc5c38385206650fc1ad87dd01d215dc477912b113526a65598b8b157123363b88a8f170e0e14819855d06b60a8c3d980e90d1623bc28788b88ee329c45788547972250fa1dfc9a915490ece2b397fd048e0ecc9918b5d2bfe5e2a10dca912a3a2a145e6821b2ab2017c4668547043602045e683bf02d62a0c616877129150efeaac8ee28437151c10d88cd01022ee40b585ef2b6229fc5408b2b163e501c1df4bb9919a086c2a38bcd01021e6c42688890e6a35622f7c855244e21422a3c21b119a2ee42a3943b119a086c5dc8547010230b42f78adf15363fa456b45ef9772086c04088cd0a8e30b458e87ef13fe31349718c0917b60ffc2f797a51bc53fa64078e3b151d378e10d8a928bdf2aa42f78d84985b219c87845ef954235c44ff8c4d13821c3cb948aa5021e17ba595cb2b0fe52ee610d88cd179a0204771879b007221341f795b111122ee42518dc497bb2c7c3f989ff189a30b2339c67315012ee63cd873d09461d649ec8919833607aa10dc081119a086c3d0967d1771086e10d8a848c7b24643f9421b8102233402f821b0f3605ac31e967d17ba1b7c58f84630fe627fc6048d8f150518f6b56821b0f362c743f78a05139e1dd454696b515150a560b08b60843723345e6808117b6086c0b58d592d5a2c743f78a0512d62a245468295151d086e4668bcd0436356411395d284372f6c2a580811bc659f45e688cd07ea56c41e896ad15022a245478a7f15161c843f789ff13fa28246048ce1114e3f6c10d87030e0212246bf863d1fd22c7c59181e5077d3fa609491e5254215742068a6507063fa210dcbdb01025ab44668de32b622a3c54587210fde27fc604854b09460204b3e8bcd119a0fd4ad893d904365ab43a9421b8286017c10c81e504361744c4183bf31213fa6abc988b105d378e0408854919b020402f88cd299a1e8426c8bb116fa585430289372ef1353eacc8630972f1e8426c8bb116fa5ff4123875a919b2f3404088cd0f422e9401c8de301f253740078d4f172d23360408bcd1fd2215401c84d9119941f63c8886710993ef60e4833b0629125e24b8fbc9fd30fcc42a4fbd8c7a35fa7d6c061246d3e4e23895de9e9f11b45b14f379d7e2c3c3938afe9d7f1cb47c94df1958a11c45784dc990ba2142616d14b14fd2f3604087a32bea21525c5ce2115692e1e7108a7293532a6454f8e2115411eee38d87ee8ee3302c4ff4547951a2a4c2a38a810fde1bae4ff8675989a19ce6318a7e8cdf35c454545ef8d865cac63c8e3b2b0e097c407893a8a031b840e38028852b5a3c54540819716140402f86330cde19cc33a82731be21e8c040805b052a26a493b886310ae2f6c2f78a81151e2a247f68c628bdf2a7c5528a97153617bc2448d7f1326338c6048c4d135e45cc3dd45ef954a232c6858aa127ee1c2c23894191b751406040805f00b60a5493b8857152513fe39f90ae852b017c02d87a30ce619bc14a829127b2)) (q (ReplayFast.packedGroup 6 0x1274b7f91810cfa5b2416e9686a30300cc0f55015a2ea16fc39d87891b17405466d8d8aa1773714811c49f2af115be2b6856f001e07947f14e8f8ac238b228acba70f9e0fcc28a867c9b571e243e94d1f801a3f8a607cdab1a56358c18f8059238a303c39d967303022f7c7478d1f14ae28ec5628af115c637c42a680130e5645544c5896b262212ea68fca2f15060a96543854d02c6453c15286390d1a26bc61cc989233215da152ca631556347c04080130aee262c4c78c09122225ac47388a7135a41cc85d8c39054a56248114d2b8e7636ac02c8bdf230634aca3d8a9323022afc5688aef0a9a477c6318aab0f1247967168759049e2cea8efcad1142a26240408576a303016439d967317be4604747ca33156a293c5568ab10a9a371424480130e5611c474751818e7659cc517818102c62a0c0468a870a9a1a344d68f87933239be73785de9a571cec6d58d2b1f0d45565628df10aed39be3c490889b5706045448a850e762f7c02c915501f606047d791c5150251ec6d88dab15062a2c5498a872302328c737847120720a141ed85031b1e22fc4c49169142a60526d5c73b00b22b440408d8f130a36ac6e251819446338c6d8873b2301476654281630d1a26ac5fe89ad189a26bc4c48a8b15062a545498c751fb645f4ba08ca2a38b21ac8d4c3b110514556c2e9154a3070604544517995aa152c56251558302016439d8bdf22aa0cfc6b191791a522c628bcd17915124f748a7863f1946288c6719181a622167a8bccad71582398cc3c51558302016439d8bdf0ba648cc8aa9175063e45e456f8a3715c22abc8618a9aa2f34c44541914f15263dec694863f19462f846bf4d2981022afc55595b51956318a0c0c73b10ee361c0c0800d1a52116c3c4870303d60a4c3af4e4f9c9e017c6d84eb395024bd454941818e7621dc61581811d65458e1bf8379029248720c0c4a32a4a0602759c73b1b8936c67598db11581453e4518a7e9ec711c45814ec78a7e5cb20c0c7930f9d016602c81c320e1016602c818108aa5aa20c0c73b21e60602759cdb11d8d349e2a98a869a4728dc56a8d9b155d016639d91e722c601640c095250946348c0f58cb69a471a3c6914059a2c61cec8f393f900b200a436f84f3229e1e4c3ca93d08303349c2a3405990ee21ac39d800f1ec60b843f5856f0c4e458c42f947d00ba0164029854923ce2f7c8bc81810306049c1d78eb283030cfc0c08d169d673ebc5418eb3152945e68f3803303d61cec6985173806e0b228b1c00f0ad638628aec6670b8616d28aac80110ee2a228a7c7030fa61a3c0f5514b8e8e301a893c33d2aca588c18b50f1932a32f401a9486a1174ec4bb39206a107202c736881f09ca3ade08494b480fb01f4b70408d9d6e2a2203ed083143501462df908b10ae21b403e95b9180e43c4893808d0c4618442df855f0fd6452c1b48681029e16dc24f84810b2a0144aaa514b8b7e157ca828bb5093e015c2409554811b449c03e95b90b7e301c2af92d91cfa41ac22a8481004a4d6c046506b8abe16dc2d9814f20d5449e03e912708fa11ec8a58e7d0dc2071c0de96eaa1e301f4adc90f1224e26548a58e7d229b4204a43514b9e5e3a7a893c07d25b21b9c74f50f180fa56e42df8c070569420e4538fe9951229945178a81224e29fa15ac5bf2106013203ed08b0e8a1cfc15a956b10de157c7f48e9f25b239f4043807d005211dc00793c901ed3fa642b886d0b7e157c87885b70b6602840518fe9044e2dda7f4c6810a365af47f450f1804e4d848d28fe12d7a43c2690c2e31a4143c69b08fe9a59e5a7215ac73f211621b442b8fe90b7e157c8788b77056a2ed42db8f81226b4d843ab42b5a1e24b6474f873f0b7e013484587fb104a5c5c0e2855f002e3ddc43788571fd234dc01981f1056a08a2878c73f0e8a420e8418994a18b5c5c01449958b7e157c4ca508b8b7e157c82a8805257e1d1439f833d009a420c4cac9951769420e2df855f20d6420601a814f197a5412835d487014e164c005862309013fa63a3886b20a901362af85952aaa01340058bb52d4616da7f0c5cd0aca43127c2c76326c92f164b28ce124e509662e48f9a83eb06bc392876121ad06ce5e287b9271209640fa81b29ed7209c41783bb110d3d765398ae515e23d362a693ec9db321b49684c118732304275fc73f10050576206840f053e0572757c4d10ead35263f484608d0735243f7467d8cfa017c3414e6786ca00a2703c6772a61378e40690da82db017c0b64db18a9a152c5694d5983ce0aec1184d4f977655a40144c5f9fc22b8261cc29f07a64572601c32b05ae4efa5f9c5170a461afa5eec1c317b7158c2b2800e979b0ce47d04bb981160cfc2e694a701b52e5e4c58c0912d626b425f8b8ba29e1a4a5bcc86d18052d5e30f910e963f0d1c90849a3aace16d2489d4051226148437c87a926c25cfa489c7570eb2116c9b096390e721b940cb89d52a9a15acabc46a987320aac910840c8cbf21144238152898f16cc2db86770cf2015c00780390f463daa229c7a10f3612921fac6e50396070ca3984f10051087e2c58db1202104ce308861b153a18e454f40e1843e54f2040cad108e22c1202fc05f01c2016cb29808081c32a44040865f02664f9c09980e10102197cc408a8e82d73d743e840e18266176c02f80810cbe) (q (ReplayFast.packedGroup 6 0x4b4e6dd8cc11d1144869dd912120e54b0631c913ea577199410d4f5b848e3d6a94bc0fd0aed4a1e009897ea5031f8c16a82d71126412c46187830de52d5e42d928916ae20a2932cc092135382638d88a51c11492e2f384e5103537fe2a986490bbe37fc2cf524384ca08b267dd58b00de33ea919c7451db25012630c2d318c1489e2a988110c92383a910c9af1312440290ec54d11e105de043817701a5481e30d8592a40b21cc41451fba95a54326ecd5411bb1477e8ef880481570cf405549a189264c344d051df900e1d1c44251d98a3e3d2a8dfc1250c5d46ce2e590eaa35f3d8c88c8aec8143028c0508ef9001d16c62d8814f1a15467e0368578a3332044969883c966716fc19f8bb901122ccc06b80db10de46fa4b7c5370e4a4dec839896f12d2229c4f394f5107648ba1c3c3d70e4632bc8f69197254222fc45983870eca46cc20851839196520c383518189ee0c6cb46858d0c5145d635b86bf22ab047c0be4df59bea1fba86bc1250dca13dc22b9297005142ee23d86e496d30cd45b4509da49e5e6a4edcc4d181220342a69235103615dc131810f09d600844ed8c090a9a15dc27584710edd000e4068003007e580c36685078a0e1312829c80d200540de31f863520072a547f1c05f150d3e0e81b8a269dfb2a3454a87770c72204441e4bc5978a3e0a775c8631d87423c9f492c08ddf0aac38b85370026058c34989af1362243c4b48e251b4212f43778e409d1f202c3bb871719b218fc3f08e0e9cdf089c7684cd9a6363362599c55f0b9a2ee45999563260a13dc3164de59cda2d048344d2ba1ae62a22b2c761235d14562e4919e80b30604544856500b218cc5c48a9480b3159440b80ab067a1cec5ef851500b237946958abf15c2157c0b1868d135a31346318e2d1555379639d879110be1f44676927706d21a3c96f40598aca02ac19f80590e76291c51e8a371bca017c42f8a15147241544c490528a2b1594055833f0e761454523885f0f22379450c89b328621a2a6f2c0ab067e1594523873b1ce2205c5ef944505ba33b46e287eb08ba553a28ac73b17be2a042cd856503021cec0b1868d135a31346318a9514fe217c3c88515109d358e011862c9a5320f47c4877505ba3e4449dcf792ced159639d8bdf01560cf440b88331a5624ec74781810aca34a4699800d05ba20cc716855f21ba3f8c0cd8d63006a128c380877522c636461c18dda9ac7066c16e83fb1dd60e041d780fe8acb15947164d2981560cf440b88331a56003c2b18e2d127702ac19e8817106634ac49d85610e7637143c492ff2af124ee055873b17be0cfc18f8181151224ec5198a39146218e4a07493b927618e455890c3153924ee4058de51016205c759881e8157060402c873b17be3b046b180ab127634a45448e6f1f5e280cb398a831d8618e451c8ab11b222a72761cabf15de2aac2a691df18c539be73785670e7642ea6c8c73b18c6286c4538a191366283c5fe838907ae060454481630d261044293829d1b223852737ca8503023b0449d90031511369e2a691549a5324ec0558ec122ea060407d8ec31f5d280e58c863915d924ee6b180ab0e7645d40c08bdf140624ec5628aad159e2b04b398a3502c61a344d68c4d18c63b0c54c493b940601646b180ab0e763b040c08bdf1a5224ec5598afb15aa369ca078a9e9b4f3b0c8ba493b8e762f7c02c81811d82358c0558a031a5224ec55f8ae12ce6291c04081630d1a26bc4d68989189a15dc631854d155603ec577493b8e762f7c02c81811d82358c0558a031a520ba44058da7130a30244c48bfd135a2854755868b1cda207c27482631cde61e4b3997b5213a24ea737c73b17be01640c091751d82358c0558a031a52202c4c48a15103e0e0c16e83171cde3b0e39d8dc50b5638b2737cc09135a3b0c6914da78e762f7c02c81811d82358c0558a031a52369c56b8e6f01f63a56238957e9cdf2abca078a9a9b4f1cec5ef805903023b046b180ab140634a440596731cde15fc6d380611442313440f8383062e0b7c170954d1b8939be73782dd01f611c455a8a3d15ca058c8f5868d00c24e144d64e6f88e22ad451e8efd2cd1369e2bb854d1f1203ec5434d2995f22af458c8adf2ce629147b181630d1a26bc4d5898917fa15dc89f854d155203ec5764a0380b2358c055873b14062b3c7b18d8f130a33849888d7e9407166c02c8d6301561cec7608bdf14062b440408e4f1a52363c07d898528f62bbc4a98e6e940706040558a891406285450c898919c626cc74a8a8294071cec5ef80590156280c6e284891b4e59a4a078aad1afe11c4893d3c11325369e2cd8aa1153257446d34a038e76202c40f838314060b7418b8ec380f637143c48f911d861d5a501c18115121cec5ef8a8100b23b046b180ab1526166cc2e8a95145e202c8ec40ab83022a248ba85bf1d8202ac8018a848157358c7608a93152a1cec5ef93770156280c9e55083810652c2501c80b0e762f7c4d689ab189a2ff47c482dd103e0e0c7bc9126815745d42df93770e76358c760818117be280c0555015933e285451185df0bc6427484140ab952a2a245438a851f5e154c540918119c6167c24480ab144e26cc80a40ab81561dd43805181935e40563468163145d280e8ba873b0302016480a87890ac2280cab685610b7e0034380870308aa) (ReplayFast.packedGroup 6 0x4b827aac2dd1fba0c5418b939706f20dfc0a48f549fbb3f7416e9013049e448659d87eaa0270de41bf8bcf0292403c01c86770f424fa43fe85b90a321d7a7eec2dd1ea60e9419c9397062e0de49f5837f07ce3d5601c804f022a283480780ff0abe16fc2db8f3923b11f9e3f3859e9e9b021c09285929d6f0aac392820698ab2dd44358c5481af173419f808901ad35be25083692a092e5e1558731224106ce38697630eca06ca4f2c9af135a262462691eb270e48d24e2c2e526bd25de2a69479135e26b44c48c4d133246bc8c58e6d246a3adc2f1478f81f6189c02e8a650f1e2a2247ec9c3131223f4a308bc68f1f2a0c07d86270f1e215c4358f5500ba25dc54a808d13ca15344e28ab927da29024f2cf4d1561271607d862700ba3d543c78a8312ee215c54a808d0a9a337c6a98f4d146525de541897701f6189c3c7885710d63d540f983470b8e33bc7a892110e163f749fd89c50c722ac45748ae70eee14dc23886c313ca1d943b18d6f172e270c80949c5957e2bbc5898b0d0102153474485370d8627146a281b10ec62e5a7eec0fb152a1c2c7ee8ab115d22b9c57287770a6e11c436189e5080e1d943b189c31312404e4e68d65178e06246524fdd902222c451189891fba3cf67448afe92ef03ec313805d12ee29925e7c37f06f205241fd4977950603ec313878f10ae36c47d7886b1eaa0d4c5448a8f15022a1c5428a9512ee3bf4947873f0eea1d5c38084f128cd25de40892ab14462884513898919c626644d98d8f170a2f3c36685df2552406c34580e709fa25da3c7ca89150603ec313805d1eaa1e3ca3680fb0c4e404c3c78f5501f6189c02e8a831e7a46ec544946d95023d365438a651e9a28ba4c3c9871ebb28f47ae8ab4930f261c53b92d314dd261e238946d130e2ac49698ab8a8db29049698a38930f01bc0b189870afd3cf65448f3d0e7e3afc40083470ba53cf65468a830f1e3cf4542546599be354a8c3c9c11812461aa2fca6f15622b8c9f68a38a8a732845d28fa799422144a708fa6a88b4fa45d2478f8c665114426878f10a1513e53b8a2d14e239145345445a88a2a52a26cafb157e3914589544581f602327aac0fb1eaa189aa21c639152943ae2e494170b2643acb6c543fa9ae0dea91cc6451115427e012836d213e0dea617c54d23d615dc8c5806d00ca48e22b6c56d185d4546127915087bb1e0c1ee883ea07f40fc7744c8390fa320a827c6c9209d490e4329442a40754cc0199202837306e4921972e853700e40f4824b0f3e0a6aa19c1e91f2a1c0aa18c49f283316cc33185b18b6e16c42d954179a2254ba633c6e10dbe072c6335411811618742c94421884200e2685c3691a154a8e3f492a2a813206c58c54018c722b129fdcb0515e218e457253f78a9a38729f7cf6110394c1e0a79306a7d70fa41bc53e78bb216d29f2cfb3107939e60a88e78a7c3288c9efcc8527a32a3c71cce3915154f364378c4299cb154c67250c58e7a0b1c1154fa1866a3e845dd90c4a79706ec5ed53c78b32165c2af85d69843308477453c1810256d29dfc7890fa613b43ab53bb81da180a9d8d4d707d210ea9d3c7611eaa2c629d0c5cf246117562ea86baa73f4f3451153858f26219c7c78e60a6fb017c56953778e7a07aa9b2c265059545568aa86b6a6b702247fcc5cb240d33963248ce524ad00060d4800124fe0bec0878ff8a67f204c40a932b957e017c558532392a6283a98ec7270fdd4c6e02f875926231d5ca38802728cd4c3641e828510814c2639d873f040931be1a08c6ea5ff5714430908f25eb00e433493e680cf21b48838a950e8a292c43692d114fe2de40338a6484374b44a808665043626d4b14979729394a3e54a929d15093cd6398891112d6368479a84ba9a5319246945107904e1b7c27b9106a1232a3c545870d1519305e3d88414912326d4436882907064b4474088911256305c848528d8b863e6a448c891150138662a68a869a470d244024c71904e188441482692ca12566b14884f0a46214240cce9f0b06538a047c339182901ee240859480bb017416e935f011d017694691a910ae21bc436807b103201744ac83d115c22b4c4088faf1a4631c44d5405d80f628dc8d4886f155e4a344358adb10da2b5442b8faf011e0b741d894c114a6386402e8d2318f626dc1e895ea903346a44378a8100f646a44368857011e4a347d78a95001621ac40c83d12af20174636528d811e002c00496a692b3023c00482dd076231b40279649251920665448a8724ae289c4d9868d02c6475c52040918ad216d2047ccb92352215c03d82dd07620244947808f0767091c74f408f8766065c133800f011e048c40c83170ff64cac36f408f811e00a418b928d09ee1fec36f40918c22024240cc02302464a3203dc3b110520b741d8833f062e01ec18a92d701f602149788197001e099c014886d10ae4bd497f8faf09a21d5c3ba8819107a2044543481985ba0ec419f8317010a4b5c07d807b25e20c540cb886d25fe018440c82dd07620cfc18b808525ae03ec03d92f1062a065c42b886d25fe36c47d78958a5ff0b7419f831700f6003c16e85690fd54bc616e83b125e14bd642b8a949033288c4c4881892b3289c4d98a2313120b741d8833f062e0184435886d0d1615e44ac52f1a9b24bc296ed397062947e64cc8bfd23f1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c3fe87f90f46062c90198af033608cc166875d004e13720c5ca8103162e8c7b984af1a4e2a1c40688969a4f29dc5248a2d0dde29c244bc89719d121167758b3b0fd216a433c8039108a213c40088051f2a08841a448458cf2211463b4d239622291453d8af928ca2b3a63bd6f5167512be5888abd148a29ec57c8acf2f6e01bc25743f587ea3e9c8238ee30ad615a42d78679108a5d2a1facb3b2ebe211c1fa81e528c50fd6baf884707ea159c2af885710923bac2b5854906923f1cbdb8913174a0fcc630c4a1014e16e2489cf612e16225eba68a1487eb1fe42d5870081ef21ac13688e10e6e0fd402d891328da215c43787f910da225c5f58b3b0ad215ac07b96390dca27547ee875909ba1ea401284f100660a6407f94dd2fcd03de2b48b3b22764bac9e78d2d01ed225e9b0913b112e1d5a5f5c5b30b6e053c7c08f8f0d01244e1fa88e104da01745e488570ff61fe448993d316761fac2d985b705c24ada1fac8e10e6e09b42df855f089e1fac42b8beb25b201347b2805d07e92fae39b847b132a015c007819f014e1d743ac80332df52386435928d0dc223844f985bf0abe201c3f5830503325b745b7907926bd27ce36f86e1280a58e402e913891c31b7c370847b08f2115ca02805d28f921ae0288745251a56e44f9886b002e2fac37086df08f2115ca3e44af82c614dc7228c95135e26c4470956f095e03025d1cab7147e2c1c5648af31a4e2e8c4e2ccc11c8921ae3a289c510d531563a295b9002e2faa5f4c1a30dc127163a289c51d26003a5d1ca3f1aa629d24f9c9f3138a2e8cab9800e974727cc02e80510e8a4a340068ba29753215ca294ba3a8f211e483349f38e8a21ae02894048f330b84aa69484856b49dc730815112b219f2152c49317d23532136c26d10d64a541528a8284db0a941368c55150509b6136873b151a0a94541926b056a544c136874714962a1c53f8a65102a318469f8a80854b0a944da879904da1cec15294f91746597c4f94ba3a4d62e8c2b982b504da1d1ca864ba3854a21ac5e84799854a2ea43cc80390f2e3e3c5d1479990d63d72152c86b054a39ec3cc89592a0256147f447998f320a9473d857304da1d1c43594cb238a174c6914799854a39ec1368e192996471463b8633248e2e8c1f987989c330a9470c9500aa5f20a474e9028aa0331dc9dec63319d938661528e7b10d601d4a8042a5854a544c54342a59c3256145408e1900ba544c2b993bd04da1d1ca7c8f7305494ef670c926b00ba544c136873b10d6370454095851f5e2a549de8af31b522b529dec5731d1226145fe8ce125824ef270cc26d0e762a3454094f92a262a1c63b8a8b04da0ad4a8987471496299454a808d1022532c6308a7e856b544c70c82b515055006a008ac29a4f2b9c2a68ac8856b1524a898d3f056a54742e694f910d637044028c770c662ed470b80c50b26165431191a4856b21ac136873b29f2544c6938a85252a0ad2835c5b30b6e41ac0a7951fa90e1652a8ecd27150949aea7c8a8a98ef53e4545826d0e762a34a8e8e7b14ca09b43a38c7704da1d1c52581af2a262a1c361870b18aa2a0c2a6926aaa3b53e45458a8504da1cec546951d18aa09b4a898747150229945258a7f150e154c40a8c60aa3b2a0ca7c8a8b04da544c6d8873b08e255fc4c28ce12f2931de63b8a7eaa2709b439d886b1fe6016aa87ca8b2a1b29945258a832b8228baa80c9591fd31e647aec78b1aed31564358c55105131de5408a65149631dc54a42a5945e2a041528a889827299c54c8aa1182629327a2cfe9152935de427815110991e6601c867d0f322e9a4f9cd771519231e5738d4515851f669fd8f5d158d1e3e19e83168d4f2b643248ae68c3f231c572442794ca2a2c4f98a4a84db21ac4138829024a2004213802904da1f643538e74884f21ac4018125004e3d1430f862309ea109cb96878f1d2e0f12a7cc74110d6441a144c29705121f429c8ca711b3629a208ac8632721013e16e83b1246e0dfc027811525e150964308665109a1be42dc411fa93a009408f9424a9e3556442854eb82f621f421f54e38fa610bc3e748a18222228466454398c420ef4a1c418f8d96266c0c786f4a9b311c451a51818dca48348c054bb8786008c41786e52d1a0c3e16f830ea9070cecbf249e9a3ae27a49174f839f0644fa10dc8570b86086a7e8ca6d1fa218fc02f8a7ca8db51b4a41419d833a15c26d7c48929752e5e31a8dae92d3243c4b48b96a99b18e481754c18dbe11e401454bb8eea232aa58d37519b64a62a54c7451b0d40a64139029105146a616487d2a30346044174bc9a352209c4148bc9024a0fd203fc07f001d4e1e69a972c8cd319a49c3449d8dbe460c7ef849d2c35529e5068316a45f1cc4917549f867e173c7e354918a4619f2a47cb3b1c590c3e16e82e1061e51caa46c11b291710e421f828b0595520e4148827024a00a413790d71f9151f63ae937513aa2dd43c7882ea8f31cdca0286e100ba2dd436f882f2c721e3c89c54718e7e56e2a36c82728c32edc27b913aa70f19ac01c535f8dbe1b849ba89d525574a6428e875885cb093c36f8fdd25324baa11cd3c90fd61b7c172823880ef02fc060803d00ed32de65b87072c361b7a8ecd3750dc946ee16e837ea35f3b1454a4fdd8eb214743ae4f438f3a3d0a7aacf5505ba) (ReplayFast.packedGroup 6 0x24c46a86391022061c05e8a41145636ec29b89af135a26c44c489991c4a5dac2bb8b850bbe11942368007111a25e42bd88b2817b18e4408806f220226144c78c0917fa254c47389ad0bbe178c345868d1b7613f40958a5d064e004c05e90b9261a3f0c7fa48d58c7220442af8b3b0a9216a4124898517fa254c2ef84c111a916ae59d8baf0b56484246ac63910221f66719883c8b5f061c53b8a2d14de29ac53e8537102218e46dd92d3135e26b44d88a731312266471285770af2177c232846d00da0194003888d12f222cc2bd8a490b531d14749457b8e6232ec3be84c4886705f4049818b0abe2cec0c385670af629a453b8a2d14de29c45358a7d086614dc4768e4510d626bc4b48a488af705f4049818b0abe159c2a488d50b5e16a43ec8a8311da11c45748ab1147214dc0b1806f0af630244d6808d0d2116a62a485670abe062c049817d11aa03dc2d445af95a22bbc5239221289916a62d485af15a116a6a3d8977130e18e42d48a02930f348c4c38a3328ca2ae24c3d3ed19d23fb45204977955a5004567900b1b9a33a2476c639130d23560498a88895f4cd4674417d8126062c2af8b3b030e159c2a4826d28f605f421984af156628ec5628ae315f2200e674806f266912be0c3826d086651ec2578aad146a2b44a008dd1159d12be0c3826d086616bc2578abd148a280c9f645af948e2afc5c18cab1aa512be0c3826d086612bc31c85a995622d6c51c44af84da061c219947b28be12bc8138249170a15dcbb58ce90e823a4c3708465141e28642d481a31126254c4d9892d11da178c346815b01cd12be136947b130a26244a98a150bbe244c26092ea886751ec5348a2d14de29c45358a7d14f618e49c889af135a26246268c2f0736207a0bec0930ace157c136818b28f62cec2a48c5902fa1d042198a6f14e229ac53e86392672454ca1044338ace157c0c5809302fa21e43a086e10346200c18f8a9504da51ec59d854903aa12bc5449339086628e4518863922a512be1728a9888674ce446b96d3011a454a0eacc59217105f62af809304da3164bdb8549031637cc1ff856728f62a1c0be8a2d14e229ac539863921723a244bb89891daa40520bec56718b2157c049826d0a92062ca3d81d502fa10a66ae8a4a83ab159c62c855f150e024c136818b28f62cec2a48a891be618e480381d48493354c2bb94d9147907568a98df282fb5edc0be838f182628c20bed6d3284242e49f98cac8127159c2b485c30126312c43d8805068605f439d8741049212942148667007210cc0ea802709ba2352219c03916761fa47ca8c76885309b443d8c4b0b86157c2b3856b0b724dfc0a094db0d7e14fc3e691bf1a2909262b580350cc614f405385b90d7e148421987d482fb024c4da85c3012621ec11088050686312c0c5856b0ad205f412485af0cc635e2124c56b014e16e463086f918ed088601a81730cce52720bec74d0ace0c7c2af856b0ad21fa4053817d0b724d842528513083a1afc35b842925aa34b41bd91d882fb159ca3d855f0ad62cec3f485490c66198c01c81b92da631dc3ba8f9503462a1cb3f817d0442177c26093748443267c4cc8927144236f441e8a7c837309241f3838129460de2049c5c3037216bc333809318564a34685880706922cec7498f5c812706e433186670072170c59d87e901261cfc3a2874703c63d74436880504425df2049c5c301260b3643b8e18812706e4331866701261d3407b82cc812706e43318667007216bc2b5856901250b360c5855f0ace152425785670ad62cec63b954329ba528c77041b98b86062c2af85670ad615a459d854903720b341a4880510ee21b42578f810b724d84252852117613e06053900f029a5372166c2cd0372170c2b585690e8a1d1c7ae886d07ea16e47ec80a69ebb062c78e42cd831606e42e18b3b18564a3440383491d263c72116ce99157906e659d85c31eba201c1a481e50abe062c3f48017037255cc9468c2b0ad6318427f82cd045a068c0cb8f8f20263e045494f8f86da54b41e74f81951e5b845418a1513862a2c39187610db53d7639b873f0abe1524a874c61806a31825f9cbf30a2e455208fc11f1cf7050ca4e4d279292452232bc657148d2e8e2b3856b0ad22cec3f4824f25d61d647ee936109ba1ea414c909f0b7128463b4839b236d12be2d496312cfe12bc0be96e1142a283c4c48bfd1aa629f453390bd1c2916a62d48a33142228b22d4c5a9064e0c8c52745a994d20cb4524417d945a291c1028a30823f527408f817c87eb1294289803522e9062e2af85670ad22cec2a48eeb07ea062c5d185a90b864aec332949b27fa58a4b5245a98abe3bac2b385491676062c5d194450abe3bac2b385a90a922cec0c58ba32a5d16a62a48b3b0ace157c775818b1746349c70c85a919d93866400920b1009381e33b94409a4f159c2af854916763bac0c58ba31a4d1ff64d78a1512261ff2693c55f0ace1524ba689af142a4fa43fe8ba512252e8e42b885f10c2211cba689af142a1ff47c889139ec25c2a44bc5790aee01bc23194d92c8628f2074ca6f289e29ec07488459b9a48d20c5ce0703151ff65888abd148a391457c418b87ea3bac2af85670ad615a459d8549094a2114428885510ae062c2dc900f29ba244c54944af955a28cc53490611561062e430885f10ae)) (q (ReplayFast.packedGroup 6 0x1fcc4ff8c4d166613ac7364fc38f063f0a7f4d80727062d8a7f0c765072a06c48688b549d530f6c7544fd98efe3f0e1ec883e9f4f49240b24f8f8c8a53ea7c0c645264d276e60489db23d520b63ee87e10fca20b27bfc1730d793dee0a795409ee7172c2c9930b30613d762a185130cc6385a34cc6191a221a5c34c921e9e9f215c4274f3197b61faa152c6c3054917e638785f882bb0cb40ae4b9b90162e6a0d9c01f0365131e02f84c6843f184410f459185d2164278cc05f253d1aa619086a89d7f4ac4be54d238ad2348a67bcbdb19ed0f7640983dc8adf159c2b7470d8e1a5d8a0d0c2df034113f616f84fc981f15a4a1841018156303a077c79b0ead003e077800e80f301e4007405780ae003a029c053001d00ee01d800e8017002c08040ff801603fa054c00b0151002600481009c43002407f40a78012029a6f9c00901511bbe19686ee9bdf2ce43f8871d14b937362a6846d1c3937065768af90c6a2b7a46fc8df12f136b64068a869af32a247228a2e9aa7338cbb04d4580c247aa241ca8f15262994a3d8a95151a2a043bb848314952ac6558854d1559348e7d485b29a2b3ea4685d42f007133de30e90ea8cbf1e8c3d0865f007132ce7b98a809957174cb194c9d90c231841f983f125e906860e181a098c3218442894ed109d309e5678ac3153228d455694f71589304eb14953097e319245424beb8e3239aa5e1d25715092ee631c8ae6851710fc1458438975f174c4004ba39baa2c2a5cdcb2f1baa27fc4fe8b8f8c8631345fe919724712e0e7bf8f7b15512dfe2a58b7f0fe517d6330865d0bea092e01c824b1dfd2d6e02f8a9496b31cbc5284b358a9631d2599c54b184d020e0918e9f0c22020c13392f081af166c343863501ae56f24bbd5492ae90a2e1459526816327f40588bfd26190b8643d8ffc81af017c57440ad81120cfc2e680191772377406b8141166625dc0568b8f05c211f48998cf7063125de2af89771b812cce06b833f0b9a37740a08fe12ac602b258fd1570ead292631684f10eae5ec45f54a0380662f3a4f9c5e30bbe041c2228b58856b1e6c93b96531cc20ad46bb83f1084219f428d8bb0931f1e6c84793d90ebe1c040cd9200930f0fac21c449d893a36b465b4977867e171c9828b330d6237724b4ccb305f5258ea8583991e61095e12b8d6f2d66127c2d848ed801a127c8c148e782a22eca46bc05b0b563ce427f803891ab01443eb48c78b7e452a3ebc5bf20aa201c1a188848f6f2eb43824323945e29941918a808f332a2481b8a848b5f173458f45ab8ace171c051926e842b1c0c10a87d68af70b7c3cc456b8b6a45fc06944fd867a2cd2246c49f0e0110ce090826f06260f121e7c3471d7d0a86a6888268373204481740678e6e27ca025c0070b8e157c2b3856b16761fa402586e900ce3ff4b2f8345204221ec43c93690b52006485c95dd153e028c0dc824f04373f7401c41f58146199c2dc418b8e8239c2033c067000e062c5408a65151e5da452593ff1512157c5418a93073230ac3858741151611c40d792cd142a472c54a866519d9062e1368a8e80cf012c37480070f5607d45448a4b043621b40c580672425086e5408a650642159c54380070b8e2a4c40686a907a2086c4308f1884372a4c5408a6507321eac3748a95229e58143198ba283eb171c59d91b90b522a2405ec86d10c23c72025c007009651c4546404b80962a2405e826d151e062c00385c710da201418f928d150229945258a8d05561cdc54581af25a220a48a796d30706541a0c5c26d043502f6544804b14ca292c00385670ad615a459d87e903162a3c5408a8715262a34190880d010202f43548a8b07a2453c39b81f50dc20f3c0cb8117070107d639b86e1315e065c8b18e2a83174e84546417d8cca213205ed3a10b8e444c33288611786509465080c72939024e42b975e81030c845a6839903ea2852025c0070abe3ff4b2f8345204221e443d8af919de2bd457d8a7115e6295c38587371be22bc43b08de4800f024c544818b0abe001c56885491676159c0be85af15de291c8808c09135a2c4c29b84330d161a4c31b863b09fa012c05e8b0c8097057c5689101131625ac712898f162614dc0c387171c821edc65d82a114c616a45828081274e41bc7108f85097e2aac246888d016a3ed402542a185423d3c83944fd8316001c52385670abe2b442a48b3b02fa16bc5779101181226b458985370d26057c345863b0c6e262450a80bd161a1dec5a288bf09fa2c1407b947b316245b48b28b6089fb3e146a240bd8abe062c0038ad10a922cec2b3817d0b5e2bbc5239101181226b458985370d16262450a80bd28f6280c7328def160a2aac39b82e4817b10cc0c5855f0a9221bc07b8c5b1be5001e2b3855f02fa024c00380bd0eea2b0c40894010a92402c4d6844393324d1205ecac31022500464e900a800f152459d85670abe062c0be85af0866024c0038a390ace2ba429b855f167615242cd8d53130a262c6048bcb1c4a26b434586930c8a190c0af80bd14aa0d0c2d485ab27f62b9c46387110eee32947c290430f7902f629b8d53181226b4349815f0d16190c322898b12d638944c28bcb0e620c9cae08013097a41cc572844308c611b405e896317e24a045cd88d6817b008444e877f1975001e2a48b3b0ace157c0c5817d0b5e) (ReplayFast.packedGroup 6 0x29943b3807500b651ec5408a4b15060e649ff8cad12d201c403490ee81671cdc2e18ddf0d0e012c03a80b30b6a16dc3319361197a12940068b812d7a5a5a059c5c3100a1a1c02580c7016618cca4e86bf0a265052059ca6500ea3ff42e18ddf01663b6439b8a8115262a541cc960481675a5c03ac07510c2047c0598805068a2f5464e8c6112b257d429c411fa5fe01d4059886117aa327463096292bea19a408f42998ef6330a03ac0750166218414c87910f4e1e949e785398cd200e401a8e7a853301d40598861222614e442882990c961e5c3e185fb0071192e43080b3100a444c03a90eb0e9a0d0c08f803517e514e6a7680748a070a64ad2407590c205f403a441dafba129203aca8b10c202cc20e8c3b1526017c543864b150a01d45178805067a292c009951d22261c2c4e58a7f0d0e594c3a68a8d109a1eac36184930c6634242cf8e3f05b60b644c98997138225ac6b68d6b097a223c281897d0a7130ee5bc841c92471d84999441daca62a3443080b3100a444cb29892306861d3420e8c6092472a2c43080b322263a54b2989cb00be248c3a39213187618cc332951d0d86017c5438a850c96531a61dc8532c52047a491ca8b10c202cc402831f22263a54b2989cb00be1d341a4892300be21844e58a87016620142a4854d0aa62a143328c3b0b663dbc0628cbd0b2a2a0a491c6c30e9a09b45498f6114fe23c44918f6c9d2b2184b6989cb909e21341f88668883b0fb41f780390cd202cc29e841d1cbd192e40a8c9d14fd02ceb2985c3150a327453f88330b86172472785cf10c202cc91989671326272c74a97610c66017c5418a87145e2a34249864b0c8e168c04b91f514961c7c00984bb08ca412c8c451f583e652a43a28f59064647d274ac5c910c23a52919c0b3193a29fc2e48861189a4bfc5408c6315263a569198b5f979251b2059ca8b0b86172402f80b316be302474a8a8296bf20cc7278993277a5d82059ca8d00be170c2e785c91066393c547871127da1b0c5418a2f08e2124c2d193f312ce272c25c84bb2d6a02cc3d78b5ea7e711c4604957ea7db1b0c2e48993132e27044b589cf150611c424996b509721ebc36a4d5d9aba2992752cea5196d0b2e0b98439087a0edc16553cf90c24f3a9eeca3900de2b0a8faca93145e2a1c5418a4b23ea361c53253cfa9c219a44284d939b2637866f0929c8b43154c32580990b413c461ed8f10a74f0e7462942838dea0a0c378508587b6421298cd319103d4e4642f97a71c0e3452863c0250a7e13dc863537f924e338c17d87e51a994dce2df8e5aa6af18d44ff89fd140e313467089b3103e098c4cc85530b423954346899b0bc604b402288b306ae555a59fc553167d4d464328e910cd2213296ac79117311f1e0b9887d0f8e14fc9d8466b8cd64b5299ac7f317fe4a72997cbad264f325c38252f58aa65f242cf519d90ce4672978c6191cf94b561f7953ea18b06ec86240a1893e128405052bb8ca64d4295bcfcd28794a7e43e8bbb087210dc0bc926f858a00a2935c66910a5491e3c8873520e2219c91cd45705124e72911d223028e3882911c055028e03fa910c5bd094216ca90fc7790f5e4d5c88e520b8256039a903ccb50f02488a901c4710e4e1f845d08d51035e06c40d49063115622cc274857f097e01bc00a5201a49205a2627c7ef189e3c4a5f7c78117dd471639e82c725e61f4c43e942c98f3193c1ed884085db1b0c4e08c4d133631e4176881c98df05ec43e8c6ea3270e6491a4d859b0a15dc5c29192a37f068c4b44f9b8b9e3e6a8dbc5c92461466e722902d136131262e48c48a2ff1b8463381cb038633da7aec5c92382157c96c9411218e13cc7ae48e191c232da8aac7311cd5452e391853725425eb43df877f229527be3918ce10a6e18fc9878d7f080e1a444f7877f02b6452e45f8f84a2731cdca02502d865a004c4888f35205a3372639c5cf19e919463288c7297ab1d045ea4d9f8c6a367c93945a58926154c4b389930b462f6404c897e808f338c4e6859f0b4a329c023919a985718fc50a8a231e26499c754930d16c501f62df9769229631643a38c2b00f943ae4309212a02b405455450d1a6ea483284fc5cd100d419e9398a9aa087173466b861116ee41e4bb78433044e1b848ab4f6ba95e2d2a416c1a9105a227a3f6c7dd26e51ace4098a7e843f204c5528fb327ba1f7c2b086110fda2a7c4da882f104e087c359920d08fa1d2c219869d240d1ace308882f0706209c92789b5152e1584550872120865ba47b584d3064a1aca821c6110ac25204903869d2ddd3dae03096e903f2134c359d82d14cd087e308856123fa2ddcaa985cb0d66087c2ff47ed9f664f743088561102620cc3f6868720863dac8fe9061add2134c813c611204d3dae30887ed1ed620bc413822720c2299cc1e8383110e3a8460e842f034611f400b82332c49410e3438fb327ba18442b08aa510661f743f690430b2e164c23185c10e5a044429b8a9b140a27f4503863f12d633844d98cc9097e16840aa8011012a0344830c82f104e10ac44350438c221584b7484d3204f40d4c2b450f8a1e409a6bac5371aea1efc997902784f622fa80ac54d0af2203440f810f0aee206c27582631166350c47485df088a00b62a6880d0bc6177c00180e7005a13125eecbdd29bd404e0368db2a00f))) (q (q (ReplayFast.packedGroup 6 0x2e52297c52f0c6e1a2a856c7e926762cea84ed8332cdd41e61f3973f09a6589a834cc09189a3c4c3ee976a97eb1fbc5fa87bea01318ec80446c78d8e417e16c88f09ffb20a4372882721ae34b27f5cc0930c63c0a5cec2d117391ea644d88b711de224c22291fe8e97134c30a97748e0f2df409281212776136cb37410d821a043c060467fb06216520ccc00d1c7d038690680e10cfe158402f87eb03325b7483c8595110a089c400467f8b7e1d2c906937509b2038425185cd14fe134c2b0805f0cfe1ea454a820514ca072c0e187068f5306f40e38707805242ccbe8467fa41a4dd426c80e100be19fc94987590f521cdc9a187072af208441a4474b8b9a48349ba84d30ac2017c44286112f561d2c3f5882f0c6619fc8ee87590eea2a548a788431452229c7a24f6fa1b62a2a6dccf6f10792bb6b2c878307b236e230fcc5f0c3e1a9c32484ab15d927c6736903f141e254c2f187611cda283c5fe8a15131220f4420930d0efa04d45a2897313e2138c23584c493e327c42be803f216d2e0ea3d80fb17053e56574863915e93dbe5f88a869edb4a4c01b92989ec31b844ea86df25561d72425c84b1bc53c3e2af8e2c938f0e0c7aa484b90962852495c0fb2272016a193c2770ed61db445b88bb12420ac41cc8feb247e224a031c761035e0c9c4e38a1913da24ac93186d720d20a9c78787e30d8e11bc45b82ff00c6224a5b9c5630b26163c0438b729ebb1734308856119ae1e9c5bb977508ae2dba7adcb6b21393d3e4ed89929883022449b44218abe5acc9e4849f2a0a31040a7927908413c06bde90ac9d97058c19680be9d2b16fc72e9373009901ee2af85bf2a0a16dc0a7807a8b4b124c4948925139e0a0c2d24c878e3e321c8854e7b82e64ec2739c87b217138fe3ac875d0a3a13726f0cde10f791a1601b80330d09383643d8f58968f0cf47a840978132025c5a34b818aee118c5c04dd9806e00cc33e8f009a93449c6bf4d0b9ce6239c7a74cc395be2b047328ad6997b26cc7224ca18a3e39ca64ec701094216d442a814d1765322663588571ce63d3c6bb8ca10b5a4c9a635c857100131a604a80dd2cdd31867548be12679055e1ed81572a950a9e39882a70ed235ca069d83101a531161c29506987739b431c8fec984717248e047658eca51ac1e88c452c892fce2e18569282a16dc33397dc91db1cdc4764b818e6e1b7a5aad0b913973b4c958857b09b6127c1138d4892fb1e243ac407f80fe59ba4a2c5bf0e6e013249bc319039638342ca831708f64ac218cc6970631218631a863f26551e9eb6480fa8ef720443be864d1c791c5e38b97648ecb1584c0f946b09a6183c301924f2d5d1ac6358864b9d3e0f0432546b18eca1ac4635476597ba1be62cb86b188fa60b2325ce9f0396192c18d8697a1764ac2325ce9f0396163437245fb98460c0a2b2c76516a914a631b85290d1514e6525922f1501120e98f8a908823213442783f11f510b863348d0a83eb157c05985c3017a07d417086970c3218745da95050b3a46942ca42e1817a157c05992d922c2104422a8481004a4edcb7b899522ba54ec27f92d9082211548b080b3017a120401293b72dee07d443680750b863224a3d887b09060b8453e4483a5b21154b8a855f2d65104605991610abe170ca0a85b70cce521a170cb19157e2c14589808114c507d62af80b30b860b84a0a85b70cce07d4a4392f085c30b842af85c3234d0b8682a80bd0abe02cc03a82e108aa43c439f96b32d2d0b862e180bd0abe02cc0268f65093e4edcb6e87ea817b157c05985c3017a41544028f5d067a18643a6902303eb157c2e194150b6e199c03dd4872fba01ea05ec5c30abe02cc05e94150b6e199c34b948722c102f64368075017a3c7208fd2e71ea902f62e180bd181e031e95893c4817b170c2af80b3017a554c2ca858f1da21864a3385c30abe504468880750ff6470400b9489006a00cc063874d094a071400681f104521ea44a2875a818f157c81140bd8abe1154abc40b38b8602cc67a833f017a157c982956301121ac434b86192b224694a8240bd8166170c67a886d05c22a3c03a80bd293e016c0638a952fa62a4c2d38a21189a3acc91a8a86818f527c03a82dd0fd62cec0e1824f1f223e54c0b40bd8166031c05e96730b8647943cf879d0df207d401c40bd8166170c05e8cf4818f02cc2e18cf510da01d478e8075152a02ccb3985c319ea0b845408075229e1cfc4368b8314fe1c2c54780af0d0e2a2c5258eb315262a0c15589230ec211c47658a15141e286c3be877f138624bc45386d508221f8c49b835e816702cc063811f10da484c2418ed914ca4c2453f448380ea2a5208fc0c701660b8403a811f0e7e3c7208fc0b3151e01d408f8a7f229e58c4b7e8abf160a29f42b28a62823f031c059870b151e2a4c08f880b15162a045258a650ec23daa08fc0750d0e012c05980c70e9a2a4c5478abf160a29f4531808128f65acc32d85ab1eb63762063c0750b861a1c02580b318964a3440395b9018e3c7460796b2818f0c7c5478a7f2c624be4634876120bd02ce05985c31bbe1a1c02580752d2e08e4b8040b38b86377c54780b310da21ec343804b018e01d47378a6515022a4cb4b947b07324ffcb5987eb08f60b448df86e4818f01d439b8a930d0e012c02d84832d2e5acc3f5844105a2) (ReplayFast.packedGroup 6 0x35e06b8adaa8d72a2c5408a8f145e292c3cc937a933b5b044ce54658cfa00e4b448850a8c716642ca8e9f312a2f6a9b9c7e926e5517e4b98b44a89f022419d81c9063145ceb968e7522e61502a26d44117b551162e48bd4a83b16d4a0e859ca0a328bc5409051149551060f28d1ea87b1f4c13586e0981b072496d833d181a162c18c54318116614c014542fa9de2f6a4ebc9d714f950960438126a843053c69b4c8182c60cc464087f6977f4ac45df540195be16f457c447589c611d29fec5b3094252729fdc1bb199d3e96973903a96d752dc3f747078e0e158426d8b6b1f4946bea5b8dd69a830fa438380f90ac2136c7d2947f295a331e1238b6c8e0f03e438397d1048e350402f8b6f21ee0fa450187590eea18441c183d100be46bc549470796de15840a8814f198e3e9407c837b21ee134ca6e870700514fce2b08db6986b5cf461a474b96fa1d2c5ba53dd95ee2b74a5e863500be2baa9b2c90911854d1e7db8a90a5bb60cc2da50438386416277bd2dd0eb13b7e1228028990f26bc76f49bb9c8a28da486cef715912186123861fa5c22f3a2d2ca5314aa296c9138a5c88df317c324861f15d110a65598861155d0c9ea3490431e89083e32484930d86292c0d7880b085228bc00985a5190e0a9468491a300d611bc23382d7137e24344dd8327041d46662359198a56f0e949f552238e4e1ccc52c520d9a224582863c05b2fb23b442e490c7090148260a5949084332a3c1368a9284274ac4384848d27460864109831ca20b204c45850978eb2571c48c50539e865dc280acfb3011a20f27e8c71d160d3d269588f4881ab05bc05180d49ec7488c2db4f2db0ea60cc06a498790ce017c19b83a505ba30fc1f589871e5a05bc07f8e211e9361d418b4f3f850e4d924c3c3a5130d3b7e9868eab212d2a7654e901515313996529872f15b537c600694729b873b7c14384349b5b478ca5a4d498ac22a1a685c80b20a5330e0309511150502c640580b093e31534405876113e132864ed8d068b0f072c2c386e4993b213c42695f51f5132263c58b89a7d2370a46fc3a505ba0dccb068fa8888321dcb5487cf0a7a48321aac80d1dd2207c2ef85e304c6139408489d881eb178c1aa884081d75164585409b87e60de4123837b01d600a426f8ee101ea11045c38f271dc6017c094875710521e2c42b885b10ba2e244178e9f09ee1fac58e8b3b0fde281c4d9809b15e62c1c57391d715b1026e5418b1d1dc21fac59d87ef13fa33844ff8c090a920de4123837b01ba15dc2bc8061013648dc18b88df06a2072423892b691bf018418b9619268e073a04dc7ef13fe30242bc89fd19c2266464480af15122a1c54284970c6a49542f091050136237c2624c89b1261fba613cfd114e12e26414885715212c7638586df16392e1e127824701ea03ac268802896f709b45484ac39bc62a2a4d4c7011e7e0b9c3ab48978f3220f23fecb8915251f9e21785f7846208cc0f281d289ff3d24736445d9b7203ec2d340e981d21cfc22e40e98e7e017c03a879b257213fc38181e501d21f9c2d787fd068e3b0454785f71e561c04a3380ee8bef20cc727805f0f361c042448c89184e1e6c380848900be17dc5628ac3158e18d45bd45f79066393c3cd870303ca1c04244805f112e18cc7e68ee307e600e466d85f70ebe2dbcb59836700a658642388d8f131626244b58a15151226a45c383992411225e2cf8d4919c6225c6f84c8995be37045678f631a91309e569880d19852e267328a8a8fcf017c3f38a86901f0f4477147e78fce01d439f879b25721c0c27f81e501d21ff402f880f2a3a1e645408a8902c61a344d689990bbe130407747e780ea1cfc3cd92b90e02122438184ff03ca03a43fe805f101e28cc51b8a3b1472291431a87e725ea28b23f3ca390aa618d424480ab151e40743f34897935e36ea407cdad15251ff63808ca11a1511763cd87030e02017c3ab94670eb2009c85240e98f361c0403a805f1912123459d8fa92a763b8c5c48c9d17320f441fc85c714fe1174abc83231526203c168967101d21ff46568c271312225c2a693dca7db1d8457853cf8c3224d29a8c64b0b2e11f423d910f2b050b8643293511d221e5c17053cb801e00a29dec087282d4eee0dd8b3aa6674dcc9994ec59bd23b129dbc7431a714dce9e593aaa66702249d581c52a454cae0378d1aa64f127c5f952ff8dc24fe436f937509de58e474f982c91c3238436f86e100ba55f4a5848e18dc227543ac879f273a238297cc2690c413dee24f87090b663dec2db445d8fd62cec22e84a30a321d5a979d195055941e69588fa09eb70cdca75437f848e0dfa667c335199d2e5697990791eb6134c26c94d7172a00e27add2eb1eb54bce5b782e309b63d6a67bc6df0dc211f40de81c719ee00a2978c49322594aae1748fb715122a04637973ca11f52fc3ac4b6590d2423c5b2528d90d21e6c9094b6590d2484cae28b64a4672a343618ad6a427213ca73884ca41b4a643ab51f58e864bca8eec51b25321b928dfc5371e29239e1b488e6a34f0d0c7a84bc1868a2f028c4c73d25e5429e22390a6a27321d469e5127857e21f40bd8e830879444e964867ea1e352b466390f7201e2ed2877c38918a543ae46880388b0f16342c389368a17443c18a831b063e018428587f2a1b70bbc72c4b9581f2)) (q (ReplayFast.packedGroup 6 0x264c6718c091446363c8cc857895cf31e49868b4495cb3a245674809868a29fc1748e732612202203dc07b1d29282e2af8e170b6e053c5054ae3950e4a7451389b323ad2b4e4d789ab19c62ff47838daf253929be7378c4894730d247e349458abe1fac5b7847b0e6e16fc78c894492330a3c48c4a0b814e5f7475f467990be1cec3c88c930f422e9c70386790b5a4cba3d0c85f18ad19662af85bf00ea017c32c87a10f4600e47d490812a0a4b6402693611ac63ddc71694728cb301d402f93651196196238bc77526ca1c5c465c4f10ead1c5e03a877500be196658f8c948bf317e458f908116cd17e603a805f192a4b6427887572e7e1e847d4803901462ed22b6d1a510a9115e16f933a86234ac4ad8856d26d610e2182c7370f36232c79594670ead035e06b8af482ff0b743d3416d82da013c1dd94af29ca44e494d8d3f19ae20bc90491f11d3e05fc133824103e20a3400b8365152a0c144588a23190a5b3c548430594720c42146c337141505fe0b683bb105e20643258e9f19ae013ca7291391a7e05fc95887590eba1dd4b8d84570a3a00e4afa9783051a0c2c1828595086a055494885c11f5e17e49f28a948bf3288c51389cd13661a3432c8af282ff05b41dd882f1d3e1894a72804f19ae47c4a579139253634fcae585f902fe344c18f8717152a28e4a3a88b09473112c5dc8f948e2f2a54188c31125f62bda188d1f125f62b4a0bfc7590eba5c6c28e817f00725e0c1468311086917e6a728d3f0eb21d74afa9802809f0eeca7291391a7a4a6c69f82dd19ae56b474f82472a06013c20f80831a2505b6a72929b227234fca51816d0756335c2fc947715d517e689c8a891a7e4a6c89c94e5295e1c5ca51816d0756335c3f789fd17fa281c4d98aef1d3e094c5748247140a389453789cf1c522b9c51c8ae30a6e1ddc1958f810f7a17e414e8ae528da409c0e3875095d32bd45208b071f2a2ba476490451f0236d476a8b178f062d8a577cd3f227205b4a72929b2b5929be53890bd1ba6335c537416da9464a6ca5791391a7e05b45778b1714e242f46e98a6e962f34fc94d9139295e1c5ca51816d15de3ecc3f789ff13fa281c4e0892517fa26cc58b8af514822c1c7ca8aa515d230f49d6832b1daa4114169901f04a652cc74f946315fd2c5ea51816d1f664052577cfb315d72bdc569d3db161d05b638b80170c2220bc69e94e5253644e469f816d204e2b4cb3d4ae38756335c5718a390a6e4732569c3bd085e10ac9b1415982b2250238bd4af29ca44e494d8d3f02662a3c38b8b1715f62c3457087ef140a27f44b58ce11c4649cc2318aef23fa15843088b9520c11c5e69f813317f252a4569929b1a7e1c5c56e8b01244e409c0b68aea95a7539489c929b1a7e3ebcad5816d204d1c5e3bb8d3f1baa1c5c10f88110756335c56954a9a2724a6ca544bf9a53644e45fc94a995e62c24adf8dbe97f352bc3bb86cf22724a6ca54865917f22bdaa54c77729ca4a6c89c8d3f13422b743f78dd313fa2b4c5fe86112b5a087c44b5463a53634fc813882f0ea20e0c60e847d0dca068c9ba81bd09a22f6c2cb8061306207042fd5015a946518ca5794a9202952be94d8d3f0e16409c79b54a9a9ca44e469f81c102663ebc6ea8dbf15e5528ea728a94a02b539454a91391a7e518c3f889fd17fa22c480a844b17731ddc5dc5463a53644e457b93db95d6533458452fb8fde2ffc80a4ec9961e2bd45748dd3162504ce69e94e522724a6c2e092fb1d3e188c30888250d023b24b159637217258d454f81331b7d1a0612396bd1c7e519c26b86811c2d4beea729139253656b4b3d8ec98abe3b24417858f0b26307423b84ef30621d740cf87ea9d934bec74f862324124f6c96798308937126c76453db8682157c06a92cf306638fc120803927b616d297dc61125f65dba9bfc3bb105d409ea72913925361b8436f847d08f630748138e3f105e099c74f4583a8c601842c186e5105e068c1c188dd91ba1fc29bec061299d34863118e9f0c222dd4a618d20a413188c74f8611048a066260cc329183146465ed8592a12f2b7c56b8adb18be378c9be4c198e5206bc60c413f827e051c06c48df8732464417d41158672218c03a8c3f06e6237c90481149cf757b429e853f1cf600e2615c3990c7e4dfc61546fb8df6425a9bcc5370c7e4de2a4fc77d1689526e4378bd092df11c44b75365963e4b628a6cebd002939f696c914d1cf9447e1a3909e992b157c2df92d91eca18b21c3c16308e21c8c29b8e45192a26b44d5806d1e062ff43b183869493116c9b249458abe1cdc71696b3261611ec5248123223e2512172c23905ca2f6aa09c9d5282552464058dd0a913058c6e748e79cc2239c93b536589365dea6f6cded1a9947c67d98a94a053209c41481251d3a0f148148269259e38fa8eac2dd23e1469601b80330cf93b2e09183c3062d255ebf1847d1f41030660e91d4813b058c1968ecb013a0302271d3651fdd11d622284e312ae11d28a6d14d13294206840899480f713dc8d2807aa8bf173419f8c40a38f517c2624681a38e1a02a40c5bf0abe01343f58995210234daa3fc539151d51f60448e9f104a51e2a3dcbdb0b2d206640c8bdaa1c7157c8714797806e1e5c8d44d63804e358aa3cc33b2ad131060448c412a422f6aa38d46b151151b641782711d3d) (q (ReplayFast.packedGroup 6 0x2f540598369052e28e21b4c1ef0202170c5ea80b30d0e012c03a8a952e2a0b7e2e18bd500ea5acc5248bf283ab153440b8573020201d45c18a95133e07520f7c1ef150e153440b8573020201d45c18a9506d20b7c54286492ec2264c671899903ab288c0ea43698202383473f81ec860b0a244c242df8e6e127214bc73718962bba108c7372ac2084437041ef8ae624aa0f6ca65145e2a048c98a152e862a120cec10100ea2a1c40b857317062a545478a8b17e21d847368a0f0a9a0a220c5ca85151619244f88a4a822b07b40f782971f2104062738a8f060a040402f8a87033a062c08a8c550f4104561828101022a18cc0c5819d00be2a1c406854d0ae6205c3fe8eeb0356501416f8b3b0fd64ac41b485bb0b66171c3fc8d371cf221421b4d36108aa476216fc00d03860b7c7bb8fc9004a581c315833f062906aea47824f294a1d6414b81ee822b0da4057818b03560b74080811515120c14273805f150e20342b9856d17f221143f58383167642b450691508adb2a241b4818b03560b74080819d00be2a1c406854d1b36058c4d78dcf13120e0c2bc80610f1e2a34257c6ef14950da6517818b03560b74544810100be2a1c19f89e51b7506ae18281011dd62a24273810100be2a1c6dd880d0a9a26bc4d68989189a26642bb987b0bbe118c26091d88317299418281011dd60da41828101035615b40c541ab86d2263c182810100be2a1c406854d151206ac2e38a8f1bbe062c5d38a8114960b5c16a82d3142a285c50789891c4a254cbb584af0aee462c15387a88357040402f8a87101a19e20c5c98f060a040402f8a87101a15345449331174e2a042e38a15142e28641cc818b1bbe26244938e2513662a3c9ff8a4b05f61c6415581ab0a72462c90f8d72931f139c080805f150e2a2c5aa8a151007378c54744e7860a139c080456da7223a02273c85f07e31e2c64e4305950a0c141b4c19d15190c16544810100be2a1c9398b971e9d0676080805f150e20341b4819d0cf20404431830509ce0da42b98bae860b0c14080805f150e20342a688170e761ff4547419d89ce0da4080857319560c142b6836909ce2a240ce873b28d506762b6857309ce040402f879b07e2067438143058202017c1824679950229944018a2e89cf139c2b6c0e90201139e0808eeb0ada040433c805f150e20343cd84e70ff61cdc4c747a1902e20342b8c54d0ff9139e080879b09ce1234380954f16563b8a2b6d75f0201139e0808369100e0d242bd879b0eb21fac381819b16750fc602f856d0e0607ac9d1857086d30fc408083690f422a3a1b4c7ab0202017c543880d1772218c1b487370e7e1fec5fc879b09cd0da608083f101d21e6c77187010e060da464a8fa905261d6264ac56d271d2ee61f89277020106760ce8e8c87e304040748bb902020fc44238b2b8e062cac7464bb982020fc442f884710c6017c543880d0e6e1cfc3fd898f97f2139e5dc880d246a61ec273838305ba3bda1f8c1011cc204040a883f12042519428f851b131d0fc60a88101192a0fc401c851b01dd32560a896292ebe19f2422c8451b75324e6bf90012805139e4068ee9103e33a4273960097f32ae48738ab49703153450a8a0f143226244a989b30af2178c6cd90f5007e01ca144cbfd12a62104144883c925f18e45fe895310824c349d685e3026a2502144d30d0bbe178c09a8509128104062b9810105120d564958a8685132a2454a83551442313431c854d1332289c4d981010d9e0a221aaca89152a18e42a68101102e0d54497857708c65aa4b6a492f951204041aa854d17011c4601f810701cd0d5654a86390a9a205c2b98b83130a254c0ea42899b760d520eac5df09821f62080ca89152a205c2b98b8302022a1c2a6863903aa2a2c546856f0d8641d4388898513123aac729876b0eda2ff44a98b6110824c342f18135168907565448101150e24bc14481d4977328545aac9890adf3a24545428990f21cec62c87891a621f3c144942d03d6066c3ad41d596aa2a5431c8a15143226244d98dbb1e79040640b857303aa040402d856f139504062b9805b03aa0404545881717062a14a158a8e8adf016c07d873f0ade1fac95890ab249d075649785731516205c5c181d521ce2a3a0eac0fb03aa29fa497ca8b15122a546498a8717f228644d98a0f125e28544c4857301f6453c53f8bb9102e2e0c23890950b4e47b42bb857f0fca1544540838906be41b41ae4c9397722a5440b85731706153431c8a8b1d122614604898912a626b450a85e30d1a39b440f812b04c64c349624bb9944231345fc8bb9150d2fe640b85731706207c02d80fb2bee0404c3d4bb9902e15cc5c18a951442313440f8e6d04c6289c4d98999144626242a686390bbe178c27281091d1236ec4ec4bb59442313440f8a2306a60d5ca2c91452cd12e9e5328ce915012e561cc8a8096f32d3c1d282dd141a5b0a5aacac3151d235e46b8b54895f12bc5434aeb9dd6174a448ca23144a26244e68e250beb456c87c8c2e87974bb4011948c8237046c0c24259952609641e544698bea2df21e5cb7914c909665ca8a9308d201d453f826d04b250141e58a9484b301d454a826d07960962234ca9308d22a2c5418aeb112228ba5caced915252bbe706873718921272575c86d0b9e01d413691b918e62a54968971495d3) (ReplayFast.packedGroup 6 0x470c929870b02463d649a1805b0b4a2a1c6d8811f142a285c4c48ce3139a38940c486492ec1062656d8ad9146e1ddc2fa411f8ae6012c0598339020221ec091934300b62a1c03a8a95102e3d6464691c301221694929870b170648d4736838304c6047c0e5828b02f200a426f818915b62b6451b8777112236d441f83d1304e2de453f41898ae6012c08080b323860ce443d81232686016c6d88a8700ea2a543248d5303a9048e5458101009602cc929870b2386323419c8091102e15cc03a8b83152a048c5438db11cc648d473683830ec2290456d8471196219242bb86c315d22614936940c824702cc048804b020215cc43d805b18b603ec8e08c8d0672048c08f828b02f21a7c18896c30db25b9a091c3b717760ee4b0e84d31df61fac2348cf3006657a4165411f863a0c541e592b08167012c2b981010246170c0598a8700b64b6c4e540b38096024408081230166170c08f88170ae601d45c18a950a9a067450a8a17141e26244878e2517fa3a2455a8aff147a15dc8f5918b08ca0194036818925b6301c57e870b314636d463c8fd926922d8a0c4caff156a346452c95f1065a004c66e8da1031230bc4478a112692241c3bf8fee833b012c0488101024602cc08f88170ae601d45c1923530f60e0c7168f552aca2cea091c10100ea15cc091811f102e2e0c545942b1509048e0488a8e823f012c091873723ce501c08f81818af6448208fc57306aa048c39b811e82472a0440b810100ea2a54048857300b62a1c0918a8f020201d402591e7152a06ac53f97d32d01048e2a68a850c925d845f097d4823f040403a85730096501c40b91e717062a542a6933908ba1dd4715934103d503d68a78bc28123012c40b8573020201d45c18a950302016c543854d01222f549d987410b864ce422e87750881029e1269872812315cc02581010302016c543854d10ee31cc74b881700ea2e0c54a809118860ce472d91c303de267c50a8a23246a0e0c08f8f7500c2029c8f581cf130a0c547a982d114fe23c407a86492465047e01382c5253e07b41e88e2f2bd9029e506838310ee01d454a91510db229fc0bc812301ea10fc31987cd236102460538091020201d402581810b8615cc02d8a8710ee3a5c54a88170422067408f8a7f15022fc4a07419d804e3b1a08fc2dd1d2e15cc5c18a9525ce2f3c9cb82472c9e0b2403087d123d61dd44c28bfd08b90246025810110ee3a5c63980910a4e14fc0ce811f020201d454a85730096060402d8a8710ee024429f80a70a7a00e40948527033a08544e182df1cda283c4c48c731d2e205c5c18a7f0a9a2a2c5178a4b151a1b1c8868c2e85bf012c080887718e63a5c08f82150202012c43b8c7303020c8c50782de8647262408080750ae6016c543854d102e2e0c53f8a8b0d8e1db46178a2e85bf012c08081810ae6016c543887718e63a5c40b923507063d547594215809604040c080750ae6016c543887718e63a5c40b8b83152a28545118e6d246a0e0c1318f5514fe453c07596690b4e0e4c63e876b162d06760258101030201d42b9805b150e205c5c18a95033a07bc10a8a23261a11743c186a68123029c048804b020221dc74b818a8123012c080818100ea21dc400857300b631cc40b8b83152a1dd43e1809108ba07bc511409185be00d433386bf02820244b5242df8072198c8ba40a7806652fc025810110ee029c19c8e5b057e1f540f6c6b50a7e47da053c033006e012c080818110ee31cc0f685c3014e2cec16f8633282a10742da42df820201d40258a9505be38b492f42df8ae6016c543854d0096205c0808075170628844cc85e31c5a2ed453f40a7806600dc00680a7094a31dc2db41ed83da0404025887718e615cc0c0805b00ea1a141398033150e2a540ce82150422149c8ba4215820201d4025818110ee3a5c04f857300b62a1c40b8b83152a07bc50a8a23246a11741318a8b0ed611c4abf898b12d62a0425c934d18f214345b14211820201d4025818110ee3a5c04f857300b62a1c40b8b830ffe07bc50a923507062a2c2a692a7196107be5aa8a8683db040443b93e30fa106762a68e6d187228520c5c759283e1f5208ec0390a7a198ca23404b8202062c43d8bc10202062c43d81ef00ea205c08e804b18b63c72025c11d0202062c1ff81ef0ae601d454a868714ca081453f80fb033a012c625874d264e5aca08ec1ef0316040408e81ed150e15342b9950e83db15cc080818b10f6016c07d92310e76170c3c48d311b8a05ac852940b1755062e2b98101031621dc1088e190b8607b4543805b0e763f4c3c48dc5069205ac10a961d06ee4cb4a9242118202062c43b8a6503de205c2b980751706173c9d090d500b6027c5468a8b150e1b0c2a68b95103e285423888fc831729940f788170ae6040403a8b83152a2a3c10885cf01660b7c07d8a8709fe062c507834717fa484423797d485bf04040f78a65042202cc2e788170ae601d45c18a9514fe5a2c8648347144248447c4805b08dd084640b810100ea15cc5478b830646084407d96d3151628bc3b0806f2115084640b8573020201d45c18571150d07be10881ef0202170c5ea80b306d2383419187450d0e012c16f86e114fe068c4968a64842304040f785c306d23d442d487450d0e012c607941904221bfc829943722b90da60f781010b86))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c03385cd10021c2c67a8a651ffe2a0495f8a4b1a163dac3b5876d01f606bc546819d1512201418f8833024730ac85c8a8514fe157c9e48123150e089c2528b5d0cfd048e385812281f7342c03385cd19ea299495f8a4b1ffe2a0407d8800833b019c2e68cf514ca4afc5258fff1502200412c809f1a1603ee39d8a8f0e6e020454540679506012c549825904da2a245478067033a2a2c07d88050b8e1e64542913d151a0f3c541804b152609b45478259151214dc5429039150e139c87440fb9506012c549885703722a0c0258a9310ae2a540ce826d151e0964544853701f62a1c046868b198215ba07dca8300962a4c4378a8110ae09b4547825901f629fc46b8a95151214dc3cc8f82833b019c541804b1526067442b8a9503721cdc6778a851256012c12c8a89152609b45478a8715a6475a0dcca951506012c549826d151e09645448a8d00b62a1c04681b8833b2a0c0258a931d9e2d7a033ca8300962a4c1a3806710ae06745af8a8a833b2a0c0258a9300ce215c0ce834504b20cfca9786cf1506012c549806710ae06745438259068e09b45478a890a6e13fc81c874d17522a12033ca83033a012c12c834515260d1c19f8a95011a019a0f6ca8114ca29fc8a796d318890676541804b068e096419f84e714c903861a38a4b068a2a0419f8a650b9a20040708a930422017c0ce888503da127454541ed867e017c2b08347217207b453f419d80be2a546858877151e020454581ab033a29fa108c34714960cfc5328345150203845498d0b04222a3c0408a8b05ca4d7a070cf9b01c20c9c18140e18c220382181c3470b9a09b46358a95151e0c0c3ba8777151a11be381842792321d62181c5cd100209b419f8a65068e292c6358a8b150e2a3c39281af063e109c1c1882508de4a3c5118927259a4df4181446f8b9a2004412838304da2a3c1a38a4b0e4a0cfc53281af18d62a547cd834515020c7c87192d900c2118c18192cd1252252c5118911229211bc53f4427867e109c417920917b6188c74f85cd18d63e6c3f586810dda120433f44279f362a1c1a28a81068e292c1368a8f151227a45424327868e0cfc7b040e18b9a15842c9805f068e0d1419f831f04da335c1c1924f30624f24b69832701c232442134067952a29942b98a4b150209b4547881704b22a246dd89af136226dc4c48e25114e51fc8a4877714fe2a3407d80670ade2a1a27fc347067e29941368a8f102e09645448537100217342e38a83150a139c5439039220e2a2a273c05f01f62a540c68a7e88df2a041368a8f150e2a244198efd03e6204475b81d708421c0c3ba8db8842309b4549804b150611bc52585cd150e342c9cd909f100239c4540831f067e21dc54a8a65011a2e9c50a8a0f124e2ff44a9821119d606bc5454211873225a449683030fca0b542f185df1bb6041c2848210893b09b4549804b150617349cd8a81213e0cfc5328399100221dc7388a95063e11bc5258d0b035e1cac695876d0ed61274543808d174e25a450a8a0f0fca0b5416b8927259a254c4f98302893b09b4549804b150617347388a95213e0c7c9cd8a81067e29941cc880108de292c39581af1a561dac3b686cf10ee2a246858561093a2a3461590b9150a29fc2d593c9297e12945ae9112894b158412682472b3a47ea24ecd31123225f2237c747223d11a63678a8100962a0c40b87ab08d22a3478e805f150e378c50a8a1919c626cc9398e45150a17e451744698e461d843d586871502342c40b8469150e017c442846f145e058c24e8a4b08a229945a58c4d1371127629b8cbd13da39aa237c04b1506342c2d780ad1496020453244698a6e1d843438a8100962a0c40b8de3142e286471289b322aa39148eb8a4b145e43f41a380e923bd11765468b2f0cde33545474441901626bc50a8a23300110763f08442882f381c7488d1487db1cd4838879124710f2e26188cc86ef295402f8a6286db20344cf8a15249504be3d88299081a04bc20a41438a7a14fc43e95cf177630dc0a18179192e399a1b4c33320ed0d5629b8f82813f027c12c432d8f463ea2191c3ed07de00e420b919c86430b149d84311803e14a483787630a6a2fd4345869304f618ec0b18eba85cf281c4d989fd17fa3e3a16fc2c72a110b2e387932524526062154c87d23e908560b08dce8423472c5078953101621041ed930d07322b9c46188eb1d16178c3888cad05ae039a0eaca950332205c174804b150607bc31987991c2e013473e845509ee1204046874503aa1f5a0f7c19915020e6454a880b1512522451741ed8e8208e20eac47b0ac22a54b59807c83332a0404fca8d023e07540f78a8703da066404f8075152a048e1cc880b1516292c0d78123239507be2e488771cde20020f6c11f0b9249ec0eac075228e066608f81990e8a33da0d5d0c91a4d066608f944500ea2a541028a7f033206769f98ed0833301d454a811f288a081453f83990b922a1c0cc86191a2258143198649150a385ca3396bc83332a541028a7f05d2205c9858b6f1e62093c0cc875906da458a0c4cc791b6a22fa091c3210d86285450789c3124e27345fe926305f6481c63c9280823f012c54141018c921b0c5e58ce112a6468cb2c9847267a177c24a91c68167336c173409185522842025c0910096040403a8a950ae602cc19c8c8d10f6) (ReplayFast.packedGroup 6 0x2b44708a92815b2a24028806715022a3c5258a2f015a1cdc8cd40ad82462a2203ec05100ce09b439d8a9300962a0c8db805901560d24623879900f902ae39d8d311232371472e85bf01662eaa04fc289141d01f6136805100ce2994549804b150646dc5448a2f15020d247609491152901460338a2f00a2027c544807d0f3202b4547826d015631645498a651502342c6e840ad813e2a240338a2f00a202b45498ea71502058c03e87990a6e1a444d7898901c261742e992db3121038604f807d0f32019c5178a89150a14dc02880ad15263a9c54081630d2226dc453873f2882038460680e910ae2a547a28ad3150e1d2c66b40e980a202b454980e10e7e441a070c051015a2a4c753809f1516038422881aa81c3014439f807d289a027c3cc8067145e2a245428537015a2a4c7538a8102c61a444d58bfd135e338c4d68857152a4c3c7d8848b14fe0174b598a6501c22a1ca8e92571022495444f83d9012d0386308924e815b01f4542809f1512014439f80ad15161d84234872325722a5461d89eb150e1dd44d440ad80962a0c0288c0d14ca019c04f8a8900fa2a143cc873f002e02b454a80e1068635646dd8ad3150e26b48648a7f1a823ce401c40e194ca342c5178dd1150102b6074805080fb014403e80e9152901f603e80ad1016086203ec833013e2a24028873f00ce28bc0568a8f04da02ac62c8a9314ca2a04025839902c62a0c2df855f00fa095c0468dce815b20cc04f80510e7e1eac46a8a8300962a4c0568ea7150102b6419809f00a21cfc3d588d51506012c549886b15162a240338a2f015a299402e838714fd02b604f8a8900ce28bc0b180510e7e1eac46a8a8300962a4c4358a8b00de14dc76b409f80a21cfc0338a2f04b201d4685804b152a2a0c2e491b71892484496d8a8f15020c7c532809f15162d3450d88a702ae09641cc8067145e2a3c6858a8b169a285449394a1141e2ff44e1876100962a0c03a8a9503ea1c8c5428fc11fb206a49878b45111e42dc23386d4813f014412c804b15061cfc67b405181c20144544825900ea172493d88171e3a469c5a3819914c90146070806700a22a4c05680fb0b7e04bc532809f03a904be02880ad01f62a4c0708c55118e048e5458469151d03ee0338a2f015a2a040b181230d0e1e6407d8a84815b048c3438c59015a2a3c3cc8a85203a5d82091c0511526342c3438a8d0246316454780ad0f3254748178b5a815b0d0c07085bf015a311a091c05115261a1c070806702461e642df812f03aa477c19e8a64825f014454980e10d0e048c3cc85bf0c6654142448d0b151a027c62a88c71516424454787170791027e54080511526342c0338a2f14ca2e9c04f8a191ce226cc7228a8e8247048c54280e10b7e019c5178a8102c601445498d0b0d0e373c1cc8a65067a315432c91de8247019c5178a8102c601445498d0b01c2166ca8e8dcf0d1a017c759839913562a545328bfd24b65f54a56876480a31a1c0708067145e09b4028879902461f74a8e805f28d22a5454093171161048e091929b01c1048e0338a2f01c2014454286870f322a040b180fb8d1a354c4d740e19506016c543804b04b2038454080fb152609b45478a890a9a019c51781b91c8a215c4d78d872e9903ee0258a9304da2a3c12c8a8900ce28bc3a289c50add03865418067009609645448a93068630549288aeb01c1027e3a38a8f0e8a2a2c5468067145e2a0404f8a8908d2058c29b8a9301c2017c07d80511dea2a0a07dca890f322a14a8e8dec81c31d1c547874515162a3454a81b91342014454240ad8e8e1d141a18e5f182a3c72033c0670b9a03ec07087fb015a29940918a81182a4e6443c812f0e8a484478e412f815a29940918a8100ce4e6454a85cd025e202407d80ad14ca048c5408879151e03843fd80670b9a3054549812f0e6e2a2c3b0820915124e6454a81d126f22a120e8c5cd0abe5acc24f86fb1ef504be03380ad14ca048c5408209151203ec43c8a8f27322a5407087fb0b9a30545498a8d1e3a081453f8e8f128a2a12056c067015a019ca2f8a8b011203ec07087fb0e1617343a3921109fa2a3c5468bdb0d864c142ca947d08c62a4c685908682470ffc07d80e10ff6019c2e681230e8a1d1c9088a8b151e2a3404f8a8908d22a4c42b8051152a2684542412387fe03ec07087fb00ce173409187411f8e2a3c546809f151204bc42b8a950eee14e44f18bfd1dfa2a1c0e88b76825f2a3c544853727fe292c1ff8a931a160e646748a1714363894453947f054e2fac60b812f0ece0a52091d3ff14960ba4070870b01f6019c2e68a8b03da06bc5498d0b1ed602043b6876b151e217c43b873b152a2a240918a8c81c3019c2e680e1100d07b652580fb04da2a2c17493ff07fe2a3c1558857035e07b43928a9510da2a2403385cd0e9a14dc7ae8421150e2a146f0877528a23a7c5b98b6f033b3e4479840819a16020207dc19d00ce3ffc2e68cf501f62a4c0d5cff3054240a207dc19d1512019c2e68cf514ca4afc5258fff1502200440b80fb151a08443a08a8f044e20cc74781ab150a251453f42278e822a3c6858a4b15022a5467486a9142e0f447128dcb28fd084607d8a8d1a16019c2e6880119ea299495f8a4b1ffe2a04545874d04222a5402f943519da2a1c53f8633082e2a1424992f48423)) (q (ReplayFast.packedGroup 6 0x2a3c544805900be2a1c5e28a851cfa192ca40405984da2a3c0038a8d152a1ddc0288a4b0e32205c12c8a89006a019c51780130a6e018c02c805b1cfa1f849788a8480c7205c12c8a8904da2a3c29b8067145e01445258013000e2a3454a87770e321f6c89680f709262a1202dc81704b2019c1368a8f152a00d40038a8d00b239f454287991c1d016640b8259151209b45478a95000e00d45468611009702348174035806a0144541804b15260164540886f16bd01665418067145e012c12c8a89152609b45478007151a0144257403595162a0c0258a9304da2a3c003805b04b22a24543854d151a01445258067145e1d34a8686ef279a2a02003c0511496019c5178035000e2a0403e8a8f00b21cdc54580631506012c549825901262a22031c0590e6e2a2c0288a4b00fa2a3c0038a81006a027c0338a2f0b7e157c1fc81f5151202b465e937b1526253c319906b29ea3b8c24f96b3229d016603e803500b2018c54185bf0abe020454481230179020601a8063150616fc02c8051149601f454780071502019c5178687197a02b44a78a9329ea3c3c635914e80c701f45478067145e001c540804b04b22a2403189b11c89018e03e8a8f00960964544853700ce28bc0038a8100a2292c155873100263894488896b205a35cc66e84bf0da62a2a02cc07d151e01445258067145e004c0038cb3150200d45328349188e201c54185c300de029478088e3205a2a2a003c09f006a016454480511496019c5178013000e21bc431887915262a54547804b0e6214dc54185bf0abe055c5328063097e12f423184890b2a3d942ce85b680c7259c4b590c9136229fc9e18707150d001e01a800704da1cec5499055023d001e01a805100ce018c545873711da415462186e1000e545c7ef4063806a2a3c03181571506012ca4d8a9280c7027c01a8059151201445258067145e29947808a831aba2a3c29b8731035632a40318a7f13661c1ca298a8727862a5202ccc4b0b8621ec39d8220806b027c01a80511496019c02c825900ea012c54a8a83236e1724547808102e6470443d8c49293a29946ae82970e16052c0a8968b15161d840d78d2b070641ec79f837c80b3014402c87ab015603840568a9310ae0ad2070c0ab013e0fbc4319276815701643d580ab152606e407481ab01c106e63cc8a8500ce61740f683ff28d22a1c0dc8a951022014403390b9060a62420f6ca831512019c5178a8103a201748d58a6483a32a0454a80511496019c5178a7f229e56ec8a140e9815603a20bfc7ab00a2019c94d947081d301643d5805100ce06aca3840ab952a01643cc8a89150a027c0288a4b01562a2c392876100962a0c09489eb18761df43bf8a871fda22fc383917114fd02ae0258a8300b21eac0568a9515122a1404f803300a21cdc0558c67280e2f348c181eb05ba02cc71590d10eea2b8a055c05100b21eac0258a830e6e02b404f8033217232dc53f86df03d60fa423e94d71dc101663cc809f00a22a3c1368a9300b2012c54180e9217229fc3838a872a3a2a3c1368a9300a201640748a9500962a0c685809f02521ba4055940d141e2e9a074c09f00a2019c42f8ec10f2254541a4409f80fa2a3c03380e9013e2a0c0258a9304b221bca348a89150e15340bf92c3152a14dc046868b25a626bc54589890e6e310cc48417f813e2a0c0258259152603a4033817f14ca06e62e9808e82ff2a1404f8a83009609643cc8067145e2a2403e8a8f19be355204fc0e907fe01f454780511496019c0bf8a651aba06ac0dc8a8b0ec232a40e88a8903ea07b4231809e83db014452587310ec22a2403a8de51529027e5428075152a342c7688a872a3a192404f8e6c83a301f4074817f03560144525806714ca2a3c0dc8a8b0e6228bc00986870a6e018c4b689b320e612f4231848903a207563cc8dba83a316fc2af951f0b6d06e603e80e902fe06ac5328a8f00a2292c3988067145e004c39b8297151214dc0dc85bf0abe41544768d6f0b62218c2448a95097a259c4b590c9136229fc9e18b6f0f4e2a1a0dcc07d151e05fc0748297151214dc0338a2f0e6e0144525873100261e6436f8463197e12fa0bfc0e902fe06ae94d8a9282ff01f454780e902ae308c3cc8a890a6e019c517805114961cc4009817f0e6e501ca428489197e12f20bfcd0b00fa2a3c074815718461e645448a8b0ec23fb440d415798462a2419c805100ce16fc8028e5f182a282c5458a951526127c3b08c3b256204be7698a8681d301f4028806701d209640258a830b9202042af81f50e6e3f1c1a48123a822319a040c25900962a0c03a8a951a162a0454780511496048c39b8a8b0ec20204532812f0ac23b44303851502fe5d22097c067145e2a140288a4b0e62004c54082ab19661ba4543951d1a52364c0c88c6114461dfc48784e28247019c5178a8500ea09640258a830b922a54685805114962a04403834902462a1c6948a21144a31348168f6e8247019c028825900962a0c2e488070692292c5178013102e01d454082ab19663b4428a8463060e1e9c79a8eb3229e253420640fbad922a1a074c0fb150601f45478051149603a45458a891502019c517947126f616fc2af8633040616d207dc0e9151601f40568a9315122a0454780511496019c5179471012725bc0498a9481d301f4070c73700a2) (ReplayFast.packedGroup 6 0x57f470489ff140a27f45048099189a25ac4e78ce1114e063c5ec804715165a540038a91150253f401a8a4b00be072466a8a8f0d2e072487986e508c6162c23e84b909765c34b2780b507061ed49f740478d86329c14192fc806b00d454580510f1607cc3ac891928ae2a340038a910e66017c02e8a852a3a018c3cc8d4d1302281c023406390ca484c426869b2b0101760038a9100a21ccc3c58049278a327454988671a162a04b4f92f711fe299202ccd0b16861fba028c03515162a3c0038a910e5e07cc02885cb0b7a28bc7cf8a850fe62814488896b00b22a343a884930dbe118c8264059951e07cc02f928d0f3603bc540875919ba24640d187090dca11f4a334051806a2a2c547800715221cbc0f98a890a6e01442e08a2f1f3e004c6ca8a0512d641cc25e846309121b7c372875103461e6c38481d717c90146547800715222a2439781f30f3222a402f951d150a2a1c938979509121e6c2138708806b001c5488035151e07cc02894e5164a2a0459b89fd19c2281c367805f150e016454694e9151249cc5428cbd0b8228ba02dc85b252901663cd84271c99014601a8a8f000e2a44549804d9a1638ea01ac007152207cc02f8a870f1600d42cd85c10b7a28bc7cf8a89002636644ff8a07189a23944d980491526342c774881f2b121db43b5810d16c2236c04e804b9502219c5c4404990b20fc201ac05f2a3a2a143c5800715221ca40f98a87006a28bc2e58a890f32011c4fe8ce124e25e54244842727b1011e00395a2806b2a143d5800715221ca402f8a87015e36642eb8a0513fa1a1c432896b139e33842d080350c66191c7308a8d0d86124c1419286806b219402f951d150a5e542cf928d24ee0b84730848902a2256410b400780ce28bc0288a4b000e2a3401a804b15161b0c3898047152a017c03a8a87151201345498d0b00b216fc54287992a3a124c93982a5002634244c9899703b227044cc896b1ada177c2f18d6b224613140248fd680b301345498d0b0096011c54a807500be2a1c0038a8d15161b0c0288a4b00b2218cb198a65035e212c5478c8927262a143cc951d2da6531a02cc047152a017c5438075151201345498d0b0096001c5468a8b006a019c5178a8108d2058c547885f1b3e38646768a851e1e18cc7598dce809b09b45478047152a215c03a8a8900be2a1c0258035000e2a340288a4b00ce28bc3a68bc520aa2a12023c04b006a011c549825904da2a3c02685bf02fd01360038a8d00a2292c0258a8b008e2a4c1368a8f04b22a24419804d150e3bf451189cd2cb228a44538a271366023401a8067145e016474f825300b62a040e894f513be3e2c02e83db1f460e5c532405b808e2a4c94d803480b3011c12c8a931066014402c808f105659ea02cc007008e2a4c1368a8f04b22a24419804d150e3bf451488a700a2292c0338a2f1502380c4ef404d808e2a4c01a8611008e2a4c1368a8f04b2012c01a800700ce39f40bf4047809a011c0038a8d0096205c93e80350b921a1c54584ab00a2292c3898067184629948678a8700b22a14a8e820e80b301ec73e404d808e001c546804b102e49f443b80350b92201418f8a8b1a1620cc0288a4b0e261b0c0338a2f15020b34c1f804d0ac638b453f914f281e5a047598c6326321e0450a8a1b0262270c4538d6d02b901360238007151a012c40b927d00ce00d42e482cd10ee431c543804d0c6619241fa957a809b342c0288a4b000e2a340258a8b15022bb4023881724fa019c01a85c9059a1a1c25587130d8628bc729940f14fe3c3c542951d092631848d18965250d011e544804b006a001c546881724fa2a2c685883300a2292c0338a2f008e2a142df8e7d00f62a0465990c314fe01343198f4b011901360338a2f1502058c02880070096342c0f78dcf138e2992023c0130e261b0c249903719b2468c7298783137e26ac4b2910d1ad6011c8b48f81117d012e0038a8d00a2292c0338a2f00b22a4c02d8a950e3e012c5428493009a2a243cc8e8f151e468c4b296cd209901360268a65000e00d402c805b00962a1454a8a93151a51140cc8a6f151e489c543404d80ce0144003803500b628bc0258a85151a124c525871f152a01345478741288a2f7c54487991502058c8d18d9c809b001c01a805900b6012c5428a9515262a349138e8f150e2a24737917e8097001c02d8a9500b200d454680511496019c2af80630e822a3c3bb804d1c5a012c5408cb30b4e3acc8a782ab25dd012e01a80070abe018c026805915261d04547806700b639f454a8d0b151a0ce46118587151252b4025404d80c61d04003803500ce014402d855f0b7e2a540268db72e29018e003803500ce014402c805b1cfa16fc54a8a931a162a344008c4700c626548408d3700fa0d247398c4910f2107c53f8a89151e43c4025407d806a001c0338063132a025473e8c47063e0ce49fc8a8100ce014401a805b152a28bc68894ad151202340b1905122621a32031cc470abe16fc0268e690b29016e02c8a9300ea2a2402f8a871a161b3c01a8573000e2a340288a4b00ce28bc009871f00b61d0442f9055150a54743cc849324e6264c4cb899912d6177c89184752099016e0288a4b000e2a3403a8a8900be2a1c0338a2f151e2f143778a851dd62a0202cc035000e2a340338051149628bc40b826d04b2))) (q (q (ReplayFast.packedGroup 6 0x1d5c24382092c51121e5cc8f91049a00e459d8fa9090d0dd63c58c9d10b208243ab965100be12bc42a95f509620fcc7c8837506ce0dc401c818316764f1426b8519099a16ec3138123290e049a258c78b095e2154afa87572ca24a4c372907100ea58e2257c78b193a2164104849d0eae594402f8a870c663ea4126949509821eaca1687d30e161fbc4ff8a07189a26644d98a9308421b3cb4f8f690bca61dc1318109094b1a2c29889d8893b001c548448789ae1464241d8330b7511d602f8a8708421b34567446980de54420a3cb6707e61e8c3ba87db0fe228144e786f109121184a8d8755028e0df2233c759020e1d5a228c0792cdd109ea9d95748843342c549440d8662291a205c4c900710fe600382e51b8d0fd6ab184f705ca4eacab592e7292d092631c8dbb135e2624744824914e50fc640a881320050fbe8128ab486170c2c84143e582c22fda1e7c5b3284216da1e4c6431ca50ece48c8e8d06f90e8e29185170d710e5e123837906fa2dbcb5e8b5d08b63d8a1c3c757167a13447b280288693163c4658f66868f294c9178ada868b3c7c01443439b6a2b9a0adc15b07b6103a0aec15d2a690cfe19291d0867b3e443ac81ab0eae041c63d43398eb21d5ca169580864f4dbc736425587ae4abc20588eb16c2095482e43058d8a1262181c5490fd50b960449618859b20bc1c190c0856b20bc156c3b30eb10a9e3c588591afa2dd414bcbb70ead0a5616b8892851307ac9ec427f887210d44398f3e84eb217495e8c9f29e109b61d5920484c30eac42e83eb06e62e34427425d8e1e1b0c4ff89c1178e06bc502896b124a3024238825d002a0cacbab8d5f2405097638786c313fe27045e381a903623544502896b181211c425f84e91ac9096623886c30e1e044499489ff036206a47f5425799760ab2113c757285a1f4a10cc7792239085e29a88948423043c6d9401d84c624e44e983a3003a043c724876e841f0e4495641cf874a0b7418d8317066a073a01ec03d111d08264338c8884070eec90241fd9676093c7ee41f58c4a34820f7d20903863e5cc1641ed8aea3fa20ebc3250fe227fc492902b00e21f946d941d1aae216ca0dcd29320e106ae973847d0dca070c189947a833316f4a0b418f86360c5c22b81c917b65d6a0bfca0d246d05765b9983082af0af4095c7d10d421f4a091d80f1c7d030643e8f230181047e16393b6820f09341238b870072133426b93ca81ef0b1c19a843681d309744d340e18ed62d8205ecbdb18ba01f205cc1bb06264642059c17b0b964f3c6ee8bbb090e0062056d197111502ae36192071fd1029616394ea813f0e14169894b1292249c49882fd06ba58b413f8137007e041c460409d870a0b4c1928a23144228a44938c851262229c6ad82fd0fe20d74b16840f245610340fe810b04ea04ac01f8bfa81331ef43dc826109d22d82049c7f313fa202c63a900716c5023e17196d6811b2b3c56688ff155902065d6945680fb2f6cb6d407b940e26cc17390951281019e1f089411286434c47d8fa680c732141738c8680a32f749a8858b0dc900c601883e48097001c2414035800e2a4401a8a4b0096172c2e08a890f32014454994e5150201744c08a07263a3434545944f14c9017602f8a8700ba26bca8e8a8524e25e54244879b0e021cf48eb8a8e80bb017ca8e8a85150e001c5488ce3190a49c4bca931d09121e6c545971912ed014602f951d150a2a1c0038a911a1636fc5478051135e338c938979509121cf46e24051a08a1a2c2958051142a338c642927109621fba028cdbf1dd2207c1318e5513b2008498e897913fe4d5c4cc8fc4809700d40038a2f00a2017454685d7000e2a445448a4b00962a2c9e2806300ce36fc5474075a78a21543ac83710abe1d643ab9643033e4d8423d80570b75019e2af805f0f161d0c36f8c9d08f626f443396b30cee304a031c2d11516292c3198063151e1e2c3a188550eb21b84afa83712525018e02f8a870c7618dc0038a910e3615cc29b806307fe53945498d0b0fde27fc5028a07189a24944cc904f12d6273c4d98ee9103e1a4c3b4876702be22ec01088b7116624144ad8979117e3c5426281dd017202dc7458893036a0bfc2f380e52969018e29b800715222a04a7e87f71d6a281a025c00715221c6c544805f150e4c744ff8a07189a26cc025863300c62a3c29b806680c7157c0038a910f1601244268a9310ce342cb4f8ba71c5a3aca025c00715224c7450389b313fe31340318a8f0f163694025406380be2a1c6648de302c62a4ca728a8080bb01445448a2f006a292c02f8a87000e2a442eb975f00ba2a3c29b80630e722a2c98e89ff140e31344d980679bc62a4ca728e431501018e3cd805f0e021c0c85785ad0942079477180390eb22e64988405d800e2a4439e886710b234049658a8129fa2a4c01c87f325aa1baa028c0351496001c54880510e5a1c6c5478063151901465178007152200d42de8b6529fa292c0288a8d0f361fdc4ff80670d3a3b8c02e87390e025134a2080b30fd64c6c1b8875e80bb019c42d8a93189a00d45258063151e1e6c5408a8b12461d6402e8a7e80cf49dc73095f50cd1018e39e886511cd017668582e1049e2a3c5ed8b4d1c5a2992028c05129d22a4a028c5bd150a124c5178007152200d45b294fd1502017ca8e8a871a16) (ReplayFast.packedGroup 6 0xb82073c05f150e1e2c025829700a6060c03e80c7051e1eac24e82e90ae620cc21080e715f23704c1c40e782fa2bc456a8a3b0e1e1b0c6b8855306625a7c4ff8a0513fa43bc6eb839d073626644e78ce1153e1dac4598be30b423e444748d4313ba00ec0738123184905f60be8ad7246628dc3878d710662058c6d2969f140a281c851863b0c6e0e741cd89cf11ca26cc45b88b30d26234c45f8077050712cc141417d8aa618d46d28a3d0d8601166b882a713fe4d5ca944043800e017c543828f0842010c57b8b1516022b749ee8a5f000e154c3618289007601147c8899302fa2a9a144c553054e0a2410a88b311d20a9424a92711326338c6268999135e318c2f1901b01cd0a9645b87130aa6224c0ec82a4842b0e7410a42a78ed654a481f89ad222d0a268be8b41221901167df8553008a43b44aa89830bc5048e24a81232ee5010ea5b87ef13fe270450389b313fa338450289cf1222266402f8a87051e10841448af916062b7c6e08a610d1a1b0c2a9927117c6495480d868b065e05842ef85e3092a010c27092848513001ca5b92b107fe108402f8a872d3e0e0c15382891f22588cb84428987fe52dc3f789ff189a61dc1ba8288854f4ac41fc93970eb10a3e003842115e62c245858afd15b2154c31a88ff1b4a29d451f92b1051e296ca5b832f26ce375cb4f89ff13fa1db43b5839d1332338445993570bc643b48de428f800e2c24172838313f25a7a03ec07d059e1e2c1538f911676105c24e80c7052e014c147833d2a6e126a147c2dd173210845d2803910aa486c31980dd051e11d4581899f190a0c3219ec2a70f163e4459d96b280fb0a9c029878b1f222cec16782dd1ef2444401a807c86072bc41f7869280fb01f4b718594859f001c24e829703060ffc2108b291526307c6269694854f0d5c029829703060ffc063849d00be2a1c153830d13fe313475994b8854f2c0c550833d18c50a3e02f8a871f520a9c126921b07061d6c06e881f09824c8c2f24289884252dc6d284c3148a43bc518419b800e2c545548b03202e2982063c78b018e3e4493c8289173254ec0cd82ce85131e2c0638f9124f203bc6c591a103371cf414440c781de1e2c3ac805f018e4294147819b004e519c9bb8dc4818f001c07782970306014c02f8a8727b24894698845b0a321c2c2518303162a2c045538a5f18c628544c489271d1227d456680c714f10c0e1ff805f06ce1fbc4ff8c4d12260ffc95893c518c659a454c830305210d9e02f8a8715522c0c530931d13fe30244928ae513ea031c53d433d942a321419e4357852e2a4a19eca8b061b35c454642e195f22b7c9388981140e4c7458142cfa4f2340401c42a79f5221247784183800e0a5c0c18a90852f1e2c42c8d7d054e0a5c60e42a790b2209c16782a70f160494ba383c4859f21643c58829052e443a148c7271f95060e0c18a8084130fd4aae41838306014c104813100be2a1c5468a8b08421b0c6b889ff189a2a4c5428ee90ed64d5a0c1c04b151105f64cc85e3189a1074a5c8357133504c6104886700961e2c83e93852a2a19f2091c2830f0d012e0918a8102622a4c24e805310ca012c62b8a8d15161c3c68382e10ce904c64328c708097012c3c58865151a3984af9866880971eac3c5805310ca048c1e89243174a31c40be805f150e0a44003804b015e10845458a9115023acca8e8a7f150a1b0c38d87f5242e124c59f8a090306382474d813105b6229c323923d13210a46003805f150e012c2108b2915262a2c548951d0d861c6c59287ef23e627fc16889db26662a0a025c04b016b001ca7f8a908097001c1488421150a2a2c5488a811d6629fc517804b0d861c6c90b8493140a27f40c18b3f1c1204c405a8e9b12d6273c363864705b6011c6b5904a8523001c210855315ba2b7c54d8aaf0e3653fc877418393fa33846a68a84824721943c5921280a71e2c02988652426014c432878b0eae594402f95810a7a4a6409195f500720fccb9c4123800e014c432878b2ca2560429e875700be14fc22f84dd02fa1304170885324d631c4319869b048212bc1c3870b0e862a444198e4f0842017c5438b250fea4e344ff405389c6048c15384212ca209343c58f91093a0a443ab84c100be2a1c3d5805307e60d9c1b88b270072135cb59854917b61fcc4ff89990bbe37044ed8fce80a7001c271812300a659443c58f910eae041c14881830dbe1b943a18019059e31ec18692e7075e0c4c27891ad067a17420c1c78b0eae017c94c851b2a61048eb28878b1f221d5c083805f07d6219c8fa8c3f185a0b3c8ee4053800e1e2c2718f9128a20a440298bdb0bae0e1cb5940538f161d5c27182a72ca23e44083824d00be189c273885507e60d9c1b8803903061fac26b84cd00a6049c09144e789c60a9c02f88330522393c210849d0f161d5c2608a870c66146c2ef9299133e37ac36f44e38f161d5c02f9651095e1cd4385849d05222a1c3f789fd19c212ee5448a8d096349cc54244af8dc23db436f4375885261dc6318fd4852312743c587570982594402f8209193a21641ba942d090e12bc01b80330522525494c8c7710aa1f4c319870b096217041a444b18842017c54387ef13fe30246268999153a177c2a68ab118c62b3a257c78b2ca21d5c243805f1f52215425792992e7112be3c588552ca2)) (q (ReplayFast.packedGroup 6 0x6445448669822214dc5028e251c961ef20c8c4e715160e0c24e8a8f0e7e0eac53f96d3183a1c9c0e0831f21b21d0454287450b962a0cc2e81910d7a09d429384ed152a1be47198de0832312743938a650c6619a454a88130cf647ccad7819100d242dc892474581b24c1c35d4741a30a2cec2e293fc8e7f127439dc7270e6f108454987318ec2474a09fc0a302de61f409f865902a51cae26c87568e4b05bc5d646c190ea1884360423d85d20ca429541a1ac4650440d0823d282d1be630486f88e4747ac30447198cba17fa38bd05f23d11c4e006849f16761182351c6070c1600a228ec87d0a7a147464186a2823f21f408f447590fa03e431581730bfe159c23a47078a7a189c35e470381f218ac1bd87e90bfd1bfe1a484388df7442401c45db8e8621f416381731a724ec2289cbbb0a7e511a1c0d56308f64ac42af85c12ac64c1427b85db2d1a04640e1818e86c70c5c18d81c906a10b8e5a8873520e20b8c3c881c31d1a07ac289868f06c50a4e5b780391df20a4c1c046f98bfa14a215ec7390f2a079c15e87050fa614c436f42c385861f4a378c827105218545ba400f97ae1cd437794d720e2003c1f483e7175a4e743db95251d46108c3e7400f8e6a1bbc5b790711e161bbc5b7941306f6003c63346ef88f61b7a375c7391e5d1b662af90488d4f185c35346d58cba180a1c0c65d07011afe85d96228d5318e422046a78c2a00a2350cf1118fa2d1234dc6590c0200e22a3c829104e185460e434b8a525b4430140df933224c482d80df0695144e3d285130a8d147e396873314b9144e28f85132a7e2d4439a93f90f2d110e48c93d883fb2cec0fe8ba51dc10f962a68442854714dc87287bd05461a84248869b0c76230c457869307ca058c89598248d4314dc65d90e5097a12e48958b8a8d3714dc348904507c91a160e08c6f09c51a06a1480388cff0c7c8e481c08cfb2c8c24e4081992e020233dc7271f2519e64f389ee8cef18d464942b3a5e60aca0d9c01b036519d62af906a849315cc124400185aa0002331c49f149102c631f80b08c5b204c44b41d78e5a075a0c1c4210305119e7c884668b7f2f742df45878cc6161a2edc5db0c5918be2ed862e8c53176c314400b8bb6002a004c5db001119c62ed8e2081ff176c07f44dd8bb61372336c5db0cf5180e3018a868bff17fc5434661ae422a1a32ed6af150d196e8598a868bdb17b454344d589aa2a1a307c60f150d184e3098a868c2f185c54345f38be62a1a076c0ed150d03ce0798a8681f303e454346118c222a1a267c4cf150d185630a8a868cb319c4543462b8cc22a1a313c65d150d183632d8a868c17183454346098c162a1a303c609150d18163038a8689b3136454346018cda2a1a265c4cb150d136e26d8a8689a7134c54345fd96fa2a1a2b3c567150d17e640b84211e2517d640b8421103d17be40b84211bcd179e40b842119d11766006849f2909175e4088dfe8bab13d476242498a9a09222e9c81115cd10ae21587e6898f1fa426345d1b00a5fca1a1c811068506264088188811b108404645cf901a3c6a192c3251fc11736210940883071dc40c145c9a01a017a2e3d7e90939170ea55849c831f2cec0c745018e8614022dfc64b0df10da639983688b6f1ccc5f645b1864a4aaa2d7cbdb0cfd15a62b48f7a8b5b4fac50145ab902231e22d4c8752871169601390de81670cdc059459f8abe51322c5c2dd256d161e2af92208ae30cd46a741778b9605da2b1c5632365041e127810685c71e44a2b41f585c607d22b6ce65051d15860218a948a6b2cc41b3453188aa567a295cfb706e114a62fe8a868a2f180454345158c0a2a1a284c7150de513fe409884089fb10845888ba3054d11463e987cf057e0b3a0c7d83308a1001e003818e811b001c04644e7800e2ca2271c007268d138600393dc8987001c9e344af800e5c2224ac00727cd12160038b1c88eb001c2ea445f800e3cda20ec0070bdd105e00384848813001c77243f9800e3d021fac0071b8d0fce00395ac87df001c69d4387800e17421a8c00706a10dd6003888086e3001c52f4367800e2bda1abc00715750d3e0038886869b001c1a64349800e0d3a19ec007161d0b86003887e859f001c44142a7800e2c52152c00711110a5e00385d6851f001c56e4289800e17620c1c007159905f60038a7881fb001c52140e7800e1d42063c007161101f6003874880bf001c5804053800e1d4a025c0070e9d0116788930d117d010e029804b052e060c063807d008605f44198e4f00be108454387ab1526039c5648fcf158a2b044868045158d039e07e8af115aa2bcc3878d710d865a7c9a791f313fe28144fe8389073a0e6c23584731332273c67088b317c623a46a184c501cd03f607e82911f9903f647f89db135a27fc346868b0fe6102440f8a15141e2e044c48953119e55fc2ef8d4301fa111464c417d800e2c045848add27ba36a4566412393b62b22073c5df0bce04dca0d40438f16012c14b80430ac654dc02f80350691010e24e804300be2a1c029804b052e060c063807d051e048c4fe8ce101cd048e3f98d71064a29ca073c04300be2a1c029804b052e060c063807d051e108409188ff14da49cc538404380be2a1c029804b052e060c063807d051e10843c592b10086127407382e50e360e0cb4f8123af82) (q (ReplayFast.packedGroup 6 0x368c21a4187952629944ff90c914fe27f45fe8a05139e313424e81c109ce1084396807109c60b046d18ee1030e2a3437b848909262a142e28b3b0b65061e39c8ee1030e00e43ce8cdb0ead061e7848137251e1a8c38141378b8a303a038c49d14ca0704273831f15161c9c0388187151e088454a832302f604dc1e88439086a21d414e842115261d8420c8111045e281441d9422845f2a4c3b08421093a1c9c0888bf513fe27f45038533138231345fe822f261a0bd417982eb07424b1c36b88b3026a04e43f088bd237904de24e81c109ce0c8c03884e3026e21d4a8482c10c4220c209bc49d04422a545458727084256bc24e8a8b0e4e3414319849d030e2a3c5458a930ec2088478e8323152a01c40e08a6509ce0f240948653026e193c5428a1f0b8a159c3e28a7f0b6616d4c1984a12cba3b821e4c49d030e2a3c1108a95084229945458a9308321c9c27181f309ce0ffc68183c8883312743938e051cad0f2641f877f18fa22fc48e8b450ec21c9c15987bf0a662d841d091d2864712740c38a8f04422a54545872714ca138c0f984e7151204444ff8a0513fa31347128bfd05ee0c8c2108a9310821d84c028e570bf219146ba88b2864712740c38a8f14ca2a2408889fd17fa28144b589ff181214dc1108a9515161c9c19581c109c607cc2738caf06021e643228133150611c45c884bf107e00543bf8ebc860336fc24e42f7822227f45fe8a051c4a14dc39383ff1b7e0a6e3228643107220ec3de8cbb232a3ae4159422180e2139c1108a9310ba20a2110cfe3093a061c5478a8b034b203471d41878ac2061c27383ff093a299419581c1063e01c427182c729d62a24545931d034a49642108a9304ba05bc0ba94bf044109764fe8bfd0c72018a110ca65151612742738071034a4964210931d13fe31345498e57181208842a485671a92227c5428d8515050886545849d03820c7c03884e709c60b1ca758a89263a27fc53281a524b22a4c8648a7f140e26cc4fe8bfd065631342fc83ff0842601472b8b6111ea3e9c86988b3127a28144e7872704421a44ad7930d0a4e0f843e981390e7a2a347568a850eb2091c12680290d36094626985288443127431986450a523fa48e28a8c834b2a2c24e81c1063e01c427384e3058e53ac544931d140e26cc4fe8bfd140a273c4ff8c4d181229940c3815502de434c34686930c72191429381a51a1e10845498e570bf23fa4a5f8cff1519069627384e3058e0f4421281a50c22584c541877503ab2e4441f41a5884237a441f4187951612740e0831f00e2139c27182c729d62a2498e8a07136627f45fe8a05139e27fc6268a65086a10fc1e8887308422a4c6518c7d05ce20fc86498051cae17e454291030eea29fc7f4827307d22a34a9d873d0e0101c624e8a8b0e4e29940e084e309ce0e0c0c38071151e1cf40d28a890b6205ec0ea80c108425a7c54940c190fa30741d590d90a7e598474192df01810756273943b0a7a0c8a0d2ca8d09ce06941d58a7f093a139c98e89ff1812075454a8fe31a7e3a2454141d5893a4c744fe8bfd07e22a34361872714ca139c1e491ed07ba22fc455825d04a101c60c38383093a2a2c3938a650656138c0f984e70f5601f437480711512044429b89ff140a27f4626896b17fa08bc1d596d314fe0fc40ea859b25862a548f091ed232e22fc46188ab12c2005425f84bd214e12620eac49d151204440e9ca0713660752038c1870f5601f41c1849d15161c9c27381d3183a0ef41d590d9251a5b4c53f8a9507e2088489c849d14ca1c9c3f789fd07e22a0cc2e867b0d8e0bdc038422189ce21d424e81c102f6138c2e286c104421aec29d80390c660aec33f83d12b5d074e545849d0e4e0e0c39b418787061274545818703a62a3c39d8a8d093a2994273825904a305b454141d39516061c54686c3093a1c9c0e084e707fe138c18f87ab058e069480c92b5183a0ef429384f309ea1f449b18775002244b42498a850db22a0c23884bf12ce25944e08bcb178e3b9c37941a5952610841c1849d18a235c20c3ca8b093a070427184e7030e06940bd816f08622a241288bad231106960c38a8b034a2a240e9825109c6139c1638e7509c6139c16393be84a3127400883830e4e070427184e7151e044429b89ff140a31344b5822f097e307423184711506167c311825083a7127400883830e4e0704271931d13fe2814626896b03a62a3c29b84bf08c611c4541859f045e2094128c597019a163a0e9c4e7085e29944398a93219229fc9df94d6834b127427184e7063e069415d81e70456074c14d82510cfd0a6e01980371765094627384e3057600cc01b8419053506961c1849d15161c9c27381a510ea21f42108a930e622a3a0d2c18700221274545872714ca070427184e7063e094434282c71e760f44b2e803914fe19ac0a88a95034a1af44a385270a7e2a0c60e8471152612fc8648966834b0e0c2d48a93034a1f42128c49d151e0e0c54587270fde27fc6268191045f10847668a92832326d4273418787062a2c27184e7063e356421585f7053a0b1c160842d151e1cfc1d596d30322061c0f2822f03463bb41288a8900e312743938a6509ce1fbc4ff89c1124a44e49318301150601c403486db111a3e12128c49d151e1c9c334419189ce2a2c1c1849d151e1cfc1d5872704a2) (ReplayFast.packedGroup 6 0x2a2453f8bfd1f611d8e55a8a970e4e204cad747558d621d4424e475387624b5a3a8d31d15151d3e33e8b2506ad1d360bd85cb279d13be6a4869d2022180c2ff84ef2aa51a766a485930b2e1a7427785288e97204431c8e3c8e93382c375847d1d3e40d23a3c6df0dca1c2c0d188dc8e8b18ec5a2474180523a7c2c98121105d0d663f283590bc51cfe013882f0756092a39bcc3d1a92184439b873f183a0eac10f88410c66094239fcc3d0e77184441747378c2220cc398c34f104d05263088d4907a220cc398821f108218cc29485ff0292583c2cb84ef20691cc630883f28e57136429447038e862cb236dc6070d462eec16296bb087d0fbe1f787588d83005c11446bda56253ccb11469789a61d72348c1c90d2e255a342c457062e2f6c9d792b08d070c543f486e52c720d2a33fc6030a52052c728466b88ce2d3a334c3a506b649e4b2e803901f231ea2fbc5a91f2219722d8d1c50ead16a626d8756890f1d6424387568a77134cbbd45339fba14b2125c35b09a651cc30185290296092a296c2472d7a59742f98b6c897b1364b2e44998b8a3e4493c8b3b0565114639c87570dbe58e422886eb1a2111462e5859f0b261bac9de427384e601c4218d5e10a5108ae0de81e50455023e0de81e5011d10b62e29185167604dc96e442b85820e9c123989a884b05ec17a965d00f20e9cb9d407982f61a8c20c84d329ae01e40144419ae7e4bac01c85fd0c5614a217ac4d92d7a4bac17a402f805e19521f2d2791f221d5c26c84db09a6597401c94d71e110f363bf949e86b71e74395430186021d5a191c75728a20c062698028856746144d142739a921bbc749871884af14dc12b8e40832320f47b8868a830f05d430b807882cb1534341407981e6454409385fd00f2136c30140ed81da17fa038ce930bf9019e0b28a8f0ac2061c34384e300e20594547874309ce0b1c0338775044d0306a16875680cf12740c380c11526138c0388165151e1d0c27382c714ca070418f806703220f447ab8a231442289c64290c913661eec53f8a8d2cba0fa45d68d010fa62a14293928a80cf12740c3868701822a4c41984e300e20594547874309ce0b1c0e0815502de019c7ab8a23144e32144d987bb151a2eb41808d010fa61e6478b4067893a0704273816f02aa061c34380c1152610844198165151e01c4532832b07fe138c159803904e60c0454687bb13fe27f45038c4d21922ff44d985f900ce191441e430180721d0c5d682bd08a22f5c2a042b3830e1a1c0608a9309c601c40b28a8f0e86139c16382b3151a1e4c68087d3150a1e642938c9a856712740c38165151e1c6c6e9878d0e550646343849d152610843a182c7086a0e0c6c8879903223404159419187061a1c24e8a93084218cc3cc863903220ace5468c510f7506462b38743259600e405181530b6a16ec07c80ed0b82127c1e6802908fe1b9a0c3c49d01822a4c271807102ca2a3c27382c714ca070418f8a890b6221f4a75811f07a2535c53f90c914423d5c3ba91f4818320cc271807102ca2a3c3a184e7058e127453281c107fe0c7c80c92b51e76061c54485b102f60304a7541878d0e41020b2c49d03222a246df807109ce0ffc532849d0656061c0c88a890f560acc54a8301152604444fe8bfd187a281c4d98a051c4a27fc60485370d9e070427186330f32159c0998a830646185c30a869302ca00a4085835b310d0c8e417852909a630720b2c645195e14dc396869302ca42fc479877f1aea20fc65d877309d61f7470f4301893a04444fe8bfd195e281c4d989ff189a14dc18085f91eae19143bf90308567127453281911512044450389b313fe313429b832b09ce0ffc7f182b308422a4c6df85f922ca3ba4349863b0ece3f9a159cfe3093a29940c88a890222281c4d98a051c4a27fc60485370e5a0cac27383ff29ca21745418dbb0d2637342a686330c765dac4268fe70eea32ea0c8c49d0382139c0bd872d14ca0c7c0c88a95136a108454987ef10d227fc62690c914fe0fac6d184388323061c24e80710382138c0c8842115260acc7ab88410eea1ddc3198a8d0e720c8c1e443e3805203cc2ff43c99b161d5a191c7390b8a1234ab081e516764b72159d39f0939061e2738187136a061c24e872d09c607cc2738a89022214dc50289fd1c4a2ff46df8a8907a20ffc319829b1b922a520c3c49d0e5a299427181f309ce0ffc2108a93030e2a24088853713fe28144fe8c4d219238945fe85f922ca0c0409e829b152a0f8c7f1893f1dd21d9c5b04187893a2a4c21083d10e5a01c453281c109ce0ffc271831f02f6061c3f789ff13fa31348648bfd19c229fc15984392e7610d443482bb152a20f498687750efa3b844a08129027200e417a83e524c22a0c54294c90b9608ba17ac6a30bfa0bce26c82eb8c4e14a2159ca930842139c1c194d7246a3f8c26987d91529061e24e872d030e1fba117d417010e4832110c3a70752505a0c3c13d093a0704273817b152610841e88a6507fe0c7c4ff8c4d2192459453f8187152a0f8c434893f1e2610e45b084df29ad061e2108a9314ca27fc626916513fa2ff4864813d09c607cc27383ff030e465415983e1127a24720c3c83b10662a4c53289ff219228147128c4d027a18cc24e81c109ce05ec21083d10e5a0ffc18f87bd0a5a25041398281030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4841e28e8704d209bc0de85970b1e0a5c06680cf0eb21f04119967a86df0dbc54a849d0c222044005800909ce306c0df877505590dbe1aa800b001220bc5ba83b5093a0efc3368a9509ce1fcc4fe8bfd077e20443c581bf07a21dd47c88eaf16de0f042c98597052e455c27992c92dca09341b784a72cde149434043c19f2260c414b811b20224e042ce858f02a6455c27992c92dca093425396b8877f134c1d1c60306c317dc07c94be86ab002c0048a95069e0d841d186111d3e20a413483551022139c60d8e4b037d0e8e005873086c3002c1a782a086ab0d5c19e8a7f06ce13841aa41218242045c2cb91570c05002e30d9289001509964cd81ef902a29fa0b8cc1b22a501460048a64801712b424e800b0b96186c00480510b36157c87186d9010e20bc1328e9d078a09a40de85630eba3f7426e85430c1a1ae40b885fe837b455c3ae4051952a186c00585cb03de01448a7800900ce06f46a49499299106f6004861b105e3a742b185cb00ce3fe43a09831048a1d6407ac7751836169a028c82f0012019c07a8b7517b6160423e81bd0a3e01420f7ca9508be002403387f113fa2ff400585cb0c3607bc8a7821f1f1218cc5e183079a92456429441ef8b96186c5b982a1105e2dd40f7881104ca19248a98bdb30623fe2132c61b0b9653249e4815c83df134c34e92eb306103d62c7847d29a901462c18a64801712b424e861b001601442af918f0b7a163c07a882f261611f4090802904d21d747ee84dc81eb157c2c78009105e04849c084812d663a72028c00b0c3601444178a950706002403387f313fa2ff44ff893103de2dd407a847d0a3e382c24241ef90225b4c8a785a724ae1dd48978a9a81eb019c3f989fd19c22ff44ff899903dd0146004800b00a22a5422f80670fe627f46708bfd13fe266407a81ef96ea2a3c02d8a8509be20442a9929d25760f344b985d680170024033861b1a921fcc4fe8bfd105e002c54a821f1f12169c31987750bfe1d6408b82690789014630d882e8017186c5ba84ef19a5002624e87510016443c311800900a2557caae8b5715122a3c54280bd8f1a3f8a028c00b221e188c24e80092aba01441d88751017a2ad455f8a97267e1c9c3fb89fd17fa09942148f8882972bec1eb8a9e817b002c887862300121274aae80bd07621d448a79295069e0c1c3118d4909a614a4301814b02ab52fc3ab40bd8016443c31180092aba022402883c107620e0c3a885cb03de02f42cc8d6722ae014c8a787570eba1dd48528d1f2ef62a541d185a702aa2542181c6231a921de42c94185946e495c523405b8fee27f4670877b15c2123c3238f048013002c181910f0c460d8424e875100b6002c887862300a20c0caaf845f0fee27f46709295078606147f183c107620a5c05e8df30012197c3ac8757214a46849ec84ba86c3157c7bb80350179016e02d830384ca002c1d8849d06062a548a7931f13fa2ff461e8a88860f1e8c3f9430384ca4a541a7800b221e0ec48a7862300a20f0c1c1849d0ea23524269834b0cfe14a430185970b2618cc0a580dd09e60a5c3b793530d3608d425795190e161fcc50488a715120c0c3b1836116a6103a132c00b04ca12b4887862300a20ec424e875108be1dcc8a787f713fa2ff45e18a9484cb443c31183b11a92134c1a5826486072afc6408a4684cb188c34e929484270b7404d8b6728a106fe94e883d0c722b52041c55310221e2c32483d12696178a005c49d0ea220bc32580832abe117c30d8e9f0c46002c3b887f7140e26cc3088a8f150a475c544400b86061d44417861b093a192c041955f08be1fdc5028e250c4a061400b8e9f24124a5440c86110f2206fc958800b060e2a24109807d077e00cc0f8826521f60d44547831d04ce1d643ba853884cb09943ae9157006a16521dfcd3716ce5c8caa84213a5621e6c24f87590482084a183c2970152165432f8b3c860712743a8882f0c96020caaf845f0c361fdc50389b3140a273c712801724121624b11878f278a0c2c33a83070912116c24f875700fa1dd44c68a8f151214dc1df93f10605020e4178e9f252a192c40c86230c4a184430d849d0ea20d3c04180890ea6488c00c87a10f4a558c2e084810f2e028c2b547a5a29e1fdc3d1c9fd17fa1e2c54a47a185ba540c12385a50b5a35ec07f84dd0edd020e417861b252a0d3c3258611093a1d44041914f0fe627f45038bfd13662a24a218c3d245a1a323cbd4bf0eae1d6426b96ec8f2b475c542478f893a1d44417864b2abe117c30d87f7140e26cc3088a8f151236ec31a89bb085106fe18d81bf0f1d1e4632586231d3e07d43c8478f8f1e0c6a3c8c2dd2c9e1e3e0e284ae8f1b18d46fb44d595ae49cc57e42eb89aa0baa3c5cc3d24ae2b523c3c0bd00511de6269834a8ee7157c2de8f7701791dc6ab185c122ae120422a97371a4516fe077879b1b1510ce7bc91110635020e9049295104a3a7c16e985507ea020c25741efa6e64d6a028c5bf03de0ec4887843300a202f23b7d4bf0eb51d5614b8592865f2afc1978a628ea31d4424e4753878251e23a8c753016a1d3cab5937326b61e64358875113fa2a545448ce100b91d4e05a874f2ad64dcc9ad831f0ea61ac43b2831f016a1d4c3a7937326b655ac1ab8367051e29fc7d88bff0ea91d96419914f0f321d8c3a889fd150a) (ReplayFast.packedGroup 6 0x68c37086e501ce118c0f987f1140e26cc502896b0a6e02f425f84b915b21244722914c81bb419c551400b808a014402f800914ca139cb69800b070a056c2af87eb259e307c4928931173a11f406e415b8f361d6407785bf23421ce4221400b8012139c028805f019a0484b6980450f361d640778fe3022202f4a648a9b0fd6002c376819f1d3e188c12084dd0a3255d2090c051022f010c54740dd9fc620543cd80ef0eb2137411a851b101e0d72005ca09114e27fc492804500be0024532800b09ce20bc1c182fb05fa068c03086e121c61ce425a82ab1499017e02282a1001201445328fe309ce033404b879b16ce211c02f85490fd22f6ca6485810136093c3ae94dd1a1a18d40d18383098203744ff8ea10bd1025e7c8945117b63a7c04b405fa9a6299404b805f01cb039c11c4097905e0e0c5ba847d0b2e01843a3405f9fc63a7c31182472d7a621c7ee847b09b90146028800b00122afc02f8a97267e2acc27387f313fa2ff48a0805100be2a5c0058abf001229a427387f313fe24940c682d3008a18440ae8743105e0e0c072405180be0144022815d024200240058097022e2aacb158b0d0e861eec4ff892517d2356a08bc00909ce30cc004800b008a045c31c88112125045e2738f47153e14d41c2818d0fe21d0c4ff892501cb2fa417d409780be0144022815d0012002c27387f313fe025c4928aab2c56356c3a18be8812f0024005812100a2017c3088d49008a05744178383019a025c74e8a09114e039432c869b297e1d6412087410b823d12072ce9d070635242ff8529022e4d8401493f50b7209bc2e085010dc2453c85c870b190228c204bc4e70fe627fc50289fd1412249449889cf17fa3384453817102b644fc5518a9b18ca1c6c75684931a9a45ec24587e10aae1e0437a8991247e025a02fca9500120114273815d00be03343f989fd17fa204431c8841107a0f443ba80e522a61d64a288b75076a0dac7cc8f2b0e86504a0dec2d5052906a69aa8ad480bf002c6a4805e8243002400584e7008a057483881a300a206f40d4863d09ce2aac54f88110c7204820dec0450e6a1bbc8388bd700122dd45b7882f1d3e07d4375826b04ce4484a0985ad1d4635ec99741a98e6a1bbc8388bd70c2235244178c2904de045c3a0897d0f1217fcaa790a50e0905760058045069e113a071c81501c60f5202ec3d31439011624e8a8b1502017400496d302ba002c273804514ca3f8c2b9804321221fc44ff892512620cfc54492a7037a1f742ad8559035106f61328fe282bb2a2c54080cd00120174022815d1fc615642ad87dd2da6010c2738a650ae62a3c3908b3713fe2494498833f035329fc1c28d5b03f206a4745888d122e233c13e85dd1b4a351a0aec00900ba011496796d30016139c53287f313fa3384544815d1502010c0de8a8e82bb010c7f18bdb299249c4244815c837b3f8c15a803b03de06f215ac7eb0f36067c3ac41eb8a3213720dec7f313fe266c362889f0e42249419f8a071366281471289311fc615cc8de8899119e246c53f8385173e09f417e8fb50622351a02ec05d17b6157c02294d31fc6002c0de8367051e0cf470d80c70f3605748d08bb0837b01745ed800b008a534c22f800909ce53243f889fd19c206f405e8a88837b3f8c57a9271091256dc0aed3d90f360794029870080bb1274540805d008a07ac2e0859b05424f240ae8e9f0c4a20941238397037a2e9424d85ae83d70114a6980090016139c22f87f1140e26cc6bc8a8e80bb1274004804529a6139c22f82b500ba2a143f889fd19c23f8c2a9979480bb002c0228dd90012534c273845f056a2a243f889fd19c22a147f1927109124f649e4805d03d50ad6005879882e35dfc4098633184e10a4bbf85ff07ae43fa072c83d01bf1dd415a40cd80162a2202fc61105420d3c41783bf16e90116004800b008a033454a855f21ba35242a4881101ca0d5c0be828f00be29fc1b383d721720e149608ce519ce28845128a27091e031c49880df1c4a26cc2cf962d208a1cf4071914b067903960728d48819b2a5424e800b008a2f6c86e8d49102200242738170808b2a5424e80cd008a002400580e589ce0394408812198363e22072c4e7102218e47a38ab315e22a7c538812107de0e143f889ff13fa28244988bfd114e0d7c2ae840f01ca177495790b71fed0ab68ab834a819b1274545800b001201140668611029618cc033914f2da6196498e872713fa56bc5fe821f13ae52fc2d4882f2e9e0b32022ca95093a002c150834f06aa2044066859b0012139c02285c107820ab4385871b13ee1e2424696b287df1c9c57842ad9c7a1dd47c882ad02b90f0e0d48e8a808b002400584e706aa20443f989fd17fa0f0c41e91530eea0ad45ba84df1d5e00ec54484e714ca2a2c51787f31412229c50389b313fa2ff45408ed50e4e20440b190d3008a174c45990b703624dc46c143c380160d541e0c63915110dbe71385b286ab0334004800b0c22052c32c869b0c220a84126834f0ede0c1e26994d482970c1c2ff85290b8240448ab84c2819b2a54066836f06aa0024005881102960d5c0be828f00be29fc27082d3070a0f5c89f9313144238441f7414b819a0dbc005800909ce1fcc4fe8bfd229e1e2a090c14b1565033e245889f012d0336308836f06aa002c0048827105e)) (q (ReplayFast.packedGroup 6 0x16a495886430c8a22fc48e899b0a9207e4887982d0c2e00a4545830d2162282445382a31496071459082528547069c994425384a607cc0e280dd0a1611cc6b042a18fca0b6c16c8a8b111e1c3c2358e1c84cf0d841d88cb92376185c30a980e84830494028878906b61d5c2d4875909a64ac4887982d0c2e17b42f9830106460914133824107ee0c6c01c98752dee046c0a942958c72204461e83430b5623ac13589ad13fe1a3420287f284d71534604826a84fb04943f9931f063e139c3a78cb927aa13dc381426f8aa2153c4ff89c1035a2f1a135c9990af21c44366426988d62e820fcc61504a1049624e8051069e2a5400481f9179220a4883882709ce049438582690eea09ac559874b0de20f141378ffc84d701441a781f904d21dd4883870b1792139c3f889fd17fa2a54544874b1c2a1bc453f4269904e20a409287590eae09a47584265b0c25daa11ccd8103bd08063ac875713aa58e437241f995024f8454582390402041c5478051069e2a543908dd328de1c843f78a07136627fc49289c1190a07e4421840721ea29941ed83d9064a3e8a0fcc7210fde2814712906f09ce27fc132883903f22992132c6450c861fbc50488a7140a38944ff8c09107e1f74532976b25421a2211cca8f020e4f444ff8a07141208e44d988a7151624944e08a950efe1df43ba82010e4209942738a6503f20c9441a88370fda3584665426580a20d3c54a91e528de4b0453f4239951e041c5458a07136627f46428051152a08045428799255243d433c420180a22a220fcc721138224941928c091fb23c448f0882d168a4284858976a83eb0b4c1c282011ab507be23684650e2e22ca0ebc54d2ed50146028849c83ab18ac847405180a207540eb81f51529075eac28871299620a441381ef1d3a075c31041f580a207d40ea88112b0a0024a6596d303f22a2c5418a8d0d8648720fcc067186507d602887890eb207be438882725f220a20ebc26f1fba1d7486b84dc83ab21c4304882683171cf40c541d180ce43cc3a7419781f218ac2ff418d8e4e2a2a0add33515b5038e2b3860d0b650376209936d081d02f626984f881331fa40e8407585ba0ec471691e51676093c8b1405180a2127202fd2b129de4482028ca9500a22a0201ecce10a96122c83f867b0d8e00f2028c05f229e038c05e805f151e01d406e881107b20f6c3438009150604444ff89fd18122ff441e864d11722d1445f88f90132014465c4099822228244538a051c4a1cb46e6806714ca075c45992a101320e540ad415da4f23e44aba8b3b0cc65aca06ec7751f221d64a28862101ba20ba071c0bd00be2a3c08889ff13fa26645fe8ce1229e00241ed807501c64a3a0adc415305617ea071c07507a21dd43bb877d079a3e443ab846728a225ccb1c8c6d0c421b9436f882f039a2dd439c84df0bae2b6205ec05f02b6453c05e810708be4f444ff8a0513fa30244e78bfd0b360f641ed8687151611c49fb860d1722038c41e8a8d11921b0c5f7415b80be453c0048a8f00be0f6c05e8775079a2a0c545811113fe249460489c128a247940ad8a65031a075c1928b60820f002454140cd8c5600e202fca8f0012017c066939f1c2a20fc408807514fd03363ba87770eae1d64b1c86e50dbe068c13381970c4220bc06680dd020e2a8c0738111039227fc85e89251ab5041e8908e0b0612073206ec36b224103363ba87590eae58e437282670c4220bc1c186df0e16065c3bb87ef13fa28245fe88a7207a033435988410c66037492b8ad91c16294a06ec5a9060217f432d85fe819b188403a8cb924ae073439c8ad880bf2a3c06e80cd022228144fe89cf17fa385441f884315421f6c40886330c12038c02f85c8819b2a3c06e80cd08be057202fc56700be17fc26984db020e19745ba8b6f22c63e420aec7ef13fe27f46048bfd03a903360048ac702ba4f8400497ef107e2044066415d80122b040888a0513fa273c5fe96b52fde210c94e8ac90c66038e304815d28a2038a0aec79f0f3a00e407c83070a2d03765478009150602f4545845f27a227f45fe815d13fa2ff406e85ab00be134c30481ef305a019a0f7c9fd17fa1acc9248a09114e28144b589ff1382166c3be8777082607d44af895d03dd07d63d987b128aa0c146a841ef915627f45fe8a09114e28144b589ff181227040f7841324921f7414841ef88e21ecc3d882ab097e35448da801500ca42da0c6c54d1fb505763bf859b08be1a1c0c6815d0b8629fc40993f7241d05762cd845f02b906360c6831f0cfa019c1d882dd0fd64eec18a418d8efe166c22f868702bb2cdc4ff8c0902b902f60048a8f150602f4545417194fe204c75440bd817a2a120aec47127ee2e44907415b8c1a038e30480e309a6136c5ba8029008a03cc8a84121849e3c22071cbb10df101d617a860900ea10642698b7481bb16ac066c609060e017a05ec4710e5a4d3a03ac609105d017e306860900bb159c29440518c421c8c0e58fac808b17f438c400ba5ca1e6c0ad8b991f22109a004c49d1502017c004805114ca139c02280cd0242002c39687f113fe249402e93c500ea0e145ce847b08fa00d42638453226901d639687f1140e26cc502896b1c4a3f8c55182a30eea01d43198df680bb1cb43f889ff124a282445389fd19c224c40218fe301ba0e146ad80e300ba) (ReplayFast.packedGroup 6 0x18b48cb8a8923c20b9c3d788bf25161a4c56b8a3702be3e12134c8130c5a441441d95f884cf09a4541425380d2002402d814702b2094c30b861500523074160985f04cd0a562b384db0cc6118213ed00f0a29099e2b387eb0dda015c24a869b0bda5cfa129c06900b6051c0ac825304cd09a65458a65145e01bc8da4267a7a227f45fe828904ca18cc8828a8d15422a945338259153109962b385290bfe4d84b584253801201a402d81470ace092639f903482b3052400486170c2a00a40a5c2470a65052600483ab105d051e54193d113fe30240a391011482092451d414794e2092453b40df81be2cec77081e51e86597206fd6b30fd6127c1e740cf80ce1fca02dc1f300d200240a380670fe627f45fe805b0abe1fac16880cf259e2a3c06f81490c22157c004816d0296094c32c954f0d365504ae391da81bf01a403387f3140e26cc4fe8bfd140a38944ff892508be1dec5458a7f14ca2a2451783111abe1cdc80f81b1071630d2067c009028e0d4c03480670fe627f45fe845f07fe056c4088a8f0ef62a2451787370c722284986815880b701a403387f313fa33845fe89ff08be0a5c06f821f151e016c308825280b7019c0df878b00b60a1441d8a89151629945178a850aa6033c92a42539a92163c156859281bf01a400483ab02b6204406f81be82b700241d5873a828f00240b6801700d20eec19a804f26fe087c3088e9f0c4a188c1608365038a15c411985890dfa19d45478e3913fa281c5fe89b3037e1e2c1e8883b2e76415c5444125a1c214aa083c00907764e92061c28106d1026e56d86491596056ca4c8b7f01860a14286813913c101a64da800880a3153479240318b0e16f42af941c8013127402880431502026c0288a6509ce09a43f989ff18123f8c083854d0aee118ca888069140e26cc8049101124a099401889fd19c228147128009024a1b9424281a31ab60bec1c18a8f0a5e2a34129899b04ce28bc53f8a8503fa5acc0a384868063026c0288a6509ce09a43f98a09114e281c4d98a05139e27fc4928c0900123f8c41987e305a60b5408382652a220bbc8048a8f151a14bc01887151b1109a6544810700a23f8c2a6812510b620a41c192d101365b4c53284e70fe627fc604892505f6068c84d4031a14200c4a244009824a026c02880090f3603bcb1c8e0b04010496092849c84cf153431a8d4c84a71b24365888f053244acbd642358cee2bc2109c90d254a2a620bfc3b122a206ec0bf41f58c6e1d1204dc49d00a204947f180090086017c083854d013607d4109409b80a23f8c083854d0012049402f80430136084e97f870b1c3a118c0fcc6e50392039a04dc0511fc6041c2a6812516ae0ba41a983b105ba4b94109809b164e46045b380390fe6070c6d9875709ae13344ff8a07007601842608029133226cc1b18103015e01cc46788e915121e64346920b0bc107d61d881fd1c59017e3cd80ef16a21d6448c93d908b658e402f91a0824b2a2c08380511fc6020e2a6829080eb18e42a6881113fe27f450382e7181226645fe940d13664a5c2bb85df261a36d422291c680a3127454a8a8100ea07d409287ab00a2002403387f313fa2ff454185ab0a9a2a2431c940d25820a5203ac49d152a01d40fa8051001207e40418aad15662a5c2a6827d07620b744ff91f913f907e60fa881100ea01441a988a325fe1c2c1e095ae8107049403a8cd50e9e07d43d5805100121fcc4fe8bfd150616ac2a68a890c720a54a06407583ea04940288009010601d424e8a9515062a042a6881515122a2ca2e863925822a347c38a208107127454a80670f560f0440887f313fa2a0c5458a890a9a5174173940c80eb127453f8a9505ba049465c81f500a2002403a831f1d9618a427896e503f101d61d881f500a201d404141f995062a2ca2e8a8c81071fcc60d89ff150a266404141f5801204940fa81f9046a014453f90b904831d0ca0242398f12515a11acbc925fe3df42699639305a614c11a41f583ea12720fcc125047204941b08b7522a217f40fc82412bea31fa120cb7506fa091c11a882e83f30d845ba81f90a2a091c26d8b708473185426983bf25d617f20fcc1f90bfe08d630b802883eb2a540288241046a08e48a78a8109ce2a2435987f313fa2ff44ff8931124a169c7888c7d151a1e0c5a28a7f122a07d45324239950208d400480510482139c3f98a07136627fc4928c09138204943d5881704a61f6c3ee87df1512099c41b8839151a0f645328a8315160994a5992970e1e27245b08fab2712241c11c426784a61f7409282350482139c3f98a09114e27fc4928c090f56205c0838a8d151629943878fdb059609947d5918684a708d400480510482139c3f989fd17fa27fc4928c0915123c445418253151a0f6453293ad11862d1454582650e1e1b0c41690b12142266c0d882690379094e41f88410eea18cc2d48f91008a185c191423580a2090427387f31412229c4fe8bfd13fe24c409287ab0dd21e243ac823504a6453c3598a812da6169c1338f11298a09ec53f855d14c9099e54f8c3114e1094e09287890eae134c2d4836124f23e441918b6f16ea0dec63f861700890906540812504ce1acc120812504ce2a3433789ff13fa2ff47c48051001204943d5824104ce2a0c8a78a89151a29fc2d395e50c663f0c35082a10eea))) (q (q (ReplayFast.packedGroup 6 0x1164aa08061151e05bc2bf827f158a39e402740cf8a3e1fbc50389b313fa2ff44ff899910222a2431c82e720164c3434686cd020a01d429790be812f1ac400483bb105e4e945a881c91db61fa495894830dca58e423c8b3d2ef618a4b8d85231ca21452008ca8f007a025c0ac8067019e020c034967b00120d040ac80090a8e50143f98739140a25ac54485370022041c41786a7038e0b04c2f97832641004638580110446426425f40cf812e00f43088009021620bc60e847d09a644ea04bc06902662bd404b8acb00ea033a099c097026600f40d8851f04021dd46e94133836218e4033803d012e20443f989fd17fa20f43ba87572c721b94c438e0b0346059485e4097826629dc0ad823d012d04ce0ad8811010600f403480090266409c38595cd13fa2ff40df878b107636fc544415b821600f20a4c32b0719041e0048c1d077a10bc34b84d3214a4dd4114408381062a3a04bc06915ea00f4004810b204e1ac43858a772c6e056c04b87750e95020e0048149077601a408380831f3e1fcc4fe8bfd007a20bc0b6826b0d4e4bfc0e591812f064ac49d185a90eea0a2407385690c5a29fa0b6ce29036105260418069217200240b681490d4e18540a58a7e8293052453f416d807a041c0418f9f0fe627f45fe881102da18e441e8775040105b60348a3b14e211a45624107807a1ac40418009020e05fc0b641b3902206fa0bfc03d0012409c38580692b9a27f45fe829702fe056c3088303206905fe40881bf0eea05763ac8757123246843844107801205b404181b10abe00f400490270e1601a485c81070c220922083cf9f0e961dd40ae8a7e810700f40418107256200241dd958f0392042ca5d92ec810701a40418067007a06c43f989ff13fa26645fe817f036605641348a7e8367204431c8dd5151905fe085873902fe0564a02417f902218e40df80510eea4d12085c0090e9205b2041c03d0362020c08587151519042e0d8803d0106019c532810b0346071c0b2c0670fe627f45fe81652da63bf40ac41658fe627f45fe89ff124a0bec1c1882f1dfa1a9a085c03d021601a437282892c725dec3ab87750a4614843a585b90ace09f2085c16d0011020e39c8e0b0dd61b8474981a322420b445328c35070620bc27b80291c52185a027cac10c7e36ea01eca8f1516002401e8083066e0eec390804f015e06c4085816527a206cc4ff8a0513fa2704604896b17fa478453f8a83232e47b42388537117e12fc455801503fe42a20b2c0090776572c146816d02ca4ac49cb80532bf61d742bd91a0821706c4004803d01060cdc1dd8721009e2cdc4ff89fd140e30245fe89b302fe06cc8f08a7f1506465c8f684710a6e22fc781857f0d26042c7c241b38fb61f744098a9926524e5433d417f82ca05fa0d8c069151105960048d3d28fa4dfa041c069009e019c59b89ff13fa2ff439089251512020c53f83f114ca2a0c819919723da478441690a1071606c473b408380d2013c544967b001201a40338b3713fa2ff439b81f305ed013e0278a8e80fb14dc14d404f951600f4027807d02ca019a03ec04f06a600f40348a8902ca29940d9815b00fa020c5418259151906ce59b89fd17fa00241ff8187902218e461e807ba61a01ea0b2c00920b24e5c8ea8fdd2cb9020e00483f306b61854296802880fb00241d58186809f00240ac807d00ce013c0418a8280fb01a40ac800903e62cdc4fe8bfd15120bdc61e405b8ace1a6c0a3403d951e2a2c034805b00fa59ec7cf8b3713fa2ff453f8a8907e2465c8f691e1168a099c54181650f3200f454241659f3e2cdc4fe8bfd07e247848f6919711862d145178a4b140a273c71289ff1812270468c81650c72087c54687770d86300465282a320de06cc858919f203d05965fe89991812346427f9105043e15340b286c706b215dc03290a71125099e0348a8900b63e7c59b89fd17fa01f4b3d817f80120eec0bf86390e75087e2b387eb00a615ea0bfc21f1a3238f4458877500a611ba03ec06900fa05fc13383c104d5099e02d817f1a321fbc4ff8c0915162a0c5328a2f149601bc72c8c1882ff01f403483c102b501f60bf807d04d6099c547426b80120eac16e946f0292185c30a8029048e540c8dd841f294d099e034817f00b634643f78a07136627fc49289c115123e7c5458a8314ca28bc525806f035e3b5460c927f18064c0c3f18565231901f602d8d1900d205fc3f789fd17fa0d4c408915310820f4403e800905ba2d3ca818a0d039d01f603e8a8282ff056c5478009009e016c68c95cd13fa33845fe83531f3e0ffc408877b22a621049868bdb02fe28bc54282538b4225020bfc00900b6014c0b685d92d65057e26d8514828f1cac2ff80f9007101f603387f313fa2ff44ff8811151218e4173807504d620f447583cc80b701a49e889fd17fa051c03e815f00b629fc316877500120cd41dd937f0b52185c95897170601016e0af814700b6159c004937f03ee1fac14a92b082bf01a402d93d113fe302450389b302fe18e4541815f00e905fe6d38ac482bf36ec54440df95423a2454c407d8012051c19a83bb00d2016c9e889fd17fa0a2400b82dd02fe344c5068bd1169e0f44211807d01be1e2c334407d80fa62dc118414780d2016c9e88a07136627f45fe89ff181227040a3815904a62a3c1338a7f1026) (ReplayFast.packedGroup 6 0x5940ad804704da2a54008870f0fe227f45fe89ff0f5607cc13a8d490c0a037453490c9152e065c1b085ff0c0618cc31384db108200e45b780a681bb004438787f113fa2ff450289cf02fe27fcc0386c3138231341428a09114e0a5c92483db301622d406e429780221c3c146d3a7015509d638787f113fa2ff450289cf0d8605fc4ff98071382313414281891501011e54a826d0e1e0594163887d0f56025c343800102b61fc44ff828d1a9218141358a65219209d4361804715350a36008870f0d861fc44ff89c1189a0a144fe8bfd140a273c90382c710fa09fc5328f131fd204a4a5f8a7f050f473c73d428580221db440e825f0dad09fe008870f0fe227f45fe8a05139e27fc13c839318a509e60088c4d0aea1c3c3619207300e3fa480f926884eb065c1b094bf0bfe180c352862709a643aa136c001151909ae2de86050c1a251c1324165952a000404b8a6502ca07860048f1c82cb004400086e313fe313472b94b71412229c4fe8bfd140a273c0ad81e1151a09ac527816507320804055426b989a24940d788df1501078600886e313fe52dc4fe8bfd140a273c0f086c3240e09ac025826884d700446268e5702523c4c7f4426990fa52fc3e787d10a7a23620f0c3ff0f5652dc2b98a5b03c2081a0c4c0110fe227f45fe8189274e22ca129c25324ad09563e5802880032a2c0008fe304aa2cdc4ff8c4d1bc6025a12ac1170001088e008935c836300443b38dd68337303c8578b6f230a00e42da9437049e565a000c001012e055e2f78a8a80030004547401f86b65e32000c009033606c4000873d012e007c1678789018303043e7407b8fe627fc64290c900f5007e0ad860504461cf40ad8a652bee1e24b69801f0c56189c0ab8038803f18146a4852922ae430200dc00900222af455496c705a60e1404e8e15227e31f404f855d0402103c13d850f123a0abc00d801f245624cc12a419b801200440d88a65033634645888ab90732314a0cdc009036200040cd82cf0f121d643ab942d2dbd05ae3ac816b0fa20a1c164419b833600440ad8605044657dc9118c5284cf049c34f85fe8337002455e8a650336056c30282238f120d6c2d492791f22033402241b18002299404b8a8f0fe627fc86481b114fd00060008561162500063f98009000227f450389b304462a3c39e8267059e1e243e7852727862a22133c15b04b2157c130c5bd0e7a303c3c48dc5215e38dca9d9185286e16d212cc6e90493080c542422380022a3c163873d044608f66d58789277e08d64ba87008447088c547422984062b6a111c73d0f12512a000ca8b152a00046108096843f21f4c109184840f00446eb400194ca056c2b98207012e00043948a4a80031ba43f88c852a1600443b6876b0fe227fc6268f131176248448589fd17fa281448889250002293a103ca650dd2056c2b983ff2446025c52581e180221db43f889ff189a3c4c3b588bb1242242c4fe8bfd140a24444928001835e09e4158820703c23e7400040ed8c5603b2109c013140e23944fe8bfd16c222dc47a88d3038e01da101c01119c22ff42a99257253a4aec90a828513c10806008908483ff00447ab919505021ef428490010ded02ae00880aa838f0044900415b893a2a0c0338a8b14ca025c393815a837f3f9c34941b18f120f920bfc0110f064902023c0110e1e1fbc50289cf13fa2ff49c1920713fe313472b896b0926011c2aa8557194e05b47f488bf12fe412c0b288ab065600520b6c0110ca656bc09c8eac82cb0044035c3a118a5011e008870f0fde28144e789fd17fa4e0c90389ff189a395c670892523e6227c95d82d722523fa42d18047132206bc194806a82b700443f789ff105a056c3f087e30da1056e00887ef13fe313472b89c1189e5cac459906323e60b5c8c682f1174105663c4873d215e38dc216413380221fcc4fe8ce117fa4aec049410b8fe6276c4ff41058c1a159c2da40df8a52136c02240cf89b61c4a04bc009152501eea858a96809303e423a90f70d4500462108009801226d4008403dad7610ea008c49d001200f41018010807b127401e80cf007a002469f803d020a00f40218a951512012401e800904da01ea024c03d009200244398067012e42e43f989ff18123bbc06f40cf801221cc04b8829104e518460e407b812e00241ff90b914ce2a6c11e864910221fcca4c8c1b00f5025e004809710e6042c0678743220d042e1018008819f002404b8d3f0012025c4398547019e025c5bd8a8313f2019c083c7f513fe30242b74105801221cc2a340cf812e002443987892311025e008849c80d313545784011801200445e9803d802200f403387f313fe2494033800929ca299442e882904c23ff41c196d31db900f65478097019e01a40088a8900ce42443f889ff13fa338450389b318120024532885d1fc620cc1ff8ec31c9e0984b698213007a2b5c5508235254900f66049101150a00f454640cf8022002413a92bd10ba1e6c6bb964c812f0044a72800881070cdc0ba808501b5013e23d865a807b1c843f789fd19c2125c4ff89c10e1a1b0c6048fdb1f76281c4d98a05139e2e1470e986508d619049224011952a020c0048011066e0eec057803d00d20ffc41786b1012e147c3f789ff140e30244d980cf02b21a9c97f98530396039c23196391a5a115459e831d0eba)) (q (ReplayFast.packedGroup 6 0x26cc16d82e7181228144e789112172293485a8a670e3a17e44ec84eb26de15dc2bf87e100de0be494190be82cb127402381ef0d9e0594568829915f629f486687f306b22aac4ff8a07157e3024626906913660dac2fa81cd84c60e0c0c8c7ab13b213a4275868b0aee18cc2a4854d0541059654487ab008e05940c8808d012e01d63f98a07136627f45fe89ff189a30240f786cf0f564ed417385f505b6098c03a8a7514d20c041cb88bf13b2233c275936f0aee15fc0b1931480eb27fc62685f50706098c8e5906901622abc50389b313fe30243d5807513b20d842b384e909d64544345857f0c66018403785151466136c5b7909c811b02345354191839a07cc3f989ff189a101c0c880752e3e006a0c8c2ad21922a620b2ca89008e059454182c703de1d0c3f989ff140e26cc4fe8bfd189a1eac03a809706c217d40c883830c6645442fe82a086730d84a6e87590eae0c8c2d4824d09b20ea478642d98c660a861b082418a2a136c26c8b6f20c9073653882a1219a2a7a0b2c047048207ba023c0470939057e16a81cd0595011e54a804707e642e40f78a7f0fe627fc4fe815f14e20a840b28ab282bf2ff409ac2c1026a2f6c86e833e826b0ce43ba82d50c6618e41b0815f2d65011e54a83f32172011c54481ef07fe1fcc16c89fd17fa10446a481350536052c1b3c61300510b664fe8bfd2efe2a8c54d8a4d05960d9c16c871d02da2502023ca9507e642e40238a7e830f27f45fe8186808f011c54481ef1836104631c8c3d05aa073619f83d10eea514423381cd21763e645b783a906f510163a184050dde2dba207c7750671101eb8f82b087e7299404b81ef07de0fcc23d8b6f080b1d0c3f58e9317b50fce0f787430dbd0fc6309860f00510fbe8668a7e868b51441a241779a2205ec3a694d7005205dcaca942486ab3524302819705e60fbc01c432d8c0a04d201ec87d1a220b141d3803c83174fa42088ba5065a0d52060c78924f21d5c060942d03150fbe1268eff09b65aca1d9c3b30e123d0caa2953b2cba3c220f7c0050939004600881ee832300440c8425d802209721c0c01119890026004838087cb002431743db801213f21eac0112b5d0f4e0048f5e842b004410a40eb801203aa04fc011013d0b9e00882e68203004408040638022018a04ec01101390f3e0088650811b002404643c7802246ba1e2c00928010f0e00490968783004485343bf80225fb21dec011189d0eee008920e876b004490343b180224eb21d5c01125750e660088f10872f00447e1439580225a7a1c6c0111d510e2e0088fd886eb004459a43738012195a116c00904590dae00485cc86d30044629436780224c321b2c0111ba90d7e0048eb286bb002462f435b802245b20c1c00903050d6600888fe86ab002420e434f80123fc21a1c00926d10cfe0089152867b00448f4432b80124b8a194c0092fa90c960088e3c86230024b63430d8012581a183c01129890c1600891fe860700448f0430180224d3217dc0111e510bde008919485e3004495942ef80224592176c01124cd0b860088c7c85b7004484a42d9802232d216bc01118010b56008883c85a3004441f42cf80120dd2166c0110bbd0b2e00888408593002417042c180120b3a153c009054d0ad60048abc8563002453d42a580120a92157c00914890ab60048ace8547002458542a180122be214cc00916310a360048ade850f0024318427580120f1a136c011103509ae00888208477002453041df80122aa2023c55f008e0d84b2e860104e903863b680e0835f2e64baa40a79a9218140c9814709b6134c12680a683273524302852882cb31342f3415b90fa0a1a09acd4906c2011c25e860280d721f4135404785360d84a6b8b6d06f6091c5b7802909b6184c3014005951600240008005008e2c2c2f78043160d011e04b8047000a3f8c38787f113fe313440140478086001600081e100022a340028047152a0024008870f0fe227f45fe8a05139e27fc62689c10d8601ac53d8a7114d20a14788828c80d7025c09a80110e1e01aa09ac70f0fe2321409a950b156504d6008870f0fe227fc62686c313820a144fe8bfd140a273c0558f111501001604b826d14ca001454a404180221dac6eb400580221c3c3f889ff21921b0c4e08c4d050a27f45fe8a05139e2664492804702b615ccc03920727062a242fc80ab116e22ec010889b116619144698909123625e4420823b027204d40d78299008229fc00280110ab213142f240058abe166c38787f113fa2ff42b9800506c2077c74d844d02ca2312020c7e51832064c02042998022011c38787f113fe27043618c4d050a43244fe8bfd140a273c54485f9015619144208139035e0ffc4cd829900220b440ad855f10820f44b698361287e0a6e30783be8533004449741af9d5a2a120c9c1af0326442c601844711190a5e1b0837b2076597434d827589b214520b2c0111c7a454c3ba803b09b61d7c28a824d0d35011e0088001008e3f8c5328a8d0e1e059414b87f113fe313449280971e2617bc72b8ab916961dac45b88df078609d214bc1650002011c5328a8d0e1e21a404b82970cca0dcc70990c90bde2a9214bc001151a1c3c7098097008e05940008a65151a3f8c2f78adb0aa609d60088a8f0ec20bb20b2c043008f000402381e0814f2dbc3c24047812e) (q (ReplayFast.packedGroup 6 0xd4c03d80fd007b29ac516854d246a39b46e69013296900de04e801b008e1eac01b807102161fcc4ff89fd19c200f4091935513b62b0201ec1ef0bb61fcc4fe8bfd003204b41f485db02e621f40af803d0232355a096c17310fa1d3419081768217006c01b80710102027402381ef080a07bc3f989fd17fa52fc0af810b28a21d5c3198d11099a147201bc09d0036011c01b83e9013e028409682af05460ab438d854d1a9504b60f785db0d9e1eac3f989ff140a31344b585f913b62b245288a350e360da4103839f13b213ac274907282330fa40b9887d0a7e031ea6b86fe8143199c0b9887d0b8a028ca2386bb02a614fc08c83e4813f199c0b9887d0b7a4f3c35d8d2f276100de1ff809d0036011c34381ef0d9e052c151809f055a153464589ff140e302449288e503ae00dc157806f19f61194050823b2656004c89b8149025a05a406381bd11ed00de08e80370215027e2cd868729920f14110809e8297027400d807b010104ae4ed8a82821752fc01c82bf02b503f643e817b023a0afc88488d1070634e4385836881031eac0858a8280f7166c023887d03de53242de8221014203f46888269058a1c2c3f889fd17fa04ac03d86af2bda1dd47ab83d1010104ae43e817b29d6442421d8039230a17aa07ec59b299216f4110887d191e54d401c965d057e1f24040409f8b7a21f410f8269013e52fcb4186b70f9a39ea063cc8b140e23944ff892500de33ec6de82fd08da097c5b088bb11ea24140b4932b0369027604e849c81431d0c134409f9a2221f4a5f84490a7a5c0a04ec097010f0fbc532407b869210fa038c2a3051a012638d88a526a901165518a9b26aa365c3dd401b893a07bc0228735008e006c03d80490c5603e403881970a2a1814af04049810e01ec39a8bad00e2012430286a3013a027c063803880e31cd42fe8d3300e1012600b8bad00921cd40508039069a0234054c1e72e25028639a853d0c4e10c42ff8bd701e650f4014408780f61cd404380a1006618ac07c80712bc21452038c0711d4902860438735175a027404f80390152028435180c785721f4435687d281533be42fe40a1975a1cd401c84310e6a1a3c095409f80f61cd401b8ea4813b2eb404e82bd0071027639a853d0c4e027416186a2813b1cd4139404980f60274063809f02e618ac1f480f90092054c0548b6e813f21f439a8bad013e05e405040c790fa01ec39a817b013e031c30383210d45031e07c862b07f2145c3e38d8a813f21f439a8bad013e02863e787d10a7e49ba04fc87d0c160ea438386fa813b21f403d8bd71a92181407e81cd29ae065cb2e8bad00720aa415f8081869210da03dc7350ace340403d85d90102065c30587890645020639a8081052501ee39a807b1a02159c30692cb007203e40cb85150d4658e4373407b8ace18142de8db70b1d006e00d80c70531006e53280450dd2011c3d5814b014201ec15a828d03be0c4400d809d227e38541c682e1013e157414f8306810f2f5c6a486050b96164c8388f73010e45da050c047008a052c0f787350f56159c050807b055e0ad40ef801b070a0b4c0f9873303f6164415680610c0a16f42c9407b808e01140a5807a8143159c2e280a0829703b40f740fd8c0a352443e873502f6251c2b18f730e0e18ac83884a3032a1eda050d41901420412076c73512fa25c40dc4045893a299402280970fe627fc62685e715010116022804706c20bd4b2e833929ba52fc2fe81970c0e052c35140c794fa43345554045893a2994022809703de5014385908d0fe10116023804501da2a540ea82a7082e0d5c0f780c702fa18146a4868714fe09d416983d72192258c608894912ce28840d180612432080470a859304f60eec2e5849302d6446c07e40ed808e03b4586829914fa1c6c3f889ff2192075455540ed808e03b40eac6051a92065ca5f85a92d65064630285bd0c1a0992035c06b1ee505ae3a186051a921b7c03586ef08fa1404b6c865b04ce164a076c04514ca01ec04b406b8e863a4a022c0470c0a07bc6a4806b10fa0cb40228a7f054e05f4063828f2192124c4b380ed06e21c7c179819101fb0dc43028d4901fa413423185970dca40444ea81d50bfd047e31594be808b025c023806b03de047c0228a650fe627fc864816b1555011643e86051a92065c0e68039057e59749e48f73069210f421b822129ae1ad434f847d09f2133c02241cd8c0a35243138529099614720b5c87d0c0a352434387ab065a0bcc0b581918b96251c2b185930c5638c4c18416b8fe627fc50289fd219224444b58bfd15462a6c5268a310e360bb4249816d00264a1c3c18c051ead047e02381ef01db1d0c08f86051a9209a40768500808f011c24e416581622aba03ac78902d5011e02380750582025c3f989ff01825d6203ac1ef008e01d4046c97d13aa41c203ac2c7008e07bc39a823c808f12740c88047053229f41ac8abe808f2a2402381650322023485c809700ea29fa0c8c165008e07bc3678191161a2b4414c8afb14fa298cb1587f30e3a0ef44ff8a07040e0da460489b3039906465448097008e059454187f313fe313464283ff03de1b3c3d593b5016217d41c182f90322110453686330c72159c150419193fe31342fa838304c6302450389b30d9e17e40c842f98fe627fc62685f5276a098c4fe8bfd140e) (ReplayFast.packedGroup 6 0x15c017813b05c21952019c071000a000401b83ff00aa027c53e872d0fe206c44ff916f189a299c0198a6b0a9a39b491a82112969027e02a8071013e2a52016c507005900ce2c380332cba02da04fc01b000a00dc00080d301fa081428f87f103621dec4ff8c4d0bf20bbc44d88ef004225e44cc8c091506153404f923481fb0d042e28a830a9a36cc03080d52a821142069c0370b8a0014000801b0b0e157c11782b301a600ccb0b40d3856e0d0439c81e702250156532801b006e001400085c501c6127c08298330ace128415980550a3e1fc44ff80d3219203f455540d3803600dc00280010b8a038c24f81053066159c25082b300aa08142b393c914fd01561a08739057608aa019c5c502f6161c2af822f04420064b2e82b3004608fc019837d0ce203fc02a80d281fb18342b385c506dd035e88a83d480af23d43f88a0711ca27f45fe81c7064a0f5405d8139079900c6306801b0c0a00c48b04037812e001407e8fe314ca019c00086cf0fe600dc06b812d151100de033813d000a03f453287f3140e26cc4ff90c900023f8c02b803707d6411c3cd81ae80af006c2af800b21961e6c96787590fd618cc0cf80571dc64c6c2dd412d8fe627fc62682ef1fc617e450389b313fa3384864899900023ba43b3812d116623a407640d7803627fc62685f9140e26cc57a80d70b9e1294774413d815e03f40388a8900ce1fcc4ff8c4d14ca0bbc7f185f9140e26cc1ff8ee90ece00ae5b0813d00563f9c29b8692827b07d46df412d80162a6a07ec06701fa2a243f981d300e104963ba8f3281fb019c53287f301fa006c54a89ff140a27f45038c4d1c4a2ff44d9851f00e22a2452585370a0a04943228dba81fb019c5328a950fe6001400080fd00e1049617785f902470c0c5a296a116c103f64ff8c4d05de281c4d989fd17fa281471290c907fe2a2453f85f90606061c2b3872d0a6e088c6dd8645168a03f45b041198ef606c45b140b78b8a157c1108118800b025c0338004814f1da43dc825b04d5001653280051519028626d8fb8802b091c3514005814e005405083ff00e200143678353016e2d9454a40b7967227fc62685f90e2a06c417789fd17fa28144e789111c4a2664492877705ae1dec16a813d16c222cc45d88b7127e2d144748d43120a077414080b71d1614240da87e30d920bfc2628304814f3f8c03880a1002a2a5459c82d713fa2ff43bb82d5027a27fc6268a05139e3894604871506a60ffc0538a83021624fc0ff83e0814f27f45fe877705aa18cc1e880a6823316f42af817b06825cec117402f805e042e177835b01cb17e45b0402f827a24fc4d2802f07c102860508a64816f1c543bb82d7064a193c1f0822303b6301425986f6814301c4546908d167102360cb82f3007101f61a0842480d7194c1ef84fe802b025c5448a65151a0ffc035801500fa3f8c03881c1000a274459c81b1040e0da44ff89fd140e1da41c183a1071e266467089b30a5e008444d897911de03b40508a7f01ca2a1203ec071152a42e40468a8c802b2a24546807100fa3f8c53281f300d6070400286cf07fe1c5459c81b1040e0da44ff8a05140e1da41d0838f124a38944b589cf136614bc5b088b311760084456891f043223a46a1890512b6028429b8e4104ae46fc349827703ba005437981b5016e4c0207ec4df29ae39b4274842b0d1600a431980f3048103b61c092551fea33f2063c56704a10236092801b13a237bc3bb82d7140a27f41928e2517fa1914321808d128101ae04b8a89151a0ffc03580af01da29940388fe309c6006c4e88def040e0da44fe8a070ed20e8467089b301fa031c54240fd803601ac2718def140e26cc0768a651fc601c44e88369071e0e841c182070ed206c40028a7f0a5e008444d897911de0284072c01b150607f407240ed952a2a245328071151a138c00d89d11bde1ddc4ff8a0513fa281c1928c4d1c4a2ff44d986450bf20bbc10b9103011b0bdc720406b812e2a24035835300fa29947f18067000a1b3c0f980af00e21fcc4ff8a05140e31344b589b30bf23ba42e785f50a5e1d9c010889b116e256c4bc88ef115e0054050808c818f18d47f2925481431fcc4ff89991812153404fd51121b615dc18283c1098902362a291be80fb01f45444081950602c4542407d80362a541ff806703e615145478a8d0fe627f45fe8a051c4a0b5c03e836480e3006c547406b80ce021a00dc06700350126b428278808f31348b591ed0155006e021801a806f2a642348a308037127401b8049003500de0f78037011a02040f7803717ae01c439a86e90036011c3d5859f0a0218740358561093a4c7c04ec24913f9020601b81ef17ae01c4023887d010205cc04e809f0bb60fa4063409f83de011c0768036813b21f45eb87350b9602742cf82df1e9a140204ec0330e6a41c49ce8cb68103011c0f780370e6a09a2038c49d03de011c01b801b00e2012203dc3d105a101c639a855f0b7a303c03886670b6a50dca8b907080e31cd46808ef922421cd46808ef9175a16f4607855f2dba015c90691610b6a1a54a1e4037806e1272024c081012d00de5328037007b025c1ac8a80806f2a5404e801b006e29d401e804914d900f61588a7507fe0d4c023871b0fe227fc626807107d2027c050803c80e30ac453a80470e361fc44ff8c4d07fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4e454280a11506152c07e80250046042ca7785fd025903f600080fd001a53bcb1c847f09e613dc3ab811f07f103f600080fd0052072c9324127800211f423d86dd2e39013e00086051a9205e41dc808b024e165c22b804e8277319c00040a1800218146a48f7705e659dc25480a08273000401d87f113fa2ff400e8a7f0c5a1dd42d487570eb24ac426987eb0bfa3524a7782450215041605d87f2818f031c3f9403b807604144118a8c82273f4452e4105800200ec074c01d19aa015e38d873314b500ee53f87f10076015c05dd16f151d015e01d80bb0fe227fc6268a7f003a1b3c3d58a8322d648d4736854d07224ab470e404784ba2a2201dc0010fe227f45fe8a05139e38944ff8c4d14fe00742b380e90c1a011c1948a8d151e0f743bb82d722ce0d6c8b8916b16c2407c7fd84fb076a1ef436486cb053a2234bbd84db09a600ec5dd84572bce2c6c02b404780021fc44fe8a7f01d21a1c306856701762ff4502896b003a33545468a4b07ba011c51780e5020a2eec011860b027651cc2ff84db0cb50416000859b01ca00a4c29846308fe2cf48268775297e12441928129119103a6000856701761fc44fe8bfd003a03a41948633020a044c1dc81390277000400681c308ae4ac4b468a0d0bfd04e600080230ace04b6a3984db2af1044e0728289050e0992082c00105920cdc0828023077202140ba958f2915041607280d281fb009c269947281d32a3400080bb003a29fc66a87ab0fe2281c4d989fd17fa281448883ff07ba03f4517810501ca008c08586e50346292c5448f9d05ce0b6c0748206821758e46f8847e820b000414480e5177600a414381cb2f061a6c13240fd800202ec00e833701ca034c01180851bfa548495884db28e5039600080270ace134cb9f94730d360034a778d2d0a51034e0008bbb00520a1c0e580010d060c7205dc0010fe200742af80bb018e16f4a0880d30002030c06bc0e718cd034e000855f0b7a5044a0b8027076e072c43e82c5217609c49589835177a0684a1891850dc21634647942729b5031e64283ff151202fe03386a88177007403e8191151a007403e8a7f07fe1b3c05f80c3145e02ec5cd8a88817702ec57a40c38d22000205fc00100fa0ffc36787ab19aa28bc54480bb8fe227f45fe83dd140a24448f683b1168a22fc480891d1496004c8af81d901760e441b440bb80ce06dc105407d80020cdc2e08c4080e31ddc053401d812e2a2c54a8a8d003a1b0c38787f113fe28144fe89c1189a273c5fe8285076a29fc542806b22d63fa2017cad5158a45e4017401d95162a3404b801d14fe1c3c71a8a80803b2a2c54a8a8d003a01c42558a7f15062a3c343870f0fe227fcc03827f0c1a27f4502896b0956011c00b8a2f01721c3c36184712652292c0d3925d00fa48ea05cc00110fa0cd416381430db63dfc04340b780ce48d4bc991ea808f0004306887d02f60cdc2e286db0d7500761ff8a8b152a2a343f989fd17fa28144e789ff189a270403886c30e1e0a14023801c810f52fc3ea407d867a25ea00ec0670fe227f45fe8a05139e27fc6268c0907a62a8c54c8a9f15421eac9c18e6d07620da400e82e7117d01c604b8a9500e201f40438a7e813f00040e281bb1a221e1a04ac001058e02cc19a85bd2b9e03dc668853f0c3202e40b98c8f2bda4e2c3604087951a09fc545407d8abe16f4302858f0c1a455c0c9407180e2025a03ccc4d0aea011a038ca7f13f22a540388a8a808f011c54440718fe227fc626857513fa2ff450289cf1512011c546406fb0261a32033c2e90001015e35185fe807b0e2c08c4001893a000401e8a6480ab0e2c5404037874e3c82019c60709a60bd420c4031a076023200dc5670c1a1a8c06383e2800b47bc1d94001893a000401b928d0009000604b8067152a299402a8001006200cc00d80790fe627fc6048c4d00e20bbc542851f00fa015c1df8a8280af27f45fe8a05122238944ff8c0900ae28d42a581330efe0bdc1118f570502083425b8d8e80af27f45fe83cf002606c402b8b6100dd01f65158a51046e352a03cc03300620014000803706aa1fcc4fe8bfd13fe313400d851f040a58dcb178a4d14620bbc1e7801300ae06c4072806f93fa2ff45028911079a2d147ab82f70185015e3f98a0711ca194c06b403394ca2a54019805580620004038801b0a3e0152019ca65152a00c400080710036147c3f889ff189a27f46708bfd040a001401b8a8514fe0d54c2e83ab02160f347ab83d105ea007c03c80f9004e331a018ca65152a00c4000801b0066015c5474033800a00dc04387f313fe30245428a2f06aa3554541403194ca2a5400080310066015e39680558fe206c44ff89fd150a31345fe8ce10aa60bbc2fc928f07562d841e64033806e433403e8a7e80630014374801b15b61fcc4fe820300364334552807d006d00be1df81328003019c532802f006601c454a803700360004102868707fe28bc5258a7f08d2284c3978a8313fe27f450381b10b7a157c6268bfd11ca0bbc2fc801316c223d40e38d1b017e018404a91610b6a1a648c24001800a00dc0008739145e11a454185bd0b0e157c0cd8086805f29940028037006600c4038859b152a00dc343872d0fe627fc62683ff1506042c3f989fd17fa27fc62685f911ea071c4d290c9140e2394517806f0176) (ReplayFast.packedGroup 6 0x9f2099c54b0265038e00085672046171407140cf80021fc44ff8c09009e0ffc0088a99032606240978463019e4ac2093c001026200740088b510a3e1fc44ff8c4d2e8903a60278011003a03a402fc05f000103a6098813c809f03a4008928d00020074008813116a2147c3fa8157000235240748605003a013c633812702bf00042cb85930dba11ec5df412781d218140008d490696136c88840e9800203a400e801101df2d44077879b0eb2061c48c91a127b103a600080e9026200740088b510a3e1fc409883ff02bd03a600e801100023524074819b033e3ddc093419f80023524c29943106ce165a0cdc0011a921b8436f86ef18ce4fe40e1830f2c46184c8908dfd0ea904c600e8131002106563998a508327019c54c8dad153506461e882cb1529062603387f113fe30241b497930afd05de5a8800082631cd406b897d214a08e2068c00110fa0cdc7ad817b057e0b1438384390072053431580d107f2021468e40cb9532516c550401d803a032c015410795a2080c56040cb802205e4911810702621eac06587f113fa2a5412c8010820f032c00881770312488c0838a8283131e2439e82c71a02512c9df8cf082ef00440bb8789030f00042af8f770eb259dc48c954482ef157c39e82c704c208f2065c0cb00550576506857082a7000419b85c502f654ac01d40cb82ee0044065878902b9032e0c380110f123f8c39e83f701960f2208dc7890e7a0f22065c0010e7a1e242b38701091a4b2c71b953b25621a6ca1b86610b6a054cb3785ff01961aac08d4187800205dc008817d030e488c3c487570eb216a4269939725622eec18d8061150633e4542418782f200420bec78902f2000407487590b524e5c9588bbd01163b7cb1141798f1216c20bbc001002205d62b387890b5255e20b8c35f0b8d05ae1148b1282d345bc54a415f990a2a5405f8a9f22de2bd20abca95017629fa09ec7f3023f281c4d989fd17fa27fc6268a9514fe2a2454782e705b602b2075c0010bfa06ec95140e99a92009c307824a8137026c58940d7a7f20002011c0230fe5020654a80811511004604b8011003b00743f940d593b62b2a00ec9ff189a19ca008c01d16ca0042015c157151d004604b801d1fc600443f989ff189a0d7ca5c4011805603a400e8fe30a8a1fc44ff89fd1812313407580d515e62bd454f8a3b158a459c2a690131c3e00443658c2e81ab000407485450fe227fc626801d1fc603ac136802b0512281c4d98a0512d6302406a86cf07fe52e4131814922d6035c08f80e7280e36ec29b91d70c662a1459d85b309124d8425c846323b1047e00085450fe227fc626801d1fc603aca5c813d01a903ae544800101d215143f88a07136627fc62680d5003a3f8ca5c838301d6047c07386ef25624f143ca411f8002563c0e4833521761af2075c0e901aa00747f185450fe227fc6268ee92972098c01586cf154a29048b589d9018613a427585b714b9035e6048acb0a9a4ab42bb40d581d242443f889ff189a00747f18ac301d22a3a015c097000203a400e80d701aa00ac2a280e70fe227fc4fe8c4d19c203acb4880011fc600242588a888057035406b80af01d200747f183ff0a8a039c3f889ff140e302462689b3023e09b40a581b10ed205240158ac502b7153499b402ba2d600aa0a5cca1159505265528a9902730d6c05b411f80020cdc06a801d006b00d4620410b8dde3d2206ac0d7296e047c000801d01d2035c37189ff189a3f8cb35833701aa042a06bc00101d200747f185450fe227fc6048c4d027259ac0e4944f0dca118c06b91192d3104e60008139289e000400e8fe30a8a1fc44ff8c4d297204f61c18cc32b1d04e600080e90a8a0cec00e8fe30216035408f412da7da2bd208fc7f113fe3024074801d1fc615bc0c1410b8a8a1fc44fe8ce113fe313403480f51bc62c1a07aca8913fa33844ff8c4d24e60f0a06ac00101121704ab180d516ce2c7a074c0430039035e88c8a988123328451a402393fe3134136401d812e2a5400e80e900462a8c583916f0fe5008e00e80e9004603d406b8aa50e2a0b5c0d8809107b2062207aca97157245bc59c401d803a03d453f800119aa015c71a40f580462a02074ca95151a03a4011914f05ae2a3a074ca9501d2008c00e80f5020b00042d4875725621fac2fe963929dd03f666a800081d32a5400080e91a921814b55801d03221eac66a80230fe627fc626805728b21fcc4fe8bfd140a25ac34380fd07ba38d45578a4f14660bb40358493250d03f63438a97149a28c454d8171072e004c24982ed12fd03a654a80fd00461c6c07440fd8046453c160801d0fe227f45fe840f05a103a65518ab701af0e2417840238046025a063c0010abe16f4a0880d68047008c54a403b800205ec19b85c501b1008e53f8023020a00ea050c47d01d100ee53f803b0046031c00e80a10fe627fc4fe8c4d17fa2a14541806b06ea02b454740e9800207e463340c7804600ec3f989fd17fa1e641944023807629fc00e86cf0f56008c06380e900a21fcc4ff8c09189a2a0c8b58e6d246a083c2bb40e9800200743f989fd17fa4a3c3ba80e90772022c30e845717b6165c23d957881d3000443e80e908fa11ec12a92b10dba2ef42c287ea81d30004a1786e5039634449dc4023804603a400040238002007401d87f113fe)) (q (ReplayFast.packedGroup 6 0x21605d809680d700045dd802903960c543f4809920464614ae3978080c7025c54a83ff15121fbc4ff89fd171e018a029c0e5001a147c00c8011012e2a5453f803b063e039c07780530fde27fc4fe8a8f150a2a346268bfd261e05b40564053800205ec9fc94070b8a020ca608f2c807703940088f9f001a039468c8a7f152a025c01d87ef151e2a144ff89fd261e31345fe804f80d602b201dc001001a0394029801900220c7c042804f02f617142bd81370076036c79680a30162000401c8bb30d1e50cc18984348163014c25095410e01013e0728011009e3e7a03cca9506860d741a7863f01620f6a027c0af001a29fc54a80e507fe014c9e889ff140a27f462689cf17fa025c5448063009e1dd403c846f065501e654a8d1900f2628a082c0e5002204147cf410b8abe0662082c011063e039400c80ef000205ec9ac40ef812e0034072851f023e1fba026c04d1515039600080b903e60ffc0068545012e2a5454687ef13fe28144fe8c4d1c4a2ff41948a7f22d60f74547877700e20d6c1688b611de63fec3de40d380020bcc26c860b0c0e057428a40b996a20034059c0971516027e0268a8e810b0784006c011010a003404f80b302362c92059c011164a056405a409f800200440428a95164a0034160809f16a21d9204fc011164a02d43c480010e7a123471b92b130ea027c1869618813f1cf411a87ce810b00040068011063e027c0728f9f01a602cc0bd80b90e6a035ca0380ef0f262eb4042853f2eba38041fc8479029e61d468b4085800205ec94f80290a06021468b40ef8e6a21f4077853f0f9d03be0008735280e4a7c74694568173000404f801101ca3e7c06980b302f621f400c8a95012e0c7c91180ef0171034e00080e500223e7c00c8a95012e003418f809f07fe2a240698387010604143f7870b2446035ca0380291c0234d423c98751e92036c39294e2820b020404b40d38002004418f80d30e6a501c5eb8bbb0215034e1ff92230fde034c0be40e582f20032054c00109ea13cc204407f80fe000204fc00100220c7c0548f9f152a006404b80e510fa05ec2e2809e81cb0004054800d01ca1cd4a03818081cb00040548a89012e003454a83ff24461fbc069817481530044072800d063e04c4163873d002e02a41198001020a44841848d37029a0504666410580022cec39e912125620c24680849f007216ec73c8145199903960068011063e03940824131800207948624105858e1cf411e40ef801a1ba43d587ef13fe27f44ed810681b3276c068c0bf15890036006809701a200040088cd5164903461af8a8d15161c3c1ca40cb881a2afa03ec7570eb2134c26c85412b0101161048000801b025c00087ab002201f4006804501963e7c54a80b300ae03363f789fd19c2328456493551581032e0008045001a01f443e8011063e3e7c54a817b0032015c05cc08729d610f41c18bbb07a2175429f8d5707a9021e00080b3057e0b1402486a301a262741fc40498c4e0332022c001001a33540438a95151a2a2c38780450fde27fc50289fd189a273c5fe8048810f01f40658001058e21f400b8143017218ac04340cb8002003403e887d00220c7c0598c6f014a2eec303853f07f218ac74183fc801b000403e887d00220c7c0068f9f152a17140bd8019013f0364051811d057e10fc21e838317760f442ea8934812b298c1998a46801b000403e8011063e33540778a95001a27e406587ef13fe28144fe8c4d139e2ff4b428a8d04f22a2a006c00101ca0b1c43e855f0b7a504404f80950d825984c5b8c97001a05cc9e7907881cb000463780a501ca05441fe8bbb0a7e449a077c07d00220c7c30680e5002e02e2072c0010a26029203ec3ff00fa04c454a80e500fa04c407780111f3e015c3f78a9514fe27f45fe862d0eea0c7c08280011a92022418c81cb07e200040af8685077204ea077ca9500ae1fbc4fe8bfd151a28144e789ff14fe01e454540e580ae1fbc4fe8ce101a606a457940d3990a02fa03ec3ff002204c47cf80af00ae1fbc54a8a8904ba04c40088f9f00ae1fbc18f807d027e02bc1ff80630c6600040088f9f063e03940698bbb2cae070c0779374827f04c402b87ef13fa2ff450289cf13fe29fc09f8af315e201e457d413f800204c40088f9f00ae1fbc4ff804b189a27f45fe80af14fe0ffc54a8063009e1dd43ab949309a600a41628226809f2a2c02782d080fb000400c807d0b82558c09f81488263000453f8cd5026105268ab81548263000422e8a9513fe28144fe89cf17fa2a24626916b23da2a3454583b103d903be2b384db26c2120a031c9fd17fa018a027c6430ba100760bb92468023025c00e8011009e017c0008011009e03bc00e412780022d44171886507d9013e000801d00222d4409887f31412229c0278126827b0b049c39172824f453c0b840e98b560462027c0e900224a3402740cf82f618342e281530d72625c28b404f8002013c09883ff003a00445a8851f0fe227fc6048c4d019e48d410382630292000400e801116a2147c3f88169151d033e0008131003a00445a8851f0fe227fc626826d000204c400e801116a2147c0748a8f0ece1da409380cf072604f40988a8f152a00040278131003a00445a8851f0fe227f45fe9197150604cc542413d8002159c306812f2046038c95885bb09b6) (ReplayFast.packedGroup 6 0x5044000407780ce01da0acd1bb0001055e7d0800082ab2da40004153a75600020a8d7bb0001053e7168000829343cc0004145a94a00020a1d855000105069d48000827f58640004137ac9e0002098c3f5000104ae9e98000823f019ca5a411da5ce000208dd2e9000104464fd8000820b3b6c00040ff98f60002045c08b00010226044800081eb2d3c00040f186360002077c3170001039616e800080e7019c03940db875a000206cc3af0001033e1d28000819b072c00040c18392000205dc1bb0001015e19a8000807f0cec0004015812e2a54006801501fa00643d5803f0e16015c06b80bb019a2c943f989ff0256021a05dc01501fa00fc38580d7003204f201fc00d002a00643d580bb007e030405280cd80021cd49fc82dd01122f5c9738006807f02ec006801501fa1b3c3d5803f0197000416e8115294a24ea01fc019164a00fa061c0010b8a0224ab1855f045e11f469240c1800202ec00a80fd00321eac1608b250fe227f45fe80a50012103c0d940bb801a02e600080470bfa38b204cc0012d064fe48d4403f9506019c3f889ff133231346048c85003202bc00683530a9a39b491a826315020c044ec836d09d613942be8305007e03c2043c6a30105010600c8a80802b025c54a8001013200640439223164a1fc44fe8bfd140a273c4ff80410f56003400a8369040e0e0c13180b90f12119c63d83d11af6495c24c8ca1158102e605c8ca1158d02e600c8ca1155a02ae56485ab01550056000922300322c94006801506d1026600080190082003404485cb0132000416e8d11075a218204cd6ab0b322f6c8ab92ea810b00043028d492d5500561c18361002a020e00082dd06c2011c04c4015802a46ea020c08700321eac00682c1244601040428ca101062b42042c019058200340608001010e012c00c8b250582003416e82f1070649d49cb8379179e458c7424041810e488c00c80b90fde27fc4e08c09189a021400c8b0514c62afc19780408173000400680891a9202e4aae840922ae0e8a05cc0010c26183c01483610b4901060208ad106d645f418088b321521b4c0d3964081570e7405540b1a96e02b6006804700f5028e0b28ab2810f025c04380a3031a000400682dd26661eac052c7ef025627fa051c001010e0cec3d5800d05ba028c5828727072a32841c1913315a1028e0c680870146006416087ab001a3284041c0c10105028e000833b001a0b748998383031a0e52043c087012d027e00082dd30aa0d8402386a3013317f4301808d09a63e9202ec60d00b9021e00c8a95010b0034023818d00f5011e0008361008d01ee00087ef13fa2ff4006836105ba17f4012903b18f60f4463f83fb1eae14540a6877500f5020e4fc87ef13fe27f45fe8a05139e31345568ac7158a24345649815300a2fbc1cc817f1fd2604c10a407b89b601fc1914047849e454434b92e6804b0e0c1ca40198002003416e83a5066e00649ea90431f7a0c5c0129875008e3f8c4c38c3f07d603fc8ea816f1e7e10d2023c09700020cdc00682dd074a006418b80611f7a4f5482198752f22020c042804702f6147c3f789ff13fa30245fe91eb15a2000400683a505ba0c549708eaf2a4e1dd403d8434808f00040418085001a0e9416e80191f7a0ffc0578a950a3e011c3f7408580020cdc00682dd074a006418b904330ea4f542fe808502f6181c0cb82eb2cba370c01c408580020cdc00682dd074a006418b904330ea4f547de80270bfa0b24a45960d02de102a041c00100320cdc00693d505ba0e9418b904330ea11e47de979107fe1eac7008057010a020c0bd887d221210e41f4811d019a2a52041c7ef13fe321404140858002006400682dd208617f43f54019812e2a2c00c809e80d7302462680b68033025c000800d00d6261c3d583372f220e9400c9223003a05ec43e8f5b221210e454183e9023a3284043406b812e000400683a52f220cdc052806b003a27e43858001058e0b74c2a93bf1bf900763f789ff190a30243d583ff003a020e65080d915a101ae00082c7074a30fc1f5886712050076000800d074a0d840088b4f22a24f041e885fd05b20f52008c0010ace0e9416e8296801b004400e800d016900d635f8000801b00740088b25012e000401a806b289e07245418a8f0e5a00040068fe300220c7c1ca87ef070627fc18e8c091a8900d60008cd500d5007600880831f3e025c0358083001a3f8c008831f006a2a0c2a6808510d205ec00e8a8f0a3e387c1ca846307060a2c372401d810600d4541800d003a01aa042c083006a2a0c0068fe314fe01ac05783ff15120074547851f022236fc29b8059072a3734503863b0ed20e4c4d981be803b3f8c3d5801d00ae328201ac00100d60034008831f0069020e000800d1fc6020c541854d00d607240bb8cd5151a2a3c38a90991c39020e061806b80d62a3c5458097001a06947f14069a1221fbc4fe8ce100d2020c0d28b068107424407a87ee80d7010c006403b870637d2006c011007600345924063819608b41988372801b000405c803b152a00345478a8d0eee4e7c2d3403b8022039401d8f9e80a71c54a9c404f94a20ccc51a403b80760414072800d00220c7c0578a7f152a025c28f8053151e018c541811113fe27f40428c4d17fa01ac5428375009d01ae00080190b8a033c041860700d5))) (q (q (ReplayFast.packedGroup 6 0x3abc6c68460802b157c0068143000603940678057058e06240ab8193034e5a0c23b84d103e2126cb2e801701ee3df4118400b83e6000c0068009160e2bfc2f8800b00c6037455c400b9a92039406780570312055c0aa81930c1e069c29d92e1028e11dc7c640099a92003400180e5013e050c14d8361023a055c014837b0116184c5c94003812e0024001870b007e00ac00c8015001605240e886df1ad215b423189ff01aa1cbc5998a508017000c00a845e8013000c0048015001a03940b9851e80070164022800900320034029803b00aa05dc59287f113fe31344cc805b00be0064592803f001a00ac02287610016154c3b4876715a2000c91a405b8112001c01380cd026d001e07280071a22066202ac03f001a0054022803b0be2010402d400b95ae002c570403b80a61da401f80450032017402a80930c9200ec0bb8b251ad20c944ff877f189a0c04034405d807e00ac0048019001a03940448173164a1fc44fe8bfd150a192494e833f0eea2f6ca28952280ab014c3b3803f005600640068353155e2ab41ca86490f5a05e2020c0e50f36067201fc015007e147c00c803f164a081c0298009003200fc6b489ff1412229c6268b25001a3f8c0228687015e1d9c3b48041157e0ddc18082ab0066007c44d811d025203e447c80ff02ce391a020c0190012021401f8b251ad2014c541876913fe30244fe8bfd189a024c1df8055026500fe00a804502ee117c7f1803f00a601cc54a80930fde152c6fa89ff13fa30246268bfd19c20dd48f1835b07560174020409380562a12039c009010a2a0a022c545008a016202ec38b169101160158019007e01145928d6913fe266402e8051014a1d9c3b4836900060114541405d808a006401f8d69164a3f8c0298769152a00ac4ff8c0913fa2ff46268019002a0ca45418a85077e194c2a580550125014e00a8a8e808b00fc01d80cb001900fe01d800d01ca00fc0c38140807700545f3402b802a00ac01d870b0292147a01dc045003200ec592820680770114006802b01ca00ec0cf4045808a0024015800d0186005400c8177164a1fcc4ff89990a3e038c0a587690ece01cc1b44045802a01740228053022501160068019002a002401580450186052c3b3805d164a1fc44ff899906d2098c039ca830a9a000a034c7f113fa2ff4074403d8b5600f202ec00d001200ac06181ae808b17140728fe30c1a0b3c02286070d4604740ba80cd133a04dc5e780c5048616e4372845502bd01162b3860d0b8a039402e85ff032e1aec35b80f309da144408e8175005200e406480cd047e0544138402b80560054039402b808a00ac00a845f00b70054026d24d0295011600485c5001a18342b3836f00890026026801900120164136870b142a07445004009802a002402681770a3e0064004804d02ee2c943f889ff13323134034805b06d2098c54180a50a9a0d6c001404d802a117c00a806900b601340a5405b8012016c00c8fe3152a05dc08c405b802a016c039c26d27be285202dc0151fc62a54006806900120394096801f24f203e4039856700b619640fb8515052a134c08e828722a2063a039c069002a060c9e880190146100c5424069802a01a4039851f011200340728395070605ec7984073801a006400a800900d234640729279072a0e0c0d1939727ae2f3a034c009002a003407281770336117c012402381ca03ea004c019002a002403480a900a202f45928d69004627fc626899901aa17d43b387691506000e0578db3021e008445b897911a6000c03940bd817a01a40d940bd8152002400a90910fde01644ff89fd140e04b4626899919c226cc05e40a980323f8c54a81191fc602a4006803f018205d40a785fd2b4e1b92054c01500322a54004834306ba100c74c40698012006400a800d00d22c9405480ed1512005407387f313fa33844ff8999189a022400680e50bea0e0c377817b17b6042492a8c690701042600c80150fe627fc6268ee90bea098c28f8a07136628147128adb155e2b641a381b1243d03b60068019002a00240348b250fe627f40548a07136633844ff8999189a02f4096826c817b0054006835307863ba41c080ed0bea18d42a9810911de098c16684e5113502a67f18a9501962a3c54683431d1e0d72034c0890012005400680e5030e04fc0b681530176047403480a909a6183c05e84770da9002600c8015054a0034004818b15290026004801902332c943f989fd17fa27fc6268019002a2a045448a8f05ce0bec1c58301024500260048119036700340d7c0e5007e0506060817502821b94b1c847925d6057a004c119002a061c044800921c6039c309813a8233006400a82a5001a00ac022818b002a424400c8a9506863a6431c87ef07aa08540a5839505ce01641ec84010ed20462022c0151fc60782015c019002a00340728045164a00aa00ac0430029019e0338212800319a400041ab886600020d4c66b0001069e35e8000834b0d8c0004009801200020d1d275000106861858000833f3ef4000419b85ca00020ccc1ab000103de07b80008327073c0004007800e00020c4d3fb0001061ea27800083034754000417dae1a00020bdc457000105e60338dac82eb4f540004173a66600020b8cccf000105be2c5800082db4dcc0004169926e00020b2d6230001057ec3a800082bb) (ReplayFast.packedGroup 6 0x5e00c8003001a00ac00e802d06a204ac01385fd003600cc351811d005203cc00b401b940e26cc4fe8bfd13fe31346048a8f00620e2c17d802f0732006c0b081228063028c556402d811e17f40a7402b8e6a03f400582c100e9004e0028015001a1fc44ff8c4d18120d4c1ff8001005a2a3c0d8802b002a00b400280190fe227f4006800300022a3c3bd81b102ee2ff4502896b0d9e15cc01083d1030a3d5c16592570efe193c529889d0026256c78a87af040d008606780e51dc23cc2000c17712fa1cd43c489190dbe00043ab87051e562cf40f54019801a000c0729121278a023c0958145049e07a41a8816f0435005654a80190fe227f45fe8005001a039400a87eb00422fc4194402b950648d47368263016d008607285fd028a093c08a81e30d2e041408e8bce802b008400c87f113fa2ff400a8a051c4a27fc6268a8f150200241c58a8d00e201a200ac0210fe227fc6268c09001a0d4c1ff8015150648d473682630272328200ac005001a04141ff802100321fc45028e2513fe313464280030ae6031c07380bf027600542258af51476040c05381b100cd008600c87f113fa2ff4002800d0ace0ca43198a8f005600841e882d7151900ae269853b25d61454264865c8043047407280ff06f203ccc0740198042000c00c87f113fe31346048005001a039405c9235070635140d24027804e033408d402180321fc44ff8999000a003407e8021019600345688ac10056002c1608ac5024a01f2015d3350aa619243ba908905990086541800501fa00643f889fd17fa000c0068351022a05140108023152900862af85bd02ba00840b44023801a04d45444021806a03340854019803200343d58ca10171007e275811e80332a0c002800d020a032a005c08701b603941b0837f010d001604b800b000a00847f1400b801a0014020800a802f0394018400580560064001800500461fbc05a89fd17fa007c0268a8f1502005c6fa8009073600f4568401f801a002c01b85fd0032000c01180b501ca007c93c80f906d20e0c5e78f2706f6091c06f8515029a1a8c26984db00fe0a1a01bc0e501760794b6b40198016008c1ff8a83003200b6000800c805700145478a8b00063e7c2f74023803a003407293c5000a002c37487ef13fe27f46268ac302d50076011800c80130e741b440058012001400e8021802e2a0a00ec0ad0ac100260028009001a039400593c50f561ba40018561013a57f2004c00d001200b2002c00b00421fbc4fe87ab0dd200343c49451000a00740438017020d0076010801c800b00ac0058789001a033c2338f91000900ae01087ef13fa2ff4541801700750086006800b0f1251440d48f912cba064c045834480230394098400b8016000c0088f9f151e49341e34011808600440f0401b864e01ba008c00b00060084008801b00a200ac3f7801713fe27f451a8ac7159229445609807020100ae001800b15a2298c5828b0d148e0254570965b19f237ec361847308d601b403289ff140a27f40d689c11222273c67086d7250649b45ec80e11689006e00683610036020c01f86a2803700dc00680470bfa000c010801100160ffc067802b054201247cf80810dc50046010800b000600441e586e313fe28144fe89cf17fa006c1e3836904c6005c5568ad101562b1a00dc00d06c200e400d803f81b6091c0ac4039802200de005800307961b8c4ff8c4d004200dc5688a63160a2c345238afb157e1b0c851830104de0a4201bc00b016100460058b6b001a00444ff8a0513fa281c62689cf17fa239413685f504c6002c01083ff006e1eac001804b002e0244134804f15a22b1c5648a51025236d4009810d1fd100de3f78017190a0344568402d81ca352414d8361023a00b40ac40218042002c00183cb001a03941b4838325c22f3c016d39702610086005800d0056033c0728f79004252fc01c8f9117b605940d5811103264e5c01b875b0a22106a010c0cf02de0fa4090401594c602fc52b400b802a3f8c00580178a9a00341a987ef00320e5470e89ff073a0e6c6048c4d133247ac13684eb0042226c4bc88ef060a1114016400b80162a0a00ac1e1002e002c0f980030f5600fcafe89ff13b6000c51a8aad15a22b1c00a8ac8807f003400b804700f62a5200bc00d0056000c00580171506015c1ff80e50fde27f45fe801901d600ec03c808d00921a8c069965d006d00663f789ff189a0064136403b801a000c02b80cf01d60d8415080f50c66064200bc01700b100ae1f3824d0301005e0058a8307fe005c00cc54d001a0d4c3f783951c3a27fc13184eb00d5005e006801103c1002e005800d01ca033c02b8189002e3de40d3400b8016000c05a82068017493408b800a802f05540c9400b80162a3a00ac33101b9002e001800b002e02d2005c00b03e61fc450289fd139e2ff46708015002e00ec0158019152900ee56c8203161900ae001800d06a62afc5198ab5155e2adc6da817f04a5005e0068143031205c40d08192802b002c00a8a8d001a157c3f88a071366239450289cf028615cc0f98003150200645828a470eda1dac361802b06d20e0c1ce80e1116e234c01d801715f500ee0b18df900ee1a4c14181f480570034072811d0052022c07880ef02fa483410e82c11ce9006606e8a8a802f483400680e50c3e093c0b2847709a2)) (q (ReplayFast.packedGroup 4 0x400980050ada000c7cf80110fe627fc004870b151e302c5ac40018022003c093801300063e7c00587ab000e004c0088001000a1c2c06b813c8017002400981950009000600680110002003a004c0110026003c002870b00060034072851f17ae002c08e80ef00120d42009c00f02ee004c059401584da4464087801e802703f4008c18d0009003e2a280048017022c09d40078fe627fc00689db0015001604b8005000e0034020809700220016007800d000e3f8c002800301ca57f44ff8c09004a069403091eb150500460078007000a000c00680e50086004c0d2808b014204ec01480cd048e009c13882250021004e08e80d90141003e002801500261fc44ff8c4d1812001c7f183ff001e052c0d8800d06a601643b480b715050056006800707d60082007c043000d002600681050012003a003c097000e001400980030169004e0068003020a3e7a004c0cf0e6a035c5eb8029011605ec0729120800f2a54002801500321ba43f8800d0026005c0038009013625f439a80fd0f12246436f80990a621c12004c7f113fe3134604800d06a606c40048aad155e48d40bc8e6c80131fc44fe8bfd0012006a003c0050fe200540098017000627f45fe800d02ee2a041a88009004e001c547801b85f600f2003c00d0e6a008c09d808b000d) (q (ReplayFast.packedGroup 1 0x1c2c00180130022002c00383cb0fe627fc604815b0001001e00180131f3e0ffc005800d06a61fcc4ff8c09189a000491a801523d5000600680e5025e) (ReplayFast.packedGroup 0 0x24e8097000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h46 h53 h58 h59 h64 h91 h100 h113 h118 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3099 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z3860,Z966,Z966⟩,Z1588,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3312,Z454,Z454⟩,⟨(R u7 Z1127 7),(R (R Z4064 u27 27) u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1742 u66 66) u100 100),Z2432⟩,⟨⟨(R Z631 u69 69),Z3489,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1294 u58 58),Z4150,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z789 u72 72),Z3697,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1480 u125 125),Z2148,Z2823⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3183 u46 46) u58 58),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z992,Z3882,Z992,Z992⟩,Z1621,Z2371⟩,⟨⟨Z504,Z3333,Z504,Z504⟩,⟨Z1170,Z4083,Z1170,Z1170⟩,Z1789,Z2469⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R u71 Z2003 71),Z2658⟩,⟨⟨(R Z840 u113 113),Z3739,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1500,(R (R Z2193 u44 44) u59 59),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3234 u59 59) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z4028,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1640,Z2389⟩,⟨⟨(R Z553 u44 44),Z3384,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1200,Z4113,Z1200,Z1200⟩,Z1852,Z2487⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R (R Z2059 u72 72) u100 100),Z2684⟩,⟨⟨Z878,Z3776,Z878,Z878⟩,Z1525,Z2253,Z2890⟩⟩,⟨⟨⟨Z421,Z3296,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1687 u113 113),Z2412⟩,⟨⟨Z592,Z3434,Z592,Z592⟩,⟨(R u121 Z1252 121),Z4131,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1909 6),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z755,Z3645,Z755,Z755⟩,Z1452,(R u121 Z2096 121),Z2764⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3824,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1555 u27 27),(R Z2298 u46 46),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z3864,Z974,Z974⟩,Z1599,Z2357⟩,⟨⟨Z463,Z3316,Z463,Z463⟩,⟨(R u71 Z1142 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2444⟩,⟨⟨(R u6 Z641 6),Z3501,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1300,Z4155,Z1300,Z1300⟩,(R u7 Z1974 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2156,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3206 u118 118) u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z998,Z3886,Z998,Z998⟩,Z1625,Z2377⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3341,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1178,Z4088,Z1178,Z1178⟩,(R (R Z1797 u67 67) u100 100),Z2473⟩,⟨⟨Z686,Z3568,Z686,Z686⟩,Z1390,Z2013,Z2662⟩,⟨⟨Z854,Z3757,Z854,Z854⟩,Z1510,Z2197,Z2857⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3247,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨Z565,Z3390,Z565,Z565⟩,⟨(R Z1210 u72 72),Z4117,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3615,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u91 91),Z2064,(R Z2694 u100 100)⟩,⟨⟨Z886,Z3784,Z886,Z886⟩,Z1530,Z2261,Z2902⟩⟩,⟨⟨⟨Z431,Z3300,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4050,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2416⟩,⟨⟨(R Z602 u5 5),Z3441,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨(R Z763 u8 8),Z3654,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1457,(R u121 Z2104 121),Z2768⟩,⟨⟨Z937,Z3829,Z937,Z937⟩,Z1563,Z2302,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3117 57),Z141,Z141⟩,⟨Z979,Z3874,Z979,Z979⟩,(R Z1611 u64 64),Z2361⟩,⟨⟨(R Z472 u66 66),Z3320,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4074 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1752 36),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z656 u46 46),Z3512,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1309,Z4163,Z1309,Z1309⟩,(R u71 Z1988 71),(R u36 Z2650 36)⟩,⟨⟨(R u1 Z811 1),Z3716,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2165,Z2837⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3210 u118 118) u122 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1002,Z4018,Z1002,Z1002⟩,Z1629,Z2381⟩,⟨⟨Z528,Z3355,Z528,Z528⟩,⟨(R Z1187 u8 8),Z4093,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u36 Z1805 36),Z2477⟩,⟨⟨(R u7 Z695 7),Z3591,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R u36 Z2022 36),(R u36 Z2666 36)⟩,⟨⟨Z863,Z3761,Z863,Z863⟩,Z1514,Z2214,Z2863⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3260 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2399⟩,⟨⟨Z574,Z3413,Z574,Z574⟩,⟨Z1216,Z4122,Z1216,Z1216⟩,(R u117 Z1884 117),Z2547⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1426 u91 91),(R u57 Z2074 57),(R Z2698 u100 100)⟩,⟨⟨(R Z895 u66 66),Z3791,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,(R Z2270 u100 100),(R Z2907 u118 118)⟩⟩,⟨⟨⟨Z440,Z3304,Z440,Z440⟩,⟨(R Z1105 u118 118),Z4055,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u36 Z1707 36),Z2421⟩,⟨⟨Z613,Z3456,Z613,Z613⟩,⟨Z1277,Z4140,Z1277,Z1277⟩,(R u70 Z1940 70),(R Z2615 u59 59)⟩,⟨⟨Z772,Z3661,Z772,Z772⟩,Z1465,Z2112,(R Z2777 u53 53)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3835,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1575,Z2307,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3167,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z986,Z3878,Z986,Z986⟩,Z1617,Z2366⟩,⟨⟨Z481,Z3325,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1772 u3 3),Z2465⟩,⟨⟨(R u70 Z668 70),Z3522,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1319 u122 122),Z4167,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2654⟩,⟨⟨(R u65 Z826 65),Z3722,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,(R Z2169 u122 122),Z2841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3227,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4023,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1636,Z2385⟩,⟨⟨Z544,Z3376,Z544,Z544⟩,⟨Z1193,Z4098,Z1193,Z1193⟩,(R (R u36 Z1820 36) u44 44),Z2483⟩,⟨⟨(R u7 Z703 7),Z3598,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,(R Z2035 u8 8),Z2677⟩,⟨⟨Z872,Z3767,Z872,Z872⟩,Z1519,(R Z2221 u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3292,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2408⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u117 Z1892 117),(R Z2565 u58 58)⟩,⟨⟨Z746,Z3635,Z746,Z746⟩,Z1440,(R u57 Z2081 57),(R (R (R u117 (R Z2748 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z902,Z3816,Z902,Z902⟩,Z1543,(R Z2275 u100 100),(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z448,Z3308,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2427⟩,⟨⟨Z622,Z3472,Z622,Z622⟩,⟨Z1286,Z4145,Z1286,Z1286⟩,(R Z1952 u118 118),Z2626⟩,⟨⟨Z781,Z3670,Z781,Z781⟩,(R Z1476 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2812⟩,⟨⟨Z962,Z3841,Z962,Z962⟩,(R Z1583 u91 91),Z2317,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3100 u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,Z3861,Z967,Z967⟩,Z1590,(R Z2327 u125 125)⟩,⟨⟨Z457,Z3313,Z457,Z457⟩,⟨(R u7 Z1129 7),(R (R Z4066 u27 27) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1743 u66 66) u100 100),Z2433⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z790 u72 72),Z3703,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1481,Z2150,Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3883,Z993,Z993⟩,Z1622,Z2372⟩,⟨⟨Z507,Z3335,Z507,Z507⟩,⟨Z1172,Z4084,Z1172,Z1172⟩,(R (R Z1794 u67 67) u100 100),Z2470⟩,⟨⟨(R u70 Z677 70),Z3563,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R u71 Z2004 71),(R u36 Z2659 36)⟩,⟨⟨Z845,Z3750,Z845,Z845⟩,Z1502,(R (R Z2194 u44 44) u59 59),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3236 u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1202,Z4114,Z1202,Z1202⟩,Z1857,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3611,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R (R Z2060 u72 72) u100 100),Z2686⟩,⟨⟨Z880,Z3778,Z880,Z880⟩,Z1526,Z2255,Z2891⟩⟩,⟨⟨⟨Z424,Z3297,Z424,Z424⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2413⟩,⟨⟨Z596,Z3436,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4132,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,Z1453,(R u121 Z2098 121),Z2765⟩,⟨⟨Z925,Z3826,Z925,Z925⟩,(R Z1557 u27 27),(R Z2299 u46 46),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3106 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z3866,Z975,Z975⟩,Z1601,Z2358⟩,⟨⟨Z466,Z3317,Z466,Z466⟩,⟨(R u71 Z1144 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1748 36),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3505,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,Z4156,Z1303,Z1303⟩,(R u7 Z1976 7),Z2647⟩,⟨⟨(R u1 Z798 1),Z3712,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2158,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3207 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4015,Z999,Z999⟩,Z1626,Z2378⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3351,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1181,Z4089,Z1181,Z1181⟩,(R u36 Z1800 36),Z2474⟩,⟨⟨(R u7 Z688 7),Z3569,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u36 Z2016 36),(R u36 Z2663 36)⟩,⟨⟨Z856,Z3758,Z856,Z856⟩,Z1511,Z2198,Z2859⟩⟩,⟨⟨⟨Z391,Z3257,Z391,Z391⟩,⟨(R u117 Z1043 117),(R (R Z4033 u27 27) u91 91),(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z566,Z3408,Z566,Z566⟩,⟨(R Z1212 u72 72),Z4119,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3616,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u91 91),(R u57 Z2067 57),Z2695⟩,⟨⟨Z889,Z3786,Z889,Z889⟩,Z1531,Z2262,Z2903⟩⟩,⟨⟨⟨Z433,Z3301,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2418⟩,⟨⟨Z609,Z3443,Z609,Z609⟩,⟨Z1270,Z4137,Z1270,Z1270⟩,(R u6 Z1924 6),Z2597⟩,⟨⟨Z768,Z3656,Z768,Z768⟩,Z1459,(R u121 Z2106 121),Z2770⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3830,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1564,Z2303,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u57 Z3118 57),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z981,Z3875,Z981,Z981⟩,(R Z1612 u64 64),Z2362⟩,⟨⟨(R Z473 u66 66),Z3321,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4075 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1754 36),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3517,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,(R u71 Z1991 71),Z2651⟩,⟨⟨Z814,Z3718,Z814,Z814⟩,Z1491,(R Z2166 u122 122),Z2838⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4019,Z1003,Z1003⟩,Z1630,Z2382⟩,⟨⟨Z529,Z3372,Z529,Z529⟩,⟨(R Z1189 u8 8),Z4094,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u36 Z1806 36),Z2478⟩,⟨⟨(R u7 Z697 7),Z3593,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,(R u36 Z2023 36),(R u36 Z2667 36)⟩,⟨⟨(R Z866 u2 2),Z3762,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1516,(R Z2217 u123 123),Z2869⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3261 u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,Z1661,Z2401⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1886 117),Z2560⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,Z1428,(R u57 Z2076 57),(R Z2699 u100 100)⟩,⟨⟨(R Z896 u66 66),Z3810,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1536,(R Z2271 u100 100),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3305,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,Z1710,Z2422⟩,⟨⟨Z616,Z3469,Z616,Z616⟩,⟨Z1280,Z4141,Z1280,Z1280⟩,(R u70 Z1944 70),(R Z2616 u59 59)⟩,⟨⟨Z775,Z3663,Z775,Z775⟩,Z1466,Z2117,(R Z2778 u53 53)⟩,⟨⟨Z951,Z3837,Z951,Z951⟩,Z1576,Z2311,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z3879,Z987,Z987⟩,Z1618,Z2367⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3327,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,Z1783,Z2466⟩,⟨⟨(R u70 Z670 70),Z3524,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1320 u122 122),(R u71 Z1999 71),(R u36 Z2655 36)⟩,⟨⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2170,(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z368,Z3231,Z368,Z368⟩,⟨(R (R Z1028 u5 5) u53 53),Z4024,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1637,Z2386⟩,⟨⟨(R Z550 u44 44),Z3378,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1194,Z4099,Z1194,Z1194⟩,(R (R u36 Z1823 36) u44 44),Z2484⟩,⟨⟨(R u7 Z704 7),Z3602,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2039,Z2678⟩,⟨⟨Z873,Z3769,Z873,Z873⟩,Z1520,(R Z2222 u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3293,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1895 117),(R Z2567 u58 58)⟩,⟨⟨Z749,Z3641,Z749,Z749⟩,Z1449,(R u57 Z2083 57),(R (R (R u117 Z2750 117) u118 118) u125 125)⟩,⟨⟨Z905,Z3817,Z905,Z905⟩,Z1544,Z2276,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z450,Z3309,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2429⟩,⟨⟨Z625,Z3473,Z625,Z625⟩,⟨(R Z1291 u58 58),Z4146,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2627⟩,⟨⟨Z784,Z3689,Z784,Z784⟩,(R Z1477 u125 125),(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨Z963,Z3854,Z963,Z963⟩,(R Z1585 u91 91),Z2320,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z3862,Z969,Z969⟩,Z1593,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3314,Z459,Z459⟩,⟨(R u7 Z1130 7),(R (R Z4067 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1744 u66 66),Z2434⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1297,Z4152,Z1297,Z1297⟩,(R u7 Z1971 7),(R Z2643 u113 113)⟩,⟨⟨(R Z791 u72 72),Z3707,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1482,Z2152,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3200,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3884,Z995,Z995⟩,Z1623,Z2374⟩,⟨⟨Z513,Z3337,Z513,Z513⟩,⟨Z1174,Z4086,Z1174,Z1174⟩,(R (R Z1795 u67 67) u100 100),Z2471⟩,⟨⟨(R u70 Z679 70),Z3564,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1388,Z2005,Z2660⟩,⟨⟨Z847,Z3752,Z847,Z847⟩,Z1508,(R (R Z2195 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3245,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1037 117),Z4030,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨Z556,Z3386,Z556,Z556⟩,⟨Z1204,Z4115,Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3613,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R (R Z2062 u72 72) u100 100),Z2688⟩,⟨⟨Z882,Z3780,Z882,Z882⟩,Z1528,Z2256,Z2892⟩⟩,⟨⟨⟨Z425,Z3298,Z425,Z425⟩,⟨(R u70 Z1086 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1695 36),Z2414⟩,⟨⟨Z599,Z3437,Z599,Z599⟩,⟨(R u121 Z1261 121),Z4133,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z760 u8 8),Z3652,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1454,(R u121 Z2100 121),Z2766⟩,⟨⟨Z928,Z3827,Z928,Z928⟩,(R Z1560 u27 27),(R Z2300 u46 46),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3111 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z3868,Z976,Z976⟩,(R Z1609 u64 64),Z2359⟩,⟨⟨(R Z468 u66 66),Z3318,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1146 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1749 36),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3508,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,(R u7 Z1977 7),Z2648⟩,⟨⟨(R u1 Z802 1),Z3713,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2161,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3208 u118 118) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4016,Z1000,Z1000⟩,Z1627,Z2379⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3352,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4091,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u36 Z1802 36),Z2475⟩,⟨⟨(R u7 Z691 7),Z3570,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u36 Z2017 36),(R u36 Z2664 36)⟩,⟨⟨Z858,Z3759,Z858,Z858⟩,Z1512,Z2201,Z2860⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3258 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1045 117),Z4034,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z568,Z3410,Z568,Z568⟩,⟨(R Z1213 u72 72),Z4120,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u117 Z1881 117),(R Z2511 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3617,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1424 u91 91),(R u57 Z2070 57),(R Z2696 u100 100)⟩,⟨⟨(R Z892 u66 66),Z3787,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,Z2265,Z2904⟩⟩,⟨⟨⟨Z434,Z3302,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1704 36),Z2419⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨Z1274,Z4138,Z1274,Z1274⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨Z769,Z3658,Z769,Z769⟩,Z1460,(R u121 Z2107 121),Z2771⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3831,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1569,Z2304,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z3124 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z982,Z3876,Z982,Z982⟩,(R Z1613 u64 64),Z2363⟩,⟨⟨Z474,Z3323,Z474,Z474⟩,⟨(R u71 Z1153 71),(R (R Z4076 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2463⟩,⟨⟨(R u70 Z664 70),Z3519,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1317 u122 122),Z4165,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1993 71),Z2652⟩,⟨⟨(R u65 Z821 65),Z3719,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R Z2167 u122 122),Z2839⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3225,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,Z1634,Z2383⟩,⟨⟨Z532,Z3373,Z532,Z532⟩,⟨Z1190,Z4095,Z1190,Z1190⟩,(R u36 Z1811 36),Z2479⟩,⟨⟨(R u7 Z700 7),Z3595,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,Z2025,Z2674⟩,⟨⟨(R Z868 u2 2),Z3763,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1517,(R Z2219 u123 123),Z2875⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3263 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2404⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4124,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,(R Z2562 u58 58)⟩,⟨⟨Z739,Z3623,Z739,Z739⟩,Z1431,(R u57 Z2078 57),(R u117 Z2742 117)⟩,⟨⟨(R Z897 u66 66),Z3811,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1537,(R Z2273 u100 100),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3306,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1718 u2 2),Z2424⟩,⟨⟨Z618,Z3470,Z618,Z618⟩,⟨Z1281,Z4143,Z1281,Z1281⟩,(R u70 Z1946 70),(R Z2618 u59 59)⟩,⟨⟨Z777,Z3665,Z777,Z777⟩,Z1468,Z2126,Z2806⟩,⟨⟨Z952,Z3839,Z952,Z952⟩,(R Z1581 u91 91),Z2313,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z3180 u58 58) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z3880,Z988,Z988⟩,Z1619,Z2368⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3328,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,Z1784,Z2467⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2656⟩,⟨⟨(R u65 Z832 65),Z3735,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2188,(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3232 u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z4025,Z1031,Z1031⟩,Z1638,Z2387⟩,⟨⟨(R Z551 u44 44),Z3380,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1196,Z4100,Z1196,Z1196⟩,(R (R u36 Z1824 36) u44 44),Z2485⟩,⟨⟨(R u7 Z706 7),Z3606,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2045,Z2680⟩,⟨⟨Z875,Z3773,Z875,Z875⟩,Z1522,Z2250,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3294,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4129,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1900 u69 69),Z2583⟩,⟨⟨Z751,Z3642,Z751,Z751⟩,Z1450,Z2086,(R (R (R u117 (R Z2751 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z911,Z3818,Z911,Z911⟩,Z1549,Z2289,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z451,Z3310,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4062,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,Z2430⟩,⟨⟨(R Z627 u69 69),Z3477,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),Z2630⟩,⟨⟨(R Z786 u72 72),Z3690,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1478 u125 125),(R (R Z2142 u46 46) u58 58),Z2814⟩,⟨⟨Z964,Z3858,Z964,Z964⟩,(R Z1586 u91 91),(R Z2323 u125 125),Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3102 u122 122) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z973,Z3863,Z973,Z973⟩,Z1595,Z2356⟩,⟨⟨Z460,Z3315,Z460,Z460⟩,⟨(R u71 Z1139 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1745 u66 66) u100 100),Z2435⟩,⟨⟨(R u6 Z638 6),Z3500,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4154,Z1298,Z1298⟩,(R u7 Z1973 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z792,Z3708,Z792,Z792⟩,Z1483,Z2154,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,Z3885,Z997,Z997⟩,Z1624,Z2376⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3339,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1176,Z4087,Z1176,Z1176⟩,(R (R Z1796 u67 67) u100 100),Z2472⟩,⟨⟨Z682,Z3566,Z682,Z682⟩,Z1389,Z2011,(R u36 Z2661 36)⟩,⟨⟨Z849,Z3756,Z849,Z849⟩,Z1509,(R Z2196 u59 59),Z2850⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3246,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1039 117),Z4031,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z559,Z3388,Z559,Z559⟩,⟨Z1207,Z4116,Z1207,Z1207⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3614,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R (R Z2063 u72 72) u100 100),Z2691⟩,⟨⟨Z884,Z3782,Z884,Z884⟩,Z1529,Z2259,Z2895⟩⟩,⟨⟨⟨Z427,Z3299,Z427,Z427⟩,⟨(R u70 Z1089 70),Z4049,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1696 36),Z2415⟩,⟨⟨(R Z601 u5 5),Z3439,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1263 u91 91),Z4134,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1918 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z761 u8 8),Z3653,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1456,(R u121 Z2102 121),Z2767⟩,⟨⟨Z931,Z3828,Z931,Z931⟩,Z1562,(R Z2301 u46 46),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3112 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z977,Z3873,Z977,Z977⟩,(R Z1610 u64 64),Z2360⟩,⟨⟨(R Z469 u66 66),Z3319,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1148 71),(R (R Z4073 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1751 36),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3510,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,Z4162,Z1307,Z1307⟩,(R u7 Z1978 7),Z2649⟩,⟨⟨(R u1 Z806 1),Z3715,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,(R Z2164 u122 122),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,(R (R Z4017 u27 27) u91 91),Z1001,Z1001⟩,Z1628,Z2380⟩,⟨⟨Z527,Z3353,Z527,Z527⟩,⟨(R Z1186 u8 8),Z4092,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u36 Z1803 36),Z2476⟩,⟨⟨(R u7 Z694 7),Z3589,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,Z2019,Z2665⟩,⟨⟨Z860,Z3760,Z860,Z860⟩,Z1513,Z2207,Z2862⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3259 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1048 117),Z4035,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨Z569,Z3412,Z569,Z569⟩,⟨(R Z1214 u72 72),Z4121,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1883,Z2541⟩,⟨⟨(R u71 Z730 71),Z3618,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1425 u91 91),(R u57 Z2072 57),(R Z2697 u100 100)⟩,⟨⟨(R Z894 u66 66),Z3789,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,Z2268,(R Z2906 u118 118)⟩⟩,⟨⟨⟨Z437,Z3303,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4054,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1705 36),Z2420⟩,⟨⟨Z612,Z3446,Z612,Z612⟩,⟨Z1275,Z4139,Z1275,Z1275⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨Z771,Z3660,Z771,Z771⟩,Z1462,(R u121 Z2109 121),(R Z2776 u53 53)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3833,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1570,Z2306,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3158,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z983,Z3877,Z983,Z983⟩,Z1615,Z2365⟩,⟨⟨Z478,Z3324,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4077,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2464⟩,⟨⟨(R u70 Z667 70),Z3521,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1318 u122 122),Z4166,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1994 71),(R u36 Z2653 36)⟩,⟨⟨(R u65 Z824 65),Z3721,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R Z2168 u122 122),Z2840⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3226,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z4022,Z1009,Z1009⟩,Z1635,Z2384⟩,⟨⟨Z538,Z3375,Z538,Z538⟩,⟨Z1191,Z4096,Z1191,Z1191⟩,(R u36 Z1812 36),Z2482⟩,⟨⟨(R u7 Z701 7),Z3596,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,(R u36 Z2028 36),Z2675⟩,⟨⟨(R Z870 u2 2),Z3764,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1518,(R Z2220 u123 123),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3291,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z4040,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2406⟩,⟨⟨Z577,Z3418,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1890 117),(R Z2563 u58 58)⟩,⟨⟨Z745,Z3632,Z745,Z745⟩,Z1434,(R u57 Z2080 57),(R (R (R u117 (R Z2747 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z898,Z3813,Z898,Z898⟩,Z1538,(R Z2274 u100 100),Z2910⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3307,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2425⟩,⟨⟨Z619,Z3471,Z619,Z619⟩,⟨Z1283,Z4144,Z1283,Z1283⟩,(R u70 Z1949 70),(R Z2619 u59 59)⟩,⟨⟨Z778,Z3666,Z778,Z778⟩,Z1471,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2811⟩,⟨⟨Z954,Z3840,Z954,Z954⟩,(R Z1582 u91 91),Z2315,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3881,Z990,Z990⟩,Z1620,Z2369⟩,⟨⟨Z501,Z3331,Z501,Z501⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,Z1786,Z2468⟩,⟨⟨(R u70 Z674 70),Z3546,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R u71 Z2002 71),(R u36 Z2657 36)⟩,⟨⟨(R u65 Z835 65),Z3737,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,(R (R Z2191 u44 44) u59 59),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3233 u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1639,Z2388⟩,⟨⟨(R Z552 u44 44),Z3382,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1198,Z4101,Z1198,Z1198⟩,(R (R u36 Z1825 36) u44 44),Z2486⟩,⟨⟨(R u71 Z714 71),Z3608,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2051,Z2682⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,Z1523,Z2252,(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z417,Z3295,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1684 65),Z2411⟩,⟨⟨Z590,Z3430,Z590,Z590⟩,⟨(R u121 Z1251 121),Z4130,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z752,Z3644,Z752,Z752⟩,Z1451,(R u121 Z2093 121),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3823,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1550,(R Z2297 u46 46),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z453,Z3311,Z453,Z453⟩,⟨(R u7 Z1126 7),(R (R Z4063 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1741 u66 66) u100 100),Z2431⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4149,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R Z787 u72 72),Z3696,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1479 u125 125),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2815⟩,⟨⟨Z965,Z3859,Z965,Z965⟩,Z1587,(R Z2325 u125 125),Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
