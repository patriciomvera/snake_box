import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7852564533) (lf 155655) (lf 155655)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 53332555816989)) (node (node (lf 1187857) (lf 140754603065566) (lf 1187857) (lf 1187857)) (node (lf 3984766962290204688420) (lf 14362214486) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 14161633475) (lf 7181459523)) (node (node (lf 3246879172297385738248) (lf 3309923) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 33538661834789) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 14966595743) (lf 786439) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 4280059004650550607940) (lf 1135037413527748780))) (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117023) (lf 138553297830044)) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 16643981408) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 3984965149814424109092)) (node (node (lf 7969822190145161560200) (lf 11274616837) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 14027432133) (lf 1117020816129425576)) (node (node (lf 106113677910169) (lf 10200743953) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 122610110881943) (lf 131407411994831))) (node (node (node (lf 9740061023700435124228) (lf 8255266907) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128105521225897) (lf 126456320278586) (lf 128105521225897) (lf 128105521225897)) (lf 292766964886405152) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622121) (lf 138554169589866) (lf 35737416622121) (lf 35737416622121)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 15301640197) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128022) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 12013887651) (lf 786449) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 66526963769429) (lf 4169459615997977296944))) (node (node (node (lf 1679533) (lf 140754468700348) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 53332689952801)) (node (node (lf 118207768879251) (lf 3277117) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 1044953874094915720) (lf 131407277777063)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 12416622761) (lf 1728595) (lf 68727060930605)) (node (node (lf 99517413499043) (lf 92369177608216) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 122610379350171) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 8121147479) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 53332555767885)) (node (node (lf 663569) (lf 140203706269886) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 14630518874) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 15772459235)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (lf 31339638464533) (lf 1053962173398221003) (lf 66528037642281)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 4280059004650550493204) (lf 62129856929839))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750325256) (lf 126455917625396) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866543) (lf 69825498701915)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 128658162139236) (lf 11879702699) (lf 11879702699)) (lf 13893165251) (lf 130307766132963)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 15906480325) (lf 131407546245347)) (node (node (lf 864779649745617040) (lf 12080021521) (lf 864779649745617040) (lf 864779649745617040)) (lf 855787295844155546) (lf 999917878962176198) (lf 140203773452495))) (node (node (node (lf 368657) (lf 563017031416119388) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 140202699612319)) (node (node (lf 702645114753925252) (lf 3326223) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695672361) (lf 17046683760) (lf 62125695672361) (lf 62125695672361)) (lf 15638143175) (lf 61029942616163)) (node (node (lf 981886983952621714) (lf 15704342533) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 16040714443) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 16711885015) (lf 974965))) (node (node (node (lf 647185) (lf 69826975227999) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 15301640276) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 436900847076180000)) (node (node (lf 10671546515) (lf 3178821) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 12953526425) (lf 5704933395) (lf 110016824881924623227781164)) (node (node (lf 125905692598437) (lf 10201235480) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 122610245066955) (lf 1859795)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 128654135607336) (lf 15503515811) (lf 15503515811)) (lf 12953575611) (lf 68725987057693)) (node (node (lf 1712273) (lf 141304224751809) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 14630649946) (lf 12684992677) (lf 12684992677)) (lf 11953940561512599404548) (lf 15504007363)) (node (node (lf 119309428007063) (lf 1105925) (lf 119309428007063) (lf 119309428007063)) (lf 4279914871868140961812) (lf 7315529805) (lf 128108608659625)) (node (node (lf 1318945) (lf 917511) (lf 1318945) (lf 1318945)) (lf 4501284809600976371738) (lf 4353854988144777773126) (lf 69826572574799))) (node (node (node (lf 319495) (lf 1153058409375531192) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 138550545711156) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751483038) (lf 53332690001951)) (node (node (lf 46730922074131) (lf 3326217) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (lf 15503843527) (lf 130307497681061)) (node (node (lf 120407194837147) (lf 688133) (lf 120407194837147) (lf 120407194837147)) (lf 12819308711) (lf 5436465223) (lf 130307900334251)) (node (node (lf 3615787041520735256611) (lf 12885426193) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 999917328870719638) (lf 1076488969238724782))) (node (node (node (lf 1286289) (lf 4612235521360850026556) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 1004422578034032798)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 15638143173) (lf 4058752127208773959718)) (node (node (lf 4093911069) (lf 16643981317) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 29140078370853) (lf 917521) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 136354006220952) (lf 958515))) (node (node (node (lf 1695889) (lf 572024230805094462) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 16643981396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3615931174303144902723) (lf 1859683)) (node (node (lf 7895918115861830975622) (lf 3211591) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170899) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 12885426183) (lf 4228128799) (lf 4228128799)) (lf 16711622809) (lf 14698602707) (lf 139104127639757)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 999920078253867210) (lf 8389599349)))) (node (node (node (node (lf 873787397950718084) (lf 4464643554372395663416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 139649252048936) (lf 26940786663461) (lf 26940786663461)) (lf 12953575599) (lf 139103053766813)) (node (node (lf 1812127763) (lf 141304157634752) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 15301640288) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 8634112179769926238370)) (node (node (lf 7969714099905612644488) (lf 1089553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 14027432139) (lf 16712016101)) (node (node (lf 53330676293661) (lf 16912449543) (lf 53330676293661) (lf 53330676293661)) (lf 103916399648923) (lf 4353854988144777674774) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 8389615675) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 2398355985748246003744) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 12819259543) (lf 7449731143) (lf 131407411765419)) (node (node (lf 15235063971) (lf 14362001425) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 48934106603545) (lf 62129856913489))) (node (node (node (lf 1417349) (lf 141304224522429) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 128655746220096) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695649) (lf 53332690051161)) (node (node (lf 10256524826167014998022) (lf 3178785) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 864788446912544912) (lf 14564335753) (lf 131407277777123)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 12396644407632502292496) (lf 68727060930661)) (node (node (lf 88255274378863047984037892) (lf 16912449553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 4501428942933745877018) (lf 974899))) (node (node (node (lf 1433759) (lf 141304358887647) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 14362083414) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 6778806307)) (node (node (lf 18143619768329) (lf 3211601) (lf 18143619768329) (lf 18143619768329)) (lf 12550824099) (lf 129206375243971) (lf 66527500755045)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 14698569875) (lf 1135037413930598604)) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 999919527894007962) (lf 8389566565))))) (node (node (node (node (node (lf 548883) (lf 7852433461) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 105564391079976) (lf 11342766243) (lf 11342766243)) (lf 69823350956091) (lf 51133398294605)) (node (node (lf 139273) (lf 140754603065534) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 136353804124246) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 7181459491)) (node (node (lf 3246879176145877778440) (lf 3309929) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 33538661834773) (lf 129207314768067) (lf 66528037642341)) (node (node (lf 10671579287) (lf 1106016) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 3394597273064513765396) (lf 1957999))) (node (node (node (lf 565253) (lf 141303956054201) (lf 565253) (lf 565253)) (node (lf 3837174995301750325284) (lf 119858847760436) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12819325103) (lf 1826911)) (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 16912449632) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 4280113054993776934948)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 14832771277) (lf 1925227)) (node (node (lf 106113677893785) (lf 10201735192) (lf 106113677893785) (lf 106113677893785)) (lf 102816351084699) (lf 122609976631447) (lf 131407411994799))) (node (node (node (lf 11342651529) (lf 8255266875) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289417) (lf 128655343566906) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 140202699612375)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695688745) (lf 139653681234026) (lf 62125695688745) (lf 62125695688745)) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 15301910628) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167016493206) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 15235113123) (lf 1187936) (lf 15235113123) (lf 15235113123)) (lf 35738221977645) (lf 53332287332377) (lf 508967238280806448))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 14362001492) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 53332287299617)) (node (node (lf 10671562903) (lf 3277119) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 1044953874766020744) (lf 128108608413863)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 12416622745) (lf 5839167571) (lf 68726792429645)) (node (node (lf 125905692565667) (lf 98966247473176) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 121510733439179) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 8523800679) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 11275075624) (lf 15503532199) (lf 15503532199)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 1187977) (lf 141304359002361) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 15369789635)) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (lf 33538661720085) (lf 1679437) (lf 13282196226605860028456)) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (lf 4501284810151336230954) (lf 1761367) (lf 69826572574823))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750308872) (lf 128654940913716) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866527) (lf 53332690034719)) (node (node (lf 14161240211) (lf 3178761) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 15301738596) (lf 11879702695) (lf 11879702695)) (lf 14430036163) (lf 128108474425541)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 15906611405) (lf 131407546245323)) (node (node (lf 864779649611399312) (lf 12080783412) (lf 864779649611399312) (lf 864779649611399312)) (lf 846779546229620890) (lf 999917878962176150) (lf 140203773452463))) (node (node (node (lf 630801) (lf 563017031416119356) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 140202699579599)) (node (node (lf 810731505810817156) (lf 3178773) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (lf 14564253833) (lf 57731273482311)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 14966972615) (lf 68727060930667)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 14564384921) (lf 1007733))) (node (node (node (lf 9961593105864873607174) (lf 69826975227967) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 15435874388) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 436900847076114464)) (node (node (lf 118208171532435) (lf 3293509) (lf 118208171532435) (lf 118208171532435)) (lf 1482931) (lf 58829979639883) (lf 1071984270166999238)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711688377) (lf 6107619411) (lf 139104127639781)) (node (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 122610245066907) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 545000433883349080) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 11275206696) (lf 15503581351) (lf 15503581351)) (lf 106115691405487) (lf 68725718556749)) (node (node (lf 1204243) (lf 141304291885304) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 15504007331)) (node (node (lf 119307817394325) (lf 1089543) (lf 119307817394325) (lf 119307817394325)) (lf 4279896855820162596884) (lf 6241755205) (lf 16712016103)) (node (node (lf 53328528793625) (lf 1106032) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559979) (lf 3468384250458863616022) (lf 69826572574767))) (node (node (node (lf 581639) (lf 8523849851) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 139650057355316) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (lf 15503909063) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 1089620) (lf 102814874558611) (lf 102814874558611)) (lf 12819308695) (lf 6376005711) (lf 130307900137643)) (node (node (lf 11208532131) (lf 12886089792) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 1777753) (lf 1144045712696787118))) (node (node (node (lf 1417361) (lf 563013732344234044) (lf 1417361) (lf 1417361)) (node (lf 58827026571307) (lf 12885688384) (lf 58827026571307) (lf 58827026571307)) (lf 106115557105825) (lf 1144036915530088606)) (node (node (lf 47830433718291) (lf 3277079) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14564237449) (lf 4353900032388126785574)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 1712209) (lf 59930565189677)) (node (node (lf 55528357437477) (lf 1187952) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 1794139) (lf 1007735))) (node (node (node (lf 1302663) (lf 572024230804963390) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 16912449620) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 6913040483)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (lf 1532083) (lf 120410416455883) (lf 1071983720075411622)) (node (node (lf 6375612447) (lf 12886007872) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 14430134467) (lf 139104127639725)) (node (node (lf 8412526037914533249156) (lf 126454038577176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 999920078253867162) (lf 8121131109)))) (node (node (node (node (lf 1089541) (lf 545000433077911608) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 102266661453876) (lf 22542605918217) (lf 22542605918217)) (lf 12953575583) (lf 138553297944780)) (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 15435874400) (lf 3288719399) (lf 3288719399)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 7969822190145161576596) (lf 1187973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 13758980293) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 16912539772) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 4353854987594686316566) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 8523833451) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 119859250413626) (lf 97318121808009) (lf 97318121808009)) (lf 292768064666533936) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 12013854871) (lf 7449862223) (lf 129207851638955)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 66526963769431) (lf 62129856716849))) (node (node (node (lf 1679493) (lf 139104127525053) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 12885819456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 53332690051153)) (node (node (lf 10256777031044682629126) (lf 3277089) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 864788446912512144) (lf 1044953874766020804) (lf 128108608643271)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 12396716465226540220432) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 16912621692) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 4501419935184131276826) (lf 1007715))) (node (node (node (lf 1695903) (lf 141304358887615) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 125358687682646) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 7181492323)) (node (node (lf 31338296188951) (lf 3244369) (lf 31338296188951) (lf 31338296188951)) (lf 12550824083) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 981902380672499858) (lf 1135037413930598572)) (node (node (lf 56627600613411) (lf 138548666662936) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 1810525) (lf 8389566549))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523817079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 11274977320) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956079) (lf 68725718605909)) (node (node (lf 270353) (lf 140754602934462) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 138552827412566) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 106993846205060452603936802)) (node (node (lf 3246879176145877762056) (lf 3309933) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 29140480991253) (lf 981897982156300482) (lf 62129454227497)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 4280059004650550607892) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 136904835801273) (lf 1122437) (lf 1122437)) (node (lf 3837138962656239321096) (lf 12080382004) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 12819325087) (lf 53332690034775)) (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 17046683744) (lf 7449468967) (lf 7449468967)) (lf 12027664488512300269574) (lf 4280131069392286416932)) (node (node (lf 50031738724379) (lf 12080021509) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 15906513101) (lf 61030211084331)) (node (node (lf 725166411895472272) (lf 11274616849) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844221098) (lf 118211661586583) (lf 140203773485263))) (node (node (node (lf 6198790635083801870468) (lf 8255135803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 12483166266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 122610245099679)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 16643981424) (lf 62126769446959) (lf 62126769446959)) (lf 14564335815) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 15435874309) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954029718) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 8338730055520019054755) (lf 15301640209) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977629) (lf 66526426865689) (lf 508967238012370992))) (node (node (node (lf 253969) (lf 1153060608667254972) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 14630469716) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 436900847076180048)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 1044953874766004360) (lf 131407143526567)) (node (node (lf 12684861589) (lf 11274616839) (lf 12684861589) (lf 12684861589)) (lf 16711622837) (lf 6107603027) (lf 68726792429613)) (node (node (lf 125906229436579) (lf 102264782405656) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 121510733439131) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 8523800663) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 125355600674856) (lf 11745419427) (lf 11745419427)) (lf 11732417495893935505438) (lf 53332555767837)) (node (node (lf 1319057) (lf 141304359002305) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 2213861519564692815892) (lf 5436448837) (lf 136904835916005)) (node (node (lf 14966841503) (lf 15704342535) (lf 14966841503) (lf 14966841503)) (lf 4501284810151336230938) (lf 52232641470535) (lf 62129856897103))) (node (node (node (lf 73735) (lf 136904768684216) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 12080513076) (lf 97318121824421) (lf 97318121824421)) (lf 17114325167) (lf 53332690001999)) (node (node (lf 7748434236364146507923) (lf 3211529) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (lf 15503777987) (lf 128108474425509)) (node (node (lf 10404368998033204142098) (lf 12885426181) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 1335331) (lf 12482723857) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 972895731106496662) (lf 1144045712696983758))) (node (node (node (lf 630813) (lf 563017031415988284) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 12885590080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 140202699579551)) (node (node (lf 810733704834072708) (lf 3277077) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (lf 15637995657) (lf 4353927054535982596166)) (node (node (lf 2214830107) (lf 917509) (lf 2214830107) (lf 2214830107)) (lf 35737953542169) (lf 16040714439) (lf 62129722712141)) (node (node (lf 29140078338083) (lf 15704342545) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810909) (lf 136903762043033) (lf 958563))) (node (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 15704342612) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 436900846807679008)) (node (node (lf 14429642899) (lf 3342661) (lf 14429642899) (lf 14429642899)) (lf 12550840499) (lf 58829979607107) (lf 1071984270166999206)) (node (node (lf 1302559) (lf 12482723847) (lf 1302559) (lf 1302559)) (lf 12416524441) (lf 5839151171) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 122610245001371) (lf 1728691)))) (node (node (node (node (lf 1597587) (lf 545000433883349048) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 136350717116456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 1812111379) (lf 141304291885248) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 15369543875) (lf 15772442819)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 4279914870218672078868) (lf 7315497029) (lf 136904835915945)) (node (node (lf 53330676293663) (lf 16643981319) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 4353854988144777773078) (lf 69826438324327))) (node (node (node (lf 1122439) (lf 8389615723) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 105565599039546) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260921) (lf 69825498701855)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 15435956326) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 12416508055) (lf 7449747535) (lf 131407411962059)) (node (node (lf 11476967587) (lf 688145) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 53332287348821) (lf 1144045712428351662))) (node (node (node (lf 1679505) (lf 141304224653533) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 1144036915530023070)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 15637979273) (lf 4353927054535982366758)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 52233044189211) (lf 974947))) (node (node (node (lf 1433735) (lf 572024230268092478) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 17046683732) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (lf 1466531) (lf 129206509478091) (lf 1908841)) (node (node (lf 6375596059) (lf 688135) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 14430134419) (lf 139104127590605)) (node (node (lf 8412526040113556504708) (lf 128653061865496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 8121131093)))) (node (node (node (node (lf 73733) (lf 544999333566283832) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 105565196386356) (lf 31339370061863) (lf 31339370061863)) (lf 17114341567) (lf 121510666272924)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 15704342624) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 4280131071041755430980)) (node (node (lf 7969822186296669536392) (lf 10200743941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 14832738507) (lf 15638241449)) (node (node (lf 87045020344130017658339344) (lf 17046683655) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911276715) (lf 119311441748167) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 8523833435) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 12483035194) (lf 128104984289445) (lf 128104984289445)) (lf 292768064666533920) (lf 69825364418639)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 15704391786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 786437) (lf 120409073901723) (lf 120409073901723)) (lf 12819161239) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 53332287348761) (lf 508967238281003088))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (lf 864788446778294416) (lf 972891882010476680) (lf 128108608643239)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14027448525) (lf 62129722662957)) (node (node (lf 99517145063587) (lf 17046683665) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 122610379350227) (lf 1007699))) (node (node (node (lf 1695919) (lf 141304358756543) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 126458199326806) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 6913024067)) (node (node (lf 3246771085906328846344) (lf 3342673) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 1482805) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 51132995625029) (lf 1067481769849749676)) (node (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 53332555817045) (lf 8389566517))))) (node (node (node (node (node (lf 1204357) (lf 8121147495) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 117659019165736) (lf 11745435815) (lf 11745435815)) (lf 69823350956063) (lf 51133398294557)) (node (node (lf 401425) (lf 1153061708313116862) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 139652339056726) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 15504023779)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286613) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 9150449853405299277976) (lf 4280040988602572242964) (lf 69826572574827))) (node (node (node (lf 1220741) (lf 140754200363224) (lf 1220741) (lf 1220741)) (node (lf 3837174991453258285064) (lf 125356405981236) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17114325179) (lf 53332690034767)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 12027736546106338197510) (lf 4280131071041755185188)) (node (node (lf 50031738740763) (lf 12080685108) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14832738501) (lf 59930565173291)) (node (node (lf 864779649745649808) (lf 11275477032) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844221082) (lf 122609976533143) (lf 140203773485231))) (node (node (node (lf 237585) (lf 2072701) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 16912449648) (lf 35737416605737) (lf 35737416605737)) (lf 15638077639) (lf 1892455)) (node (node (lf 981886983818403986) (lf 15436128358) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465551376534) (lf 14966972619) (lf 1941613)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 66526963769369) (lf 508966138500743216))) (node (node (node (lf 385041) (lf 2089087) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 786516) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 3579091739248066953248)) (node (node (lf 14429659287) (lf 3350935) (lf 14429659287) (lf 14429659287)) (lf 3959840803) (lf 1663051) (lf 127008828350631)) (node (node (lf 14832345237) (lf 11275395112) (lf 14832345237) (lf 14832345237)) (lf 12953526441) (lf 5704933443) (lf 110016824868412175078228012)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 121510733373595) (lf 4501537042519412064306)))) (node (node (node (node (lf 1335431) (lf 7986798679) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 11732696719070832476190) (lf 68725987057741)) (node (node (lf 1450129) (lf 141304358969537) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 11953868503918561476612) (lf 15772475619)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (lf 4279914871868140961828) (lf 6241787981) (lf 15638257893)) (node (node (lf 8191210140627843104918) (lf 15704580202) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4501275802401721630746) (lf 52232641372183) (lf 62129856897071))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 136351522422836) (lf 101716168335525) (lf 101716168335525)) (lf 17114325151) (lf 69825498701911)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 138553766936676) (lf 16040468655) (lf 16040468655)) (lf 14430101703) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 12416606359) (lf 1695823) (lf 130307900334283)) (node (node (lf 2617548835) (lf 12483436602) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 999917878962077846) (lf 1144045712696983726))) (node (node (node (lf 9887797121271134814212) (lf 563017030879117372) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 117660629778496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 1144036915530088654)) (node (node (lf 810733705035423876) (lf 3162391) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 15638077637) (lf 4353927054535982596134)) (node (node (lf 1946378261) (lf 1089648) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 16040845519) (lf 62129722712109)) (node (node (lf 55528894275619) (lf 15704662122) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 16711884953) (lf 958547))) (node (node (node (lf 1433745) (lf 572024230805094494) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 917588) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 436899747296051232)) (node (node (lf 14429708439) (lf 3162439) (lf 14429708439) (lf 14429708439)) (lf 12148170915) (lf 12175328519692063703115) (lf 1044962122311188646)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 5839151123) (lf 130307900350637)) (node (node (lf 6641602578041397330052) (lf 10201333784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 120410684874907) (lf 15168323762)))) (node (node (node (node (lf 1597603) (lf 545000433883217976) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 139103053766861)) (node (node (lf 5570207763) (lf 141304291852480) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 1187845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4279914871868140847124) (lf 7315628109) (lf 15638257833)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648939) (lf 4353827965996922093590) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 8389615707) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 12482936890) (lf 128104984289447) (lf 128104984289447)) (lf 35738356228145) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 12819259559) (lf 6375989319) (lf 131407411962027)) (node (node (lf 12013838499) (lf 1187924) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 66526426882133) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 141304224653501) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 126456722931776) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 1144036915261587614)) (node (node (lf 47830836371475) (lf 3277083) (lf 47830836371475) (lf 47830836371475)) (lf 797232803100295312) (lf 15638143185) (lf 4353927053985891008550)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 4501428942933745877066) (lf 974931))) (node (node (node (lf 1695879) (lf 572022031244836926) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161584323) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3178833) (lf 13745439023113) (lf 13745439023113)) (lf 1466515) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 4228112407) (lf 1106004) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 14698569923) (lf 139104127590573)) (node (node (lf 8412526040113757855876) (lf 10201464856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 990912328639266970) (lf 8121131061)))) (node (node (node (node (lf 172037) (lf 141303956185305) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 12080283700) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117039) (lf 138553297944732)) (node (node (lf 12013707411) (lf 3195139) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 917600) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 4280131071041755430948)) (node (node (lf 7969822190145161576584) (lf 10201636888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 15906480331) (lf 16712016041)) (node (node (lf 106113677910173) (lf 17046757502) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276699) (lf 119311441748119) (lf 140203773485287))) (node (node (node (lf 9739988966106397196292) (lf 8523833403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 292768064398032928) (lf 69825364418591)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 14564253893) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 1089632) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128038) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 66526426882073) (lf 508967238281003056))) (node (node (node (lf 1679517) (lf 140754468831420) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 138551351017536) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 53332690018385)) (node (node (lf 10268893331) (lf 3162411) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 1044949476048404616) (lf 131407277777095)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 12953526453) (lf 114912791199888) (lf 68727060930637)) (node (node (lf 125905424130211) (lf 17046839422) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 122610379350219) (lf 1007667))) (node (node (node (lf 927837191354318982) (lf 140203773386943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 128657222615126) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 6913024035)) (node (node (lf 3246879176145877778452) (lf 3318163) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339638579221) (lf 129206509461699) (lf 62129454243881)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 51133264076869) (lf 1135037413930401964)) (node (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 68725987057755) (lf 7852564565))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac39e4b4f966a2d141d18b47169e2cd45a283a316ba1cdc3f74b5d966a270c49f815d07422c6454f8b4704d61f4c3e589830e7a1a3c598885f11122a6c09c888b00fe192c5894b4596ba2d142fc8a89107a2a945b2c42711112d764c189c3168e2d142fc8a89107a2a9459f842b16c52d3e43187310fdd2d165a38b3504d609b41328b45151220f441b8aa515462d745b08b4f16ca21f44304b65968e2d8e17983a696c31cb443c885e96bb1fac398885f10fa0e9a5a7c73d10aa220c1ce87ee968b270c4c1893f0bee2d5c552883315462d1430c8062968f2cd4135826d1386260c49f839b169e2a945a38aa3106e2a245a085f916af1924323807e968f2d3c5528b3507260e5c1d7826d04ca270c49f83e107ae0f745a9806314a628945ab8a9f16b22a6c5a3888b0fde1cdc4414b598d1e1fba5a3cb4715412d5e3e989c3130624fc3f48afb0e7a2cfc54f8b5710ba2214293818b14ce2d745ac8b5f95c62a825accb5914492d761a4834096b71b0c35e871b03dd2d663ef87cb061e0c440e380b90d8627bc54c85cf03aa20ac1c28a0a96af24fc4c18afb14f2222c5744b2d800a075c5964b4f966a0e6c13682651386260c49f8833107a2a8c54483e11697018c5a2c6170bee2d062bc857700312cd64e1893f166a2d043f487eb07562d145a58aa5106620f45518a8907c20f7c2fb8b4d8c2e018a5a5cb45166a2d043f583ab075a1fa44e18983127e10ac2148b3f00fe1d045a98aa3106e2a2432385f8968b2cd45a087eb07560eb44e18983127e2d0c552842b085201fc27a850116952d0659a89c3130624fc5a08aa516ae2cfc3a28b4507560ea417c82fb169e00625a2c98313862d045528b57167e1d1439f8b35127e2d4c5a68aa3106e2a24280807f08522d141d64b5796822a9459a89c3130624fc21583a9075a1fb417c82fb00322d343a18b53154620dc54486490bf12d4e1f08b18969b270c49f850309f22d2e544883715460f841ef806296832cd44e18983127e20cc41e8aa315122d042818b4307562d1617c82fb00312d0e4198aa307c22d125a0c74316320f8430c83ab0fda17da59ac9c3130624fc5a0815b166a04f409f8b3116722cfc5528833168a2a8c58c8b4296731cfc3a282950a3e018a59acb4102b6270c49f8a89166a20dc59c4b419386260c49f8b41027e028c17d80ab026604e454483a5107a20dc5528aa30852105c58c807f14a62d0c2a285470b62217c53c8b1f91162c7a5a0c9c3130624fc5988b53027a04dc5a0801905f20e945a5873f0e8a2c642808aa300fe20cc5a64b53927e260c544883d154a2d4c00c82f916512d4e5a9893f13062cc417983a516962d3c3a24b558b9616b25a9ca89107a2a942158b249683270c4c1893f027a04dc599850316321d14551883316812d465448143107a20dc0ae8aa51546222c4304b4f9386260c28184ff151201fc41e8b4d88522a925a5c1851386260c49f82bb00fe1e942a48aa5168620cc41e8aa3151204dc58c4b35951220dc551883d154a2d0c4e18983127e0e540ad83d707be0f745298063144a13e428e84f5166a04e40c380190d2e1cfc3cf8a9f15362d1c5508b49911622125a3c7d30f960d3c37e8814966b2a2441b8aa3107a2a943e989c3130601fc3d3873f0d12217454c888b153e2cd45504b45938624fc419883d15462a241ef84fb00c52d0e4e18983127e1d0c3a086950d2e006409f8139151220f45a0caa5167f1e9c3d2807e966f2304450c04f114222d2573c39b02b6270c49f813d027e2cdc5738aa5107620cc54e8b3996322a8a59bc7d3130624fc59b801916662ce259bc9c313062cec0e28b37153a1cfc3a18549057201fa59bc7d3166d2cf63c286ce96771f4c34b8b39953a2cde41a8aa307ae0f745298a25166b0d3c577489b91360012599c6950a061d0a573c13f027a0e6c0ad869b1386260c49f829500c614ac28f85f10c8e190c03f8a7915ce1dec3d3874516631a5434b801895cf1c0c40883d707ba294c512834f15cd2cbe0028b2d809e226c48688b296571c0c34f4b2390762a9409b813f027a270c4c1893f164601fc32385f109fa13cc00c806305f20984594c42707492c9e4458880964720ec5528137138624fc2148b230a3e018c1448b2585e60e92591c83b154a17c43218a7910c22c86446888b14a62c7e54f8ae995d22a8258ecae914f12c6e2d9881296331dcc3b88062962f140432385f0962b0bb41e883a696272a8456a8b118dfa204a587c7eb15e12c363ac8b0b878e212a584c4b30b512c1e40786cc960b12a4581c4fd09092c06035889f121e230257fc8c100d52bf623c84750e7920761b6811e903720743e4881a95f715cc2ba801895f308143774af781ce16b257ac6fd100e2052579c4b315e3082c3774aef8fe61c0c40a4ae98b1620245748ae295db1fd440b4ae986920d641ad834f141627bc5128ae915aa204c37a86fd0e062a6c54c820b03d6010c1254aeb83ba0ca2571cae315d31fd45334ae79012206c2c58ad495cb1bf43818a9b0d0e2a62571cad5102d2b8651486fd14592b7e53586fd14dd2b7656d8aad156e1bdc5624adb95b62a9c37e8aaa95b71be43818ab495b329ec2dd8a9895ab2b5456bcad714c616ec5334ad78b8216dc53c4ad594e22a0c2da8aa095a7204c3f987f514d12b460a0800700c5) (ReplayFast.packedGroup 6 0x20a2619c62f10e52fae2088bea9863082c3764b4f85e62d3a617c2cd045530b63258c2b8f522202614c4b30dd5309e15b807e984b12743664c2386ca20aa610c53510dd2f96010801d17c9307e1bb882a983b188c4374c1b92623066305858297cb1bd438f8be4982f0ebc21e4c158f2a1b5a609c93d0b8624c2608c62310e5303e38f8baa981b007c00e81048b1321cc29d88708b07160c3e7858898171fdc40b4c0992b220fc4944c0785e60f5c1d34c0586d62244414891707ce0bac5c0832508ca08cc14582d6980718bc600c80d10e52ffe28185f697fb1fc440b4bfb85e60d045fcc451074d2fde1d7830c97eb1e444374bf387ce0d7c22f4bf1907220cc494842712b12fbe1ee83a697db0c344924beb85e60d025f4c809102d2f9e31b887297cb089c4904be38046007c5ef4be18e3a1afa5efc5630b0d2f76175836506812f6e1db884c97b3190428085f897af1ddc0314bd58e2a2f4e1c0882897a312e42d84bcf86d6244400d82eb17022f0415b8bcd842a004c0d9832506520f940644bcb86ee20a25e4c5c9104d2f1e20b8b14978b18a44394bc3833624f25e0c2eb06be0d025dfc7f512612ef632285b0977707ac1924bb98a0617e25dbc3e900c52ed6175836106852ece448882a9743223c4488ba09763161c4984baf80422eb600f831297570dec4164ba9862624925d3c1eb048d2e9632185b0974719cc3514ba192b220cc4aa4b9f85ee0bd400c4b9d91222e6e1b58828862f200c189430d861a1f4418b4b998fb20c4a5cbc91712221094211807e972b223442e4b9391222e461b5882a971f1c344134b8d8ed6217a5c5c4a30b2214ec3664b89893a16425c3c4b30ddd2e16010801d04552e0e1f3846497030bac1b2834296ff22341f3885e96fb12cc38985c90dde1fa42d64b7b85c20ef41874b798a4e018a5bbc6730d3d2dd62b287e696e314745b84b0b8a9a2c2a5b9c7ab0a9a01fa5b4c26d0e892d9e3fa88129647081438a86ee963b20144384b0b857601fa574c69300312b8e3fe8b0a814b029454e8841106a2a245518b6715c62ba459180a5153a21045448835154620ec5528b6715c6218454f888b1542223458e8a5295d3029454e8835154620ec5528ae916ce2b8c4308a9f11162a844468a5310822a242f98b1d8ae22c72571cae915c62d9c0528a9d10762a9441a8aa310822a244e18983127e0f841ef806316e617d42798b6911112dce0528a9d15d22b8c41d8aa5072a2222591cb2310c52d5e13383ac95d3029454e8835154620ec55289c310822a24571898316ae10a44418a9f11162234529864315d229e259dc78515352b9e28f85f695c72d9c0528a9d10762a9441a8aa310822a244e1893f15c621e443083e107be018c42e851f15ce1fb41cc85f695cf029454e883b154a260c4e1884115122b8c5ab887f056a190c15c8649075a04fc5738aa116270d1c19f837101e12b9e0528a9d10762a945718841151221fc4c189c316ae0ad41d685eb0fde20d45518b6710f221841f0893f07be018c42e877515320f7454f8ae7167607d2571cb67014a2a7441d8aa5106a2a8c4208a891386260c571887b16d215242fa839510c12b8e5b380a5153a20ec55288351546210454487d30f962b8c3d48549153617c454f8571110a222c5894b718a3e21725b6c7ed073217ca571c0a5153a20ec5528835154622144468a5311162a845b683dd144a0d3c54f8b6710822a243e98b710be615c45714b71814a2a7441a8aa307ba28941a7883b154a210454487cb1386260c09e807f0f562dbe57a8a9a96db029454e88411512270c4c18b6d074a0e9c15a813d00fd2db65b380a5153a20d4551884115121fb44318b230be52dae12e83a896d310ac214807e96cf0bcc0528a9d106a2a8c4208a890c2e270c49f861900c60f7c41d8aa50fa61f2c4c18b67074a0e9c144825d0bca04f42f0807f10be222c5508a9f11121fbc3d4854d15ca2a6c4098b130b6616a25b3c0a5153a20ec2138aa4968f1a4c3f74b3f8d1a1fba59ac7490d392c865778aa096032c040024b1f815e1612052cb21154a2cd459f80a5163e29e2052c7390e7609ac13689c3130624fc57d8b4300fe151427f85470b62006405287ee968710ac326888896432d1c5518b3f166a09ac13682651386260c49f883d16862a24281850109f62d0400c807f00c604fc17d861916a12c7e5a38aa3166a2cfc39c826b1386260c59084170856294c03f8547163e2202590cb35167e2d1c55187391642220a5a3cb3f166a09ac13682651386260c49f8833106e2a9454485030a0213ec5a0801900fe018c5a3813f05f610ac0b483a696a30e9c0c685f2968f2cfc59a826b04da270c4c1893f106620dc5528a890a062d5c00c8b45827e17ca59fcb3504da260c49f8b47167e1fb45a08a89107a2a945a28b4f884e0e9a5a2c93f13062cd41368b3f16822a2441b8aa30fd22d3c39e8a9f13862c6441e8aa515f629e45a383a1015604bc4418b51111a2d125a7c93f13062cd41368b3f16822a2441b8aa3107a2a9457d8a79168e1cb4590885e968b2ba45294b3f966a09ac13289c3130624fc5a28b3f154a20cc41e8aa3151204f409f813700fe2cc458c80630e7a185c2a785f0967f2d1459a826b04ca270c4c1893f169e2a8c41b8a89027a04fc09b8b57167e2cc403185f116bb)) (q (ReplayFast.packedGroup 6 0xd2440b4ce98fe6023c045880919ce269c40986f5196a093a673c7f30e0e204a672c8350ea2212a671c2ef05e20062670c74913a5337e4ae8917010202c405b8b2e99bb0ebc1924cdb9116217266cc7f319af19d43a487030d39227e487889e99ab024404587170966137a669c19b088133460cc8b37966e01aa667c6230cd1333624e85969997023c045871f19930dbc1274cc7811e02341a78ca51365331605a831097bf02e45ef4cc3900e2062660c1f90d9d32fe2b28cbd8bfa1602459c8b3009d329e3118629194d32ee047808d0692104422d4cb9875e213265bc3bd109932d61a48be8996716cc2e485cf137632c64d18caf8ac632b605c858499571c5c1ae89a699530d6c40b4ca78be226fa44ec355102d226e44e889a994b10742314ca381720c42650c74b10912f662b88bd8991b1fbc2408c8d0bc621725aac0e716a9327e2018874993b1f643e48c9b817207541a8831299331d4434e48f5921a23d21fac4750a36126a1f9c3f500ba0fca19ac1b3066a0ca264bc367192b082c1264bb787d62eda649c5250a421af2648c20f0ddd323e1b3833e991b2dc42824c8b910222142108b0a9913172453c4c878a4e126a642ca7b0dee29f263fcc7b0eea1ddc63f4c83928e250c640c6870d8131fe5a6806318fb0fac4304c7b90ba217c1f48b4c98f315c42fc85f10b62028c30c8140969b18645a64c77883a221263ac3e7064d31ce25886ea98e30d6440d4c6f8fea2fa2636c83d10e531ae24a86c098d31fdc1a78be898bf06cc1924c4784060d0a621c7ed0681310641f887298771fdc40a4c398dea2052610c78310dd304e2d9881a981b08441a14c0990122052602c6250cd12f3e2d886e70fdd2ec6148806297531c1c40a48e38e122052353c95111c61a9c1a487cb179e2ec2353c8e30fbe1f2c010801f1752254460286a71763254447187dd0f96008c00f882d0b662ec2490c68f0dd51a9e4a888e30fbe1f2c353891d0042007c1be8ba891c7254449088e306921a9c48e8bcd8b9e20aa471c92112a22f3447183490d4e2474068882d0b9a24c449e893510061fec4928955111625646068c0297cb17344164bcd92a224841a48bcf0d4e247441685b30b9a2f3449a492192a224844928c6917c92fb638c882c97cb25446048bcd17ca16cc5f64c0992a224d45f286a7123a17345f6c82d179f1bd438c8713179d2f96353837112392486353891d06fa2f946048c2117da24c449687ff128220a438d870d12422534609894498132f943e48c0901a224c449e87fb12aa222c4ac862f181a21ca61bc37d105930be0f5824a97db24c45f6893c97cb2f945e68c0897cb1a9c48e837d01a216cc5f2882c984316cc60cc37d1055304e010801d0dfe30ba606c3fd17b9302649a86a7123a0df42e6882d180b03445f2cb8103f22f92471c9310ffe1c644a0440d80d61034462890911c52fde201887297872fdc4304bad87da217a5ccc6890fdd1a9e353895118262eb41aa87f7177e008400f8b98977f0d546054bad8d4e25445df86a712a22f0c49680d1124a2f0420e895905d60d7c1a18c13175a0d74490820b128a311c5f8c80510252eb63538951178624b40688925178210745d6895891b3233c48688d897871a9c4a8835b18bd2eb66098ba1900a205a5cbc53318412d2e37e881a95f70b4c22d49118046007c60c48c985da0f4419248a980d622a446446a798260344353891115f624945a58349186d2d2e5d68afb92222f741b28bf112aa2bec61c892d17d610746044afb97ba2e0415b801f003a24f408281910336301449649118fbe1f2c010801f174224b44888925069a0c4a488cba1125a245c488801b17ba2e04175836517e225544458959107e20f441d8929127225241ee8b970a020c9c19281b316822f0c3f783571662248409f80c503ce2d2a353cafb182603443538c3b0692008400f8c0d124a0d34496889117d6255449487fd05c2310a606cbdd127a0ff4620895511163032620cc411261303660189588d4f304c0688bc3125a1a9c4928c0d18d3200c4984c0d86d62fac49482e1175d1a9e57d80d1182630345e1892d06d603cc3534c678ad6318631285d8981b24f4606819b125a2244447836b12aa25645f5880d0c5e24a46338c611249319e0108b7b8ffa2dea632c7eb0e7d318644789591782306e1fe887295f724d40688afb18352f3e4a28ba312812bee2e48afb125a0d2441680f30e261c7c4908351179e249257dc9171222006c1a68357124a24845ee8b81040e080c57d85ad0b56152c0c6807e9837304c60d893d126231844968bed8046007c2c18021003e17ec305895510c20ebc1f38bec9837304c011801f18be24b4448893d18362552629c80b18a5318e1b2882c98c3007c00e819b0209317e6098bc3803e00745e1810498bb0f744314c5b827e0eb262cc7011029315e1f3886098ab20144394c538f3621ba628c80b189f1e2c4374c4d831a312e15b8430989318bc43b4bad924a1f7c01087cb17592e8e01180211745311e37e894c988b10745e04c43877a0c52620c7fb17c530ee61c8c3b125930fe3c586730d9930f633986d298770d2407986a7124a30de1a88c36979b2f8c49846a785d62e045ee841910521c7c5e6871312891a8635087cd0d4d2f36488801b0d8e2f3261cc34906ae30de4908c358e3e) (q (ReplayFast.packedGroup 6 0x2b46b789c7111a26dc4dd89c30b6a015402989d30efa217c1f389ab1ada275c2e888090e06044466388189adb341441480b90706268a6a2c9b31a8a35b44eb4d6f8dea34a26b6cd69138535ae24385809ad326dc4dd85b51acf173c4d18d65833619a26b1c0910116357c6b0c47f08f2137a6afc091011601c44af8055123612f424d84de9a8b26cc4db89bb138616d4047808b101231a45f48b6713560d241ac86f5134e093c12681eb04163512574c95f12361a445744d5d811a022c1a4835b023e268a6a2c9cb0df2271a658cd5f136e26ec6a289d70b6e1fd4658807100da195c6ae89b317d2023c0468349194935762db88090fea02340458d5c9abf26dc4dd8d4513ae16dc40487f519620234045807100da015402886570c4222344d98d5d9952268c675811e9ab707541894d59859a08a26abc49d09b9351665889bb0bf601c4036805500a2270c32b86211116351461189aa9a8b26dc2da808d0116200c6a28d559006353e2da8cae996326ec4db86230bf601c4036805500a2270c32b86210b6a353c4eb888b1aaa26ac6ab88031961353e4dd85b501a2353a6abc08d0116014448d80df06e203340904d5581a226ec61189d71aa716dc6a7c5631a9d354602a80510bba18726a7c8090b2935164d18d45023135361d889ae9a9702bc05c8327135535062dc8d409a9302ac0a14d4780da257c05380f09a8b02bc67a4d41900632ba69fc85d00e201bc0298d411a7d350e038806f00a6220c440885f10ba34fc1c98d4184de07040e18c8d0e7934fe03880550e821cfc2ef84830a0934f616687be9a77158c2c04d3983721fba694c219139e19d46944d35811e022c1b78c949a0b16cc4db8d351386273c34d805500a61df4682883513b6222c42e8d378bf633d2682ccf50bf6182c4ed8d0510b934d64e189cf1a67277c41d880d0c5e274c698c78710dd34be2bc81409a5b19d4695c7490d3d34a6670869e9a030dbc1a146a58d4a268c2e786a5134634042e589ba9a03275c35289a3136e158c3ff80af022a1a6c2d98091011e022c4af8053123634a437a87070df234044d389cb049a06cc0fa80c3003212b426f84870b0d34a64048d258d362b4a688c60b10911a9668886a51a4a276a693c37b105134964e789c3106a347c30589b69a3f1fe44244cf58ac61612667c08f01160d2464a46a599ea1a6c2d986a51a3e275c667888d1366274c1ad8d238e06206a667c69b19ea01540298cce9a43158c3f34d1f80aa014c4458ccf8efa217a352ccf5199e1a9468388609a3b08443794d1b84221bba683c05500a21872352c0f300e201b402a80511236032400a80a1013a141c2fc86570d4a341a68cc7ff0aca1612595c7f31655345e2fe8584999f33d434d805500a60144667877d0c3a218a667ccf501e61a6c2d9807100aa014c028891b13861a944eb88910efa26cc431819b0bf6032400a80a1013a141c66785f88d4b1fcc4088d1101e608644e786750d3e1a9438386f9090e269c4e58cd50ba1344667089ce99ef141c2fc4bc588062f1267ac9cf0b6633d44eb8d110ea2276c68b8323063e340467b4d1799ea275c1d780af0432345a688ccf513ae0ebc05782191a22345e4d58355061934463f989cf0cea0c8c18f8d010d3d33de3f983e713660d6c67b88189a03023c04586f50e0e093c4d34cf599ea273c6708d009a131a643f74d01938603cc1d78d011a22344c6844d158806300a689c7ff136d34464e780511236210c4d783dd019d34261d78d0101e6273c6828219139e19d468486f50d3d3426028891b1a11343e3ca86cc9a13033c18f88289a0b222c4e989df0f0e203467e4d01939e33944ed4cfd8c5e21ba672c7f919c9339e2b1821f8c16161210cc9cf19ce275c67e82191a0a19d40e38d01134e07544d5821f0873173c4d1421f9366269c68780af038e16cc1ab8d0b05d6034419283af06820ff46848357020a087c21c4d0f838e343617583289a0b339c4eb8d0506ca26aa685c5b301fe34260cd89c29a0f17244eb4d0583aa0dbc4d3421999ce275c10c838106ee269c0ea89aa843333f467389d7038e273c33a8d01134e0864681c70513a508664e781c70cea339c4eb8cfd1a02269c0ea89ab119226bc42182191052223c4e189df13a61e1c437862f19e908664e781c70cea339c4eb8cfd1a02269c0ea89ab011e023440f846507ce276c3898cfd139e274c4e58751134e19d43c286cf04321efa680c08f0116091412781f90dea1c544e98b3d139533f667389d7038e023c046808b19fa26cc68089ab03aa269c1c0824f103e1c5423189cb101610744ef4d0186ee33d4047808d101a277c20e888f08c533f667389d7038e274c67e8cc9134e075416689ab0b9e270c4d1819b06ae11041d78cff86ca0bac1924cfd8b921c4c4dd880f13953326047808b199133d62e489ba99db1fcc4038cf499cf16cc67389b30fe6071c67b8ced139633d637c881299db1fcc6768cf5103133b63f9808f01161bd43838ced134d33de67b8cfb903633e638189d299ef201c4e58cf586920d644d3808f0116082c1224cf388c20f5c4d74cef8f2a1b3a674c35f08c9339e0e38ce9137633bc4d381d50e0e339c4d5880513be311407389a319e30d7440d4cef811e022c67788071396082c1b3824499df1fcc047808b10261bd4676c24f19d7) (ReplayFast.packedGroup 6 0x2f3c4e18827111634ca18ccbcf1a0e045418c87e90fd6387c34389c70d4a32c467089b70ffe341471489b7011a022c42c8823022e352c4d14ce1939e015403881151a0e0c643f48ae91bb626bc42185fb0d0e271c4ed89cf19c2347a658cd6f136d0c6602a8cb1179e270c4e789d30632222c4ef8e318c5e1e1c41d880d10dd0c665e78d07136e35bc028891b12be20a471489c71c62200c4d5837d06321b0435f849510b638543f6857901920caa718cbcf1a0e26dc6b78e29138e20a448d895f1c6238e43608319863207945a087ee9c732f3c4db85630b6617ec6b54e318bf626dc65989aa9c5320a44e987ff1a0a38a44d580b9087138a61bd89a70e0a34a26b7c70d138e1ffc6b74e21833610f270fc07100aa2ba43478e2c979f26ec5e789d70b922f3c4eb8cc71a0e26ec2b881150b56387c4458885066620aa70fcd07137615c408a8bcf13ae16a424e85ab1236257c4ef80ed1c3e1fbc3388b31139e2ba471089cb104e202c3ca86f50d99388648d895f137604545e789d71a0e15c42d580ed198e16a470f87ef1662273c4ef885913a638841fe8333105a1b6c4e5880b1c51387e70f8e39173d388603680511236257c03880550fd6388471883a5028138e623d85f89c6f223c4154e358ea22122718ce310fdd1cee39d85f89c6720cc6d84e31966211fc67b4e2f912a20aa710c06f00a6246c4af8e20979f26ec5e789d29c5b00540518cf69c57039c4d14e299c46389e41d88709c4b1cec1d64e238f161e1c4e5868f139d38860e18b3104e1364e03680511c392f3e4e189b7179e272c6c5c8071b152f3e68389b70ae2045403880551b26039c2d884b9173e2f3c3f785f90d1e141a5cfc91b12be2e7a5e7c0e70ae2387c3f78bcf15d21a1c1a1813f138e0d241b4836306da26bc4d989ab134e0b841d88d849c3f01b402882f31c3b0bdc0a04d939a0e26dc3fa8d930b6615c408a85fb134612cc2d880ed15d21fbc19d82eb0dde26ac37a8355195a1f5c40c4e1b8d0e379270cc79f1101385e40388129c2b246c4af8ce30fdd364e6c98cc69bd30dfc22d4d939b26341c2b88115138626dc2e08d9b103620142d589df1bbe039c6f44e13901621ba6e0c08f011a0ff46e04e118e26209a61fc6f7101630fa707c62918d938361fe833e9c171ab43f74e098f162c726c9c09101161bd437e8d9309c5381e2b586250b761642702c3390fdd380e41e8df29c03202c6f94dff85da1fba6fec06f00e21a2434387b09bf71c3c35e4df985e21fba6fbc83d10dd37d64028df38c5221ba6f8c68703d61c443604def880621c25c1c08f011a0ddc5c14ded8026005c2bd4c8d822a2204037805300e202bc05c89ab06ca0bac19383291052216c0f2870d0d5a323413787430f6137ae33a869e9187230c0354de993460d6c4d94de78ad616526f2c2eb0fdd378e3ca886e9bc31fcc34f4ccf86ba333c4d34ddf911a31da6eec56b0c4a16526edc015027e33da6ecc3c70ffa214a6ebc7f1194320d46504dd58b82205a6e9c7ed0a062ccc1d185f89ba320d44264dcf838e1a7a6e6c8371099372e3ac88529b9320dc4244dc78b66371638c88269b87223c047808d083a37061b584629b7f36fc4d34cb7907232da6dfcc9713952f6e41c8bda90a320e41de88509b7b07541134dbb80e201b432b4db98eb221226dbc7b50e7936d617683a69b6710444d74db1878e36be3fe884c9b5b20b41b588949b57023404580e71b530dc408f4da785ea1fba6d2c7850cf61b326d1c71f134d32a62e38ca89b4335c43f74d97900207545bb411580aa014408a8d970c8618726cbcd9713a533ce67989b29b3f07543514cf3811e023443b886f07fa20fc6794d9d8b9a30626cdc5c116cd36664378877107e0ff45b189ae9b2f0154028861d0bbe04542b889df198e188c6cc89d7100a366c6cb8d31139d366e4ef8115198e270c02a80510c3a15c42ef89b71b32275c40285c1138e1c0c5b34d31907634c26ccc9df0c460244045807100de015448d85c91b22272c3da880b0f1636644e78d97138e1bdc3398d9b0936309426e4d9b80de014c00b86950e8a1fbc179826e9b331e2c405883b10dd365e03780530ed61a243a187ef05e60bd41374d958e8e1a726c9c4b313953646048808b1b1f12cc38985c909c536362e4882c9b171fd42e08b109b13170c6b24d8781720c4a6c2c7ff1b0707541874d81859a10ea6bfc1d50d4135f633987e69af702340458d7981ce0da408f4d758fea35d26bbc68f0e7935d62e288189ae7039c08f4d6d8fea17146544cc780aa32c60288620822b01c4036865700aa014431089b71376270c65881151ada0bac4eb87f50b6a26ac6348be913660d244468cc69adb17ec6a8c9b71aa2358e17589aa9aa3200c6594115936e04543fa88030ffe275c4d589c71a8b222c65ac365194b1c6441441159aa21fbc03680710ca2178465886230bf6023c046895f123635144468d6d196a1a2c34680191ac617446528115022202b26b1c36b1a7f2234047808d194932d64468cb1011e02344e38d63196a275c6b788251a7d32d64db89bb138616d46b1888d1962023c04688110ba232d4390837f1a7f118c232887f082e216c69f4cb5938e26ec446808d01161a946b98cb5022d35ce047808d022232926b8c013002a1a626b6c7ef16b21a1c57489c70d4a)))) (q (q (ReplayFast.packedGroup 6 0x171c5df48c183d21afa45ac8331dc21e5c03588c1121e22d476f87570eaa013a778c49509093bbe24c86c49ddb1db439e851b0d793bae0ae83a69dd3061c1d34ee78e8e1efa772c265074922fe45f806a9dc70a241384ee18c220f344264edf909621241e683cb0c1e013a76ec63510e502d605a83cd062122ee02788ff11753b6e31b856b0b213b6641a8ed78e96212a76ac5ff14c93b4e15f87be9da318a46984ecf8e3620b2766c83310953b2e3398a68913f227c00248eb91fe23aa764c5ff1941319663283a49d8f09ac1d24ec587ae217a761c74914d920be38f85cf105d3b0638f8eaa9d7f02740ac80cc9d7b06d40fa4ebb8086045a75cc1bd03760e9275bc27107493ad602185cf023d3ace41b8eb18bfe2122757c1c7061d3ab61d7884a9d57173c4164ea98a3e1dfa753c71f0b9220ba752c26d07493a8e17683a49d431c7c4164e9f892a1af274dc4ab0b513a6632188889d2f15c43f74e9182f6055c0d24e8b95aa204a73fc36705e60cfc1058a6b1d1629c474b8e7f1d3a29a437b8a6e9cff3a64531836705e60cfc1058a6b136e25dc5f582071d1629c47488a75101639fa74bce9914c60bcc1b38beb1d1629c44db8977067e081c7488a75041629ac74d8e9d1d2e29ba74ec71b10513a5e179836717d60cfc0fc820b14d63a2c53889b712ee081c7488e9714e93a6e40583671cfd3a661b38e8b1d2a29c274bce8114d13a5638f8d8c9d23223c7484e8b86ce2fac4088e8b15aa039c4f485c714cd3a4e27f84849d23220c442854f031601fa747c56b14c93a2e1b38e8b05e60cfc1058e8d94d62b7c70b4e8986ce3a22745c7f30fee29a450f8e8983d62322743c4990d793a1606883449d070eb41d2815b16711dee3b5873e8ef31de4030877a9b4302ac6d048ef921a23ba740c67310161e2c3674e7f9122223c5378a7314ce29d44198e3f18061e2c1fe8a6b1cfb082c19f4e7b900a34c273cc7051a7939de55d880d14f939d610883469ce7017c02e877c9ce317c414a815b16e2018a737c4b10ddd39b631f88729a371a4c68d4e6b94162a7c5528a3d059a100c21d4d4985e61fbc1d283ab084a3522734c4251615399e15a82709ccb1f4c40b4e6388a2112419f4e6180be01841f84e5f86e2039c730811f099a397c4154e6182be069c0c0817f188616aa72fc5ad0b5e1fb41a0834310fa313272ec18d0861396e2da8d3a9cb30ca419281650191395e20d80e30681395633d87e69ca7290c1db8a589ca300ac3604e4f8cf61b3a726c1df0d7d392e3ff8580984f00e46134e49900620045344e478a462172722c42f0c9a2212721c99700fd39060c485b09b3315ac3f34d698be617d424085069acf19cc33a8ab29a7f075434f4d0b9086332a45fc90d117d332e17087e6998f11d42834cb38c4a163a646c5b716cd2f3e08a89d7138e33e408a89d713862f3c4db8b419012366a469c06b01b2231448488d296630b841874439869234fa18cc0d10b2d086e2138346822b26dc21c89c70ffe274c18c89cb0872086c5e78d07198e270c08a85fb138e1bdc33989b7101e01b4028891b00aa2cc44ef888b110a32cc5a08d570d992d0624d83f5002a11e42bb85f90fde0e7c0a04b318ac616d4317858f1ad6355a2c7c80f0b2110e610d8bcf0632162c048808b12be01c45a0421b979e331c4db89c30b6a17ec598888b043626cc5c189ab100632bc21c421b938617ec5e789b70b6a359c66389c3179e045418c8b31111617ec4db8e410ac616d410d85810ffe200c4e389ab0ed61a2438c885f0d7e0c74414421b822a2f3c18c89cb198e270c4e98e411662222c029891b090e086c37a86ff0dee20a44d389c71996077c1bd876b0d122d6a10dc487198e270c08a8bcf0632272c4db89d31662222c65985cf1346066c2da880f0122022c646849d0942163c26f87190e3e271c4d386730ffe12341ab8d0b0d9e040c0fd821b19be33ce3ae869e991b045418c89cb13a6331c4458cb3110a2f3c4db8563138616d440785fb0d9a1f343398585138e109c6464b31822a2f3c18c8cc713863904037807113be1ed4679885910aa0c644e589d30f16341c4e18bcf0c5e203c48d895f10de366441f85e7135e1cf409f8b3099e70c644e589d313be1e2c66389c3179e18bc4078cf313be270c5e7862f0bf6162c6b44e4193a6272c407806f00e2273c3d88785164e277c41d8cfc9c6b20d471a4e3f906633f271ec833109138ee16687c69c5326cc6e189de9aaf02440458d569aa31bdc34e4cb38f061e2c44089de96831c6427284e3092a12f2589c2f3068d0c6618c8115198e2c4c4458e1896270c64683868f198e32cc3f6891b12be2d042f185e51aa226bc2bc89c3179e162c03689df101a18bc41f887307fa08445894d5184da1d0c42d83aa9967341c6638e290e260c6434781150bf61fbc65985030bf2364c6e988551aa2209a659c9c7136e1ffc48d80550936338c4d58091011632cc2724ce39236257c6714e299c521c4c18c868f1a0e014448d895f00aa26dc31088030ed626ac35e86bf03ca12545a08e149c530c6438989c30d1e2f3c2fd8e2913b61dac4db8e398d7a158c2da8d6a9c53014402a8e1f908e18826b7c7fb1b710e8e1d187ee86331c4c18c4cb185e61fba18cc9cf063232c46634d4b876e213a699c62f1a6133863fd88489963) (ReplayFast.packedGroup 6 0x305452e82e103aa27544ca8fbd06920da46c389f899d73e444028fa715aa33ac7d84fbf92c226844f78fb913d93e465668aa5150e3e445a08a749f632b547d48fb114e22a8450a899513aa2ab45498a47150628bc60a8a5d1f7b203460a85fd03aa21cc20584091f773edc1a88fb98aca17f43328669172e22e446d80bf029a17627dbc6690322117c7dac3af16613ec65d08fb1141a3ece40288130e06284a7d8c80506a6287c5128a271f5f1c1c6cd4fad9f5a0d641a789fe9f5b280c1a98a1c9f570d4c40b4c15876230527d4c83f107a28ea7d3cfa71f522a2431b8a789f5318a43178a769f4f2a945438625152d3e9612f87409f472a842ff8a929f43192c32680109f3f15042a584e29f3b3e0423f85ac9f3709b47414f9992a22a844ca89d5158a27e43348665032e064c7cbc5570aaa2cda7cac18702853e4e55285ff152d3e46558870714313e3e0c081a49f1b0ad415c81c49f17083c3794ce5955a339455f4f8980fa151c7c3c745133609ba7c2c839106a290a7c1c54b0a8e12127c0c03b006e16b27bfc54b09793df641b8835151d33be33d880b19dd3dee54e85ff151d3dde7bb8ac30ea22ac27bcc18702813dde5618f7315611a9635289c69933359c64c4f75921a23fc7b9c6750d393d6e7ad8abd0ea22aaa728c0291ca13dc62a787b51edf01e432b4f6d8052009c1944f6b8d2e194e17787ee8c9f194c03d864e9ed301dc03986569ecf20e44198a4a9ecb1a543f74f4b831603c27a1cf4b1e853d8e34886ea96772cec54e4f618e0a1c245564f5f85de1fbc0dc83249ebb0c9c19682ef03e13d6e3a5875915513d660a085f69eaf254c4eb80629eab2a642e389f09e973d2c53c85bf13dd3d4e34a869700313d4607683409e9f20dc41c8a3a9e9b0b5c14782830e7d3d2e2dd85c713d53d264b385bb12ed3d1e46e85ff12cd3d1641c8cb710921d645134f4395422a0c2de89f89e8300dc01c83449e7f017c0a04f3d8052009c1964f3b807600e43794f398e7a266c3c04f3792c606ec19f4993836a264a604c70918113cd61b889e29e6307545bd4f2586520c9c14881f09d7b1c4c4164c1585c2301e1a58d82933f140c242499b8e7a0a243a2499783360d5c2204993850a07ba4c7c1d316ed262e2da8f30930f202c60a49838fe23cba00cc94f003125de49b897692e724cc4b9496f925e25ba4b5c95712d5259e49f896692c7254c4b1495f92b6257a486c94b1219242e493890a9213247c4844901928e240247fc94311fd239e49188e691bf24ac46f48dd927623724bfc411180d01fe48d807e91a3246c4684035804a00d24bdc0291d7924561548f24808b0094022403f810600fa020c083008100fe016803e808300b4020407f922a01fa008c01100fd003e007807e801b003403f4019932600624bbc97b003125ce4bb801892df25cc00c496b933600624b3c9830031258e4cb801892bf267c00c490d931e0062485c96b003124264b180189203262c00c48ff930e0062473c9670031237e4b7801891bb25fc00c48d192be006203ac075003101ce0398018807700ec00c40398072006201ac035003101de03b8018806f00dc00c404f91ce013a002c8e7000922c647388b080d723fc03548b9921222e2453c909114d229648488a49147242c45148cf92162372463c90b11a122be48588ae918b243446f48bd921a233a342c9010d0901ae463806a91732314035404f917a013a45bc8b7009d229e45c804e800b229c00248a5914a0012451c8a300092da634b8b689e671d6468f4f318ff6339a5c5c80f171536860548da09c5b15e47164d7586aa35d26edc5791bb5322e01d8c8a961b1fe458640b58ffa02d2770c7fd1dc13bb63448eec9c7f203471f433585ea0cd264fc83f193d350e4458d4297f7109c5fd4c158cf63052797c805102920be1c2882e9d031bdc7404e69807639a273ac2f51ce93ad61c28eb49caf0da472b4cb78ffa32da5f7c2ed17dd324637d8d9698d31a4c6484b738b7631a20cec03b16e502fe042819c803f007c05f41d98042076206dc02f01b5036601780d8894b00cc25244a78066129a248c0230921123e011848e8ab302242ac4b238d262c8a01fc01d007d156e044855a8083007402040bd803e02f2796c83315c53cae38c8d8c9d7b0a1475e4ec591223b12794c37711913c960478f24970722445c14dab8b9a36aa69ac7151a69321e0158c86897b00ec25e455f8122157a065c0270195032601380c8819b009c06642d7811e0b5a16dc08f05b50b7604782dc835302340d44045806a01120d5c08d0355069604681a4961700ec58540f1806e03c2067c027019d0b6604782d883ef00a40fb41a7811a069a10ac0390429126e015849a83eb00a40fa41f1805207c20f9c02903e507be01481ee9d2302347484ebf804e3afa663c51b198d0fd601583f49e4f07740f382709e4b0a0c16c4f2385e639f2790c6890eda1afa78fc19b069a10f278ec1690c423c6e03083fa9e33010c08f4f178a0217c278ac70310253c4e2ae84dc9e230ff44384f0f89761bca786c5010e793c2e3fb8af49e130ff477e4f078a021a3c3d0873c9e0b300c5314e7f882239fa781c5010aa13c062d88a629dff20cc58e4efd906621c277dc1630c393be602181209def1cb435f4ef58c6e21ba779c3811d393b7e39985f6921f)) (q (ReplayFast.packedGroup 6 0x30845398aa314622a1450b8acf0b6a21cc2018a5f1caa3eac5654e558e322e6a610cc2115aa39545668a191f5628ca72acc2115aa3e9c29c8e551fce3fbc5158d3114593fbe29c8fa718422b5472a8fe71fde34c47f88ac49fe7154c3324ff19f56284a7f7ca111f562afa72ac6f510de39543c18de319d6204c55f4e558dea1c3c72a4feb9a6229ba72ac813156d33ae344876b0e7a217442f8b711fc9308629c8c21150e29d454b8a330ac60b8438c8fe7158639545438a750ac62a942fe85b5157620a46758caf13f933ae1a4838314c20ec42c08fe9166130867d38c210e323f9c6758a7e98431c647f38fa70a7230842d98e111fd616d454e8de315353fae5358de314d930867f38fa70a723fac6108fed90e6100c5cd8a529fd726fc5474fe9890e071c6404c219fce3e9c29c8c211bc62e6c68a8a589fcf1a243b5885d10be1af42938fe582d21872610cfa70a72308443984031736295a7f1c5630b213f863868ac7189e2ae27efcbf714a53f76166834b087530862b58591093a30847edc6870e1a1baa7ebcfad102d3f4e3848bf09f8b1a1c35e40d98c9e0e2406c4f918816102459b4efb8fd60d02675cd31150126fe6988a9091b320ac1b5837113cd23560688340825304a4597446f81120214336414d8cea1f9a07ccb19176e217a06cc0f907fa33ac2378a3d146e280451f8a1b147229242da80d91f56291a06cca3b147a28e43128a370b6a15942fe8b270f060aec46c80d91082290c3cf87a5148a2904382858f0942128c4d6896d125226bc2ca86690d9e05bc0fe81fb15fe227c21780930022003c46f40d9947628f451c8625146e16d42b285fd0b2a19a40b78a371476159451e85fd0b0a176405c80b3029a235446380d891b319cc33a8a410f3e290a237c46f1f8223bc46c8ad51f8a3f5c77d862515063eac50348ef953229ec3128a8a91b33f1447788d91fa629da46cc8d90c4a3e4450448d99416305420e8a5288df11bc422884314ca2a245048a23152a29dc54785b511b22c9c15d87a5085e1a9e4df8011001a003c46e446f88de2b543538aad141a3eac51346a795aa1a9c5028a1f1fb33eac53846a78d4e2a0c5038fab14411a9e77d86a713fe3ebc51746a78d4e3f5e50488d99f562a4a353c5630bfa1a9c50a866916e62efc2ca88d90bb11a9e7d586a69df7282c5508fab144911be2378efb14d22a642da8a7a9df716cc4778a0514ce298c50f85bd13d220ac1c18c15149923be2d988ef14f2170c415837113d523be2d985b50b723ec44f7446f9df629a454c8a2714f611bc54545318922001600288ec88df158c17085910fce17f43328985128211bc29885850b0202cc28688ee9df73bec5028a1f182a10745264efb9df629dc5108fd394f215942fe8585017227ac7e6c5cf1f630dc44154efb9df628245118f91982a10745284efb9df63e442fe85630b2a19a42c280f513c6173c79a882a9f2320443534efb8ac62a8c5128b2705c21f9c33986751f6133ae7d38efb0a7233ac4398f909df73e9c5258fa910e533ae7d3853919d621cc53a4ceb8a723e9c6758873150d33ae29c8ceb10e62a5a675cceb10e62ac2675cceb0b6a282c77d8a2499d733ac4398a3299d7204443986a7154903e667588851f4e03e45258a39146e28f42da880d147615947d485fd135a25b42c885950cca19a4439886f0a6205bc15388b911ae17640a6c16f0132053409540f981f23f4c7ea8fcd146620345104fd594ea20345314fcd9f9a16cc7ea8a871016384473b4fd5901a16d45524fd3952e3f464068a769f9f2ac44068a7a9f9b1f5c7e68a8714f2202c2fe8e770b0a02e47e589ea9f9b20344078aa5157617f467a80b913fa3f2e3898fc986e220a207cc5391f4e03e45198a23143e289451085b50aca17f42ca866910e603440c884031f92287229cc83f108a2a5a07ccfa701f229a45028a6714c629cc60a8a4d0a7216cc2de8ccb13d124ee42e886107d62c6229cca650ad624cc4db893a81f33e9c29c8a0d15322ac453d80f9151523be24888e911de226c33f84a68f77102446940f98b6a15ac2fe89c5130a1654334887301a206440b78409080629547dc836b08c60d4407c8829068a0afc37a81f9045114e67d385390f7628645058a070b6a17f42b285950cd221cc06881910806280c7e4c36b08c620a41a2834105561c4c7ddc2f504291eee3dd85b31df629e460a85c3149e332c4f54efb8b6616e42da89ef182a294c665c38310551eee2b28fa710221eec3538aa3127e270c60a8a53127716442ca849d01a20dac1a087eb0fda0bd417b8f4112762edc4308efb08bd24ee5b884850a52149c42e46a78aca17f42c885950cca1a9c49d48d982de049409480bf11b2036249dc531199619e433b8673006633d4059893a99971594665493b894e001447947bb83aa2a1c4dc897914f230542fe8a4f10e6102c204836b1f7514e67d38a971512282454a8a770a720d241a88bcd13d914e660a8a510ac607542da89bf127626f44be85910b2a21cc43780d10816102429c836b115220a41a288fd0dea07e411182bf08c611740c88bb70cda142c3dd855a9f8f1824246858099d722146754fc5944a3f0e511862514413f065338a651f7b18945314fb195361e7c54e4ceb95aa3e9c7c88fa919d629c45508a15155a2a4c5418a2f148e) (q (ReplayFast.packedGroup 6 0x24005891f199633f44bb502d93ce40162e788d89f6b400c1c4903b200a40b481c86230c5e41147da81151376274c2b88e230be6364c3f74fb585c20e247da9033126e332c6c3891ea06731f46c38b19169a185c3c190550f0e29fc30b8b4d163240cc4fa504585c2411281cd039209b37044395039a0723ed67da8860a073413443983fd0bf6216c81c85b506d6117c0c88668a07321cc1fe8433207140b6816903aa0a31a3c39f502d871241448019005205a4132829c5c91c2140b659883af076240b4430504d9f6a217a802c1c703aa4014827885f10ba0fa408a8b4d0056250c362870d129e1e2c4a3500583aa0e2482986230c5e41448269004a0a30144029811507e22182826d051209a1dac3bb8b4d1ce215c4540878714fd41368288a7b0ae239c430c904ca00b07540e3838910be2174730861907e2415c52a90050d7e296c34390598f16295a82bc86d0c5e188c42f885d0c3204541d7878305c20e2418880b91b02415602c89f720662a02829c2e110e6100c52a900510520dc44f390530ed629646988a5aa0a7217c1d78ca2a00b40143c58a5aa09f414482789c70ed6274c3c389cea0a3250c3b5894b0f0e253a827cc7d18fe413658c904b95561e1c554504794b21e1c52d503b90de18bc823887107fa100c81d8dc105c2411481cc2e116620c4c1d780b910c20dac22e828f169a24dc81c891ea07721c420182e1149e361c81d504790de18bc311900305c2075443883fd208e37041b5882b208a412443083af194640fe81f8c7f126e173448f504998fa216c22f845d051e0b5c5a68079126e17340d2504790e2100c170892f1366295452785711ce22d343bb885f075e328c81d4c7d8c3231f2822c85f10ba0ebc1f4811506222d3405c9043926e332c48f50418ae239c281fc9f1199629ea81ec3b903a22cc281dc9e72073173446c50378e0a1bec4fb8fcb156940d62e484e485871efc3de82c31f2d40b63a38619125e2d3458c877714b2296c52a867503aa4086382869ea007269c49190030c4618bc50385711ce22d3430c8617071240843c1886d205a280c1d890331e3e2782819c5710b9a16ac2d480e501c205042fc854508f6141c7c08b1920631a5c131873ea043269c49190030c4618bc50385711ce22d3430b8def14062edc42f828f10e20ff4810500390de400c816c923134e284c3c3902ca05f158c2ca502d81f22842815c2e10776407605d8310a037406c41f8a74a037406c80e502983021182813c011001a00e2812c6890ede1b0a80ed01d14e1408e3ad901f8aae1ef280ed00f1409406e06c8a7314ea26dc4998a052036188c3178a630ae239c430b8b4d204640745348777203d408e1a48351105617344f4502186d6117280fc933136e217c1d78bb7149a100c21d82cd14dd39c6430885d1ce217ca80ec1d5126626dc59883af10be21843a3861914de2c643828deb14d9406e49989b7203629a463f8bf71499406e49989b703aa30545268a6f0e0a34b453680f99276185c30c80f88f332c6442f43918a8e331a06cc53901b20e445198a1f13fe28943cc8a2f1fdb366c7d9c70914591e665128a230c5221cc2018a1d06d618e62e4882a87231e641c886391541371e50588150e022a6c25980e70b5d18e65058353102a17563848a9e87231e645338a8914162a8c55280d90a723fb47d9901b15323efc4f780b91b8e15942c282e106220eec31d86390c0617544e0893d13020b84189831103a20ebc4508b8d15fe2a7420482570721406e50581d51fda0b841898c150172294c66589ee9fdb0d241a8882b0b9a27ba7d9cfb315323fb443790198e1a405e54d90118f162a7a7d9ca0b182a294c2c5836b191220aa3ccc0d90f32286453a8a971f66404c5664fb394ea17f42b28fbf195a27f23ccc0d90a723ecc8088798a02b183430488a0a0233ecc1a98dd52021404e1a98dd4a0233ecc807c35319d7205464dc70914dd26fe17b87ee8f3314e43cc8a73152a2b2c314887308063fac52f8ccb13f51e6629c89bf0c5218d43198a65127225f44de8a9319362a2c3cc8aff117e3efc4f68ceb195a02e41a8860d0c1222cc1dc81d1061933ae31485670ad225f449c889f03923eda3ccc40910e21e0c3cc8ceb151d40362d5900b81a203fa7dbc2e11f6d326e31482e1193627b47dfc5cd1f613ede1a88d86937f0b8429c887310de100c3c18fb714ca2a4c528836b137e20ac54785cd19d627b464d8a8a9f6f14e443984030812102c1fe8fb714e2254c4ca89d514ba3fac4fc80e706d20d041a287ed05ea0bdc01c8fbf0b663ee27dfc5ad0b5612e425a865500f208527dbc53910e6100c204840b1f6e3fac46c85b30b9a3efa7f5c5fd0aca32b27dbc86f0f0621cc20189b7126629341b5882b0b6617344f483511fd629b449d85fb1f6e33ac5344fb790e60ff40ea8fb6a0131c3464050078ace15a444d4ccb8b9a332a802ca550e1a295a7d9ca17140a28243149005142a21bc3c18fb3141a33ac5088d3114253ece2e08fb2a00b282450285fd0aca2f14501900510560e0c4f08cad8b8632b2802c5b30b9a161405c89e0a0072fdc50150019392262459b4fff8336040a7fec99706e227f27fdc35310293fe607385aa9fef07f40fd8b009feb1b0435e829303dd3fc61b48fef81ce0d02610c2cd132d036629c8fa701b2) (ReplayFast.packedGroup 6 0x25d4204840b077a32dc770884b0c1e0e3c4508aff0d0a21ba1c7c76114dd02563ca8ab6803f03641c48f6702ea00041a98a708003100c00080950b66007c5c889b0803f000404a84031e62007c2de8726812b26d404a425b8c5e11ba04ac40307fa174c00f8095005e00b4018897102060dac0c8846310520afc37a8228812b0ef417080b5207a2cc45d78409081632dc3078095071e2ebc05a860f116622fc31988c5039215bc12d4727949a29a4531809786d63caa00fc5d3077a2cc40e482e1062240f45d78409081632dc770884b0c1e025445988a7118a233400f80970fce0e3c393825a8d0b1e44537458993d241cc531412d81ce0472000c40908160b841de8cb71dc2183c4da8baf166240f41888f31039222ec45388cd025a196453885c7003e000c04b87e70002260c38086850adf22d4437412d97fa29c204cc56f0132165204ac2e1207a0c44453809511ae04b20bac0d902ea3ed455242c982e219a20bac0d907123d9c1648fb50b1221cc17083bd02ea0e322c4c589054321c417083bd05420e2a2c4cb5f1416260449e89c120ee0d2c52983bd10e2162445f8cb71096184c30a88b30eca2a6480c8b9aa0ef162445f8cb70c26185481e88b296bf282c55083531542282c4c18b5f102d41d605d8314a0e715c42e68ff8a0db07248314fb78ad202cc2c242c9871203647b3840b0812100c7db8fb5141641b41a882c8a0e307e474042c993de294c1de83891ece0b2454c884b0eb22a7a836ca5305c20ef48368ca313dd41b650582c91e622a62164c9c1127a26047df8b9b14f21bd480c870d153e2a6c65b86130c2a412445f88b30ec20b243df50498c7a314a7dbcfb71f6a282a820c6230c5e40cc5034fb79f6a2a841a98bfd13062d7e5af85c50e0215c44f7905715353ed63058cb69f5f0da47da4b978c662e5a6e3c8bf1b8e2bfa152c5c117f9036606c82a51466287c518883f144a27fc7d78a2f1f6e41b48249041143941b641f906d10e541be34786f2a0db20fc3178a21209228747df89e3033610fc1668a2ca0d728b43c58a28a0d328ac3c38a2ca09326ac49380f9145a28ac3c38870a0830d5c4f18fbf1806288280dc86110be1ddc5a64fd78d0e1afa7dbc83f1356249c1fe8403143a0dac07c882b145a28ac3c3886f124e26ac63d8a250c4618bc510904920813ebe5188a2513fe17047d789ab124e289c63f8fd69b8f22cc244889e854b03641528aa314ce282c1708fb714a60ec41a58dc7182a0c4454c80b920ba27ba6e3ca0b1f6e294c1a58b5f154a20fc5058fb714a6100c439862307620b841a58aa1062202e44f788170b66371a7dbc9c3127e31fc54c81d518f603e454f8747153a1c146f548d9953e1e1c54e42a5a0360a9450b8acf11b227ec7db8a5f20cf100c82f4fb7a06e3edc5655065a02a32b4831c5670ad2227a7dbcfb703aa395455750618d121afa81bc5c3177d3f860dd826e8f77102c3dd48d9942e23641a98acb06922f3246cc83f1baa2b2c46c8a5f08063efc6018a8491b3285c6ea8acb107e23640ea8aaf19962a143178fe1173523665988a171baa23645654d3781a2165246cc3af107e332c542862f10e60e0c21980f307fa117422f82bf11b22e6c08686f5068a07e411142a5a0360364152883f10862b0c50c8d37159a256c4ef80f914c2416c5c6876b0d121c6442e86bf05222d3269bc83f20262862152c2a51432404c566903706960d4469b8a60a0bf0ec478f505d8b9e371282dcc151561413e2b18a86a06f2864170903713fa02e48278a6107620c42827c9df12b631fc6ad8ab0a06f28648098fcd159934de50c89df12b631fc63e8c7b15621d1c58c81d5206e37ac561430985ea0bdc4af42a586120a9469b8a15209e3eb282bc0e720894156317902ea09f269c4918c7f141a1704509870315a534de152834906120d4c1a5835114ba34dc4fc903910e541362b89003042216c43209026a08b172c81fc4b30b5940e6311862f2071400e10884bb204d34de1fe8d37200621ba81dd02f1505400e4eb895318fa31ec5628b190f0e2afa7dac9530b662b542b880e7200534de4eb89530c4618bc54185711ce240fc63d42a586123ed469b8dd505493d5e041808704550a9615283fd081610247ab5003868216b417a82f709563d027abd003207621bc7ab879115893d5e80189d5132a3d5a81dc9d5132a18cc7abc8bf13aa275c4a9895105c240ac81e8b31062622cc1d780b90a1627e41b4845f08ba068c7ab828f18f50a9680188731806188c541857105c20c4c05c902d13f10a7e14f82a50445400e0ea8dd512a6275c63f8aac9f6b0c248018fb48913159c2448580a0070c24801862f0c46100c1d88f1f2076410e2d98ad50b8215c47fc89f8a077100c1d88f1f2076205c4fc503b902e40e654190338ae240b607390058b9616aa801c87308063ed66ea8a5c972f2e5c3324d379baa2852184d0031f6a0d2c1a8902d206634dc3178dab208640ec184903918f534de826900320660d441a583091a6e40e48274d3790be21741f4900516990c261a8834b03aa0c24827903b10ba16d469b503386a20d2c819886f0c5e36ac81d81d5207140fe42d8b4d051e11726d5c9a31b5626ea81dd03f11b140e63a38c7d206e1a7c8028b191ace1c4c5cd5005a00a247a819c85f10ba0fa408a8b4d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e44839863d14f139ae1de82e1211d331615083b90002255c55183bd14ce260449e89c1107e32dc42586130c2a4232620c5cf17d9255e50583891122294c1d8834b1cd50a864ab82a12075162637a8ff48543255c1dc8cc51f6a0a84620862f0c4605d42c450918e321afa150c83f077a0b84439908f06a2424441f8ee1126225d4150508f86a2328a662d08f0c4618bc6629093196d16262c48a64a127182c2c488b4998b42446628fb512e942464da860b0b863eba662ccb70c66183c30589311989423e41f8ee1077a32dc425860f0c1624c44da897514de42363b08bf51f2115b62b68590998b331406c507781123e5a5e2c70d1059255e1dc800112ae285c4488a0308062f1431186290c5e2824503905f20e627825e2c8912106280a4abc3b900022f14539895714be100c82f89fb210618a483b8a94a107100c6204957a1062a543148956a107255c841907713f5422e3898c28a10702e41a8862f150a0b841b58f2b1ab62aba4abcac7107e21cc4378d3107fa0dac3c1878b15822ae434789db12ae1c4c37586ed095a12c4108821312d640f681382f701d20d025e2c891207a2f1483f8a4d14a218a441f886f1fd61e2c4f38a5720c70dc475e503da07a418a75ec5cf1d7936a607385cd1b51418e84190630c4618bc83f89e720e6293a831c83f05c2418c4395083907e296c4fb840310e6300c3119073150140f6841903ca1130bdc17a896ea10f1cf4842c8550be1420e41f82e120c621cc60188710c461e2c82f8a4f14ae42062b88b098b922c22831c83f0806293449689b112e2420431186330c5e036452785710b9216ac2d480ed095625bc0d682f520c61fbc33887e6a10321bc69887830f16296452b868f0e261bb43758211095a26fc4b7503da0ce296a662c351198a40f4450507f88063f761d88fdc978b20fc5488bc514b541f627286bd09c2149483dc53f0abd41e67bc85f6a0ef188c31790731509410645c85f0a0773ed450250398d86264c3a1503793261afa809c60d017633d27ecc6710d9d26fe2bc89be99d70d4c7d585c119d53ee655f867515593e6617a8dc78d2e1fba46dc187015922e60c385f6817f02fc45c88da988719b42878668975f084c37948c586a6238a44ec20d067d1eee53f892114f90ee61dc8a0b15420d4c83b8a9e8f731c3c614465981ce310c7fc43b9907e0ee432c88730816102420187b9134a25945048a15140a170444e8fb88f731ee481d8feb206e2a4a3dcd079107e21cc201840908160ff44379013152626544ea89f914ba0da4562878b156e3ee44628ad48cb318a45048a6520262a4a1dccdc70cb20ee450a8a050b8218345098bbf107e21bc4d288730812102c4b287911172236c2e08403017e2d9c3dc866c87730ee43dd903a96bf1dac43147bb86a220fc4398409081621bc81b8951132a2754562879120710ee683c883f10de21cc201840908160ff4170901312a226544ea89f916be2b143c8878b15fe2adc80a8f99077207445418563062a02cc3dd46598cb22ebc50a9041177e27825d7c659175e3f641a886590cba02e483d8083020941ee1a886330c6a20fc81b8951132a41ec4388ac50f2640e681c8afea0f740dc4ca895106a218cc06c9039a07a40525d7c659175d403e1d8838c9f33275c4a983fd080640e41b48a5c9b8f403c6e3907b20760d4441f8873081240dc81e85c301e63e626e3cdc720f7285481b8a04a0db1dac3614dc79b8e40ee4878a70998b0b841dd8cc49b8f0d443198635107e0b842e180b91f5e40ec438903712a2265456287931f6e40f481583130392371a81dc0b906a218cc170903712a2265406c8cad20da0c4a807c83f201e26944d3892312ca285450289e10b8240ec439886f07fa100c501836914261e443c58a0f2072281c2b18fb70f771eec2ca503ba0822782807d00f207641e6538835314de41de3848f2ea07720fc439840307fa2d7c237883f10de21cc20183fd1f56254c4eb899513f229741b48ac50f221e2c55b8fb70f7640ec81cc57101ce0d041a28e7505ee084c7a0904d09722ef2807d039201e29c281cc62320862eba7d7c089010a19ba782c5711ff12ebe7d5903913f12d7e2e08a5d1f5e27e206cc40b08122bfa000c00101b20e247b38a3316be287a3b2c765131d2d7e5128f05145e2d7c5d788729e0b289478289fe9f6715c482b4f058b823ecc4094e21876e388276ac9ab001a0044007890a975f289431986350c16212442683c1077e26a44b48925175e228457f88710f2628b25afc403143a0dac204840b07fa182c4d48969124a213442483af077e0f0422f819116be170c5d788a115fe18cc3344baf8ebe28b25afc403143a182c4f18ccb144218bc2da8668919b16ec54348b58c163b52000c00101b222d45448a670c0a32da462c0e71886415a45ac00101b23ed453281758bfe32da000c175000229d200fc6730df61a8a000c17514ce05d406c8001003e2812393c011001a1a1600788e6803f0e247b3801e871f003c4b1410381a2040a00fc01f071e0d2c1a88a4d13d2332c782438f92ea26d44988ee110e60a863198635196e183c81e88a105422bfa00fca7106a6205c4c185c715aa1c044f4857120ae29aa000c175140a05d41c480d91ece007c0008351080629344f48ccb071e298a2b7c75916ed0e3e31789b51262) (ReplayFast.packedGroup 6 0x240058d8312d62f2448d8933112224bc05c834d10060b7c6ad512380b20094014911f8496093c15582d89ab7002c00480070b92448c38c871f1ab6250a5e4c91b223e2f22894c7470f790c5e0ea8316a23f001c004800b1236172438c871f1056250c47381d5223d449e1668222a23f0d24499880305be0c4c05c8371123d360e4998803001600240038d830dea1c6438f87131286239c480801903aa15ba88dc8331b7143fe3c587be825b009c012812c9b07246c6c183491b19360e3f58e511286246c499880305be002c00480070b9220b487f80b91b06247a87fc93310060b7c0058009000e356c499880305be0e0449783c70621360e1c18385125e239c1e38d829ab7356c4734f3d90060c42583c67b160d387e0ea870521b9246e49b87eb00ae00ac0138025001600240038029127e43fc2fd8e1f12d6446c48d882b1122215442c89330d863cf44a1890b0ffe353c48f8ff3824204740be81a69237446c49b893f000e00240058e1f12d643fc2fd89331236251c2fd87eb001600240038ebd0e2624247288829128621643ff8f3d1a9e242a48dc93f0016002400389330b66246c2e789091fe61c644a187ff223d446e49b80070012002c70f896b21fe446c41191259042448e015802500b64486270907b09c9446e49f89330ac617ec3f5800b0012001c1b889092236209472889430ffe0bac656890aa23f32bc88ec2eb124d3fce49f85b50ac600ac012858f093a3fcc26f511b927e24cc2da8563123600ac012800b0012001c41387131202163c24e8ff309b92b4638986ec92371fb40058009000e188c317862512b623744458b27110a0aec48d842b073e446403f491b964e222c44282bb0fda246c02c805700b610bc03f8ad1223315242fc4e1fa1fe015c02d8e1ea22f223c4b75115882e223c44251138f0638fa87fc93f00160024003893321fe25ac30582eb05e6242c65b892aa223182c426510f8eb20062886c7fb2217182c5ed5109878e214a883c48d09162cba882c7470eb21b0c4a150ff927e24dc87f895b05e624ac41f91051a2a24ba882c9330012001c00582eb1216200c179892b126e43fc4ad880d11222e6c38f82a0a2071e847c35101804e00940d080e3022d43fe02c80571116218417582f307e2377c1b5841d17362e44441854f21fe4404071810d00fe0abc2315101804e00941a281170572068403f50ff86d6016402b80071e963e3c1a284630e3e0ae416b50fd8302069a87dc37d179943e63f8835d17d12c1e3c28b069bd7075c6f550f78ede1db403150f5901e165a879c47d21e314fc25e50ef8942128c58050ed87da0fbc0314b7990be21741f683ef16f12ec642f885d0d7e05a45d843c18ac616e41e050eb88e612f2874c3a7050e0eb2873cdb507560acc77150e583d61afa871c7f9078e0d2c0ea90dca1c31fbc04f82f90075437e3828f72a14b200485250dd8d3e1f8c18750db86ca2e0419f809b084a03c286cc0a5108a28f286bc1eb0ede1db4192832902ca018a86ac83921a7029451e50d19386003c0068966a19f19e417187e6965b073c5964e0d90163a0443881f91c19432e33986f710161e2c86586cca19b0d9419f50cb90661e2c405886f0a6e00cc43890cb02f21bdc33987590ff2427c3de88bf115223dc479869d0a6e11a428684a50c5e1562865c2a31d01432640183bd0621431e1ba88c8a18b192c861c7a9111143060bc8afe9dc3082c1b7824a816b3b843ef80b4a17f1c7485ec04309c12cf633d8b3ca1771adc35c852c9f0f1fac7c350b9801e004401b50b781a240ba85ac5650bb142ce3818a0c977f17145df50b18eb21f1a857c78b213d42b614682d6a1570b1421d50a9869a328a853c29507e142960ea8d2ca14721bc698878b156542866988a109b7b00b40188dbd1309427e04480870f89427641f840920792f5e3ba8bd6a1373d5c0ea89c4a1331a243b5802900561b0a83ac033005e165a1ddc2e1077641d26bfc48d0eb635fa84bc67516691ee634387b88c07180c2c0508d907e2fdc52d4fed86a60d2c52e4957876236021e0c0b90b0d00068468957146620fc4d48969124a289451680010c6a18cc7f683c1207b1e4c4384fed8c6618d441f89a912d2249420483c1917e0efc1e088b30c1e1d7c42443c18c220f04426489d85ea2272000c957146642347f68001108e225481e8a2c877f0efc84ac761109540f641f903d10e503d681780f519e940f641f83fd06d621bc4d589270f061e1c3c58a2b14521a3c38986ed0dd6084410984ad096240f401c5093944a366c50f508d92ae28cc512800114623fb44488a1d0806416c31186290c5e288c51689ff1442224450e82cd206e41cc4f1505ba106287281dc70d0d7d40de1ab819b087d3fb64ab8a2f144a287c7f689fea03319fc0fd86ce9ffb1a3c3b5870f1cd740dc39f4cc59f5a20524abc2a112ae2a947da8a7492af0a840008acf12ae2a9450c889114c2331482d4ceb915e22da662c89114c20ec450c8ac9059a265c7fe8c4113f9255e1508a19154a33ac56643b98aae14543de42a1854200041dc8957154620fc54f8cc510e21e1c54e878b15361a3c3c183bd107e212c3a3875915321cfc80c9036998b00041dc82a112ae2a7c5518a0b14ce331473589ef0c460ef44e0893d130220fc65b884b0c0a184c30a87611512)) (q (ReplayFast.packedGroup 6 0x2c49985fd11ba15c42fd892f025a24240cd8f6d121602e401486230be617c407f906701a2237c1a085b1027a108c728500d8052002c00480070cd2188c31488dd0ae217248064ee1a2ba1f946564e0d884e220a659c405080e2cda5f3c83d17cd251e014805b128619e440d8ced0e0e251c73e892280af19e402b810d034e05fc1a0402980160024003802912e508de2b58cb280530d2402d89430cf2002c00480072306254c7b6890b046e256c014890906a20d34491896f1dc2240400c8e810f1607e4706833f107e104446f4029846e256c8c189530692002c004800722020ff40148411125624fc41f8c0312ee04b62e6812c80530024003800b06923db44858057004e0094497834b124646740145101869219e41a080d101ce24dc82a893e846f0024003800b0692460c4a98f6d121608dc497834b12461c7c8cc402980b200940149187048908de1a4918312a619e420e888f0682034411b910101ce24dc8cb902f101e251c89c8882846f0d2433c841d067e0d044478009000e002c7b6890b00ae24241a88923233208dc231817d03494686447882880ff153c03f519f8c1634ea8cec33d022e05fc0d3519b912220a28ccc349229a20a28cbc6231109415640690549edb19e47b651958c1638ca770c02500521c5477051838692016c4a18059004a00a46768947232e460c491820b048a092c15686f505b246545b35183a32e016c4a1800b0012001c383835916ce25bc4029182a32f016c4a18ced128e0d2433c800b0012001c73e834111ce1c1c1ae8b67123e20240738976a32b19e44038805128e256c20e8e7ca327158c2cb51918be2463e2a7873c82e71e94323888882e305c40b98872a31b0cf42d85187855a0b6289ac3bd1095448e1a78814a1330da40738beaa01316dc5f44c83868e0da4078494b80f203c202dc94f0016001c0048c8312a64024480805b2132252c01580290f0a461c3628747231a20a4448892f224644d28c6c0290056461c362874700b642644a5800b000e00246418953201224043c2836f06d6239c882892ea30f320c38c8952a303202c000517f856e0852804c02b0052402289ac8e7220b0b3437f87be9e9304340d2405b8012001c0058c8312a6461c485867900b200ac02d802912d61ff47a4895b0032460488286f50e361c34473890110161e2c0008d3d11be25bc1b58411067e07e410a807d05720ac47ec86c30efe2e643a283ad0bde14127a4c94f226a002c00380091906254c8c0870d12021bd48bf88e712d6441433c802b00523d24361868912961e1469e896f06d6223c19f918b9106462615c8214a30f19e4013802906ca0ca27a4d1810e1a45fc33c805900b6001c354877f0fde3d2419f834706e2208444285a31e953d26005800900b6085403e82b9056222247a48744a3030164015805b00521b1436086890efd45fe1b78e9d0e3645364479122a26b001c004800b12d6441433c805900ae009c014841d084e24bc1fb892b065620e4571890a9e9317a42824c839906251c014802b0e1e3202641c00b0012001c64188e71e9245344039134a2a720e4425513f8fea25ca7a4c67906920d4c89f4c83801600240039153120245fc403890b0fee46044b78f490032320c4095185883a220a8c1c41d12b5451e3c287be9e930d9c0058009000e16cc7a4812d228d3d260058009000e3d228c0c009000e002c8bf890b0fee454c480834f15ea00628bfc679004e00a41b0832885370a8c14d843aa2a700ac0149152a0db1a248365105801600240039104a2fb0f7419551058e961d64882890d0d12250a6e6c7fb0c0a37328bdc5650c0a16128bcc3c303a20c3a8bbc429074945d641c8db0a2e709ac1d6517190821f9a8b7c5a709b945b629b86cca2d7182c6d851398f5244e28b4c2b10e7d459e1358429075945961e3843aa03b200c1e2901ca2c71e1c71351618e2a20b28afc8371b6145761e387fd1945456e15a83ac862f02e418b4d5b9ab621228acc7fd1095453601580290dea1c048a6515791d222ac01f80b9091d45561588270a12b0f2c84a48e1914e23828a9c711190145464018feaa29f184c4245147a28e24ca164c6310591320e37a802b00521c0c37e8c82a29b32044a350a58e0a42928a5c0b9219145263f88814a28f171448451458ac21fba8a1c3d70749450633c802700520f9c195513f9eda249a89ec417110944ce1e883a48cf324fc8998678a23b0abc16b4e518a8a01fa205c83f08163b7233cc00b0012001c33c896305d6242c3fb8e511036447440941558fea33d20a8c43f02a210ea0a9c15502a633d289dc39704dd18f631e8bf4a2731eac03f511d8012001c00582eb121619e44b1835312460d5448f911d12de0d2440288071012256c4a38977083a082c0738344a26f081c20c83449ca3002c0048007003219e44b187eb0dea1c0c728513592661fd440a5105805600a4882511d80160024003867912c60d3c88e513380160024003867912c617044b9513184d61cfa897c34f054a25ca896c83f1bdd39467288942a2571fdc5d45125831a061c1d44ff380ae009c0128ff29b07258c2e0893e9ab7182c49f46798cf244725e4c01912370b3481b46799236002c00480071b0625ac5e488911ab6247c2e6912500ae009c0128121023a03940d346778cee19e444d4d5b800e) (q (ReplayFast.packedGroup 6 0xb846d951e180a61a4c343868f00de09c45e783af00aa47844ed877d10c547863f583af078e0ef44d989af08220e928efc08f0116082c1b6824ca3bb138c27284730935476e5b389b6a3b312f423f847b0e79475e3b684970e7a153424251d58822474c0ac8b14a3a70d7c19351d18e221e028e7c3eb16313a8e1ee8ea2a39b0d0c8bf8340a397202c71351c9802a03228e3c26d0e8546fe194832502ca46fa8e2c2ed064a470e1ec83db00c54706177868d06520c9435f86c102ca14a48dfc29500c546f637a89cb0d121afc36090d7156a0bbc17884951dc140f621487a711110a7614e903ca3771c545d551b986f60df402251b7808a137a8dac68d0d8546ce2bc8645027617ca8d8c52b02d2018a8d7cb1907de21828d6c2090dd91d963fc8764a35719348d4c4211109469e44691a58f56107c44151a3911e2f5232ec65d0879008e01180210d41467637686eb095a084401d51998b6a460a8cbc0a71e95462e4d1800f0022003448451838332183433451698fda0cfc1a1818901e143ce27290f309c1453605080caa2831e1451550f78652028463f4b7985962cda2b6c4690ad9001e0038b78a1db001c87650b9800e42e25ebc00717ad438600390f68f33001c3cc50d7800e435a5d8c0071761413600390e09ce3001c738501b800e406a07cc00701f131ee0038c7aa007001c8015027800e409a7cec007209924ee003893a9f37001c7cd4075800e01d27b4c0071ed101ce0038072806f001c01b4f41800e3d0203bc00700ed00e600380389f03001c7c0403b800e00ea79dc0071e753a0e0038f9c9cb3001c7414c7f800e39625dbc00718fd2e860038bb6969b001c5a64b5b800e2d6a031c00700c52ce60038b389633001c58c4b53800e2d4a012c0b9033600945d0810520ca22b4020513b82d205741d44ef5907a3bd289cc51b0a0944c6143913aa2030a3416c4ee1800e1fac01c803b0dea1bf477050c182b60502805c87f0b613fce142826e9dc31bbc4804d83800e00e401b835f05d60d0a6adc3e702c62182597c1630349254e0ae8142928714cc86049198ed6006448c800705d61dac47f893f12c61fcc4688b1907de006401c803b165e21844a1896f12a62bd44808d4f8d1e1e7c3794b2f800e0bac3b588ff003224fc4b1870311a22c641f7816712e6259c19385c1165b0d2440d495386920d6c19380c71211250e4468918927f001c01c80371701247e193832b06f607c248cc00712be00e401b89191702258a48cc8ff0e0620144b38d9b12e50c4e31f840710ed0a7e246848b165909f63398153025a074c13e427f8b2e14dc2ca412d96ee263c096427d9fee2bfc111827d1141074e0fe829f0d9d054e0e9812d83962cba02dc5630b0e0754012848b06260c343f182e502a61a7c451827f116d00a61b384111e4500960e782e30625006e20e800b86ce0d12004c0ef0681001e00d800b0012001c4a98d8312a6006c49f800b0012001c2e185b5123e25dc1b8812c8037016c4a1800b0012001c01480250036247c1b8836d1231249e34787a32261006e012802900b6250c0058009000e006c493836506c224625e9c79f110514d61668e791c76265c29a85588037001c0058009003625ca4a7c18301e1248e31b8d308037016c4a180250052002c0048007003625bc1b583671233258c47389138e0e206a00dc0b900b6250c0148ba1005202e4491891300b6250c400801b0b0d244e02d894303aa20043f28312803700a405c805b1286248c0ea8801091a122c189805b1286200448c801b0fca244c2c288b30c1a24fa491c92300160024003802506de258c014805b1286206c381894e97430f0c0eb830c92b703441a34953801600240038972926730942d846799002305202cc0ef068d0096012800b0012001c02c895b083a24cc6a780090cf2107419f888f23421c4c8c549478572220a499c02500b2256c49989530e3e45345e94933804a01644ad841d128d24ae865801880b30164419805b12861fe40058009000e00643ac8d5b126501fe7f9821480b30094014805b1286002c004800712d64504485880100fe256c02c919b1742258a02cc02500fe256c02d89430012001c00591411216200449589530e261c7c44889011056202c2e485cf00023b8446f805917d501fe33c841d1bbe01fc0c5834080ff19e420e8ddf111a0cfc44182b900fd3fce15c91689edb224c22f49378ad624da02cc059000e03c419e807902fa0b5c2314ee18cf2001c19f8343083603c2728c60b1add244e489801b05ca0b8c44d40258052016c4a1800b0012001c01289631a4600626a7c94712c524de31b8594925f066c07f492b8052015e37a881a804b24fc012891f0b9e3fca013c60b1cb50096012895b0012001c0058f6d121624cc49780290cf202e40cd802720160d02015c60b1dc1009e1fe842720be24aa012c933004e009401589371a9e247c7f98057022e034482a4d4f805624dc31789330016002400380191eda242c02d89430ffe24bc01480b90336353c306866d01fe002c00380091eda242c014867901a203541a083fd1ca1403638984de9ca3066c489801b1e3e10fc1e182c520ed00ae497800b000e00240968909033624cc7b6890b0172006402d8943005600948068e510cda154c2e484e509ba1c4c24e8c3f1201394633c80070012) (ReplayFast.packedGroup 6 0x20f441d86a7139e487413683ad1d4617bc5b487b51a6a08440fb81c480570d3401552359be61a9a624c9c3246a312291dc2eb219948e631485c3246f17f43345233812601bc0368071107e48ca91ac09300de01b40388871225a48ce41e89af0d4e48c62b88cb0a45f275c3f986a59386205440985b30b761a9282ac5b520a948b60d981f0a4570d645d4522990020002913c75d116548963c589d297531fcc5d452238f0e39e2910c6a7243f1fbc90ec5790aee234290dc08f0116093c0d9824ca433093c12681b303e9312662489ba995732ac66752178fe2204a90ac74b1a792fa65f489a2a4271ed439f4be986b62fa2908c87302ee1652907c709134d483630a884ca41720cc4395209811a022c0288121023e026c0664b79858a2de2903c761240b0b2c3df4fbb86823eec1a252038ff634ea900c70d105147fe3c18b1ca3fb06ec1d651fb8aee1fba8fcc0b9061947d606a863f0b2947861b38e7c9b7f023c04586f50dfa1c246df4b458af22d12715c5790aee03244688e2383ca0caa6c9c0930be61fbc1768d928a7720e41db884a8a6714cc29d87bc9abf1e1c8964d5d8a0617c267dc71115e1335623b87ee95d330c44d346a59aba0d6c71589ba8127024c8fa89cb00aa388c8f980910116139436d84dc8127388c8fa89cb0d1e1a944db89c7011a022c037806d00e233544d18cfb15d2045c04987d906da0d8c4d38ed523c23612049c5b319aa268c71191f513961a3c3528cfb138e024c4eb87f3102d2ba68fa89cb01be2ba267dd1f51396357c5744cd58b6647d44e580551c4647cc4e3809313ae03cc2e88cd5134e0d7467d51f78652026c63f4193832619a28fac9b70126275c8fa85c1138547d671189c7012633b44eb51f1814617ca8f7c47f097947b60618116a3cb0d5440a4e29868e08e41a04e238126275c71187f5136d388e04989d70d0e272c4038689139e19c4048808b1c461bd435588130b6638a426e4e238126275c34389cb100e1a244e786710122022c71188130b66138c714c49d0d9a1e144e94e238d0e272c04989d70dfa274a6fec13f075536ee2e089b69abf0234045834901be045a695c1eb0e3a093a694c75913a533e667c89d6994f1fac1b383408d5f366c4db42198fe23c52049c7e90122022c036807100aa04540498219138e1a1c344868b0d1a273c28388d10b921c644db84bd1386137c35789d3194e36ec32885f7027e26bc4218cdb13b6182c6874ca7994e08644e3868713961a244e7868b00e2024c2e489d30f0a37f44dd880f022a1fa44db89c300aa141c037806d0be21a9c42085fd1a1e276c593886f13bd343e3a58ce0994f024c4e185c9137601540388219138e1a243458507022a1fa4037806d0c4618948f648fb8c0a2122394c7fb1a2108664e9869b01260244047808b00aa086437a86f70e0a272c4d3868f1b22173c4dd89a3136e47cc3ff84df1a0a1b9c05c824d06f626aa10cc8fb194e272c10c89db2196277c4dd869b0122022c02a91f30e52357c23f84de8e53024c4db89c30c16173c4d185b3022a1fa4037806d00e2207c39486230c4a220435387b10e6a17c2394c6690336479210ccca711f608644d5869b022a1fac3f4806d00a601c402a8d0f10ba1df439787290d2e1a5448c8d2913be2c9c1b28651105217dc051871f239934a610c89ab022a343c43083dd135e2e0c4d988fb1376329c4e5880f1c4644b2687c8fb1376329c4e5880f022a222c4e189df0c5e343a653c0930d1e26dc3ff8d2891f717240494219812619c440082190d1e172447d4c999046207c1274219939e086469548fb8d2a272c34d8093022a357c38f881f134e32443a387590a6b21744ed4093812626da221c7590d390f263fc8c988127274c8f78055194e47cc4e384430122022c27284dd0dea208438f86db093a11fc4d389cb23e2277c447888b1366276c4e18e291c761e142ab89cf0d2e234404989a7138e1ffc3f5867112ba020448b869f0d3a32440e5848b1356228c0968f2511f60f240618535134547ce23c849aa3e3024404584e509ba1b6c24e8c3f1395343e7118d3110de273c41f8d0f135d47be65389c7088601543ac874913b6273c445868f0d2a277c4e5849b1aae30fa687c68f1396202c34b869511a21fac3f4806f00da01c44378877107a0ff4353813f1c4a17da653c443022a01c402a86890d16273c2838d0f0f921fec4ed888b13a6270c4ef8d310fd2329a8f6c5f10d4d343e68789d2a3d7182c71e4d0f9a1e270a8f4c13f0bed343e34489cf1a1e276c8f3c60b194138a633886ff0d9a1efc40582cd1c5147966e189b29a1f110c38c882d0d12273c34389cb0ce20244045888b13be202c1b789a70dfe138c24e8d0e8887209c38c89c700e201bc03688271056274c08a91e913b621743a3844313be388c02980550efa1a3c8f38ed513961c7c8f251e98886277c4e989c7219638444e5444393a6209c38c844313b6270c41589c70eb247a44d5837706f60df44d989a713460b348f3878311060ff481b51e9938e110c4ed88270dea368c3ac87f90ce234fa8f3c9c706ee0dec4d98e79134d110e4158365022a2184415885d00a6015441386a90efa1ca4441844313660ff44e38747075e270c1a4806f00da01c476a88011c3e269c1c28f1f1345479664889a6a3c7118c20b83f89b67)))) (q (q (ReplayFast.packedGroup 6 0x33e44db87fb1386182c0498e17228a32b270bcda313ae01c4037806d1daa26dc3fd89c30c16268c2e68e1724112146038806f00da3b544db87fb1386182c4284da3936e270c3fd860b1092270c4db87d3054934a641c8bcc9a2720e44244cf9936e1fec4e1860b109220e417989ae982b18cc6294bcd8ffa44d2357c38510591a961798b988a6b1e2c71f41cb8d5e33e40e589a31a520df44168da31a521abc35289df179a223c4d989d3111633e40e589a306fa20b437a808d0116047c34d805300aa1e0429a8c151a26024c04880711cf21e0c38989cb0ce61e1434e89cf090e13743f785a523b134a635289df0d5e2f3444589db138626dc305888f136614d4689806f00da01c48848ed4979b2f344ed86af19f201c4037806d1a523b5429a8d130396268c4e189b72412182c70bc3831b7744244d94bcd80e201bc03689d31a523b54357811510c20ebc29a8d131b76269c0ea8705179a0d2486e4bcd8d5e072c5e689a29b771abc0e5882f134534a635781cb21f6268a29ac6af022a1d1c6dd8d290a6936ee35786a513be222c69489da99f3072c4d185cf0d5d30563578d130396268c35289df0d36023c04580531b860dc417582f505ee26cc0fa8cf90676091460a89a699f3072c4d1808d0116014406681168d5f275c6248cf9165a072c4d189d70d5e20244dd80e7011a022c2e5811e9ac716ec6ee4d4d85be0bcc6a6831091c306d40f843cf91c20f3a357ccf913ae1abc4e14d5781ce31126a3c26d0e7d2e962b88ba499bf023c046805300a2478c2324cab84060cfa64cc01301992f3e6dd881a9357105c44141cb93a632ac4e58673179e276c3ac86f70ff21a74243856f038e024c048808b0396337c44c89ab0fde351c4d38c990e3e139264cc08f011632626a3c1d51ac526ae65589cb0dee2f3c4ed87590ff215bc339869d0396337c44c89ab00e2351c23e84bc9a8f32ac4e586f7179e276c3ac87f90ade19cc34e81cb19be22644d589bb1366121c0e38091011601bc03680711a8e3b5464889a7209a07e426f880f090e19cc40f8d569a8f203c047808b1a8e269c1bd824f048a207c0fc8d579aae1b4a6a3c9c30336024404582cd06ae351c41084de9a8f1fb419283af088126ae24381c701e6024c048808b0b92137427284ab10421c7c4d381d51356338c3f7857518fd337e0e58cab13962f3c4ed86f70ff2270c35289df111e337a0e5ccab13962f3c4ed86f70ff2270c0e58cdf93ae171c70b41cb9956272c5e789db0eb201bc0368071243632ac4e58673179e276c3ac86f70ff21a742b78d43134e1d940e583650ff2270c41585b30b9226ec4db848d0916182c66f8cf49a870dec61a4bcf8d4a277c34d8bcf1a86275c445885d1a8e1d1c65589cb00de01b4038921b9daa32444d391dd86de30d2826c08f01161c7c1244d478d4a277c4458cab01e6024c175836518461fbc4148d4717021c7c78ad1cd1a6b004c69a4d478b3e351a6d5c88d18ad350e65589cb1386333e2e38cec9957270c65589d7199e1c5c4d389d306ba34b269ac1b318fd34162ba857311a1333e65589d71386333c6d54cab9a6a1a944ef8f150f3e34140578d4313561a6c655821105d60d947924f159a8626ac69a87130d4a277c04986eb095a338c376869b00a601446e18211233a0d940f88f2510520c94050904d11160fda6a1cf1513ae350c69a89a69a871a944ef91dd0f3e3c544eb89d31a8626dc3ff835103aa1c146c387e30d3d3c5678a89c2a3bb26dc05c89c31a0a275c78ac3551b5534164db87ff0d36024404580551b221c4c4dd8d0523b9350e35289df0e8e34a46a189da982b01bc036807105d60bcc76a8c15135d370620e8c8e9b5734b44e94cab9b82275c65589c313a636ac6e0c0930d4a277c4e98dc31a6a1c4c4d989a70dda0b3438287830f3e273c6d9c7490f7d36ae4eb8d2d8b8e348a574c7030fe634b2352c6a513ae270c4db85c1100a1fcc78a89d28d4b26dc4e187ff0d4a276c69491ea8d4b2ba44e586a5136622445ea89a700e201bc0368b831daa1ffc433808f011a0dac23184651b660ebc1eb89af000220346c283511b552ba635289b306d61a944d98ae913b622446e092251016023c046846507ae26bc579c83f10e12ba686589d28d4b2bcc90d86a515d226ec57987830126422a8efc82306812ba64db8af30d4a2ba43c191df243748944e551df8ac620344e1862f01261c4c5c486ea9a0720343178fe295d3270c57485b5136d2ba64e18dab0b8626da352c9d70fe6201457489cb0df21a92574c9d7100a1fcc579878315d21a92624cdbb13852fa6456803e95d3024c37a870715d12bce4e18c490dea2bcc4dd8d0313ae1fcc38386f90b76269c4e591df17d1340e624921b1a6a340c4d3521b9892272c37b89d295e71bd434d805324822bcc4eb924313961bec4d3836f1992486c0fa524395e636444eb4af38dea024c38386f9134e2bcc4e552418dea023c045924113ae1c1c37c89a713960d8464a52418dea48f61b28d8c98933124402880b101a275c91e89caa47f270c037806d00e20bcc17589af20ce3b5291ecd91137548be0f883249893312491752358ce61b3a624cc49080626bc1fe869b05e6024c3f789c300de01b4038923d137648cc2b89234a47b0bcc43389c3012601bc036805300e218bc71f886f13b6) (q (ReplayFast.packedGroup 6 0xac47f04917838244c2428c1b51fe510e6028800f001a004448043018eb214ea161c34b1e61072e3ec87c9180d0456028800f001a00444b7409386963612048cc730115023e051894e811701440068011001e3cea040ca1504162ada038c37106da281c4048a1480df0144613406d801e409a02aca73159e41545424051811e10cc038806f00da015476a81cb138e014438c871d0e1e275c7d689d31e16272a029c1ef0d850146047807100de01b402a8ed500a20d3c1a689d712b6268a028c08f00e201bc03689c3012601444eb895b134602044ef80531376364491f8e972466272c35392251c01020602889d70872276c44582c280a7072c4e3805113ae26dc2b1858b00e201bc03680551daa256c4d180b91386170c401843913b60454040808f0126024404585871b0e3534186848705c20ebc02986c109be26bc5af8013002e06d425e8b290f664672161c43913b601444eb807100de01b402a8ed5136e256c4d180b9022a02045e14051936e270c038806f00da015476a87f70b8201443ec881680a301c4037806d00aa3b543fb8081061e023c038806f00da015476a83b1135e0bcc1d782c30126014402981b50602352474b89ba80a7023c038806f00da015476a83b1135e0bcc049843913b61fbc1d781cb138e014c028921d1a0e35245af8270860301c4037806d00aa3b544e18b73011d0206038806f00da015476a81c713a602043ec8301122e21444eb49179386023c4ad8cc9134630844d342c380e201bc03680551daa072c4e380930d8226dc40189c3011e12545cf85c116e64822040c1cb138e024c0e386c1092a2e7c4db86bf19be273c4e987470102275c42888091a0a26ea040c07100de01b402a8ed5011e407440189c3038e2574040891712b633244d189a70b86066c05c9179059a03fc082903702ee08841618e3b0f123e5a428c07100de01b402a8ed5136e200c6ea89c2887321443a389b70126072c4e386bf038e10e44d189c30c1601c4037806d00aa3b543fe808f12b6275c2e08e6492b7072c4e388d186e2310221cc08f00e201bc03680551daa0f1c1a691f8811f023c4eb89b306d610e22cec3d710c110e60e589c7011e275c38c89b30872466c4ed44398396271c79589bb0e3238e2047c9b70b3a269c4d989c30b82023c4ed89d311a210e44ef8dbf100a2d9a468c9b31386274c2e08dbf1035023e4e185c10396271c38e808f011623441a4824d0416272c6c589d291a32ff44038caf13951676038806f00da015476a83531386274c3848bce811b170440d40558b3a256c4eb8ce3134e01541ac89b280ab072c4e3808d03ca2e0c02a408d811a072c4e388d1092a34ac5c1c6f512b6275c67189a7170626ec4048c4923b534ae0e589c7012634ac35e408d92b6275c2ce8ce3134e0d744d18349011a022c06f91ec9a5701544ad89d719c6269c5c189bb101231240e589c70d7638548ed40558b3a0bac1a481cb138e024c0298055064a1afc1f38cdf0efd338e2ce83490396271c047808b1a552e0e4ad89d70b3a0d744d185cb1af5256e2ce83490396271c38c8f2b1376256c4d98b8319c5256e6248d928b3b072c4e3895b136616745c1871906ee276c7958e391375167662489d700ae1672637c35f083a0cfa2cec9d71892167463789ba99c738e44ed459d8396271c049859d092a338c3f7859d090e26dc3fa8c49138601bc03680710ac215c465e86a68b3b024c048808b0b3938560e589c701261b040f5920f13a5167627284df0b3a12ac70a4e399c7226da624c1cb1892271a4adc1cb138e256c624c5b31892275c1b28bec92b7364c4eb805723c5165e4ad8596a3c7364c4eb89b70fea0bac8f192099376205c682c093100e272c25987ef1a3634128f1cd9313ae31be63789b69b270bac0e589c7138604541b289b71e5631044dd89a3033645146c94e398396271c4e1809310a21fec30587471c71451600981e518fd364e4e1809300de01b40388d930cd217f4910513585f21fba668c19519a14136448885c9ccb0d3c7328db09f571fdc76a4d93938601bc03680710c461894353921d1b2538ae24085049c2f1fdc7d54cdf8396271c3a3876b19bd370e1798427067d166631785989b770bac07383630685368e4018d8699f30bac63f91f70026473266fc85113b52fd6402863317e932ee3fd91ea90a3337c4e1885119f226dc3fd860b00a2072c4e3809300de01b403888491d66214c3e986a7075e32ec6d189d706fa38ac3f74da3854a270a65dc1cb138e024c65d4cdf9386214467c89b70ff6182c0e589c7012601bc036807106923acc42986a7075e32ee19281e5243d21464db87fb1386182c037806d00e23b544288dbb19760d244db87fb1386182c4238e3d13be223c66f4cbb80e201bc0368ed513ae0d3c4d989c3136e1fec3058cb710a626bc1d78cba995f072c4e3808f01161c4464b485190a21f4c4db87fb1a22270a428c9b7138621442e185b51c2e26ea428c851135e368c4eb807100de01b476a8cf9136e1fec4e1860b012641344dd8caf19ea396c4d180af090e44d43f789bb136e211c4e1808d0116014c028921d06e2045c068905513be370c21383fb1d720cfa89ac9bb0396271c4e18093011a022c037806d00e21a9c6ee80d1022e04641c288251fea44266f687eea09b01c4037806d1daa) (ReplayFast.packedGroup 6 0x1441f083df072a018c5a684fb0be91a1602880110d0938d602883430dde38d4376528586b6206a941c549250315c42fc8ba50be249fe0ae912a9623201c588527988520e9415a88889dd306347744d9f8df619cc4008d9ea4eb071c111526d85ee004c5c0836501363c92934c80b10ed408675385790aee25ac419895e9d4f3a9c5678837152d3a9e419883d1529236e5638833159114e602891af11b61dac42d8b190ee605740b3853905da49a41d5832b0e621cb413681c703e2247c1b98379045e08fc052876b0e8e3a9c3768adc9d4f1f6c3e987cb0d3e2ab452a8ca913e114e60288539235e49ac46d926d0ed628fc58c816710b61d1c3ed87cb1d4e0bbc19581c703ba40845004ea78a7246bc9358fa91496236c936876b147e49e403e80790f4e220c44082b70ca23a9c37b8a410966353a753c0510a7246bc46d8b19147a49ac7d48a4b24f21e9c441807900fa2204328877324e214ac2af8a3724ea1dac0b3885b0e8e49fc523891f0fd61d141fa92611d4e17248dc84dca4ff1f4c3e58812a4f3014429c91af11b62c649358fa914961dac51f81670ee6216c3a387db24f2220c440818d24de151c4e98f870d1e247c1958a4715ba49ee0e38de0a4f3014429c91af11b62c649358fa91496059c42d87a50f3e49e49374ea7947e1f6c1968f5d038e3a9c6f08a46a4f310bc442818b05d60d1c1958327045e085246dc0510a7246bc93585fb0fba1f2c42f83ed21da0f7428e8fa9146e28f4525927924ea49ec93e8695110a220c46f854f0f4e003458f88daa4fb1d0c39e82b504dd49ee02892790a72217c1ee91af24d63ea452590ed0a3a1a5c3a1873d056a1e9493788851ed619346f6527980a214e442f83dd235e49ac7d48a4b07da43b428e9273057649de3d2842f24dd49d62d985c10b86291c60c89e4a4df0144007800d0022237a29cc051235e49ac1c48539108a49bc1f690ed10b614745328a8924ea2a4c93b926d24e61e7c6c58a8ca4e71cf49398740a4ef211429c8bd3151a0e246c5926ca4eb01448d7926b0a72211493783ed10b643b428e9275110a220c2a787a70d4e062c5ee527580a20e2493a87430e7a0ad493887a5085e003a93ac05107121a5c34a88dd24e21d0415d87a5085e0032939c69724e30acc137526f80a221148d7926b0f320e2442f926d02ce2e34545874724dd30d661a8f5ca4df1f6c175832b064e071c1b0836514122a4c3848de0a4db29144228a90a4d7014430b861921da1e628d7c051235e2172934c05107ba1e64430926782ce0c9a932c051112203e2931c62f189d236e3f587e90316236a930c54508f6141292fc01709fe09c292ec7150dd92e1e38b8b86a4b703b41a3525983be3e3292bc01501e149563d58888a4a71be42e08bf0a257060c895524f831a493a928c70f0dd9493e0c285f2a49b04dc1d5524b842201da924c5c71449491e217842d1da94916210841f1da9490e31180d10b4240bc5105241831202b291fc7471c7948ce2fd8e3ca44b1ce42fc5221827639d4039521fa19628b290ec207191d03d607a8668a437158c2da8590a41f0814125520984261bb2681c5b51a0547e630589caa3eb0a441d251ed8c0a38f28f1c36b067d476e419886ea3af328451551cb8a3a141a8e3ceb3144545ee2da86250cc945e65298a5b14aa29348aec60b1b71452e51f81d5140145062fc85f102ba050289bc05d0c4144c65228759147d44ae0518140a1f301444428e35110143be028800d2171436e33990daa1bf19cc6a850dd945a450451450db8d9a1bec37b8a12916b22d453386051511433e13383a4a19342542fc85f102ba148c31050958a7a14642af508f87ea17e42f8904382ba40ae2938620a04f081c19f492f81720d344975009834e06a40af8043023940060b283fa9fef0dbc1d681bb04293fce0c58dea9fc310b47cb4fb78c961e944404f978f4e220a7c5c2bb0f613e2633c8a169ea301440078011001a25aa741c4e109c6148424d4e6594d229bc50f8b0d149938e63a3873d1eb538d60c48b0a9c3f17f44ed4e158086093a700c60b0eb237626f5c2b900db01440364de3993a27da6dfc0510c9a3e84007800d1b2700e401b83469b2322d44244d878eb232426bfc8011afd35ee10b8d7a862f0d4418b4d858e92437a150c2fd05412ca64058d0489e31a54278402b900600aa1e4c723079115be37b856e8ea71d4c59447af85ee3d423d6c05102b2018a30fc7ad00fa1eba30dc61b00be187a6bfc34b1c3d35ee43380009a9b1d643df4d0f906a343a0a9c7f9088500860108152853f008414f4d49806643ba695c2e1219103d62dc80f48543219c1504d078b86410a682c83b1bc5338e2e38d6499bf00c47fb44f189e2475a664c2e1229532be40090dc8783200c1e04cad85e6436a639c353225502fe04280be989325148004c27900a21ba603c80d23e92f9e1a6915c979f1ff484a456f8ff215ba5e1c34b22f12e7e40090ce97071c146bf43bf90720efa594c8011bd5277e2df90f893b7200c65649d79006423a4c7c6fb131d274e2a78f88939f1fa474147658df61d924e5c7f91c69271e3ca91ca82ab16dc0aa49c3901a2f9a4ddc7fb22f524de4068936936f1fd480449438112250a4d9c8031f6d26be401902a934f1a4c7c549a38d2e471a4aec367226d256e1798b28929f))) (q (ReplayFast.packedGroup 6 0x221207fcab501fe206c0578adb0e120ca40f58a0e982f201c9a88d2313e6034417583fd083a0ccc54d8a5703360d6c2e38c17064e02bc07f4c1794ae0d6c60b536182ce03229afc60519414d7676b8ab2a6b743bc2168deb11114d66126824b05160b629abc7a511114d561758361204d4d4699680ed26764d449a986f30976169c97b90eea6a71a4c3488036a6a34cb4076833d0426431485c534f98fe4d36064934780ba07c2996c807101229f499d932d0dea4d1c53d86870dda084c04853478e062a02996cd2310124cb452780f1014e201c9a38a7ca6972f6c51c53498c16298a9a3c9eb06b6386c53d8a811a5a29e2996cd231012201c53e89eb05d62044996532f85160b5a996c41d23c2281c1ae9328a6571c5c37853299e86206a691c2eb06c64ca4995932d1a46038c99d933f21724cbc03b934584221a4c9a1c4b10de54d060f28328a65f348c071932b05d60d8c994932d267e42e499d80e70d2212dc99786f3015e0cf4444880914c620443eb87c90c8e29e456a8d1714ed4cfe109933d885a0cfa997d32d0d224ca469180e326761bcc105932ea6771ea43d590eea65f4cb43488d2326521bcc19e888906c64ca49968d2301c6039c7b186910de6084c99590b9265e191c2a3854105d631d400b861b26730ca41938f2521760f8a997c6f51012281c52783592669348e996932b26520d8c175834306824c5c1098211085e00e403786910f52348c99753379132220299ac8111ab32b5440d4d2390124ca4996836305d60d0c109932b042200e41a0842f00de12dc9988c45149e4c5c50383590d221ea46ac85b325b22a046918a7a9ab34ca499682eb06c64c5c1a181f904260d04217932b042200e403784b7266220246228a4f1ab2031c0d3811e9ab3202450383590d221ea425b86eb0dea00f46ac8a80a6633e842b985b0a65b4cac1b182eb100e202453e8dbb14d64cb42b9803903660ca40579330a66712bc2d75331900e202453e8571151a201c3eb87c91536170468b532d900e202453e932906c60bac7f7842f085a10e4325902ca6574ca41b182eb100e202400980df018631141a18341085e4cb453e91cd0aea02b4995823106514cb61b182eb01be0d0c1a09329085e01bc21680c30026082c3d4932d0fd24cbe96c8f24a65b030c06f82eb06c60d0c105801305d6386c792532b822e055c0d3532986c60bac403880510122a1c55d8fef1b76084465e9329007132f640288071576084c4048a8701ce1f5c3e48691097215cc2d685b114ea16cc0c68aa500de3e747c18a97090e32f2994c57520ad4c9e55d8a19146637c4558532585e20bbc4af53238ac620343f3532185560b5a98fc52b11224c7c230845d02c60e0c03182891d220ea298fc52b051e018c89d82a905ad4c761c0845d08be0b540b18062a6370da45f55319818e0c9a98bc20b068510d63fa88330c1621344db843518054c566cd8a9887c70f941f18062a62717cc2f88137262313ec031530f8fd21d144cd894ea61b15dc2bc8900a6171704535530986e20dbc0224ee587be3b92983c36105d646fa982c9f506b62962981c843108228ea980d169040600e297fc3af07622d3c520517b8bfa45ea97ec20b083a006c64780e30fd62c3c0ce8c30a5f7071419292f9850e09ca97bc42d24a94bd6389919aa5e7077c36052f18ff2212a977c76d0e1a3f6c376926103761d12976c1dd06494bae53d8679140d4ba602284dca5cf09a400752e58512217a971c7ed03c20fb419552e18f56220a96fc34f1e5d4b761d5818502854b6e1ea83d300c54b663878090a5af218c96ac3e107be018a969c86110ba4b461f08bd68ef71fa43bd52cf89d22cda966c51f0f014b2e3f487a91112152c37952c9878e3b5a963c411067d4b165038359149d4b0e13083a4a5830d2440a52bf8ff21ff451352bd9106221415a854f00194aee1d09270a5734ae45068701154d4ae637c8707141d473e55085fd1525014602891cea36301448d851b980a246e28dfc051237d471602891c4a36f01448db51c180a24702003c051000d43b602890eca173014485c4bd780a22f5a870c05121c11e660288798a1af014486b4bb180a22ec2738c0511ce1406e028901a81f3014407c4c7b80a231ea801c05120053e760288f9c9277014449d4f9b80a23e6a007c051001d0036028800c802301440084fa180a23e8272fc0511cbd39a60288e689cb3014472c4bb780a22eda645c05119152e860288ba0969b01445a6419d80a20672022c05100892c2e0288b0a80c701440314b3980a22ce258cc05116312d4e0288b52a56f0eac1d28953830a254a62cc80718b14ad625886f0a5670144036800d0022003c01d86f0a56319cc37c869c9ae70db46b952af8fee0d3c57a52ad82b6050a955c36d1fdd4aa6349869112c54a9e345868d12c54a9602890ed10be4a8e149832a871f0144008838e9c87014432386491c854a7e028929f0c9a192c00652a1913e22841718bc2a53f0144326864b001e3e844b1529d910637ac1a3529b80a207ac87286c10a5246fa94cc7fd0541470e02891c2a52f05a41fb5295852a0a4c1965293818e0dd47ae52918d221a4c473528f80a21c4c26f84db0b9e0112946c3fd11111c9e0288883110230b40c6842d0e4d4a2e0288b190e7d4a26028857700c62d3427b85f0a50f) (q (ReplayFast.packedGroup 6 0x17144978a9aa7474de43268cbca743004425a9330a73f417c4f9539b900e01c402b87d90f924e649cd890105ea080c00d83470686295c213836d148227cc9cec3b119454e6e404880700e229f402b939b273a2a6c2178809100e01c453e82f70fae4aac4f989db0bf617f48d98a8ca73b00342578cbca7370bdc216820724b54e66404880714fa015c3eb8573095616b45d285cb151a27cc70f8a9a80e3015c404820b0e2e402c95a80710f564cb42179399068e39d417b8b0f095a25da9ccc0571012402c1058717256a01c43d5932d085e034407180e913d64d4c37784ad12ee0bd46478a4f0b8a20244978a78a72f1f4c9cb53958e964562038c05704161c5c95a88092016085c37886ed095a1fac349897727264cb4216933f191e0d1c0388a4f01a227ac9ca8a78a72f1d2c57153958b8a24ba9c9c42f01d20d1a95ac7a92569402e38b820b09662e1c68d8b0f0de21fa44028d2320154dc6217936f81c60d12861c7d30dda220c388888d150229ec5428e5114f140fe05c8a351a56297a696c4b90075348e077933a997b4de4325800c900b01641a3925b26764d4c9c3803680b310bc02c4057900a20245438807157612cc402880715762024543805726de08443f68cbd06860d241a387e90dde1bcc37a937d1a4532f6402880715762024543805726de084453a87e901fe28cc07385a513fa1bbc5c3870f26e2286202bc0ff100a28cc4038abb10122a1c65e8a61069e430c81f80e701de27f402b8213200601b42d48d2d1549015e81f8805100e2aec4048a8701ce27f425980570b8a29d202bc80510122a1c4038abb01fe28cc65e8a61207e03b49a9834f00ad40fe402880715762024543903f218720144038abb10122a1c25980ff100a28cc65e8a6110122a1c86180d101ce27f42d9880514ea24bc55250c381fe201451988071576202454385b121862ac42e589fd14ea4e4c64e8a18a7271c5c9c9537da6ee4df29c9c20b1a361bc4587937d068d4e466f586eea18720144038abb19f628642d980ff146632f4530834f218533ee3438cfaa71f1c44377538d892a3fd29c4cc130b594dce077841b068d4db625d841b08324dca65ec8051592201c55d8809150e29d49c48cbd26da415c4fe536d900a29d407f8a3306aa17149b6936914314db64028809150e201c55d87eb271532f64028807157620245438cbd01ce4d4c4fe936d14324e2e1058b86a6db1c249b64cbd900a201c55d8809150e4e1450c870926da27f41b48343197a3fba9b6c0ff100a28cc1a9936ca713201407f8a33100e2aec4048a8701da0bdc9c28a1906a61c2482b936d13f94e1e25c86f2a70b0d9c98b538388220e9a9c0ce3523c14dc664e8ab0997b32f49b8537f8e9239e2696c805100e2aec4048a870a9e1ee45648d2d15614df60c6854f05764dee006801112bd4dde2a7818d0576003a02bc0570ddd348e60985ae81ff03fc4028ac926ee1c2469189fd06ba4db453a537981da15d42d8537781fe20144048a87100e2aec50c820b249603b49a98b86a6eb106c03782eb06be10648778342a6e7003c5e453718422257a9b7c5750ae6257a861d36915912b6e3d187a121dd03fe07f90c31a46201c56d536d8b8a206a56dc2eb085e03bc1a0836106920d1c326888915b64dae32680ef085e01e473a86e9266216c42ba8072a6174c2c54d50c381fe10bc404880714fa4d44691880913d6281c1ae881121854d9e281927ca6bb10bc444535185d60d8473e4bc9897212ec006803a97770844349800f0f523c3a07fcbbb085a0ff407f8d23100e20245e48a7d0872192c6228a57153627cc55a891b141e2ed410184af266216c42ba890097932eec1fe80ff188a348c4048bc913d6293c53c924b140e246c540532d802200340078976a4970bac1b0931697932eec21680ff179221ec43e86db09764cc42d887e90aea492c37946dba566022c36d87e90b612f2607f8c45177610b41fe8d23265a2ed49a8888116161ea499890d1001a0454342800f1792462a9a8c0ff177631142168d230c46192c3218fa121a2003408a800f23161a9c67185fd12e54cb6616806e97770bac07f834106c20d241a38d23100e20245dd932d13e6283c54d88070b8e4d72996c811042601b43258a0721873d0c9b48a8097770bac07f834106c20d241a38d231776084c861806c982f084c80185b09777201c56dc9f31536171c9b340ff9a46201c408932d26a227cc54d85c7182e03fc56d8a5706b62eec1b09367941e4d769b48ab4977703b4175833f1776192c32190ef05620eb4956895a97770bac19f888516ca37ac15c889926ae3a8c1ee8325036a3c9c10a4adb81da0bac1af8b1507a20cfc74883a51d72116c1588283006e42e41388fa126ad03fe4039351182e2a6c69189f3265a03b417580ff06920d6c1ae833f14ae283c9b39355157242e4325936b156903fe9a888071a4603fc52b835f05d627cc54d85c7156a4d7440d8adb0e122eec507536b8f9222246f5854d0a924d5c9408ab31d922a329aec80726a22ad46918c1701fe295c1af9367157227cc54d85c7075e4d7450793698e12206a9aec80726a22ad460b932d01da1f243e993552172192c9ab935ca6cf0f9c6d5888d165e117a07fc80726a22a6c69189f30b8e066c0688ab505d603fc40d836126cb1c2450753639132) (ReplayFast.packedGroup 6 0x2a7a3f0c7e10e3249a2a0cce3115654fae5648ab519de2af2934c7e1084e0be400b83fd090e1bd424d83f500c214844d184c10e261c7c30f94090c461904a0c87e928364faca0b8ec518ba218c0fb83af072607140fc941d24d2507ca10caa919de2a9aa0fce8114d6283c5598a291006361273bc80b1ced49a655a8abd0f2a49a2a0ecac914322ac49e48a331afe29829f5c62327d5506e6b38aa90cf62a9aa0cc641134617dc1ca9418a8234fcca0854198c4644d4338886327d6505e5638ac1155e29cc3a493caa82b2a9453a85b5150d4fae9f793f307fa4faca08c8732821504e5678ac119de2ae2a08d413150d4fbe419883515854faea0793ee8fc31f8421386f527d619042a389a327c65036387940aa80f504456253eb8fc2109c37a93eb280e1304267870f28121404a05cad5281a2b3c5658a7328162ae2a06cad527de5034a0792172821504e552802714e9504655f8a7127da2a82a07c80f1ced50365648ab514de2b14a05c80b16cd50264d1861f0aa1501e346940585f23a5a9ffcaaf1462285c639c01b18e534e6541862f1541233616a82968fc72a944668acc8fc3109c00b848709360fd402f8061134613542608d390fd215c43f085eb0a9e1f8c9f1c86310ba0f5c44b47e3a7f64fe417c807d00261bd47ad93f31a3a1c84208820305b24f8c1d581b5164209149ff836d0fb61f8c6b39179144e2f9c4f853e387f60e4c17c81dd040607123f0c487084e0fd400b849b00c234e42b887e913460be437a93eb0bea4f8c1d083950c3e1c5c37081c5038e07dc3f08ac715962ba65608ae9155d1f869f793f31eee20343f054038c5e2a6269cc9a30be217dc32083a1072a218c9fd82f90dea34e49fc93f315aa0be4a0181bf0fdd500e7ad82f9038a19c49fa869d1a7650063058a98a7ff104434e8a55155a2ac453d843515312c86192832b06f203223f0cad527fe4fe47ad93f316421f842b18a831bc229ea590c5870b0202bc305832706922c829ffcaab1a4a2b129fec69322694fee5638acb1582336455753f994d229b45378cd914e14fde30593f696432c8454c53f796ce343c55f53f5950629ec5408cd914fd4fce3fc87fb14d14fc69f893f313d216f453353f38b6a16e44f753f194f2298c2e189eaa7df29e45318a8114fe4fb63058d0ea7d74fa427992d6a7d317d41ca8862a7cf2b8c4248a4d27cb182c52953e3893614842608550a7c31e146a653df87c2018a9eec34906854f6e4b98bbf231524ae49588fea49b470c92653d98312060c1d653d79572181454653d580be01841fc422783aa0d2c1134dd5803637529e9c5c1154935762bb8d5ca7a307ac1b9832c854b006c152537b801e4dea9e7c2d30832118a9e6cb4d07d218644bf8411027a11742308369034945f6176917ca7971ffc34e53c98e8e2ac41fa873d15861d245644cc38fe6330a9e3d3250655146624984df0a3212129e2c06307c64c62907c1dd241d4f0e3cf8888a7831fbc17782f100754efe3f58328a71f1a1c102938ea77b15d407585b0a7771a3c3cf8c28a773079c19653b791ca103a9dac7591d654ece34387110dd904a60928128a75f0d646c0532b89664caa99ac3f509bd3e863268fa0a6631bcc9a98ba49f43192c03648098bfe36c207fc68725b1015e06f83868037015c4048a810036281c38480ff14420d4c99a4eaf85ea084473a833f01c60e1a403c18705e60eb4774828704e1015e403801b00ae03fc36d47279d5e1afa2eac5d514151b6e36d864d0c961c9c43e8879182636fc3f5808a982719343258c1304263e843f582f51a5a1bca7d0c213068e20142d389a698270bdc006821324b51c9e36d864b0c9a1c9c07682f7001a10b494e47278db6192c3268c1311061c9c213842d083a491c9cc926f1776022c08a86870cf223fa609c6db0c9619343d5887f1f4236fc5dd8ed50d0a00643f68ee106a6304c7c046dba6621b6c9d7533180264de4998842d085e2f22998d37905ee2224374925a8db71b6c44492551a4639d469685b126621fb49d8c039068d1b6e216842f10f62eec5e486db00ee1a449d0833d0de51b6e85c86daa75f30b463b888527323eb41fe8427085a10bc923926f1776003408a88e712ae00629d6c2f500e54eae04683aca7532e5443083eb17ad4e9607383690689201e40380ff1452006c5078ab515361c240388a6a811b0ac41a3407186a6023200dc807003601c4535539b840e0d1a9ccc42d085e0042861c2070689345e38b84ad161d32f61b69370843f1c5c95a407180ae006c038821f1012298a10fc20b043e016465e8693177610b43d58e750de6169c92a4cbd8416087c02c8805085a10745e48cbd1a2e1bcc37887e90d224d4c37a85ad12de16cc1a7881a9a2f10b45e48cbd0f5200444b9421f84161fac17b82f51a5a1bcc3d582f505ee1fac10586f31a464cc44b9407181fe287c00dc05701fe201c404801b1442402c514401b80ae20240388349069e0d5410f820b2016293c4f5841d0036323c9b887eb2676430a10fc07106aa0d3c1a48057100e202453e8a5713e6107407387af25560bd49cc8f4080e3015c403880900e229f49cd80e713e6171468b93a515722a6c05c85c50fae1f2410f4d1781721f5c3e486431536345c54653a785a609129d2c807101229f407389f301a2201c02b8ddf14ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e4986896b1256257aa6fc03723995376a6e8962a98352d41fa947707fa5302a6ec90d11fe336400c54c1a8764fcc24386f52982188c3f1800d071e006ca4854db86b21a12a60c3f50dea2d142f885770ae2534c4b98963265a52dc64654b5a7e60fd4a3b84870dea535c008800d1ea2243447f87511ee94ce682683f50fc252bc2fb813f073e52cc03a504d87ea51dc3f08487296a4ce4a60843129b63cfca6985f10c46190482694c5a98e0ff4a5b94c4a9a30bac63a4cd78002290c51f8a4719ae2912a60c3f528ee535c79f94c10be94ce61fa9477099e13041fe84870dea52c4a68843129b6516479f94d30be219043f1836b0e261c7ca66940f28e20bac99c54db87ea17dc2fa857729b315c42bc8f68a9a30fd4a6b84871e7e5342a6bc64729ab17c4a69c5770af201daa68d4450bee17d4008800d00de3d443f4887f121a23fc37983c8a99f32ec51e4f3f8022003479f849aa99b2abc5608675282d1f8e3118641296e1f8aa65d0c110c553263ff87f51559531ea63883f1076290aa63ca4b10862b0aa62c87315622b0c5648cd9159952de00d94b71599530e00d8ab710162b32a60c87d10b952d63f094b4a97f2abca5ecac129772b1c50b94b9a14a28c2a2cc09d28b152d6a57842d00f201f41fa85f1296a195aa5bc80d150552d626883f50bee13042d680a3067200dca59c4790fdd52c67c28a4910862b02a03d407159552be2bb857900e952b67ad884aa9574b0412254a9a1962b12a53c01b14e6366c55154a594e6323454254a38036331298ad31514d1528602f806107ed527e52a83c7144d52764108f5ea93728d469e8a00a93352643f887fd145d526656587f71461523e1668a548d471a8c35087f9291d522640086a2a0f33d6ca478aae8fc31f8483c94890d1a1ae4a4a9499001e04f40c685f5198e09b439f870f0f69526617c82b7292f099c0e25495885210ac0075489a0f21f8424383f5098252240c694938846003aa48d43b10e63ddaa47cac10e922b1aa46c7e92917218c1ca85f6a8eb006ca3a8ab09b0b2b145568a151b0a2afaa44c9a305f20ff437a93e90bea17c49f9813d07421fa4007806f057610a40e289a7038e3ddca0d86a3154e271c554547b956a36145594f779eee2b3aa1dd3ef287551d650c922b14c141e600b801328ea1fa4355849b07ea017c83c85f0a8eb1f8426084d10dea51ec35c870f0e3251d4663947d001e0634a3e800f031216bca398ad528920ff420d889710ba50cca4294879ece20fc524548590e621c4934878b2845520e4018a70a903291c51b8bbf13c951f615d82b30e7d51d6a3a947d031a003c03782b305ea0712a3fc7f10ff629c2a3ec5f50262003c03782b3038a1fb42f8547b8fc2005c24d83f528ee017c00981410bea51cc2fb85710cad4f8650c8acf15622aec5618a6115920b349f0543ba8762b3aa3cd3d314e950e6a1c8acca7e74fcc55787ff14e52cd65578ac7166a2b02a3ad47528ef06340c285f4a8eb004c007806f02820acc2fb87ed038951ce217842d001d48a6a388a49155e48a45185471a57e00045258a3f1482432c522545982b205026d3c68d1b4d50465658a491462006c5cac7f700012d0600d88128fc721cc3f147e18fc201f403d86f528221a3435c8b4109e6151428085490a8e424426884d50e1e1c745ca8431289651625cad44b172951be5368a6f14d628145398a4d28db0b343c294698e961efa5cac01307fa2b5499b886321da2e5417a92f9038a0cf4198946928d7047408f815f019951a6a1a8a4714ba2a844fc9467a0be28ba9cfca9b1482295c9cf8a28a8cb2a0ca31ca7d149e4abc5105449803651245415461948a296c5168a9f20be27daa2fca6f0ac62a02a2eca6d0cf629aaa2dca6f145a2f7c4fb5337883a4cdaa25c5710b512d06a0886b90d1a42443f0941100f601f4a25870f08621a341fe86f5168219042a7873d09325166a0594579742218aa2ac3e328a70d7c19254519472158c51b4b418e1e01f403d80130dea513c2fa814100ba056c0ab84c1099e1c742a882d70f06218c56a940f112650cc2328b41069251445658b4b158d5146a078f6710e1513e2b8944d89a213042d4544ba8221ae434687e100fa01ec00983fd0dea191ca2285f102821fb42b8805d02b2056c0ab886321220cac26884d50982133c38e85510f4a09cc0e2833d0662107408f944b158e2a8c50b8a5f123627eaa25cad5286a501aa24c01b101e2adaa08c7e100fa01ec00b801307fa121c37a849b07ea017c03084d10282511421894490e2617d431186410a9e503c9398b9128362244a0b8f6728215006a008a68a8931f8403e807b07ea004c00b849b00be0504a2284310982018437a85f50bee19042a787e924e63474a05944790c6112442e54458c8e17d2a21cac3159e0f2455854418d460f2451581d51421503ea078e77150d50fe409943d8fe21fcc557543b906620ec5605439957e271c55b47e3959a2b3c3f194378036485a04ac095157d50d67d6881aa8672b345b38a74a8633eb44db542f956e2d9c5354d25803634925a0ca9b156e29ac5a08a7ca85b0c94195942b86c60322976c37b25d950a61bd8324a84f2abc55c8a171b3e28c2a12cacf150a18bc5515403a80629eaa11ca9b0c5e29f2a0fca1915622aeca0ecd87146549a65648a810c5e) (ReplayFast.packedGroup 6 0x4136293862102ce05a456a9407289210b499b87b12aa20caca8488128fc71f8c1c995490bbe41340c68527190e47cc00b89d30021559e0009471149155965568ab70ce63812a74c2eb29d1558e1de83b7143955863398152aabf28fcaaecbdb14a9556e1f18326aab322546115557a25617e2aaac4752a81554e6d08140aaa30bd417b807695b341e4a628e0510261a7456c554f954616ec54254c5a87a2ab43fc8acaa91b5234663800d2a81523603d8185198e17e2702caad1596054c56247e38726149c24383f50982321c8f980150aee13443f087e30bf20634a4694c51c0a195c03e8b930861381670285acaa9b224466554c5a91a063431185772a9a004432094c4aa9b063403e865729233a5c19c85aca91b191c9cc4bf794d22d9c55647e38726149c8f98c8709820fd42fd83fd090e1bd49f994b1291a55240c6949100222fdc3f15491a7e617ec37a94910e26506c59a907929624fcc424547b9016283ca3d8aa6a9230adc15d862327e60ff437a86f329865242aa4c39307ea55246434bf78e262fdaaa4c577002a55063f085f8aa7329cc5428c8d159554b683c8848a91b52c49f980150fc215dc2fd86f50bf2063443f864700de1bcc5fbd41b20f2212434e8aae8fc305740c2814087272fdca9c948d0d560e4c3f04c118f6a552439f439396be0f7c1f0839300c6146c3a147e197ee5234355947d2a721f841fe95412a5a0634a94870f0e321254a618c1112bd54b6aa08bf7291a1aaca3e86b92a721f8437a8d5d168a550c4b98077006e00ec84884d10e1e0e3c2d794c32a5955261ce8b98aa83109ca9c553fa3860caa608c96b10663042a0fd41f15915236a9c8bf70fc20ff41fa947723d254fcaa0954910fe4df42a780112a9a52343a1839310c555363c1807712d6552c77f838eaa971c4c3da55498e7a1d043f483a10bed550615d8afd00e954fe2f885f50fd20e843a1553997ee54e4355947d0fc21bd4aa0818d13a6126438c95491ea22174a2b953eaa930634006838f00360044937862307fa20e4aa29532aa8f15c4a725545801a0e3c00d801112e6190c56a8b66aa832fdca9c86ab28fa1f8437a8d5d09a2130438e84990e32550c78b8973006e258c2d7801b12ee55042db8b5f28ae43b4a1a4f178af23c5c0065543830a01cc2bc85f2aa8325cc4b5896312ee1fec2db8812aa732fdc3f09538aa7f21f4218553da1062972a9dc7f70fe6289aa54caad159a2b2ca548ab6aa730fd4a3b904d29ea534c2f889d30a9e47cc0309272a9eb0fd479f80110bee126c3f4806124f9413615d8fa524e52fde8268bf729ea54de431953587be0f8424c8062a9eb1f8482694f517ed54ce439895eaa63258ca97c9732a5b32344bb552b968a53c42f85529801a151c8f454f58d560bcca7a87eea3d315e48f4552796ce25caa23c38f24074cb4646897297ef2fdca239202aa4b530ca42551f909a182c5368ed714dd5426a848a73100628c2a84c7fd0ff6287aa79ca4b159e28cca868d28a407413438c8bf7240654243f086f529e6546ca8f55238f66022aa90ca47159a35ec50a551fa96e2b54a8ed407242e2d9c539551b88321bd42b8864129ca00347a8838f0b6650daa79d20317ee542482686b90fc253cc3f685770ae215e4a8a94b712c625cc01c803712160d0c5df8369121153ce82686ab0fc253caa8cca49159e0a845185069a0d228caa8bca410f162912a8ad45506be146c68694590be9543e5248acf1596285c00d8d7aa40710745fb512f8b6a182c9014bf7aa12413435587e1225e10c403e94af198e543c5fb88630bee056c0a082f71d2e195a5fbd04d0e322fdaa71ca39253228825fbd50f0c4644bca6383fd17ee538ca5b88732a01538e89787e12a1210c4a5794e320995446a538acaa9c71344260849529c616b2a1cc01b10292fde897950f0fc2542421894af056e413435c951117ee0d8c68680c3092a01d28a4c7f50fe229ca5fbc6ab2a1210c415d82b709821bcca5b8623298e1ae41fe86f52a260d248a48a4914be2fdc5675149a96e4524a1c55119b765444a89c2eb23ee0d0aa88c33309a213042d6550faa1244bc218807d198e1f84a5785f0aa1b2b0c3a58ac8a25f413438c912ea9eb15dc2bc896b121a25cc4b393ed003144bea7a904d0d5621fca84864700de190c26086f3198e21f442e87e10dea512456a950d0fde17dc054950f248e10b49cc8f51022a43448978e42aa1f1aac6f2550d8aee15e4a85c97316ce258aa84c07b198e51da807c2e1201d541e00d9406aa0b26dc5425503a81e5212a80ca7514c22a1c5198acd29ff0d3c4db54fd82320ccc09054fb90060002a7ccacf10162ae2a7bd4c3102553d682686b90d561f8421794f30fda15dc2bc8039006a00dca7883430bea51640a0815b02ae424419584d10e3a04641c354f38fde17cc2f880a929e3331c23a8076a9df0004a73d2bf29cd53b68a58a1aa9d7526400054e986be3c92a73caaf100228c25fec01b17f953963208011001a3e02a71c0ed00e953865228d291459536605180f0a9171fe434e53e994923e265578a5f1f1228c299cc379064d413682683f526724fa442e887d0fc253642bb948aa9b30fd426894d9298317dc09f94b39f023da299cd339209a1f84a5954b5801a0062a59d4b529820bcca7085772965538638986991962)) (q (ReplayFast.packedGroup 6 0x2b5435094492ac9585e3058a9a8d4315c43f686f50f3e1c5c35095cb2bbb57742fa561582824b9c2a785f4abe329a4af88a72ac1f1cf415a8742abfb3814afe871709a21304847960f2c2524ae0068f510872003c495937aac27321c24d83f500be01842fb904122563de400985ad1ee2195cb08c74100fa09bab07d5fd0e2e134426095970dea583a221c67308853e963d38fa4a56300347a88439001e23fc00c87592561583ea24848715aa5596a1f9564ac1b2a145398a3117be27eab05ca49158e2a1455c8aa3159e20fc931560983b60712b03c0790f695816429884d107244c2b01ca45196e28b212fc7a704be1cfab00c13b00e54eb617b93acabff1d6469455fd9c0a3ddc39055efabde4f0a350d4b7298a1a84a8755ef8d1e3c1c5e9864910f2353c39f82b101151a860008a3f29da44c43504f778d1e3c1c643849b07ea01843a1904125ce49f2702c4871c0a15c437a8f76a17342e4a6cc207067e0d1c1b694d8ab832224af485f09eef2b54a838bf69c0b52c4a6284870dea5704af784d11eee3814260801b0e2e506c6088ad910de188ca254f73955a3dcc55f55fb8dea50faafcd0cb14b557de2fb95f59b423de2af9cc1110dd57c653790cb14d557be24386f50982134438b95972bdb506ca248ad8ab830e4cae055eb85de2d1aaf4c549198d57063908c8709360fd402f85f7208244ac70e95c0abcf2b54a03950715a557961fa9040abc70d241a255e18d2e4b9c39f55df8d2e098c3a155d5826204ecaea8062abbb060c09d8347037601ca02bc347067e015c01b55db8002331452355d98b5a1fbc0768697006d575e2f895c50bed57568188072ab032a84538860b2b01574ea2c832aaba30fd4a7a87410bee0ac4ae7d12b068d573602f849aab971fb41a3833f06c6465aae4ca7f153a56c460155c786820cfc01b820d21dd54f6a9e8a46ab8b061ca2c55c395aa2b4aae0c7ef0dba0d1aadfc213068d42e600690b900da0d1aadec6410c8a16b43d790ef113a3e02addcaa113f2170c53855b987ea17c2adbca3f08062952adaca490806297aad9c795225956c6521840314b156be0ea8a30ab5b00340a055538bee017caa955ab84ea0af436e87ee9397557c42689cb1ca556a64388c1198221e2c3c38ab298232ad43ca8abc8fc70ddc19343938fc6569460883930d561ae48484393990e0e4aacfc2ed2b3d516ea2d8a80a7eb17e40ae8620a12f52dc56a8bf7a7f253249fa8bf7191a2afc84b8ac49c0b2ab455f86751c09569e132874298231f8c60895a588f215dc65855a399422b12ad0c6ab0fdd567e17c81f2ab3b328456555998c8e1e9478155978c86512aa9fc2ed2a7d30461c987e30dea321c35584c1099e1c3cacb8c10a8db51f413294478e7e1d0c28087b4a81751b45654c11990e30443f685710af217942f185dd281651f44d1873d00ee1ed2a05d4c30c3e502c2a88b4d07be406c1d588970566098420a944698235664a3e9593182214043a183a10bf13046a3e8c10ab3706248775599882248c444b940b169a0f7c80d5597884e1f8aa36cabf142a2adc562946d14b956363c28d3ca8cf190ca27504d9026501a3f1c7e30e320e4ca33904d0fc61aaca3e870f2b265632a71cc8d29c62a1aac9c5df0e7a153c3da558d8d72149c37a84d109821c3c38e94c3289655c417594552afa225cac65467a09a1f8c35583932b261c64a335595911e307aac9c5df10fe1cf2ac8ca47196e28baac7c325065a0bc4064546787264134a3395418aee5502a33d44f15aa41343f186ab28fa0e4c2fd84872b1e15e42f1873d0f4a10bca399466ab1f2b54a3e85fb090e563aab5d56b14e1563e21787ef2aa20bd417b9467a65a0e3ca338972ab1b49ac310558b8fde3dac1788072aa8300542819540a09b1f8c24a904c976f22445db551b943228cc4eb89fca9f7292c53a94fb146552465528a7527b728cc4ed89fca09b41341c985dd0fc61ae435585270dea134484884d509821c3c38e93db2986546cac494912ae156260039455112d546ea61818d0dea5624a8495872a42543c6468813102a51e47d694e32a361064320800eab1317746f2555594e6158c542551d8bba1884abe94fd85de0bc47c053db831a1774321887d0c8e1fbca8e8619291a001c87e82f728920334216947329fa491c9ed838eaa3b190c56a94492a39551603a9544a09b0e4c82680150aee5552ac3ca3714ea0a8450f5585996e475e8eb8a2cab0729c469d8a82ab0329c44fc8a2f2aff02e42c1557d82ce05a4195557b949632dc519557986c23432a80cca114854f461f193d0a5c70aec440504d8fc61ae435583930a4e0ff437a84d121221354260870f0e3a4134a6192e3169a512ca808bb71742113422582972ae20c9415982ef04ed55c656a95712aef29c4abad56b2a4155c6ab880012ae71fdc3fa8a1eaae32d9c51b5501a986531c44b8007290a5402a2ac2eb28a955be0e28074a5c7512ca05504da122512ca2492e3209955b62c18a70aad7200c517548d911a2eda971cad50c322d34293842f083a10b40d3948d0fda15e497180cd019243b41b18324a5c70ff4a7e92e2a8cf1fd469d52e3aad6291c550896314ba27e49719466aad72d9c5378a67140a27a448d8a4ca09b4244a25904caad3297c55c8ac7255e28c2aa4c3631a195236a4695510fdd) (q (ReplayFast.packedGroup 6 0x149cac4546788ae015ca71871d0e1e18645a685fb0d721aac24386f528ce512456a963b154229c45419643145e200c72d564387da58cab1dd48d2c7e31c66389630a9c7115c38794e2ac5b565c36f8e989baf375c486551d95422b346018a82a9c758ec02b85270bf6115ca718acb148e530c35c871d269254845ed945514b9538eb1d805708ae149c35c86f50e3a4d24a71951d298658b2b20cf67109a558c5258a1b1c6628d2a8ec57109a2149ca8e944ca9c74d24a6194a529c65904a2a963eac8320541ac9630ac7f29346468a4ea9c7538cac3563bac76015ab1ec84d2ac6286c6d88a34ab57558cad58a1aac7717ec24386f52692519c56a9449102629c45508e5b150558e65ed8a5cac6f038c8775635909a2124729874b148a2f6c52d563385d637942bc942cac63281c6468a04ac5f55ccb16c0012ba155de8968a5c972b292c5ca8a3280e3366c53a405788ae015c038957710c558ae41f908320b221baabbc6f50e1e1c7424c94c321da2e84abb9629aae63312b13d12d143956ce54d8a3d2b66294aae8ca011ff6286aadec2eb1fde33e29e9ca7527a62d9a61dcacd143228cc1a98c3aa81721cca0595b0a81b01b48778344a8171e54b0e407180e2015c22b8393281a15c435c86f509a21304387871d09325134ade934929860d24a0594552ba1502ea6193492815586e2bc961aac4b29141508a2cac47290c1508a2aac43028c01b540d80ae01c422b86f528192ef62b88bbcac3f292451e860b146d5876520840314ad576e0c595daac2b34e456655db830617d2827d04f14e957460008815148d3db656687f1159d09067b6824108c14646280919085a30b4414b556fa5ce5192a9ed3491d15463e280918eaa1f28f43178a38a9ef5264a7b519f94660d3c5305059a0b2296a66bc2eb06c20c92038c07100ae115c35c86f509a21304387871d09324d24a618cd728aa543ca9e919f2ae1335ea6193492bb60bac1928349233e530c9a48ad510262b3469c8cd69973056c70e407188ae1c3c65c805708ae530c37a871d09324d241f19587000254845008a3d00e2286aa9ec30905ea0bdc46f92991215519639f8deb2ade1ed265cc4570e1e015c1f982eb0dea13442608cb9233f15c4aec4cb9a692530c56a8813148e2b2c5508a711072182c65c4cd795aa530c40d953c8d43293452f8a53233e293a02bc4570d560e4c350886300ae5194ae895dd02b6335aaeec5f30bee191c663546580ae115c350886310ba1aac58b94650c9221e43f795e10e7e245c17b8074a8cb015c58b84570d42218c35585f30be2056c28d806304be5774ad6405788ae1a8442e8863291a1aac1c985710af2585402b90c12c32188c32388790982269c56a849921da51242b0961b01a21654a328a80ac371fb41a3806d2a2200e2b0cc8892bd217d202bc457291a1ae4355839302e61c7424c90ed00ae1cf42f4888880af1fb4a3f8deb001e015ab0ac4570d4215e4a4683930c92574403988890ae2218c1d786ab0726121c37a871d093243b4afe87430bde585450a8a8314e22b1452e8a2f059a0d2c1e089f901c6063c0c88440ac2b2b54a1a558193d228146108a4caa4f299c53c8a2517be27ba350c4570726549c32495d127861a843f68571110a51249a484570d72121c37a8ad511321264a2a8e571026560456555fd8e72098c2fa813100c5579651c8f3f196d57769d687eeaba3192403c807b11121c3c3d855b9801a04d412f8062ab570f1c51a556585ee55161b38f409817006c605540b902a502aa93c3930dea1a842b8857915aa55140b984c12bde5124a9387a72bc252baa93c38f001e549aaa2c57115aa4d2437a9480aa231fb41068346a903501ca838812a8ff1fb47c694ae8d434d2422b84870dea1a84387951128922b544098aa11506467c538446f88de27029a4d47f22922b2a79fd34914f13816323954499af38743f746a18c86513222bc6a1190e38143f485710af22174431849b07ea017c26884d51e7e01ec03c8cd70e7a5594a5b88970f6a0f9c22884570e2e0334090948100023924ab98a2ea903520450d55659e7e38143f483f519ae1d0c64387ed07261924aee4cd78d42321c70285790936017c2688f3f00e613542b884872aca2174431889707ce114422b80cd02424c04431885d112e0f9ca5b8cd72b0e392450f556580f201ec1fa83930c9217d444481831cea1ec2a47d48f14193cfe702849b00c2017c1fa85790fd2321c79f873d0e86585493e54f586c2571a79fc6a11c0a321c2bc849b00be134442e88630ae2121c79f889727f20f9c228845719ae033477c93009e7f1a8470283f5190e15e424d805f028217d442e84c10ae21fa424386f50c8e21e44d3941b1e7e2ab455f8a71158a1d24a64869c9e7f512456a86f515a5269e04589a71e75381664395e51c0a0e4c79f84d1098253d2aa9c09b006d53d6643849b07ea017c2f885f71c3a0504b0980130c8e53d43d395d09eef1fcc5344f3f9eee38166438e0509360fd4aa94e059c0a1a84643848709360fd426093f900be134438b85f7225616b466bd4b729922174431889707ce335a702c6a1190e56e41c98647198e17dc260849b1e7e017c0308717234e1eac70e82dd134e56aa350c393090e3814afe87e90af2321c24d83f500be018439e874324fa06ecb0a85710dea) (ReplayFast.packedGroup 6 0x269a9eec963007200dc47f801900364f729fbc3df10c5413613081c49c0b1fbc6cfc2f92a0d336e3f782f91c09009e02b8153090e15e4826871328560fd438f80271346336a013d42b0936054c82684d509a2017c1fa85790ae21fb402b8393004e3b1442e88211b3e576c1a04d9f819a069c09080f10681336e48588ff261a367c47340278dea121c826942b004e5334a1d85790e26592c83c815329ce126c030871f03ee13041fa84cf0fda015c1c98cdb027a3ab41d34cdb9d5a5022013d04d28561c7c24d80610e26054c1c9848719b6506c0fb85790ae21fb43f486f529ce41e401393f7111e58b2a15c719209950263f687e9074e3ae42f59409292d4fde44288830c8e3e343d8504d80ae50ac431885d27ee41341fa85790fd2566439e874327d621e4a85559980ae50acacc93e2abdb08cc15e55998fda15e4826857127ee512402b942b2b321c8443183f50fd20e4cb2895ed038a596611f8dc2abdb080c39055af95060f044fc559992c600e401b88ff00324f769ee8aeeaa6356bc50b542ba7ee413426083f5099e15e42b887e902a6015c37a942b27d659a2a15d4e707ea15e43f484872856268cb0795992cb2258aa15c4870ae257b29fbd04d00ae4fdc9f1849b00c2054c38b81f709820fd42bc8057072657bca15890b11fe006447390a512194fde82683f50af215c402b86f527ee52dcb3289a32a61599637a85712cd1541e03a807700e6548a9fbd04d02a6126c030871703ee13041fa85790ae2015c1c986f52bde50ac56a896712e625ac00c950727ed4136387904ca9032b54a405619ab1229baa85c39b0be950ae3f687e92c3250ac75c92cb292d50ae3f687e92ca20eb40e285eb0dc2222256cc7ed0fd22b62826c05709324b5c355815300ae0e4c37a8571289215e456a950b0ae22b54a2494992856268c826542b8ae22b54a2487ed28563e6c826542b8fda57a42f790a384da0eb20a9c05705da0e4c0a98527190e470c35c8db506560c94abe813f2855054e268815295b3003c100949682a7015c1c9815323d2317424386f52146126c260805f15b21c7c38996652c96565c0135665934659941e89667a83641e49f9962d8d3a58b2b32c2ed074a06d4a33565f8c1629b2b16d079154e2aac5068a552b1a2aa2b0cc13d0c925862013d3f312e625ac4b3802712ed2b6685184c100ae0e4c0a991e918ba0bb456c962d2cca268cb3386f52cd215c42d486412cbd59a656a9407296e50fab33c69300f601e409e87b3075a06ec379566592c625cc47f801912d6259cb31c01b2cc3170410c562da1462b6402b8c5d09820e4c37a962d2bde579ab2fc2ed0d26003c13383ad0bd61fbaa7ac01b1b352b66851805718ba4fcc260839302a647a417684870dea1c84b2d89a32836597ca618ad90ae217c4820864129e9597eacb95e6acbb17ac1d6565b92c601d403b965980e64ac2a3ad475159959461cd82672c325114b285657956a29ac55995751a1d595656787fb14e9594e2b88de4a92f525c00756518c92003a851c0570726054c8f490a2aa7b530ca9e53eb934601dc9e453cb982250ec43753c98e7a583c3da50a38d720bb424c91c31b6a04dca16415385da146c1fa91c30d720e946da953f027e1eb4132826129e1015e02b963b02a6321c42e88631122428c730849aa147054cb1d8c8700ae218c1f790ed0a360fb442e88210d460e4c37a871f0e26115c5ee90cd225607e491685f50bee56f43118f710fd2503c98794c728364fac8518487156229d49e493caac9f0004b119625147e28048528a1aac9b576c0784f6f80fa3dbab08c5f10bee41047b88f790cae004cb088da0ac9701d403b80731255584e8658a3eabeb084c19f5515aaa64732a0ed41d1431054eb1d86a300ae121c37a93f30e3e1c4ca8a95612ace1f54a7c880b156a054c553551580ae58ec389871f09a2126c02f84c107ea321c35183930dea54543f485f10bee584cafa551580c25454aac556195622b3c55d9561159154561bb83f527e6121c5ee82eb219a576c91695152b7a0c947b883af0e7a52c4a5694cc9b6f583c8c88db6ac930ef44eb46a380ae592438986a2ac93015c445885d10be321c5a682910d564242b22c7350fdd538e3ac93d58ff214ea7c4c2eb06ca34343f781b91e4935362ef88892bd21e9c39c82db052d1a8e1c98057090e1bd4b1d8c8709360fd4260805f00c2134438f95970d46223c60f888511064f54324911d08ba11841c181a48d471a8c6a68f89147e28f451b8e4b14713e269f98f8914d229cc535956114dd3e26b228f89155e2a14725c5631c953e2641c963c9a9b528402f845700c2353403087ef0af2538c0f881b32199392e2da8e4a8d47587c3518f8914d229cc535964794de28146c38a1e9f1359143058f88ac8b2a8c54c8a0b144a0b0c52946a3a942017c22b80610d4635363f495d7065606e448f46a380c24fcc3f7857929c6071c0f881b50e86506c6a686a314d13536a0d95891a9a182c59a4d4d95462a645058a5316760b346a6563b8e32015ab17d57514d5585e79f8a84ab132b1c3058a9eaaeb585c55c54e380c2017ca3394a1111e0ddc60f8883065231fc089911d08c5519e195832506fa032222bc7ed0bee410470e40578dea115c35c805729c61c3c38e9467298658bc53895892ae958bea61962f2b13)))) (q (q (ReplayFast.packedGroup 6 0x3ddc5385433902a560a7bcd4b70dea2e34388889728aa55c2221cad50c9252dc3118265169a50cc8ed95388733009c2ee80570886321a120c2f904c20eb2013c027002a15dc23a8479073209042f8486586e259321ccc8630bee41043f7839921810906013847508f2054c1208577002a0e4c24386f510ca510caee86491ef2430402e8157092a1c7c38994ab2ccd52cea0d90792c5952ae447846128eb44744415465a962547c54e94b12c6a3b5cb0c54438c46009c23a847902a6090424386f5092a1c4c1e454418dea121c24a94cd002e1c4c10a940f247651c2a15c6410c8a0042a13ca49159e2a144068000a82f153c3d9540bacbe2a729fdd4b9155d4fdea0795f2a7bb0e94154845c85a34b6c1688062a5872924a7c8000a3c70bcc8f14241804e11d42bb82410be14ac686095d299cb33945655117870e0d02120c02708ea15dc00a8865048217dc82094ca9fbf057c7c74241804e11e423a86f502a609043218fdea19f1bd47efc4952bcd090601384750aee17dc432847902a652c482086230726121c37a8495298a41e49fd824127f259a40088fdf0e2e55849f38cbb26aa28927efd4c5296251d47ef801b1b093f7e7b990cf0b823f7c51e50cf90263dca120c0151ef2055c02e90c108f211cc12090cf0e4109064498240a19f224c230911d26421bca81ed40b10dd3dd650f81d514093dce55f8aad158a1d247b94f0ba3860e92712c3d305a309741684cdb84ba57b414b4865ab4a009a1d1cc8d14e9054e2bb90412322583c008402790ca009c02b81530726121c1d18e25075e336ca95965116da2d1c1ef844329ce1c7ca1395c1287652b266dce2507462194013805707260e448f485f70732336c42e888b103e20843f794b3037e0cfa66dc0571c4a009c1d183910bee0e64432815319b62d1cad08f0b090e1c7ca13883514562acc5548a111b0e2af2785d4e7075e121c38f94ad284d0f26a1d9443182221bca7c880b15660f245534e2587462194013805702a60e4c4318e252a56594417c92c29c4b121c1c891e9208238943238f0b05f2433c0074f0b8dea2434485896b0ffa00643a58f75121a00643a580750dea1c3438d89010f62239c3c288831a7a445a712c3912082121c37a943b19b60be475c83a504ce070c007854b0a9e1bcc38c94e720f2506c38f941710925104a004cdb872247a424386f5121a242c4b580190ffa1d2c7ba84438d5632c21d1c865004e015c1c983a308862d142f885f326264fdc5b6813d07360a4466d96451111336e280805719b61a5c9ee956e99b7140403a954b0e7e1aac78544438746219401380570726519422183e107be2174031888b103e146ca6044438726015ca3283a310ca054c24386f519b650ac95889010032242c4b587190ffa110c47f4cdb8726015ca32802719b638948f4966d1e171a3cb254e258726015ca328865004e151c7128713072e1fba66dc39300ae519443280270d561c348c8839717310e8e01380570726218c1d1931304ca2c921d1c39300ae3a944328153074650ac95889010032242c4b5871911fe1c7c6c388e687470e4c02b8ea510ca009c66d8f0b23d217dcb25868f07461d0a785c5ed074e1c4c17d964a99b71c64432d4ab19b6009c02b815307261bd481e966f28ca2194b2d8e2523d2258c48589010032542c785565b890e59b428d92d528ca526490992b12cb5219666d966f0726015ca55903d28ca054c24388651c4a218c8f494992cb5219666d966f0726015ca55903d28ca009c0a98487232259ac8f493c90e7a258c48588790fee2194b2d566ba956336cb37839300ae40f4a328153090e17b443183a729320becb2d5465934617b48514e258fd617b47124ea585f23a92909d66d0bda428c8c88397075a0994135806302ca484ca329528a427530ca4c966a872f0bec1cb8075242559c6a4c94c3279217b41d382fb2cd759ac4b14ffb9ff6242ab37d4ab004e1a9402b566d8bee59961cd8742a1470be48515465831602b2958c64905f604fc8b39528a07b52ac66d802700ae054c1c98487168a17c42f9931327ee140409e82652932599481e83a505f2258c03a92b0a07b099409e8b4516da0a4481e94650d2e592a81ed499027a40f4958838eaccb015ca558027262609941c98b252956015c0138b6d1731578e8cf8814a957015c013839302a6336cb3295e32cda52ac1c886f520824f8cb37423f84060cfc11f81c4acdf0be424394e728764feca5683af074a099c00796698c8259a2a55c2f92ca209841d283df051a52a439081db09aa530c37a94e70fde06fca55566d80ae009caee813d2bc60be4b328cdb07261c8426884c12b2e570432390b8acd7542c40a5665804e015c35591352bc559462f885f30a3604dc03155ef957e2b1476c8acaabc7015c013952b072247a44b1801b0726054c485950b0fee30e2a85c0370072578a66dc0570726336c78389272a160be4136800f2b3304f41d6550b99b650ac347802700ae054c37a871729ba258c485895f11ce1fdc1a98f2ea7ef009c02b93f72625537617d87eea8570e4c26095eea813152c2a786f299b71c3c013805702a6121c37a849b07ea1304030871723d241042f881f719b65374a0482f927b9502632093e32cd14f763499497041e003a66dc6f50c8e4f743f58cdaa7bb4f7434994970dc2) (ReplayFast.packedGroup 6 0x2b2c26789632ade4d24a594d93982250eca618f111b2554be2bb85710af254ba267c2ed027e133c5a24d9383ca0bb4ad285770af2364aad2d14903ca0bb4a9c8b0503da56942f985f1026e04f403184f700ea09c41d2831d28195696176953929861bd426785e7102616cc56a8cd92b4312ac242547b8e3a51eaac1d2a71e2254e2ab8c5772adf17cc2f8813709ee018aa59c5fb109151eea1d94c3296651ec3f487eb299a54e4ab0c6232be554e609f8b45074e17e40b4851d0c415336346868b0fd64ec612093b0a8f751eca59cc112876530c788547ba89a51ec0f782f913265264a1d83a5075e52cc5628acb1dae2afaa59d4c329321bd49188e8aa8f7264c608943b29860a44a3d54ab88222c92a3dcf1116492c165828076a89b009c36153c586ea4f129e9c18927a50e3e006838ea86715dc2bc8072a7a7059c05652258fda0eb28fad13b0c4144dea3e8ec6a19f47d40f75097959a530c9e94d4d9026206c3f88a1706ba27ea36cd3790db1336e27e807698b313f40084bbd827e0e9a5a4c061226d1b6612085b089ab29746d88a2e899f17e428e91c3098336d41d582b304e10e6695387ef0d8615dc0f2896287270d6462c42cf85220fea120c68b0d1a00da013c1190e26009a02bd4031561009e08c8399004e0e4c16793c324aa221444487a90db257a402b8b4d10b222341208c87002e15dc24d871704ee1fbc16d829705d607ca02bc39302320e6416793c3111257a43d486df24aa009c12084c100ae4a0486744c1990e126e2bb8011027a17e2167c119004e0b3c29384c10e2e3ddc24d805708e618642bb839908ea17e4895801502822ef456a94b702f62d342fd8393090e1bd45fb95711666001c87682832865130601382cf0232126c02b84730c3215dc1cc84750bf244ac00a8141177a52dc37a87111c3655c224dc027059e2d341cc85270726121c37a944f048213041fa91f32b4e13442d49096859f3534120c70f02330e641c9922502322d2491281190732009c2938241093615dca26871f07ea17e430c801523e60e4ca0782cf2256050403d93c917ba5202167c0270a4e090424d857723e632c208cc24107ea009c293849b0aee0e6491285f9169a186400a84d509a247cc26084870dea0b3cacb944915aa133c895814102f61c8466d8b33050e0a1466b944915aa033408c8ad314e256bc5174cdba8922fda267c6f52b4e2fda167c24107ea009c293849b0aee0e6491285f90c32005426891f30982121c37a94c3059e16a40a08ad500f64f245fb42cf84820fd40138527093615dc1cc92250bf22d3426791f309820e4c1ef95a7027a1c8430f855100220b3c66d5225848235360138527093615dc1cc908e95fb29741e38a2e8483090424a963a8bbb58e452342418e32090435c86ab004e0e4c57e8b4d291a0f7c38e85dd1a9a569a2eec393004e2bf45a6944f073217742f39224a89f1fb42f290e8a44b090424a8399072617e409f95a105f2222403b920380ea1ec257ec2410732009c29383930dea1344260959715fa188409b816922760e9c44487ed2449090638c824085a3470c176946684831ae43558399004e149c1c994c324062d3430c83df2036225c16884c1099e12541cb861f2956125437a8ddb289e0902901d4c30732009c29383930dea51ec031813702d244ec1d387ed05f20bec2fc94f10a06140413584d11f0201cc90154ab8aa2178c2f385dc8483480c09e824100e5480e1c7800f240551ee0138527226d3c2ea9f82ed050a3c2a9fcc67b0da50e5ead382650bce140412090e9072e0ea266cc03b006e16ba2eec5f9048243a417d94f0888729e451283c113dd0f26143874287330e6401385e10bbe177431185270bf60e4c24386f50886190c320864509a2135426087190e3e1c4c2d691f321de4f2466c83c90c3231ec74b90fd05d652046d487c90fae51eca484cd999b22dac5a64cd98dea18840b181692276599c1548cd89ee729bc51688032c49361656387f915551a8e96d83a888870e6401385fb0726121c2218d85169a222c003885f07be0a1c3518b3329721c64268871f1f624fc4a598f732956510c72493f8a96729fc5408a7b140e29f45108749192152ae7b98d3b288728145368a69214a287a7b9ca6f1556392c54f4d858886192432383930732009c2ef8527090e1bd4310805d02c605a4a2191f327e6126c38f8713002252acb0794b288870e6401385e10bba0e4c6c28b4d08863dbc23c94430e3e1c4ca0795931ee63794a40d4fb2c9e51067248a1f27f31ffc5134c7b912231ea7b9c2f321d136161cc80270a4e0e4ca218f6f093647cc31080170e3e1c4c02e959304e244eca204cd988c2208422d4443804e17841c98057048243a417d8f688733110ca4086430732121c37a84951eee3dcc38b8d8527f2006c66c4f73a7f23ddca618f7319b3366c54c8a9f19b22a72a65c2b505621bcaa60c897000d52e6323864925c20042a40c39908e611e4a408ad50886121c37a944317ed520600d9449296e390c3d58baea88712541cc53d38dea4f4a5b5c3df16d53de6175942c95fb4d24a404443873211e400b80270bbe149c1c986f515fa2ccc8c7960f0f0650ac00886490302110c93e885100ba0a1c141862127923de438b8f7715aa52dc2fd84872ae2001ca19c89708b60d24a194f77a992)) (q (ReplayFast.packedGroup 6 0x2d32b34c571027e0beca9c8bd9075a597e322826b00193e6e34b82f91f35596e4d18ea509f64b6ab28c2fb2a71593e3cd84a30d99591610a8344ac771094211838eac732f6c52355a18d2a140cad0562da132286ab13c03f045557b60428087087d1a160068684a7bf56cc77293deabd343b443155e7936a17044e055b3874e0e9409b95b2a1a720fc86950338c46299c4f4862f2066298aaf1d03313dd574e1af82eb095e12ac9ba87af2b8d267e34a899eab8307f43ce9234ab67099403146d3806600c4369520d969a4c4a470c4fb0a591d8e1e6920c8b1b0a144704537891a1d8c34e446d8a6e163423684a4ab4b02ec186c3c5061955ae076953d895600eaa79d3750681331698394a119ad30ee1ac835b13c130265268d9b14a517a637a8cc4899f13eca2b40d981b2133ca798c3b159a530c2f4871d1729133e61d8acd1576036408c8a6115923024344876b099e1b0c988953c98131c7461d8ac915762b0c3c28a610dea2864166956b1dce3022ab5cc3b14c22b245668abb2a7b4abc5195311aa7a569261dc0d90232530c2f493110d121dac3618c3b156e2b14523878b2ad6077c0f4927d169a13eca2b9576aad7291cae095b32ad60002ae0d577148d56ce1f395a583da2d345af553d85221dac34481e521da13ec93e552faae6528a988c71d2621520e02f9456a62330ec06c931129e628bc2f494c329065482988cc3b0bd2291c60894c32aed30ee06c8c3b262253ce175835f07ce0c9435b81ed26532d34431531198760bac06c86f526221aa43ba86b71d2e46fc1a4836326514c4661d8c0981b230248768617112e217281eca37204344b45264c3b8e3a30ea796d627143530ee2f494c31ee655cc462c001143623145004c09912e406a2f4c0d9099e2f5c1f081370bd120561fe89c6874740f489695b30c5e293a10ec403138d036638e80d91e5a3db456694c30dea087461d86892ca62a1c37a83a2843b28645678ac915761bd4561950d29e61e1469e8a6106be408454387851c9e51a410e8c0881b30464ad295c101b20bac1b0953c81b32054ae08ab7298604645658f2d148e2b143c595a5293228bcae9952f150627544ca8951290e21c482480d926220ef476653118d121d1c3b0875f0d8622840ef81e902964c4493e55d386ce55daa97c5712b8256943448815156e2b143c58f2d148e521c08c94c310e244b443783fd14ba188c3d795d32a5e3cdc11f9544aba71a242818d931aba57462fc815d21c15706ad28689102a2b2ca618f2d148e4a645179653156e2b143c594872c2a21baad2c71d102a2b2c796948729865692ad7c0d31a9156965239299145e28545628abf0e962adc3c586f51a7a29741af90212b0734e4af94815a2921c7440a553d83d61a2486b86c2902b54f4a6186f5102620541a4902115a955be06f8036aad30bac36183290d161a34a8a55658d6e1db48df55618cfa1b32a9ecf2d2986526438e80010dea1c74ae8544780fe51ec1069446aa6716c426485aaaa5f0bd4ab29088aa5348cc57a55258af21fbaa7bc6891bc9536e2bc8df8a92715c434486c30fde264c0db82f71666258aa3dc1bb00fd48ce1a9835d13c5408617585711bca1a2c34686ad2a2a4efa08cc6b502313cb637a84cf0d521adca3d876d21c21dbc09b94cd24620bcca6194930e8e48cc8108acd15963cb45175021a986524ca4c90212bc5533696d9382a0435264ab481370e8e530c41994cd0c463ab41d587332041533609b85f50e561ccc72c83fd2a4948cea4c94cd159a48cc56554cd95aa53daa49c13705da470cabe83ab29261ccc31190209e5b3cb452e5021a3d217dc3f6857707560e9c13683fd204254caa49d3130bea1fb439983aaa8f7133c35494c30dea48c4a9e8abf159a2b1469c8d30a85b0d1c19f83692c994e0e179938287b3017487483d9027e50b29e9c50723d13feea948b4499b7336ca6b4f11873e13f42fc43978d120a44a36839716bd2ef64c9873e8bd3406c4bf8896899f17a426793e3169a0f7c80d889708221fac5de94cc8bd3133c01386c31ff63c4426780270d8617b44c993e3169a0a440f1901b164a225c2f48962a4271094a494f11899e009c3618f111ff707a47fd4f11899e009c36186f51e22078c7fdcb4d27c53c4636185ed1326530c0f7829120362c9444b95730bd23fec47345e9932607bc1488b250aee2c142f48415082600426fec2f9075a0af409e800e964b0bec6fe45ed98ba07b45a645e983de0a444c98b24899f009c37a84cf0d124f4c9098f11231e4f2427d85ed0a06258c17d947b0bd2470c1d3547ba8fa06341c753d38d120be44d1826d187213ec280873f03c6018c3da813728fa428a788cf110aee15e44b14f119b263c444b15213899e1a24a6180270dea4f4c17686c303ca54bc5cc45e9a31e4f2428185ed0bd2177c27d90a3242659c29e9d49929861bd440984cf0d1248c456a4f1185f604fca9c8b450bf251b4a3e84fb0a02018c9e9800c9b27140c242873d0a9a4f2261cc9a304da0714280873f05721ed2267d4c30dea133c5668f6d28f2204a267d43b298651ec6c995610fd20bb460895830d5a1a3434587e9229230e41a488c9238a0184267807700e601d44b7871d29b5364ea1d94c32ac251ec01386c303ca07b4176943b1b262b145658abf0e963c442bc83989e23) (q (ReplayFast.packedGroup 6 0x1d2441d878b13aa26544a88b770ea63a0443887bd039e0a8c832894280a3479455b8ac5023e27e493d8a2f00e2530c37a8aa1098e2c64849805114e2052c3a3878b13aa26549608a47290615a426bc67309ad520e09087bd0cb6276a960c1372705424e562889714ba5b0c838cb190c3240ce5a98860898f479455b8ac50f1601c4a61903327c6291c26396a889af2ddc14f869c898f40cc960807127c6520c2b8802700e241c45d084fb11c217dc26384d721254b068f28ac5156e01c4a61889714ba4b04b6496c2a067047c8f28027156e2b143c5927b00e2036439094c30c2e2d3430c80cf2c222e8416a90332cfa291cb4196a99a720482b41c5712b42258cb38c57105ee03b4a9985e1015958468f28ac5156e01c4a61889714ba35e4b6151e5823e49eca6186f52c224792b1fc8b111d9584637a94c3023e33b46cdd5e313d2366c4f755e38b8e171453351e5945247944f955d78ae217cca9980a32181560e84a855f0a861cf2a72ca250b8e278a8b7c265164935e630b92d510bd30265a6885505aa117208fcd79023e2afc41d8ab72986560c2e58d050c463c1208fcd79156e2b143c580711812530c08f8d3922de1dc458c8121148e04dca66516f81b21c840388d39156e2b143c594c3004e048452393e320670f5c5a682d52ce25a0c34a8d92824320fc437411f81b21c840388c0906fe010c2b885cb024203642e585711af21c840388c0906fe010c93d8027023e40cc06c872100e249ec6048d79004e218c08fc5712b42172c1bf80430c2e2d345d082d52cfa258c070811d023e3afc0d08bd9224725740064d79a98635e48b741218ee22c6430c81a30242047c0ac8bd9224545be54d86f52d8940ce1eb8ba107d613ec2fb95d7225604726bcd4c31af240cc56a8ceca06703cc37a916f1b3629b48198d04a2df2a7468286232bc535e6a6186f5163603640388c091af20f5c5d083e907d6014430b84fb004e14b4263855d27921fa4b0885f7212744ac2d64d7981b21c840388c0906fe010c6bc90930ee22c640d18ced0242047c0ac8ad517b215c4891c55f0bee17cc1fa916ea12735e4838c86300e135e606c872100e23024a6186f5169a1dcc16a967d1d1603643908c09008615c46bc80e71e0a0684a724c09a98641c46048abf1076424c2e59582a12730248388abf156e530c8498d050ae25852849cc0920e22afc55b94c31a0a188c7fc9614981349eca6186f52246530c93d86f52d521bd484986f5255e3022838c071298641c455b8ac514ba58fc44b96c316a65b22b61c78b2d855b2696a96c78c2e2172b1fc071112e4b0458c861910c14b0642f8070a0e349ec03894c30dea58fc96090711632058489180d90e42010c93d94c30dea33b4afb85b31ae541c644b907110ba01c2960d27b29864b02b5fc4fb25a958fe8388071112e2182891ca57224628a2afbd5f7255e58faafbca1f191a2882ac7cb1910c54b0637a96a8a0e349ec03880d90e42530c37a8b4d2b1e5afc1ef828d2582010c8388244a5bf295c1a78a28a0e357dc96f907114ae44b452056bf80e2225c30c8798ad6315243da52dfa0b24b7c83555f7ad622a7aac7c071112e2d3430c82910f314ce62b896aca4f749ec03880d90e421bd499c83e72d7e218c66b87472b1d4ce606c872124f62adc562878b00e2530c37a8a5d267257dc1ee96c3a25a291aafbcac5157e1d2466b958f956e19cc6e75339912e49aa93dc07101b21c8437a95f72672506c1f396bf10c649ec66b533980e257dc06c872129861bd474593392b1e0dcc2b896c12d8619cc54d96c59b3629aab60c3e7064a0cb417796c0ad870f9cac7886324f71d1c93d56c187ce218c3b88b190ee63b7c06295d70a06360a76fc1371dbe4932ac7c37307ce2d3430c81e72b1d4ce61f396bf05d64ce2b5fc617169a5af60f39454abef036437a95f72986570ab5dcd5d00be57a41f78325065608e40628159123217d434b873303894ce643193392d73031c58c55f780e2225c06c872124d615c4b5c8e7110ba218473983dd21da2dc4afb56b98c2e2d3487696b783ce335ab5ac55f09b959862b882eb1ff236ec7f786410c8a01ba935d26b235d01c6b308aa501b252a4a6186f500e15ace55185c713f55ac66cd8a6ead5f432c54f53a7a89612ac1b387af1956592a100c201274d5ab62bb857926015aae13681c4acc30364a5494c32d562ad45538ab914d6598454d56abad562aac54c8d8b14d15aae37a96a7294e432c6cd8a9ead53296c8918a2ca9fb057c0b083269d373a6ca7e56a794de432c53956a59502432c54256a3992228cab50cc9114315a7e0f881b9036a59d2826c2f920995a7617c83aaa0530634814569b9a422a0ab4cc2b3074d5a5e013852c9a5f17c469785f4ad2b09741d2569380224342b48c013019153766b894dcad1f16cc569568da106293a05ec19b01795a2e1b38cab0f5e5512b44ca3d05c22892655c2f51955416e82d8a1aa9cb2574a725687a5b656cab42c2eb067d5a0e1328b252cfa258ab40c0770a0d59fe4248d292c3d4d9e00b869526cd59f60ed8263052d59ee5208bdb14ad59e627d89a2acef13ec0b38062aa7325cc3058966a4830beca9c9241001959d6926967389f61d0a926c2ed249a018ab38c7e90bc6569ab37d0ed10c159b6a9980d101ce24bc4fc566b84ca) (ReplayFast.packedGroup 6 0x90c02887210d2a22244b183fd212d575e67a80bb09ad425e52e8aa1148e425c9ae968f145e0e3c0d3905f0a0227e42fc836d01be516475d55cf8fd2178cae1cb5d1e714c5620f8421071d3a2e1218aad158a2b2c3ac8a4710722cb6a6285e9ad8a29c216dd4492d35090e74585e90486046416d87e9165a5bdc901949b169a4c5495881e528fe1ec2a4dc77703c61b0a596c2db0ae21fb43f48e8b00a217a4121811911024c5467b949b2b862f5c35b877510ae2cb419585f51ad2031c84a854525d1570e2bc85770fda1fa443186c303ca0c74a6f549b8af215dc58d4cf7969a21540f686c2997329045228a430f0a50d216dce8b00a217a412182db2dee33dc73885f30be221ec2a48deb262a526c65c815b2b9d54ee2f995d729370bac596531580a23a2c1219315291a006c37a9628a86b526c5224cf79d16185c5a685e905b65bdc1218cf71bca0bac0f683ed0d160cac97d94590bf133de0288e8b0bd2090c16d948d262a185c30c8cf715aa1bd4a1a4cf78dea3c1467b85b309921b64b299434a9b3293450e8da313cd4bee2a48506965b218c5eb86b725f50b6e98a8e8b05b617cc02885e90486454c56b85f10dea4d74b478c5929b22cfc3f786a910c643040518b2d2399536670e955100be141a98ac71d04854bee0ac832aa5072a740cd89f49c1707acabc42db9d1617a4028824302321c7413bcb4d0eee186430b948d26ba5a3c440931505b621646cd82772aa2382a8a9c05122a64bec2f892832a654bee02891530c3254cc89585f925073a64b4780ed0672316459f803684871bd4ae18242a4f70774b7d52038af215dca69920296375a3c58d803700722ed258dc3610fda1fa40ee820325f5090e2f482432dee1c847458051163617cc2f885491f161ec49aa928329b232e493d8e1ca50754ec2f885f300361bd4a99912b00be4a0c2834b1b848617a474580510dea3ddcb6986190c2e006c37a8f05163633dab8bca9f14de296c516892f13ed5c564468880ae270fb4b5b5711946e51442c242438bd23a2c02882432e1b5c342f9570f936e293ab86d35d1b4243040a0927b9ce6218a121ce8b0036014437a824310aa49ea121c05104865a3e216888884873a2c30c86170bd20144121935d2629454e8a98e9884873a2c30c82431b3701ec00a84fd028217e2121c6f50bd21c8474580511102216403d80270c322d3400d95510fde35c434c8141038606e42fc8297212a1514121968f09b917a67458d9b0e421dac34481190d864c44ab985e8ae172d7c2f996e58522056c03145e99d16366c3908051291a1a243b581190d864c442f44d9b8e3a366aafec4fb1a5d42e62b883612dca5ab211fc7a5047e2c6439585f50262056c85c887b10c108fe3d387a510ba218c43d8e611c5243bc01b95fd047d5c2637a9438adeb562c39a96f481d754ccb8480eb21dd2b4e00d8ad2ae13568401b9532aaaf1fac39a95571c515c1e44680f8ae0b57a427d873cab87006c2b895c2ae071fa45a685e31335425e935970111122c5c216842f00de43bc5da4d9b80361bd456990971b355c065a688592d6d5bfe1b180f0a56315e43f6854929a617d40f292b0adfb528428356fba56251fc2fa85490f615be62a68549090a01dab7bc07b00f21ec2b7ac5f92bbe5802786c7a51e194a0e2558b1b2b2d3c162a692829d17006c37a93491d164d2437a801b102616cc7828d9a9c5b028c71685f90a3a17ca974c5d125d150b6344842f110a2264b7a87ed0aee15e472b84bd00e6174402284dd212a157c3b685230d8606cca1656f58d121fbc9d696f39aba2d24ae856f1850a2ccaae8c5031aba57449b356ef83d24092ac2d6eb00a13c0e2b89585095e432478155b9abc256e403a558580a215c4440958511315b4e00d8e8aab0b3a64b699532aa035614a809602addb14044cd56eba66e222213bd0250d8609dc14b56e7adce22128f2c88505764792b74c5011e7149ee93d8ad2adcf0aec2b891532a662c2c94190eeadcb503407182eb1c515b8e59c828707ed5b86aaf96df909221348988759076e296a887c00d001e443c47f56dd86e60774196555b86e6556a689cab5154e2904b1787591a252d7627d8b5cadb71ec44444cf7aa66565c89584ab19ed5b661b393ad067d5b5e20f84211ea15b5616a845aabf7006cafd56d3883e454c87754a580365292b68c05f0a5634bab67ca73150a3504518567b885601ccb28c5792ca156b653595752cf505ee0bd81572b595b360ad83f6ad9714742fc521780361bd490b42778d1a09dab64c68928fa1cfc42886c2ad8b2124b61c60b15415aa66488a14ad07298c53c91f915095846007801111fd4d2ea058ac0a62b56b40088cf6a58310b4441527b8b662b54acb85710c8643e42d551e5885e3d428a9c643031254ca84bc5b3212d272ea5889cb2c3e5004a0587510a7629348fc8a52a12f3c1456a509388523e6c03a5065aac6454a0a9c6950a06054a39dc7e9027e1cec59245e9803617a24cfc853109620e4b0f49438c8622023a9c4210c92221a263c577133d0a8e54296172696293a14fc8df17b625ba08fc42b292a0044006897281c3038401b40d990fa4aec2fc405180a2425a038c0b3053d014606c8f77298603640288aad0dea4c52028d1e5158a014455f811f13f249ec5178ab729861bd45388d051542))))) (q (q (q (ReplayFast.packedGroup 6 0x2912745c43715562aa454c8e3114f510de86584371579341e4338d07112a342e2f4836521f615e42bb8cf922d206ccb254d0786ee219c2f485790aee592c6838cf9036645a2683c5770af20bac1bb8e57135e14046838aab153214d453d4d0785d6219ca43880b2d4a432c54f94851c7e0ff43c1930f219933de41f87e6984b0b84b244bf7836600e258dca3f280255724d7c2eb26ea571a3a9d61f2c8117a61b28f6b05d63e243f791cd0d2a554a29ed6a3143110de1758cef138e07e41fe90cc873341cc67c427b89e634ba13bc5b714dd044644081111109090e3ba96c682775bdc3a941119e0a3e2a075c243022203ac09d423f8be249fc2fc413b958a2afc565874b148e210c9a485e881d703ac38e824301d60144a468a5d02222a8408c8a47158a285409d823f2dee09dcb738f052a6638b4953827b145e33dca9d427b859a0ec4073899713f109deb7b8a71291a29745238abf158a09dc7c58deb04f628bc6f282eb254e38b41a3427b956e210c33d81da84ef2854523807d0a9a15242a185f10bf24ba430c912b028238740098215239a0d1c1b183fd1fba28ba11fc243142a04ec0758051291a29740888a4702322b14946915326ba09dcb1485f30be213f4aa894590a7a15143f792e90d5a3f74aa48a2e8277090c56280eb00a2523452e8111148e04643f487ed0af215dc4b1949b02762224946968f04e63f7451781e5073207143ba8331237d04ee07581190fd215dc121857912c6526c5a68a710ae21fb4028948d156e044455f8a47108619ecb7b813b256228bc0edc2e110060b6a09dd6f70232526c5a687b11f1a1adc0f288631cc243046b4411181d6046412180510d1204443b58f0d0d864c4409d899316661cfc3a187a709f6524c1c784bd085e4eb43f785792b06258c97481b301c60d1a09dc6890ed61b0cb7781df169a4d9c4b1927d0af213ecb85411181d604641218051022215c411f95850f4a1e9ca16838e8223090c075811900a204446ae8b170be617c427d81db0f4e0e3c09d813104f5076e02881110be213ec2f98b171aba076c12180eb0d1256e48708131086e0e3a14bc60b2b21044612180eb00a2044456587a50f4e0e3c2fd86892de6562cac8411183b603ac3448119048601445ae823f1e060a5c21b838f1e9a108486486212de605a40b1815d097a116c0c792e9021e044426e4437883e2222180d59115950a5e28093f4847f1c7407541db81d604641218051047e1e943d3838f03b635742f985f1027604c427d827b92c6018c0f19024847f090c52e8acb01d61a2452380512692076c6ae8b170be617c427d853b0e8e56e20edd34904862b2c2fd85dc81d7090c0ed80eb159629c4b618b1a81d703ac6ef805083b703ac02897071d1503ae14b872104862ab45238ac5156e1bd452e80eb157e5bdcaeb823f0fd215843f685710af2480c7bb944915aa076c13d927b145d09ee3398d0a83b715e42b887ed0ac21fa45a68bf703b651fc101960925f24b9211fc24301d61bd45628a470e4229745508aad157e1d2442182972dee1e0c55b899512a208fc2f985f1024651642a48f7714e21ec414c8b770f7e1ef40e3827b060255e45174301a01e100421b89af20ed08fe0758243158a291c3908a5d2bae2d34b898243148e29740758a2f05c229c47bb8aa1155a2afc4218ab70ce6341cb3682da81d7090c14b872100a21e943d3830101d61fa43f685770ae215e44b18b2d047e49ac43d90b8965b2d342f187732bbd03ae1808243052e01443d387a5071e2adc556867301d649ac7b5960110aa5672075c0eb04860a5c02887a70f4a0e3c55b8721165a30943d387a52aae0e3a612ca83145e2ab44ea89950dea17ec5388ad52ba903ae1808243052e01443d387a5071e1e0c55b8aad0ce61bd43a3802720623dac0759449184a58066ae96010be5567602880270f4a1e9c7b580eb28920e3c3c18ab70dea30965a68c252de940c6121829700a21e9c3d2838f060228bc5968ab70e4240c452382e1155a200433982db14e140c63d387a5071e40c4aabcd5d0be6493c0c193ad1c5140c63e98aad0e8e009c33986190f4e1e941c787830dea10bcaab87ef275a309661284c6965b03bca994301848629745568a47158a2b2ca628300852f090c0289031052e5c545568ac5157e1d245238843165a2b2a58dcac5157e5314ace429784862ab48188abf156e291c339872100a20a5c2b085770ae215e47bb94491a162c6c5174bf794e23ddc5568ac5157e1d244ea89950bf62d3430c885917ee076c5908a2f16ee1614769c0bb00e10a5e0288243148e2b148188a5d2bae5c341218ac5148e1c848188a5d2bae2d34b898243145e0144b1482430dea2b14523903114ba575c538861905c22ab44008abf0e922adc421867300a2366c14b82db1d3254cc19c8e96852f2d343c286991102070c0dc885510b23b4c14b55d7955a2afc3a48acb298a14ea818c72104860144745970720621fa43f685770af25c0c4b195d72e0a0774b5d8b18abaf22241fe970714ba2a845238a2f20be27e402196290fd201f428096ed05b21d14987836d10a20912818c24300a240c458b9628abab3ddc67a80b32bad56e6aea95b9071d575e7bb95d6ac534d74b47838ea0633a2c5a687730486014481896ed04be4d741c750319d162d343b990310c32) (ReplayFast.packedGroup 6 0x3c7c41284dca88f295497fd0a5140549dea238a2c9e3f0e6421b80eb11162214593962319163f348688f8b0a924a5430b96c70fc2506cb7383fd0f061bd4a3092771e3e28a497f8a569e3f10dc0758399164e1e0c445962319163f34868888507fa51847c58549252a185cb63941b2dce1bd493b8a291536295c78f89f2a4ef5b3c4079276ad9f29ec5108a07214a29fab63cda12cd949de3f085f9198245a2923ca2713fe39e450e50d1910a10bc15d83fd24ee1e94923939921a20454b5ad05f2315322e1cc843701d6222c4428b2718f6322c63e80f908423e2c2a48543252a2d3442d828f2d6a20941c1804509ba5b1664385771b355ad641584650b9e0692b36c0150af24bec2fc5623873210dc075888b110a2c9c9358f8b0a924a5430b956921da335c21b80eb0732222c9358b27110a3e2c2a492952ad243ec1b28cf8a52b222c442885d1ce64a52ab4c617169a43b4149885e873303ac38c8398aa6703b48e654dfa036090c87653418e3604641b282eb2cda15e42bb94df05d607948a293412ad2031c5eb43179466286418b89fc873303ac38f8398a9db295451f8a2715622a6483389f0a4ff28a454d89f314ae587482f4c09969a186430b836f18f62e8416a8c0908ca106c0d24399ad6a0e6407584370dea34cc2b895330b9203b411f85a908f6151401d82f51d2e1a5c93f4d33a81e39246998cb3286b00045204cb39a66561cb1192652baa0004a7d8929135a28e4a28896d140253b451e8a350f1618bc2da82cd0b1e128cb628cb3075e218c3a3943499670b341a596c70c1a182465956c7859a0d2c3178e4b23321234659cc9108761d7465956c5869618bc2fd8b4d1c9635548cc8279091a22dc4579626ac4734ccb118a332d8728648528ac2ac4757540009623214a2802b5ac0eb0e3e2ad41cc843701d629145558a2d1426324433c874718f6296a724ca3f144e2ac472482a09a6720043ff8a1e87335ad46998abb01d610dc52096a314ae0d941cc915d2846304464f56bb907e313a699c0eb0e3e34ca470c8e12bd15ad638f80eaa52b51dc697527f8a0e017c30b912b0be5027e1499295013e0c92699d27f01d610dc1cc8d332d690e6617580eb06ca15c474b83992a6608fc0dc848325c934ce9f096a3281e5aec51c8a4b147a34cc52156bba81e5aecb61912d14315b0eb61912d15615b0e89696c2a4471d2491156c3a6fe2b0ab5dd40f298e29841d18a58ad6b03ac21b96a324fe29145648a5b1016304489656a385d60d9463d889118ae14ac8df8293169949fe075843724fe49ac410915da4ca49ac17585e90fd215e42bb915d12321dc458c8857237e0c9c0d980c722d159b638d83650d523792b24cab92c92290204fc09f01915926b178cb6ac2732ec54d443781d61c6421b9611957229ac3fd8d12886f03ac38c8436a42b485453f56098056279293bc88511023f8493b5607944a442c50e55d79592202cadc55d59436460451955d3847e0d12ae7cd29146550b66488a04886f50b4075843720622c6a9f4c00d11fd4196216889c96371c7c9f482c3a9ce2c6c38f94e70dea0b0c3ac9065140228d48718a1a858729145098a2d0586296a832c75920c950b6075871f28595676b0c9602aaa316c49bc8036a83b5074405955129f15076a7395b92a323c0cace941cab733dcc56455b5895e12ac283823eab3b432c94cd299144d562e563878b159d5616555878b1561557e03d9606aabb29245678aa313f6297c51895b520bd555e2958780aaa32b24a0ed41d156154eeb6789faa93b28cca49ca75150e521e6a089fca88f2a045378d4113ed50b621b94e701d6559c405940f14ea2ac450c8a3320e632744fe46538d1a194a9fac03b00ee5ad29f0cc110f0a2b0a354c6ad0d5255a221bc0eb0e3210da70ec15d1c393a6e38d83651d354be600794b49d370bac08c86892aca3794ab485790aee0794a6f4e8b85de451221bc0eb0e3e10dc5578ac71d163a6c567878b29f215c407585c90b52436e24e90da87330d941cc44379d163a6c781843715562ac4405878b1d362ac42b880eb0b9254cc2d4912d01de574c52a4e9b81d61c7c2b880eb0b9254cc2d48e9b047e12bc25590f90fde223c41092e50d2e5bf4a4e52e5aaa63c9221bc0eb0e3e3a2c93f857101d617242d495330dea10dc07795d327c149fe2b885e901d53c0e7818a4aa2bb0baca238b81219a0624a3e84309d1703ac37a8e8b0e3e285c93f915d20622b1c560878520f24ac669e8a5ea4ff3a2c075915d0bd21fa42bc857712d649ec03d87a50a023c34b6896e8a4f70bac1b2947317ba4334ae381b301c633e28aeca85101e3d365638acf284a521c6274e8b9e9a3a2c5218a37147e47e451e4e8b81d63a2c8078f4d27e640c44e55153950229bc4c58a9e9e9b03ac38f8f4ca1730034b08500fa7e6403c5584f4da7e603ac85c8a45147228dc51e961f0b6a28fc1b2856f1e9a5c4285cce8b27e603ac85c8ab1280240c4aaf50b981d64fcc745900f0dea17a481891530aee15e43f4883927e645743ac927b1416294c85c8966a4f7182cb6f515d90724fccb0c96dea2a715dc2bc87e914de281452689730eb242e669e87831112573c21794730a025ba402f8d2ea063223c63b500f90722b2453a915d15493d360e380af1a193a2e07586f50e3e341c7454f03ac26)) (q (ReplayFast.packedGroup 6 0x17ec075836f105a172478f940f288253c4b578c11225a294c52c8a4f0c5e341452b573594b65cce2019460ad5f27f45198e6514c156d62b886bf0d1617242d585a9095e5aba94ac5ab2b6a16a210ec399066e03ac5cd96cd1f9220a4413836f252a217473888610fda15e42b882951cc20fc4a07815b29f656e46b4807b00fa10c40788347043a07e45208a0114861bfc67752958bf61724a0794fb1e3e0876a07800129e2200c5148a1d043a28aa868d4810b92503a18bc31715610e6619b80eb111620a41b28337111603ac6ef8fc921a20cdc4458885164e10bc58580eb10524c241b78fc91bbe209c2e483fd1f16150c26f8487252a0e642fd927719165ccc78fca371e3e28f2b99c88b110a0ff4b999735144a278c50e891b13fd5cd61e089e72d8b3f744f05295964e152494a86192d895cce44588852e630ff4b984c8b99162882b98ca67149a287c82f89e8ade715dc2fc46d58dfe1b52b57d731047d344ea848a732d5e28c219bd6f3066e15c468980eb0b9216ac2d484af095608fcb988689065e1fbab98ce2d198e141c1209144ac17582c53a56f3866e3cac6894ea98d7a3aa4242445583d6335c22a824eac1729845198acf14965bec4fe51458a3e1af219bc0eb066e45141bb91a1281e582c0758d13228a0cdc1bb92632de6585c4688a810ff65c34a7b972f994229fab79c0eb1a26451419b96f311a243361bb91a11ece5c34a7b8c112e5a38fc54e8a9b05d6503c1bb948507fa2f0486691f703f207ac59e86ff14155bce0758d13228a0cdc931837723423d9cb6fc8d10ff65c34a7b9724a4c70ddc8d08f67281e29ac533926314c5502e0f58cd6a38307948e0532583d64a6c360849526493b5e29386bc866f45140758b9b111e503cb0583372bca288219bcd1311a245140758b9b111e0cdc5128a3320d638fa19bc337146e28f4b0f96de866f45140758d131736223c7b3940f06d6542400096ad2e523b5c34496f30fde26fc17a8f41066e00d4226824c9daf3044b9683bd196e3b5ca05572d9c7e2a7a931ca7524c629bab95c7951c4d5ca65528a751f6a28cab93d26714855c96552950d1a215c8ea2889db1435499e3178b28a28b344c93380eb2289499e9338a5f149228c4a848a7301d65abc41697231ccb0ec473257238b9e27eab8fd4b11b615b9641c971ea603583c4288742a4cf03ac9809267186f173c61b5267a6020d94175970d2dca499c2f95641946e299c5318a4d1a2a29d2980d3012c821d4ea848752ac835424980940f01d60004b20971d8b9e1abab20d50929e25c74b2096892ac6294c8548a24ac83182cb20571d93de442c4f354f194ce293453a8a1f20ce27a2980d4f1260158261be8c40a9e303ac8a28d12a6034c0451b8a35147a344c50d88d12c114c0668980eb228a558c98088d12e461fa42bc857729e25c745fb91692612434441190f309321aecac18f0d097a138ab8ed5092e395c8eb9186892de61fbc16f908905ea0bdc4858be712115c8eab194f1aa1251928a2c36505d631048a296e52e1a53dca785301949a0edc5378a671a264c045f6837106de5602980ca4d076e29bc68985cf2e4615e42bb97212602208c868d0d111014c0653393012b015c8eb9086892de61fbc17a82f712e55c865269509076e5192b8fc7fb2c795c7635f8747133d53c62f985f91692147431092970efe059c19387eb05e253c435e57198d161af2b88c38518815b361b288289ccb0b848544d139a2640c4732562394d2287c7988a049ccb4fcc7328a732c465abc1b28a30ad5f297c5248ca306e227ea651c3b105c20d2465156239cca297c075882d0b9e27ecb118a4914620ec41708a7327e642a2732ce6506ca03ac41685cf1cca588e0758d8d05d65c34b6696e524cf17e45a4851d252e499c310559d948229ac52b8a292df627caab3c839161939967328a9921aa2a7c5298b0d1449399673288392262587c51a8dd9143539969f997131cc90c1618285849a274fcc689836b2b5a0d941b7941c9a273d3468988952c453d365518a9915365abc5524d13a7e63d346898ab89e9b3d34b88940ea74f182c4ed4f4da7e63d34ab3959d2b1629249d38acf284a0482acecf4d1e0656745648ab12bfe28caaced6a70c163c0c9f98f452b394e9e2b885c90b5616a49d380ef095e12ac20c892a9e9b5c447a68f031ece403cb8a971b2d4a5c64317970d05d65214af983fd1aba3dac1a085f30146592ab8dd5851c7e29eab8cc2eb2e2a5c345a495571e06403c7b396a50c5e5214af983fd1a0e3dac9b383412aa608fc28e955aae2b03ac75556a7ad4e29a2b89c60b2c7956b6ad68ab8adcb5c2c193832929425b92b88c0eb1b195b3617585f30fde5c2c9df83271f12079cb66570d85d615e42bb916917ee31fab85c09d02b20322b81c2df0fca5bd2b7ecd490b215b7eb6f8a38adf70b845f356f5963e0c9ab77cd5513f55b9e51c8a37147a5b7e6aa89e4ad8f2f6c526562381d620a2a22ca670fc2289278fd4511436276c4f243999116090c80d8885164e39c442e85770ed62f5c97d8f8b02b65112075c0eb0e320e62645ca3914f2293c82f89ea873303ac38f83988fc329e46a089ee886f29345298d5513cd0e666458399086e03ac593888b2c4622142178fcd161601148688f8b0a92150c94a86172d8e1f842fc8577190e) (q (ReplayFast.packedGroup 6 0x397e2e78e5e88ab0d7c22a55438fa25c0a604c8911811267e423899ea7eb00d49fa53f790ce4fdaa93d3f12a4d54cea84960c98e3006c6384f859f0a58d29f3c7fd27cd46f60f591bc8c7b203431e4cb38b6a32ca9eec2f72a651aa634386a8935f0d7c4d74d4d803635326cfc7eb1b3d4b2641a92c8a63f104c9ee44c185da130295fc01b2c612e5600d8b94925700444954c138f56304a403c079100d216e42d931ea48716cc92152a580c24a926dfc64b1b7d4a4e02e9292a1cf0bb48734d7b85fa35ea576c01b15d93d1695f8f448f3b202c3ce50a9900642a2887c011221d550620d96d8a9ff2034b274b05a9a62c12a68c6fb2b8114de3fc85368ec71ff43b14fc78ffe3f1a785c0611e15526e0c69542a87f006ca1f54978aee586aa42c2f9292d24be2e1892ea3db1fec8f652818c864a0210cc01b04310c4e406831291c7006c4714f9d84263e726bac01b1ae932a600d8ca88777200c1dd548386c65982849c7a721254f8636393e0a8ff15dcad046d98fd21b629e7d5411ab94bb617792ec9c0f006c703537d8fea37525dfc01b177d34763498d1ca4a31a1c928525986ce4f3a661c6f9198548ae3469258991b006c64651d585d647525d4c01b1751356e00d922a889f113c6ad490f8036243a801c2132005385e00d8e169adb006c6b648198036206240bc01b102d2d9e00d8b6695df006c577525f8d1a526a8d8c7e928fd465e1af94d0a27301f492f4e7790ce39da84bc87f26f9419e2d19196a02711d489c4f17852a46c2393c8a111662bfc393889a8817102c70acddf15991cbe1bf8e148cc30ee424844ef8cc210fa238c085010e110219bc76b20c105ee19b803d15aa03ac55b8a7115422a0c5178a5d1c92200c17083b11cca27e4397817b196613bc338867308e22ab2659c803202505ee51783491fda28540218cb302f615e417b80df06820d0c1fe842f085a01bc78b87a50c32425a0bdc9630d2a15dc6ae85030c322d342fc823f163203346cd825f02f63aea659ccab040610b49ac4bdf832a1984b7e4af38c6223d60ca86688e4f1e3c0ff86ce89df1c8c1d882e114e2200c2e980710d1211c63b5872680e32b141d882e114e2200c5418ab713aa26544a88add155a01c4059831080e30ec417088030ac60c4459881d7039e01c4238875b09ad11c645988f5113612842388b8b09dd1cbe01e8bdf14e10cde01e8cb3007a1cbc19b8af3007a4d2456a906714ae45a65888a5aa0cf00f419b934915aa419c514915d962228b2833c03d2692419a397ca7115421cbc517479d880a1e7443b5067869e3752724d44914ba2b34b0a90829967291c51e8a39146a2dcc50d4bdf945e200c55b8abf0cf6210ca2482e12d352bce53c8a5329fe2892397cfb515950cde538821d94ce298c5268b73143d00f6075821d066e00f21ccc78b10162bca19bc5710b9216ac416823f212a0cdc1fa930920690cde344832f1d2d00f6075803d186e00f40758337043a341493583990e5d23869349082807b238419b821d01d600f4468877b8d121dac35e84992b06121c3bd93f1146e28e44f28a1b10062f7a3bdc76b0d121af424c8bb10d7e125493289bf17ee32cc3f7916926120dbc411899309c61dec2a690ea99670bd4844890b1212419c4b3403d87320cdca0780eb288200f4b8e8e492b7250d437b8cb2807b51044708399066e0874932940f01d600f45208a6b14ae28a473289f2807b257ca7693f10dee32cc1b796ad21a228dc51e8a3928a228d44f28a1b0c5e066c05c834d13b6163c2fd849d0be242541fa84df007a0412868c78b225a294cb9c8a4e92bf5cd452248e181d60cdc10e895f1a0a30dc4704d058d121dac98886be91c30e6419b821d12be49ac397c36505d65c348ae87ef2e0217c484a83f50e5e23824afc399066e0874932940f01d653ecb8e90d0843b08741b8971487e3200c690421d9a0a0fc410e85710be65c9c05182411d2e0cbc795421d92be0874a4143a38806322a10ec21d066e22444af8399281e3044a639485074656c2b9cc62f0241257e1cc83f11a0a0cdc10e889101d643441b282eb2e1a47043f785f30d165c2c4af8d0d014607ac8e6573790ae3bbc8764483ae1617ca1f8cd0507e25cdc2b885f30be25c2c1b282eb1f12343474b81dd09061a62b9bc3f11a0a0d94175970d0be617c43f7970b09061a640dc8328a90728f451c8a451c62290a1f8cd05066e087444894830ae217cc2f883f100ba44acb93c5c90b55520e1cc8337043a2244a76940f21a23044a789735290644b43a48a58a9e3290451e97271471520ea0790d129e25cd48968a5714a6279c50e8a4f0dee158ca4143f1a47a218c0ad83f0a47b147c3be4d0581d6341461b923cadcf1ffc67a523d9a0a087419b885510b22d34075923d03da1afc36287e90fd650a4192832b008a208cb8585f9212a331cadac54509c548f6682821d066e03ac91e88590c3255ae1b282eb2e1a1fbc1938d7101913cb65338a631c6229b2682cd0511a2341410e833710aa2d342fd8891073203ac79685712b6a078c94ac5c90b5655ac2d44f2da81e43446088f2d2dce434479694f127e2200c00081e90d8a121c89685810ac6293a868ca75149628cc40196ae9a0b03ac6828f1f86e23aaa682c3370c2e0e6468290d12902503c2b892949a0b0e6419b821d1122) (ReplayFast.packedGroup 6 0x506a467ca431b4249ba30aca7f1b424cb21dfc88f0cf60efc20f88830f4e2b049a58cb6877f0034008800f1ea254e465b41d98c92191c33d86730ce20efc0ec888b0c2a28fc52188cf24dd185630a888b0ce632e482e888b1fc2506a30ac88b0cf619cc338861519ee29644678a5499ef19ec33986712c86233caa389f4919f1dac3d3947d1105185608a9547231507661df867b03b228e452188cf1491076667b867303b2344c55741d985fa3a144c08a9f127a270452981d90c2a5b92742c7cd0fb60bf4b894cf7ac623ed44c08a9f127a270452981d90c2a32da65cc00d0022003c82e88fe877f19cc51b945d14d229bc468948b2a2229ca161c17b058629ac53e8a411006158c17083bf1576503c67b43bf877e191c324888f0872107c4418deb055e0dac5c8834508ba118c0b08f48877f29043118a57077e275e55d940f21050efe52b8a4114d60efcb0088032aea2f6c55c43bf9482295c1d882e114d642a44f942c382f6188c16189d7281e0efc51c8a872d762a021dfc9d7077e292c58d926529e12c6e5228a3d14961e2c71f8a48877f32e42b1880313ae503c17083bf10062c6a1dfd265077d32e64eb940f0c4628dc53796bb14e9275e3238649111e275c407836b083a2e4499688831bd60abc19f834508c60bdc0868f4a93af19243238cb913ae28e49378f87111e0bf44f28e851a6631f40d24e85ac3e35024ebc6470c9232e47c389d69b43107c7cb49d7911e1924323862305fa275c9328c7d1f1e34cc3d891849a6731ec9328bb7111e107c44182af08c611841c08ba107d23c5c0fb851f236217dc6d090c093af4fc44eb8a852c2e32da4ebc88f13ae5b5c4418deb205e0dac74249d785c20ef481780d11f6a27bcb4989d712ba282a65cc88f146e1dec20f8883055e1e9c65c8bb718f631f453487471a6645d60d28f878706173c71b4d3388c60e04a164cb994da29bc17e950914e60ef476c4b1b85c245d48bc8ace923b5794542477b801a0044ae042c385861f243ec940f101e28e452783b10ef65804151477b949e58d453142c382f60bf4161891d0ef62c6c1b88c41148a292451f86f721a234ca58dd60114911dee51e8a37148a0b0c524945105fa27944ed85fb16363dc45258cb914021bfc69987190ef653c265cca4b1ede0dbc99c8cb924de10c42a38cab0bee023c1a08f8729e132e60c6818b20820d049d6850329e12c6e51e8a45146e51444f289db0bf6191c324888b24de21743a391dd1fc2280437f8cb8923b05ecb06880305fa24740008b1b21a3173c021871f1f3e195c0c581811d692c6e40182fd2d5e4344b9a491d82f60b0c48e8b1b1a263aae445905c9a270bf46898c4096370bf4b00837116363aaa48ec17b05861924323960d05c2188cb18888b288e406c1d7891d149e58d685489ea923b222c170891d13ce47744eb8a02923b222c17091dd2c8e42a440182e113de258448e918b13c258d48cc82990dfe0b343c28fdd08021f145e19076ac8f0b8485489f6a88f222cb238a5b022a47747f0944714b1591e44591dd0ea6590eaa389f0ac6b462c7f089f4ac63297caa389faac1b188c537960d2c3758ac53a560d858629cca45960191163f32ae0c00f12e5522e4458a4d0762299c8ee9580a3b31e145365179907e4c8a735c3b121511d4e1d882e1215219e44f042c385fa211c1618a39146a587cb8f8753119f28dc423961f147a28d41e388cf0d1235544f287190ffa0bf482e8c4110f20e144cf87471cd5233e3fe960485871ff4161960122ea5702161c2c3119e234441c87fd22f220e47da8a9f161a2a62161c64705fa29bcb06951111a229bc4238a692c8e1d6437b948b0586173c4178043090e21e427084e523b2559e292855eaa232934324864705fa559c5348689137e3d2cb0d800f05ea51cca8887eeac371c644b9849500224e647fa820706de0d12b06c2fd108e5c82b00c8472c2e2f6c52755c18c462934a2bd08314e9233e17e956305c23ed4467517590720b843fe8d20919f27bc8548a528c27211c4e5440b85aa07a439743bfa98e1f9a188cd5d12c615e4b0041d98cfe19f43398803077e0ec417091750c26200c45988b71136233c0598311062a0d2c0ec417b807a29c44018a47156e512407582fd081619c4339867b155a2afc0bd95b9291a1dac19b80010d7a12640f48b4d28ad56e65508acb0c160ef43ed88031099102e01e8ad514e2291c205817a8177200c05d860d0b09102e5508a830ac62adca2489d512a23ed45658ac52b72523456e8aad2b62102aadccacd2c2a5aeaad8c8031f8e075c45090151c2b02ec2c2440b8ac626544ea840b1716385457f41d78eba075c5bb4e15a13a38520bdc03d148e0bf40bd40259006009202dc80300b504b6407812caa8f200c73240238df6008aa81c8672a054d6e077935aa7bb15c4b8646ab80264f72354c6ab0d51367e17d8d9ea9a31914aa34c13885a304a403c18d100d216e42d8ec4a5270f94949539390165342707c01b1c1d496e17b9392a3ab0bdc92d4bdf87b647524a1c79f12861a3c5e98c2d1102193404582b30e8a51f428f806f24c21bca13ec6fb04f900961a6802480b72f8c02d412d810a2f7a011c02302593aa63458ea889af200426b55a180ba590a76fcedf00c5490609f9240a5df1a4c97752538ffe494aac1c80d189d)))) (q (q (ReplayFast.packedGroup 6 0x3a0c25e807b0a8a14fc69795cd09c9267e935804505d6186442a8859133e0cac7bc970b0af226fc2fc850118f9267e2c68e4b1666121c74190f109c9232e1b08a15155a2b1455b899f157d0b9e07c8071145e2a8456a862305ce0c461748cb91a0e0c44a2c88cb0be6218cb5c93dc9a0f49ac1758b4d10aa2164192858d03c22ccca8a4cb9a4d60bac6868f25064e163434b90ed10ae59ca174d26b2e020ba2173c62315ba2ab45628ab7157e1e143a48cb905ce39e450a4cb98e922adc3c2865b0f790b9e7bb8a8314e2158ca2487e719ea550c05783ef07da343494481dd0d3232e205ec0f900e228bc5238ad513ae2b2c56e8a5d15422adca2482eb017a49ac1738b1b90fa191c3248e4326aa1c8458d83630ba2011463e89bf0fde3d2ca4b4c7d8d2a47bc7414b1ba6aa0bac1a0889d25ca52bc7b242e780e203e4a248ab7148e2a8456a8a5d145e29c44eb8acb15ba2a0c05e856301d60b9c1b1836113f21744022819b0cd217ec6ae8b891d050b9e1758f7714e2348417385fb05d20c444658863064a0c9c58c877303e2031c9ee8f6a91970fbcafe90ec86230bac188842f1ed60d0407193dc85d3357417582e9119651642f985f50af214044b194732b8d232e188842f19550ba6194832703ba0fbc87683112bf90b9e93582eb1eee29c4aa18cf507de43b41f68859015e13ec17383290be234bc916937127b90b9eaa18cf507de43b405784fb065234bc0ee8310817b29c4541895113aa26545628aad1eee158c55f87850e92163c2508d2105d20b9c44d88cb017a18343049205116502f67bb8cf5230602f433449d781f229c45238a5d221a2a824a3c1ed278903e603880f9007a251c54d8a6b14fa290451496a31572275c55d8e852c21275e41c86470c92223c21c841f156a220c3d387290e962aca4a3c9d72d46251c63e8b1b147131f6b518947281e00f43118c7d007a503c31188391a0e2a1c6278a809a0f34cc1bb8d071ace3a16b0487192199359e41c96de9a0f20e4b51940f007a188c8078d6721a2341caf94d67ad463d34807883905d600f47b88f6f06ee4f74b8d90cb2e5a3044a818d071ed60ff43f78bdd0d2a062c8779553011e47dc2a3955b0bee214429587409a675a8c53a96a70e32498a63ecacf2b1604824a3c03d0c8e19244478377083a48ec4a3940c93af00f43118a1b1442203c51689d72d7628ca4ebc03d145a28943238649111e491476a88830f4e28ac4eb8c7d22ea34ca4ebca1f2a12479c51842978f9a1f6c1db911081f300f4311807101f2290452b89d7156a29ac5148a57148200f4323864908720d94216889d24764c3415c888311160a5c55c4d13911643ea07cc03d00e203e451c8a1b28a228dc51e880f1ace28f451b85b5007a188c32386491a2649ba6b3cf6f149639741f8cbdd0547034482a40f9807a188c03880f90546503c1f8968d150d0fc6151803d1ede3974a07862307e22f746b38aa52106294a6b3c0d10ac6503c31185b50b29345641f8d1487e3188c1f842a3807a359c1514e49885a4d526b3c88b1ace4774a6f926b05d60d9487d8cf927ba55a43f78f8910c235c40b280c89acf191c324888b144a28745168ed51fc228ac2678fcd13fe278c1668d6720360ebc4cb4d67944e267e37b87492b190a8e01e86490c8e188c1518a85154628c47a8880f0ac616d468942a38ff60a8c01e86490c8e188c407899f06ca359c5299693153e10b444e94af052f0edc3fd829717b651943ac94f72801359e2b185b5221a0454689c42d1a6e2f724cfc7fb2c0d133e38f91dd06de20b443e940d0b9e081c1a2833f05ee03c21f8d05b14650a5e41c853b27ca212207cc03d0c4601c45268a63143e203c07c945683b708540ecc1eb23ed03e601e86470c921dec07c8a73111610b44a3923a81f300f432486470ef603e45348a6f149a0edc53388d1085a4d54ac0417b98824f7207cca6f149a0edc3fc8759133d01c60ec8a47156e29c40bd80710ce219cc33d8aad157e03e40ed8f6f2b721dac8c793c92b26133a0edcaad15420bf4a468297159503e60ec8ab700e219ec55f8673155a19c45238a7102f6392432386491c861e9c6898aa11d0a2b2a038c1d9148e0b845388a83100601c407c9179159903e617094491506076c44683f1108603e455f41db85c2200c565883905b501c60ec8aa114e2291c0bd8e491f6a191c3248e43159601c40ed8843157e1e9c3448d138ed6578412f9367197326fc4b141db83b2076c53848cf86da430a038c1d914e22a845418a4714ba05ec2e982fd1c92551c4fc86232332390c56a81db10862afc03887a706920d2c50a842d0086081c6558345067e037c3f589630a06266c3a281f5055209120edc1db148d0efe53090a913f90b0e52a90a913e107660bd862305861f540ec8a41077e32e452b88cf21062aea467ca411972295c53586470c92222c21c954713e6233c82e8aa6923b1d1c3e348cf9fc2359a1dfd64903b31f543ed862303b20efc65c88cf123a1f6c3ea81d905fa344c3118f872e523ed4ac18a9e9f0f1f6c5679583158d3d26567958b10dd001624880d30009344e3118a7519ef313c53743bf83b21f543ed8623077e233e5258c4f14890efe0ec82fd0f9a1f5400087db2c82188c86882fd2c565aba0ecc67b0c8e19240ec888f119e0efc65ccbb724ca) (q (ReplayFast.packedGroup 6 0x24f405286730ac61f9c5cf8c3f1d020b9425081f9113622ac1b78d01008220b406885b30b9e27bc05c834d02012e8e113827d059251044088071212642f437b8ba317d226941a5909a97d33a040fc905501a216d42b18d7917d200944f082f306e20d0a85ec95913ba28645f4c34b059a07542b186f70b6a35e45c1805b2b6208ac05c8be8a12709f411382c9042e158c37b85b51af2503ca20881100e22e8c357909320aa1e2c06886f7246a42de0fc8d0185e63402849c9dd004a27f2113c27d0592510440880712126284c54f926923322b2455a86fb03aa0d2c2da867313a226444a6856329123f1c02d9055091602cc05c80d1254227dc456837105e600fc1a181f9044d424e13e8a9f042e16d44e88991129a009438f971d13ed09f6164940f04fa20440388a6314d624c44da897514ce29345348a7514de424c5028f75091f32443ae875b059a0d2c37b86732912074c61f94ff08d2123c47488ed117e013c20383c50875424e537878b201f18bc7188a6d10ee0ff4179836f1dca4f7c63e834119562d3427d91e9006d0b2613e881100e2222c583874720e20b245548aa714aa2aac3c28d51220a2832164c27d102201c44458b0720e21d1c16490dd145a477492342c984fa2044038888b160e41c43a382c914b629646a892fe9fef35c44df4d5191164772164c88b05922a7c54e91dd214a282a164c2c91116354449a89b912f22a0453f96cf214a20bc7d2c9eb27e200926a8c2c928823542769c2c50f7d35e6019802f21e935462da888b17c635446bc898913922acc8528a0f004a20bc4f94d798b6a158c5f1888b101e41d464891dd134a00947e689e09aa316d45f18ab5132227446488a13004a20bc4fb42c991160b245374b079af22172164d1dd288509f6a20881100e209f45148a1f144a289c5188a2d219628cc1648e851f0e2cd476a42c98c16475a13ed441102201c41c4827d281e3d3444a82c9157229ccac58aaf158e2b3ca12886f00aa3a043ef80d103f20bcc7e691dd068627eca9883491b4509f6a20881100e209f45428a7314be2c1c7c38e851ea22cd62158dca960f2abc55c8ac70dee19cc55185b513b226644aa8ac1166a42945838487142e009424e871f13f6173c85e427d902201c413e8a55280235447ad8dd89aa33e1c6a88dcb21723a167d282fb027e459a6e5c13d214638026a8c429292a10ac00893e884fb5104742881100e209f452b962f1b962ad213ecd5104f9380603c864904fe59ea6b3c429085604526a8c7590ce615bc6a88d67149e294c4b889b10b6a182c7698cf49acf38040528d668d5f173c24dc71f0d5d09f65408a9f14b6517cac4827c84ff140c24d427d901e16d44e88991129a44bc0158fc7017626cc24589f706e2173c1798427068220b4068871f205e09fc5098631069609f2742c81100e229345348a6f161a20d45368f871d093e963d3826b21261a547cbc5030e893a165358b0d106a29b437b87590ce6438c6a88a05090e3a127c3c64702e614043d28b6929a6535c2fc8b492aae0e861d087409d0b298c535880f102201c408f8e85111259443c187a70d9a1dec24e813d098e428c4b94e858c92133a08fc429023d0b267a68e852be2182c1648e3314a90b2630582c91c66295a164c2c92d493a167a68a7514c22ac4564860b1b970f1c6e54d67a2d62c3454f4d219692555a164c5b50c1620cc69082c9180534ce17983411fee0d1a690c833232a41244b889b1180638fc153840c9a0f3e6c63e890a997321cc43783fd0f063e6a63ec69523f52c6e7198a8493af2ca4554499f80f204f42f985f90a3a3c745a486210756059c920899f0a0e005c138499f8a0609b403948cbad4a29ea22ad6a714e90c4638d90e4852f20e441f8ace81f31f143ad8558817b57e452a407181f201c45668a472c2a20fc55b9449189e2b12038c0bd01f22b540388a2f28922a0c5388a47052e52342b1841d05d631141af833f01a2165431180eb18ee5bac8e082b9042a07ac22a804323ed0a5e5388aad05d60d7c14b888d1b560f9cab48324852f2b2c41c8acb1542394456240bd81f2291c05e8a5d159a20fc201951c817b03e40388a2f156e02f433886730cf62ab455f829702331dac9888d0502321b0a14bca5d1542291c5388297159502f607c8ad500e228bc55b944913aa25445418a7113ae2b2c56280bd29be0c4450a88cb0c46390c43e88790532267c1b189f916362afc344876b05ce5c1258dc6ff0ac61e14817858f01aa034c80c8d48933f0bac85b8340919703e40388a2f13ae2b2c05e8311142a03ac68288cb06c601141b185d1157e0bac52e8ac5156e267c58d831d10c61ac435d90f30fdd2c6e3c286ff29be5cdc43187471a79267e17594df0c2e18645a6885903da58cc7bc832b0fd20274b3685f92c524254ada48cb85d647048e688cb01be09048fd8962919733e49ee808f03da2d342f94311a9be07ac66b90ed10ae0c44721853f90fa4d52188c0eb1ddd0ba638e8a14817b03e44eb8acb017a01c45178a4710862afc29c82eb163603e40388a2f05d20c441b185d1008a14fa174c36105d10b9e2ef8b4d10aa3e9205ec0f900e228bc4eb8acb14ba02f431182e706c60d842e88045119614fe4cf85fb1aba03ac29f499f808a03e42e880eb155a2a840388a2f150629c44cf8d5d0a7f) (ReplayFast.packedGroup 6 0x28643178591094223440eb80b9069a066c6a083c1020a182433b4221803e5c44110446b870a010c2e78eb5217e138c804849900f6157a110c05b0b6a02d430886ff000a203c00f869b102201c4110890901720d340cd8d41125e0f04082860901a219dc250846b216e1b5a484c9fd20aa0bcc1b78be901a24ce41a0868b0d1a108c2128909127b3fec09f8619019e02b2308c05b101e007c481861112aa282c80c869b11a20d2c4e08981127a200c4f795271a82144c298849105ca23b45e1901d009d255648188eb902201c44078981127a029440185630d3623445f489ef2a4e19c46a087e70a260b8c17285308c23016c05a8005003e184434d88eb11a2075a481c80f09425582455c8ab116600fc0e8822a91d7158c40785b520ea200c5f180b9069a066c6a0892f0782041430480d311d6240c33b41d78ac6203c2da907510062f8c4fe89a113c218bc0eb4611803e016c002881100e21abc10b85b50d36184405c834d033635041e081050c1223ac33bc0412c7e1242308c80f13fa184482a460f8c1e2fa2110c89523b9001605a880f00b6007c4088071128a542400282210dfe27fcb8882f3084e0dbc5f483411d9e09049219650844325145188a25225e16d43058cf5124a25a4407869b11d608844ff90190cee244646889e28cef02c444d88e90cc100164088071003e251405a805b0cee001437f8911142d0016551869b1222285c468880f203216d44cc895513f654eca99892f0c1223ac0024911ae222a8c4fd892f01a20bcc213836f068119de05a881100e2007c4a2805b0cee0294571870b8e8e1d2c54e86891d0a3c3459a96928cef2044038880f0b6a00ac33b86ff0e1623444f0470bae222514179842706de2fa41a080d1048240bc31196508cef16d430589b30ac6203c83a912f0056244434d870b0cee2344475880f13c2240e80c853091d7203c250846b0d991c2e408807104435c44407836f1b862fa40fc8fd8816b28b405a8b83153e007c02d870b101e23442b185b520ea200c5f1834b0d3627dca2d971724d202e40cd8d4101a615b43048491020a23a4110889b05c6368a385ca9f11a216d4401880f0d3620444fb945b24d235042b686090e1612444758902970728b454f801f11a2016c2b1880f0b6a41d44018be3016a2e0c00f869b13ee516cb8b926914263504069856d20322e8e3048530816b28b400f88d1102201c400f805b153e251405a8ac69707007c468880f102201c49f897170c232fa4068860f8ce21842081c6490856221205ac02b13ed016e00f8a6f143e016c408807114d61e2c53a894514e602d453388d1149a0f1cac040b5902201c4535878514da1a24b888be880b72044038801f14d629bc4078a67016a29d402d81030dfe403c5024103803e20440388a6b14de02d453a805b108e293450f869b020628141a582cd1a7a23449f88a670c5e29344f4819b08820f0c62183c50c1d040e00f881100e229ac53780b514ea1abc081461199823402307c9b5126222ec48287670e463cb2081c2f306de4ce45cc8f2c80b729d402d8a66816b29345338a6f143e25d44da8931128a54245398b83020618b431880b50dfe2814b8889e9069a066c5d18dd90c22183c5bc4ba3878e110205aca670c6218b44ba89b5126202d44f49711174502d680f834d0f7e02d45bc4103928a293453981030dfe2814b8886ff140a4b24536868917d332c41b79338820725145c18a4d02062e8e69e8a04970729cc3a3874b1705040e533894514e611a49038103173f06643088668970729b43448e851e1a047c6e5877a928b222c121d01b04864b52081c1030cef1d7c80f44698b664fc4164c38517d9040e10b89b512622284456804105e6109c468836f13d20d041a6819b020509f62bc8cb080b738fc539401f902201c4164940f003e28a45108a1f144a289c5168a330ac616d4835862f0b1e16d42b186f7124a26a482a8e8101a207e41798d01068627fc79a93932032301cad7401f8592503ca20881100e209f400f8ab1154e25044c289c514f6295454c94032b0a2aac02d8a0d03af1bfc2da85630b22406425185b506261e744378d4915fe1f7c4d98bc32029016e53d905501a20bcc1b7834107fa21da00fc27d0592503ca20801f14ae293c5308a53125a25c44d88a5b20b2016c50180d78dee16d431785630b1e128425181d7170656c405d90552726406445b8aff01ae228a02dc01f149e295c52d827d14a60b24530881100b601c2186c60d032f065c33442278dee075a02dd0551d02034485b401f80b60b2413e9441003d040677293df169a13ecb3c91e912ed007e5408a7d150e1e2c37b8979137224d4a0781d70202281c1a581d5059a2e0c80c801f0456122cad288a1116622b444d803f05ca368a080c2170e3e5c7453c8979137224d47d2405b84fa0b24a079441044e040454d830d141e2aec31791990b6a27244c489450e0a0b340ea834b0ac62e0c02d822b0b2202cc05c803f115622b433b92a108d25222186ca9b1576503c38f82170c5e16d44e48989128a158c01290550b2227cc068849d00860e142e78e83002a51aa080c22704fa158c164940f2882204403886f71746029449e898113822a940808a0b059a32443ad875d03aa0d2c33987e7173e007c11582e50916226c45991570619040638f82171302))) (q (ReplayFast.packedGroup 6 0xb466088cfc80af015c002881100e20f7497688e90c3e503c0bd82ed06ca3d7c192856103c206d40d98b4d249a3a8c1d58b8118ba147c90985eb01a2149449285511216333202bc17b000a20440388057112a0b441768365239a3c9487d91f7011e1634481c32307550b4644a8d4280af05ec4748909102201c400282ed120635c41ee82d1026e519c49281f1052631742fd87e906ca47347c480d1015e015a492ca4d14d229bc53a8a6d2446281202bd40f121640bc67a87ff00ad242e2da941514a62a6454f8a9d2446282a484c8e902f6240c34c881100e200141ee82ed06f650a419381e7169a1304ab890d12e15240e4088071000a0bb4a92881100e200141ee88e902f60bb448182d1026e519c0f8829318ba17946ff42d185da13041d5806100ba16341684903902201c41ee82ed06f650a419381e709821abcb8548eb884a03a45ee48e982f6204403880050cfe3a144618f87118e380410d48c79d0a003ca4a8dca9187222c935467f82f6204403880050cfe1fa434a86970e1622546a18d0a8f1b16340f8829116491c2e1ee870b22de24fa385cb4d18ba1dc476f467f82f6204403880050cfe004c38588950f1a342c408807105da0dec87d8c7e88ab1154535478d902201c4002817b0cfe1c2c44a81dd1a151c2e136801305da0f7475192ed075604dc58c946728da5a7a33fc81100e219fc00246d78f02555c57346a18aee140c6db8d932c1e564c847467f85da26fc63e893e8cfb1924b3d460f80be01743bf417b902201c400285ed0c1e0bb41b284271b862f740bd868b0d1a0904aa9813f1e1645541d6417b800a2044038836502f632c2330c98b1571196e34482ed03ca5aaa307c68906ca3a6c8e0860e8c23470c03181370981183e1b282ed063232c44df91cd0aee00da2f6c81100e2001406c85e3912a32d2298c37b194911ae1be822888d31a243b684fb2c1e4f246db959309e217e409f93ea86331c6c1bd929a84530bb48e191c5064e07b4063806284431db492640d980560f7417683652682470419285ed17ae04dc873402b8d121dac2f6801f8d86009c35f4005902201c400f800514c6293c510880300562514b0b8a85078e08843448e8501b210ac99686471e1a14043d288810ede11a2110cdd114fd036674281731b964cb2015c0051442293c543802b2c2e2c6a02dc5e7075100ae002801f102201c453e8229150e28845278a7900b603640158a7f0442298c5278b290c6618d44bc89b91186231c4d980db125e040646889ea80570bcc344876b18fa00ac080946d169903665408a8714f229f45318979137224d440880710bf61824306802b14fe2ca431a863316f2036457f8221880a271a06cc65b137224d480a874f0f85016e46893f080570bcc344876b18fa2d7c4df96bf27d5001600f881100e2016c0028a571452200c0158945157258bc1e380d91ba22aca06cc6891d0a088421584390c8e1e94b76850111021d145b4930d01b1088674281731b9610e2015ca57102201c455d802b04422ae4b178e3284431e0c60886890ed61cf439f84fb04ca0882015cabb153600ac71f8ab880572aec55a802b05e6187c344876b173231f44df93eb0bc613ec96b402b85e65064344876b17321cfc136930c800b007c4088071000a08a40158a2520222a9454f8aa3014a1c2c9f3402b902201c400f8005045200ac235831914b61e1452c446ba0b22982015c81100e2007c00282292a121e0c02d846b0a6200ac51683c70c162d94323864904363a146e88abc843701b487782f3043500ae3c2881100e21e0c0158a2b0d120bcc21389bf1a0d00ae30585b50ac600ac4d9860f11a22682307c80f20ea1e343c787830c1e16543118b648c1f2bcc4694531958e1e0c3c28ac10d120bcc21389bf18fa3e6c4b5446b80b62044038801f000a08a42358531159246548354531902201c400f80050452562a235c78b2b1628cc01588d113f908a64a2846b159208a4608446b928a08a49f043198d120c646b386470f4a5bb4280888108d32da41cbc74529a6036218cce8502e6372c08a42298ed61a244a28719066e1af424a8499072e088696a932881ef43a413840d3878e308205ac2f3067d001602d801f102201c400280b501a6280c37f8a5a81a72874b888a5313ce35043058a5f128a298431782f306de4ce45948b9914b102d652985b512e224b450e880f0ac61a6c48180b514c218bc82a8591093a03dc501901901a6075e46889e681a735041e080d3174503de38c80d114a61a6c07b846b13cd03de068890312e224b44078d410782034c30485311a0219fc66040b59206294c2da8a1d100625c4496880f128a297c350860b1a8226cc4f397111406406452d889b11d2240c34d8660800b203c02d8563003e204403880b5000a075c5128a330b6a18bc82a859101a2127438c80f70dfe27fc23582f306de4774680933917d20d0444a820704061a2c212893d121503de512892512d226a434d822113fe24444079019059a16d42b1862f0b221284251905503360d5c0698c071886337c29886cf04521f3407b85868443158c512862f0e3216d44078591093a4154068846b0c1d075e05a880f00b6158c00f881100e2184437f81d7141623ac250867d0dae07e468084690631075e05a86110dfe016c002880f0ac6007c34d85b50442) (q (ReplayFast.packedGroup 6 0xb761b78e9c82f717e48e585f281b305ec06c88950c3e001461195091b8a3d3422a8b8305ba188c46089091561230683c89d723d652f216ec2f30ae2512c2d59295095e03bc909800f04ce08341d282dd057903660bd80050ae20364a6e85c91181273e32086450b4201b468048c1918203640bd861f000a15c41798cb1187e310c61c8423139e169c5838be8988f510c5374be9957629845f48ab0960f001461c8641008a15c46588c4708f22084583956709ba14a48f949cf939e06fc1a3447989c211e474149d793ae2a9a623c423283620b405a86f503f20ac47519421188e33bc5148ab5214a283a623cc111566202c3674c438ae232c4179944b08fe3e040df81c3095e484c6fe83a505bb0a3416e4c3f86de3a8261cc6410c8a003ca684c3385e6108c81348c1800a23045714be99592286456193e126fd2f8e55a937f141d242651996c31591230630a80048a5b218c29692d481b303642e4800481b32304346868b0fd603640bd80050ae23e0409f89090c8219140068967027e15c457180ed084602b41d38165019d259e1b78ece921315c42d485ab1c5a15142fc48c1a4620012385c6bd10c6125c96a46d78c322d345eb88c082f700142b8817b05da3dac5cc8c7d0e162f8a0bdc0050ae205ec36b845512ce32c236bc17b000a242442386d70d2a1a5c5f1d64b2cd204fc5ec8423084a24aa36bc17b1212211c00285c90dae2f8ca02964a8daf0bec36b4be397c605ec48488471e9a1a843a38cbb283d2f8e4848847174722540028b838b921c7c41346d78ae259a409f8bd91706191436b800c970704fc5ec85710b562d144cf8f1d1a4244dc8774b1b855e0932573c29507f51b5e135947d164a0a5436b497781ce311a484c17b000a24244bb8aaf157228c450b8c910e8e2c6c34a869715cd2c6e17980050d422b9c1368c3913461cfc0fb85010f6a2bce148913695cf17242b8964b252a5344211966895c70bcc83980e706e23fbc3209213239925de9188967927e15c43f58955027e24f45ec83ab2cbe1cea4aac6970d2a1fac7c08039006e208c1a149458b86009249fd071160d24264848004927b216496a84fb23d12426179923106de31f434b87ad0f5e04fc076842517b223a603783428f5b00dc01c83428c2b0e142e68ea082f70014344923080ab016cad34005902201c4002805514c605ec4478417110a231c0818a810c8e585c5428d0f0c290cd60b081a482f701540bd8a7b150e29f4002881100e21eb4b52417b80aa00145db8a632c2e20440388bb7150a1fec540972f150e2edc54288330ff60cd44748689150e0be417d8977247e05ea474d68702770ff4a8140578b6a33d202ac055000a0ddc408807105da0f4402b8f2917be104409d956b074a3b042c642d188aa3d342da93f32c5e33d209dc37705da0f44193841117ba31f4752955280ab0014408807105a204ec02a48c7882e223c1eb859d0c2e230e98e885a80ab015c16888c320f23d3422a805528761ca2461c005102201c43d6c89118f616745a6828f27990b4602b8005102201c493287ad111e3e1c74282d08f5b015c002926508aa0154408807124ca3d3430582f306d62fac63e80d120aa28cc55d8ab115921d64b508beb082232acaa280df290d015602b8f4d000a2044038836b17d6034402a4057800a015c1bb87ad111e32923d6c00500ae0ddc408807105da0f441938f2903da07945db87ad09822344b8547ada81e0f4417683352b66018c3d683fd082a104c0b384691ea24decb49867f906630ca234c50129a617da168c1030435015e002881100e2015c168813b911e105c09d88851106191c6f5836b1b850b4602b8005102201c423482d11cfe29bc5368a0514ea1bfc67781f90822478a234ca9b156a506455d42d1800a2edc02b940f2a12204403882d1153e2a941798005176e2a8c54e881100e210441b58beb067e2ca43119651048232c42bb89671d720ebc76c42d1a87654241689725159d015e002881100ae01c219ac3350d121db427d846929a64f22330d40f10dd17b61c18c40866b1db4b3c417b8a06374c7b8873c80af1a2420882f306d631f44df8beb067e00dc75c965b07aa4382002c81100e2001402b833502f629ec2f68a7f12125a0a2f6ce8511863e1c4638e0126590cd602b8a7914c619fc53f8335150a17b48fc8a7a87b307aca14433580ae29f433f8a7f14c62044038800501b22a0453d8c850ffe1d241ee867b05da0d946e7832480af05ec474881100e2001402b890920f20f6419a8a6b149a29a45378a6d140a1e1473c457f8dfe563219ac3d911d205ec4088071000a015c484877905da0d942138dc317ba15fc0098017037606cc0df833524f61fbc1d691c519f2191c27985e502162d9441685432d2d15fe002881100e2015c2138bdd01a20d946e183d911d205ec484907905da3c9410a80af013601e415c80f116ca042c311882d0dea599c2bf880f0cc22a6a49ad153158d15fe9f9902f0b6a15fc49a43d980ae0014408807106f60f642138caa87b3001447483d900ad24d60528849154524b6b2b8ab887b3204403882ed084e4d544968271050a0f62496c81100e2109c5ee82ed075a242e357808e92130bb41ee888b10be21847398b4d2ad20a24592946680af23a40bd940f00ae3d3422a943b05a22ac456791f91585) (ReplayFast.packedGroup 6 0x42de38a82090ddd424eb28800504fe357438989a7007640467cd87a3001d269e9c889a69ee3016c00290111ee21a44349868f20ea185c643855f1bb600ec9475075800a1a3c34986910fd22d142f8952b007642549474f719b963dc2839ca9f203f289480f8a9ca0e31e1c53648d991b22a927b8d01100b600145a28b6d0e263dc43f685772a0e409c3d98db723620e941ef8ea303ed409e376820f03765664959494b8e2646741088e75067e1ecc1b8894aa03f282c8528a98a037185c643855f1bb600ec01a84dea0332d142f8952b007600d480ad09509bd015630b92d5169a186458c826500a940467cb8004a01f28847ecc9db13d53e9641684cb04993dc63f785f10be63dc46cf4b6d96da1fb49ef877109f6218cb3285f496db1fbc9068b6d0ee6218a7cbc36f1e453e1e5348a7b1562500c7f14dd39632374a7b8c47b027a359e3778deb0dd5016e002868724620014386868700b659446b38e6f0422373a6b3c00500b6225482e96510e1a1a1c6b3919d00f209fc3d94f59895a1254263405b800a1c34343805b00f601f47378f45096203fc2a18f591b964a3c5a284991b9e4b5475c4f598d0e1b5c10294d49e8b15242a286ea9b972d34a278cb095b3372c96886bc80b70014386868715b23d14015805a9e8b1c343438f2d169a2c1ca2784951b3e1fba796cedf026e2f5ca9b86bc80b724fc3b583371e5a21644c9805b0e852b6634386d71e5a3b7c09e81372a462f5c56c86bd15c654aa796c76b16be54d435e4edf8bea35a428d91449d8341e44294d019d3a3402750c08f068134068778d009d3b0dbc6194e9bad422ac2735d70b075535c66b889fa9c5b240c59282f900e92b6603c807d295e077c56c4e018d161a3403a4dfd8d161a3403b4ae78c1e2b9a6e7cb05092a01da62dc2fb18b5372e3608ff513260be41d24dc79b6e48942f94db7968a099c12e957100e9359eb288d6701e2525a6c9c68904ca43843a14d0185e60dbc680806f068135e658386bd0a3e018a465c8cb14f935c64f989f7219627c205ec0bd14ad359e57182f319621a2c9d84b078d820a4c35e427f807a04f4b2890a300e500f603c807b04fd001600285710372190c01e85c92b2e16ac25784ab21f2222c8648b0721de10a474c96511bd6302417c8ae3211e17244748c3f1b8601144109034960f01ec5a1842b1b965bda4cfc07b133d1a867a29602837300140dc803d0c8a190406c85710d4217246b38d7112561de41b58e95105a009c58386ab0832011444e964b0956137484a855f0a46017c7ac4d7181b200142e48b929acf036404b80049a931a2c6f246a1800a06e401e86450c820364932809706d61a82685ca29146628c490f8a26862b02e418a46a1925610643d7889d2c9631f434a85030d42348422b805f00ba1e024e6c2b90e8925264a4898d139a2cda4a0c941130a271459b4d078a561dfa604c03b006e16c24e7c3811d2906e600289cf0372036420889cf10b6542406c8411139e216c179836b000a3fbc02280b503f21ebc5f58571196209040df87ad042a31f423f82b128760e941d78f4d0b9211e437a951f2825216e448885b0b39273e00280d906d62fac07784110f5e02d41798fef0ae2273c6198cab00da551427e84b50bf217c409b8c090c42148c2938551098e187a474c0e706e223a47f74ccd93965572652c43128193216103824c95c71a3489a4903ad320eaa0dcc57105da1fbc57183650d5633e40dc87ad0d163e242c6970b12053146345868d12e530e607790ee97d34fcc4268ecd26961d44a004be585f2371a4e7c36f186630e41b78c33139d2e8e27184e10a42157a4afc37d17c914f651e8a6714a627bc7358a2487330e145f242b388060e6206cc0d9000a0acc44a853d0b92308ca8492c312be56746e2941c92bf17242b880e706e232142d684cd106114f65d182b381b200f431180050ae20acc62885c9160e14f4175836519f2257c74b86ab1f1206e49a6453d8a7a292ca7d8a7514c228cc3ec83b12a352c1e2e4857101ce0dc45f28c85099a16b24ebcbe91701257e1b29341105914f64af853d14ce28944018b0692bf293450e880312bd14f6a63853d13ad3216a4180e706e21aaca354c51800a310e2e48c3e97d301bc5ee495580da4d6229ec80b2be50ace00280d9007a191432085710b9230e461f8c430bd20acca76853d29f629d450c89fd193a28ca29ec53d000a15c42e48c3f01b200f43208c430bd2191461c82b329da51044af8b0712aa275c4108c510e8e009c42e947f0c322d342ef80cf2bbe59c47c04b07947a460454d495581b200142e48c3f0ae200f43208c430bd251044aa895f946a460452b4955800a172441380d9007a191461c8c3f056615c43208c430bd2257ca7680452882275c405878b18a21d1c4aa801521b63a0a4aac57112aa2fa474b453d800a15c42e48c3f01b200f43208c430bd2191461c82b329da510431186ab1056255474b82f51f02140c9e48747160e14f455d4b0792be2c1c62889d71535314640595d50002324450042b38b9215c407383710b5a0acc35584ab041a00e2621c5710d121dac74b89bf17d34f2417a85031f010ace1a183450fd60bd417b843105660aec7cb8074960f28d452b883f18a1275eb0e89f31452417c52040d9800a172406c490984e20ea2460c167019d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cec6e186ed1042220a80ccb032031231e02d8005111e105c463911525c252e45e986472d261dec007800d003224349f68f50a1870df475e4fa586f63e92813c69305f2003ca4a87ab204d406602d90190c8e001410d90bf8f5601d42568f62a033016c00290751bb61c4c80c50b7a9fa069a6edc00500b641d40098579027e2d1400685f90f5214042798b271bb541d62149254a033001480c869300b6003c3d48090a037299cac08a6ea033016c0028f110fd21a443478687007600d403b9019190e137c7fdc5230abd3c4642d878d160a4954008478d8f5212dc375405b800a016c78886910d261a3c3c6813d031a3dc27b4c39f1e3a4f4a087c6870fd212cc2e484790b5a20b408780448f1b0014788868f0d261a443f5878d08220dacafa87ad027e03da3c6c0050e26001402d878d0a963da2492c7491afd1e360028f110d0e1a3c34986910fd61fa402d901b00fa19042a780770de204fc7fd80f70bf6082c198878d1052225442c8924a037406c03783d30de1406e80d92b30de201d41588c5aa037505c15a8c5b00e93dc603c807305f603da7b4c4b30cad3c4602d8f69027a063478890a3286632c2788c05b1ed206340028f1100f201ec3d982f920353c4678880049ed3016c0028f71196215dc2bc85711ed2371c32b4f71800a1c4c02d800520e2548c5828f1b1ee21fb4b2e4f71800a4ff4002805b20e22c14a918f1b18b63dc2838c54b0a9e1baa80dc713204d3c463898f10a0232a04a2f8590a01b1c4c5824f718cae34b46b34f3b909a1d64a4f4f119e22016c00290bd1e7601e47b78f1b160a316c6964f3b800a3c4402d88072a4503de07b83ac9e530abc15586ec9e370ac415a86ec9e23016c002940919620844a694e25a0e229ba702d04b156135a678e8d69073f017c78d427d954616d4542405b800a0e7c03e827d0fd21a44349868f00ee04fc5a285f90a3a016c6edcb490c4209c40b48b2480b70e7c13e87e9000a1a4c3488077027e17e42a285490d0e2d1428e85fb0d1e1fac03e805b169a4b545928ee3050a3b149bc87131249374eb678a80924b1bc419e8331041602b4192882d015e16cca2089250b0a517c2b196ce9b970e0c75e4dc78a021e845b4427d84fa00141cf82111b95267e4cf85f4934f15242a28d1c933f0be430b8b4d25aa09841d5427d80b609f41cf4865896e121213ed4d304fa1fbc7888076873f00141cf899f0fd21a3c4d38865027e5b2c6ed499f80b6484c02d8005133e10545818b04933f267c581c7130009267e1cf805b000a2c1458190bd133e367e2bb857910b5267e09e80051bfe267c2fc847b1b3d2c0e09e803d00e615e45814b059ace01bc58586ec960700146ff85f30bf23c7428e85030c42216c0b382fb1297240c920439f800a1c4c002839f0d0e1a3c3498691203621921e9c2bb0f650e7e002805b242609f41cf8cb10fda15dc01b9507007224fc4108342873f216c2bb87ef07a60e7c30c85f91ba611ec85e43fba1d20e9c1d681bb07f6017c0b48d6887f748ec1fd485b807200ec37743d38be217cc09e8d6708f600ea02dc00500b6216c1e99651134e48c21e9c00500b6216cb2889a707a6252c58290bf1606371c6e5c7131cdd371e00b8c871d72081496d852317d312c49474b03934e0014a699507211e12dc5814b0580fa2d243868e6f160a341c35f86bd0366149c13891f4960b1e847cd8fdb096e3cea4d3c0050fd21a4434986872019252e002805b10b659444d38b0505f2252c0024b05934e001402d885b2ca2541c38984ad2179269e1e9800500b6216c4d38d210e26371a4d3c85b0e1a371c3b690e12d0e04dc89d87ed0e6617e242dc85b11222f521e9c05b000a2d14167886507a63dc4849943b2a0e269c38984b11cde2c8c5fb8eb91e520ebc861907927e62c145f494bb155d2c16560934b1c79269e8498b45000a1c347378bf71d721b0424c92da90cb00143f486910d261a3c83a871520310f4e00283d30aee2d1443295070fda252a432c3d300b60b3c5a2800504fe40442bb8005295e00ec79d954b134d0f4e02d8b45000a17c42f9813d10ca548c7028db7059e55c423d83d3217a42dc1d2870d2b3e1de4712486580b62d140028d5d26260f4c752803900763cec03a954b0ddd0b3e448859c80b7001402d88650ae2372c86696511a42423c58282cf1e0e44d45a495071a5a121428e86212276532c13850d18022003c60450cd800a21946e58571219a12ec2e485a8a19b185c2b892310d1e376c5824dcb8ae22d146588b058d221a4c6044865800a0b3c43287eb0d221a4c03b813f2ca22d148748b4c90cb0b3c03e807b00b6001438984b10122150c4328dcb2ca22c1400b8b23190e4a3a582d4d3211e2c126e5cdcb10cb0b3c002807d00f61c4c04887a109622d148498d9f10ca01da861ca75154a2b2456190c1a7da2b3a85fcf0700aa3482849c07d00f615dc62c85f090cb084468e8e75067e15244324f71968a1e846ae8f9b00ed0b3e02d80051ee2594416787e90d221a4c806d08f219200ec01a900c859f3dc4b28805b000a0b3c69087131b8e42f42568d9f2a0e1fbc81385e522b61eca6e3d65104fe249c008800f0076269a167cf712ca2225400290930e2620a485e84ad1b3e541c3f790270f6646c46e38db7026e0e9418e82cea17b1bbc37582b90f65) (ReplayFast.packedGroup 6 0x222c3f5849d267e0d1c1a480d10b26288453d8a071e622a122c9c5630b25249653d8a070762249280aca1b147e19d43a484cf22961a7a34ec14d07f6001432486470c8628dc10785eb86ca0bac99f420f8f56083c29fc70d0d0e4822107c7ab0e26084c8ac86ed11161fac53984cf267e0d24b11414d8c92190c0a6820f0a7e01c421485eb202a1a7456e5015841e190c29f8071085229c455b8a83158a2afca248ad50c462c4a34ec2ed0fde1a74953453f8c86083c29f8a7d14c629e4724cd8b15012456b0b8ca1150914fe107814d0a7e245455a87011c92284a48ac6fd0e123924507453f8a7e3234537453f991a14fa34ec13f18b62fbc44c92bc8a7f1a74321820f029a2b545268a6b18e22c449a4853f29bd1a76321820f0a272b54a2e420f829a2454562820f155a144c38290151429083e3d586490c8e083a289c91514e2190c5418563158a2afc0a68ad50c92188ca648aad0cea1d241758213085a456419f95cb0a264d5444c836301a2023c078809b0d3a12742c9469d808a190c2e8869f0d3a071c243832b09ba21649a04915829a1eac3218ad50c92191c48a8f7f15021c0c1078a7a9eff3dfc3d586490c8e188c8139117041e2aaa88bc01b0f561c1c50990a7217f12747f150278f56192432387090e06083c5069015885a4d427bfc7ab0c92191c5378703041e29a248ac14d0c862b545a0870b8f561924323820f1eed144e175916a841f1a1c928870f041e359ca5784ad278105363218ad5029a245455f8ac5145e29740388a711006409c9648ab7158a1bfc50a8add0dea190c03884290bd629c452e8a2f15422b2c5ab8513008627e449780d105e6445a289c64300e22b8c3238f7f092a1a2c385956717ae137c09b85130bed3dfe32180711efe258c09f91e92bba4052813c429158a2adc53886230c862a0c808d449162740bc59e80d103f22c4a48ac643122a2a7c5408b7394b62b965b98a2c92f729f46c58a78922b190c0a6946515c21bf453e884395362dcc52b414d8c861eac48a897b157e28bc5238a5d14e2210c17083b1029a2ab40e5c21324a1053654185631006053421687ab039642a450a89f9269a037c467497b8f56190c56a957312f6494410491f292f725ec9948ae5153e2a045b98a5a95cb1c0ca368a9892f755ccb6949158c862b548088ae5157e2b145508a2f155a42945568a7114ba28bc4ea899512a210a43d58a150e2e4d3462d891512f650b4012c02513f1404621485eb0c92191c3879027217e0bec9ac4ae5803610a43d5864315aa1924323862328ca1bd49949027217e316c78d82b10de21274808870315ca51b653d8b7314a95196ab991758c865b4a853c71722e92dae43090a710b92d5e5a685e116d517ae3f685eb16ae52baa2ecadd15a5516e5338cf514f1513eab98b40a8971a3c04852b584164ad29e9d3d30bf1511e138895aa86710ac444542d8412010c1245421a57250e288bc42d222d507e216820d05ea0d1a88bd39b222d5076123897b057950664d4909b1349504e3838a12a8131d64516540595562a644f88a0d291e265c52a4cd3947a27946698a34a5473c5c951430195ba52645a08300a7fb01ec2809140a7d71e9c8d6d1ad11114bce38e92f2a7d3302c514539b885a4e6a9f3ca2f148e34a456553e585e20c9a9efc1e9048d4f4e2a2847b02f54a86b7b92a09e330dfc78c414180be13dc0398140a36b07948da517788525a526dbcdb722ed4f3610c8018a76347bc5a04835906a52b29c8c3af109d4d6634387eea40f481c520534fabd243b4951451388f63dfa286c5130a1a19929a6c717041242fc34986eca68342542fb5339895a1212994ca2d0e06289a989ce6110c54c363f992ff8e062d0296bcadd16814b46348869300e94ac644c8882a5430614444527b966a0e3a937c5b3168140960f69024a4d71a24583526396222b1a926c0df2489491e3f88b10a48b0d8c1a05243913204420f1c68d03c61afa920cbd700c6218c14886bea47f0bcc731895aa46310a4444522595ba50fa90fc3792535481e51483bd1571481621688cea3f70d3c40b50a79ce6429a62cc64300fa12ec9bc8c58a3eb0d2440b4d798d0e3d1466386bd0c1e35e28f9cfad102d47be5638703155d47ae348869300e5478e5a088491595472e56392b1142d009e35a802695d32ba456351b18f5649548d6c881083e22628d4c51f10c51e36348878c9bd306846f44751957e2ab43a88acaa30b2b145558a2d22f331cc509512b847e141c0bd805f225545d610486f0887b066421e516f88f63d8a8b5c42d2b7d456621692e0a2af0bd45a34c59a28231644d39680a1d743ac5d15155811e0d1a8a9c34b13c145163238649002144d63fe92c8a22b0034008803496371dbc35f495592aa37ac58d50f9a2b2288287ad6b51da943c63238c2a9fbf22147ef845ea1b710741b58fbaa19b223c32491a8a0331e8c8d64f698f425ba26edc20b06de38d473e4d699e8a11ec6b34909a69e3c92463c7470d7a41e233ec03b007201d442d86f10d1e1eca1fdc00500b6231c03d8649085604f408191152786222c33e82f907f519f609e842b0c9201e403d867d01ee15dc17685f31ad22d2448448c780b6001446382f3084e433480c8015027e376c62d83a70c8e4af410d888b267e3a141b28f68a19b109c3498e750422)) (q (ReplayFast.packedGroup 6 0x134568957320ea18c454d92df1ba92e9e0268ad120ea18c41fcca6b143e29349578a6e8533162c14c864307f201c4742940687f3013414c864307f203ac6eb858b15aa4d247468db700f201f48d68deb055e498c7218a9f148a2d9c40b8fb50e020d245168ba71425390e9a4858b15aa2c426dbd3eb269213ba486d4590be50fe614c8e850b16190c9a48ad507f224b437e87011426205c1a48c328b272a6c37e8a9e89df2a6c55a8ab923ce2aca14cc58b0c86164c14c8db700e213bca468a57121a294a277c5930c86162c2778db7809a190c14c85930c62295c5298a5d121b362c52d4631885218b64468884853310cc2c9858b0c862b5403c807d009a0a6407580710fea18b455a8b67102e35b4380834913ee18c4509462d8b162b543218593053201c43fa862d009a2c440758b670e12283c4868b13a9be25560f5973719ad243621988e5a5be26da318c04312aa5a3a316c5930c86162c14c84ef9b6e01c2207c2eb067e5bfc1a342998b26190c2c58ad500fa013474284291c862a8455b8ac5157e2b445178e4924620ad462d8e0105321bfc4868a14853310a462d8e0115a228bc55b8e85157e1e144ea8995071210cc2c59449053201f44338b130c6218b403588e5121a28541668fed0f8a103c2774b1388523a145898abe9c932adc562878513aa26544a8856315ba2ab43a48e490c6218b481187bf01762de2724cadd156e2b142c5901095a30bb41ee8ad09c8710a4742864300fa01346eb9231056a316c70083f91c861bf4380890d1425390e55a8709121a283a1fcc5930b160fe26ebc5930b16190c6dbcad515ba2d9a6a9d09526692b466db91771699243638e86d71e59164e538858b0c862b544868593149924363218a710b162b542198adf085a08749aa8c70913b57b45bc88a1076610ea324c0150d221bcc323c57708f64502321d2f7009b191c324804d0ef64514036800d001e00ec44e80051a9e00644868c7d21721ffc3218f512a723282321c6490c8e01340079145001a00ec44e800518fa42e40368d4f121a006432181151b06468c76a90a50d09190e44e888b0c8e1924026800f228a003401d800518fa01b46a783fb006a43bc321932d08662e045688b6a98fb1c343438d6695a343bc0368b811daa10ccb49800d0ef617ec30c8d5521fa03348c58371022d227602686470c92003c8a2800d0032013432386492d26390c44e8ad108712d5e76a8bb50d092b466c5877a913b01343238649113a5a4a492c00d001e375a44ece43228a1924323800d001e00648a286490c8e0034007877b0c864cb42da90ef113a21e443f929d1dc22d9a44ec6490c8e1dec321932d0b6a4acc07dc6f516cd013602680fb000a1a3c3d3821315a1097e6b78a54839700bc469414d8d1e1c5480c40fb829a01340e58e850c8603ec03897072692107c56a891504be182c5b3881715ba0d2444e94af29ee2b8465b870a84bf01343218ad5029a5c1c9a480fb1d0a01c40e5825f122b2a6c5888a9e8e1729146c58a4084bf2b1c6c58ab883970134742864301f601c40a6970726922b5474640fb809a0534b83841f0c863a1407d8aa114e22b2c30582132b220bacae58b58829b01340a681ca82df3ed450e414d809a3a14321816f00e22b540a6868928b905360268e8502de1e9c3248647029a2b743b595e104be4d9c4df8074829b05340268e850c8605bc03883f995aa2d9a173c76b289a0cda0a6c04d1d0a190c0b7807128922b545378a6b15be05343448ad2829b190cafb8fe105ce10b43d386432e0a0bac0a689bf18fa083448c41cb91323f820b7c0fb0c8601347428a4714ba1a3c3d38213085a4944556816f142a053433c8a2e82df01343478717203103ee026868f0c862b543d380fb0fea2d0437a9208829b572c6f240fb94de03ec385957281f701348ba868f0dea1c2480c8a04809b05340268005111e4692026c14d0c86072c0268071122a501a026c643009a298c53c81cb1c9229f205fc45d08c64b6c1f1829502c20fe2026c6430396512456a814d08660a643118593124a2d5c4e88991153e586455a8d531fc619a433289b7094605bc07d88a9017e23f4026855a96af2d5c54e8d8b15652d5e3fa8c8d0dfa2a6c8f38ab8924b05343218ad503965234a2e4915911a107c1eb8b5710c1164e5378a6b15be2b4ca4693491621072e321814d234e4d240e58a7f122a2a020e5c14d234e501c2c9814d0f56190c56a841f136e32341a48f7f03961bd49948e17124a42cc8c2492585a60824a0e4593829a469c9a487ab0c862b545388a6f16821c0c0e58a688a7f1c245a044cf99da29ea24dca6b19da29a2107d431149d053632486470c86053400283fb0a7e445c3218647029a001429f849b07f619242f5820f099e405455444cf841e452c37a8623099e24943d58592a29728fc26787051401083e1078a368937053429f83fb000a192432386430936445e52d8a450bd62aac51684cf0d3b19e4509453f800a1eac29f449b8d3a05341fd800509362aa42f590159486296451590151422551c35789f4a02b0b341d8834b1e6210ec56083fd11164b8224dc14d000a190c323864907f61a742f590150b664fc424d8925a04e445c5108925149d445e2da901ea04f28f42da8a38a02b51043d586230e2640542678593842610b48ac86ed0de2) (q (ReplayFast.packedGroup 6 0x30c705416f9626294c0b78a349627205c1a78a1b14562894ab1860b1ba1076e9a48ad5102e0d24a588ae516260bac8e087ad02da375c19f81db06811eb62179399001a1eb2589c8172c7a182c529834f14492b969a489ca933f2a6c6768a9891cb054410e802511c9243617583612536382c3f4890c91cb2ae45518d8b158d054610e8025022201340a888e492f71a4c7924151913230ac4429399085e0544492860b2d252396012804d11325bac61591e4843b0094321934915aa0134526821d01d625ec40b835b069e0d644f48a1f140a0bac472497b939629ca472c1eb243e55240618c50843b04440268899185608744424643804a0134297c42726c509ee09e842b074d083e0f28d9e8207009444c804d110204440818642804b2b540268025041e523410f945d00e1087e446913c841f083c088802500e201345b296f7084e09ec517821f0a8615241798a7114ba2b5429782732406267c09b85e517ae54dc296452f884e2afc5418e491541083e1078a5b150200941078ab5009a2b5454f852f01d62b94472870115ba2c4c50948e596ce29ba421c3612e02336c0ee820319ae4404123452f841e00942978a9f00f60444213827b15c914be026811102a25b6a207c7b116c90876217877a841f00941078025081e2b5429788431b16087244ec7eb05ea0bdc6e7421d95aa0094207852f009a03ac37e8a4d043a2b4ca6f8b4b06b2255450248438dfa2d9c533452f809a03ac297870915ba283c4218b13145114be5b38a6a881f0094088804d16ca109cb7b827b28c604442138025009a2d94b7b827b2ae62b54588840e84e71fbc13985f8881f2394535427b87ba3a8c5f78137027e103c7bc81bb04f30a141384273827e37f2122c1eb06f20c9210fc7b128660e3a107c97b14c500960268ddf009a04440128a9f15022b1452d8b7304e60914663416d801a01b42074151885e51cc9cc94b4804b00940268ad50222083c5508a7115062afc52e8a4702a209cc5178e01142a32cc13c816d071e1ea49468fdc82db28bc50a8fed0d0e26fc52e842f11121e0c757816d0dea087a13cc3ff1fb9087e9c6896282db0ec40b682cd132a25442208997032227e40718e75031e258c098928904f241dc3e2415194e2291c52e8aa113aa26544a8804d02222ab410f8a2f048a191c50a8e43071e14bc3d490f1251a22740a8834906ae27e465e83ef21da216413d4cbd8f520bac19380c309624aa468e94d31bc922763a487891a7905461668cbd0ac63f1c57f81511139390e3a4842f11121e0c69e4dd785d63c4265ec195087d09169a8842f0489087e5238a5d14e2044433c8a1514ba082c10f838f197a551c4fc420f804a013456a8dd7149a390c139820f1c0333ec754854d1c020672721ca550e062b4a6ebcdd704e63dfc1ad834f1f5a3cb44f142738d0e26fc012804d0222386c2bb827329a601cc721427385d61a1c10881e5038a56841394f7f95aa3d86ab988169e5b33ec1058ea9197a0672754c20b2765375e56a8111009a375c1ad834f06b23aa42178f771e5a091432392be848b492c12290ee9e5b4ca45a04ea9869222243d4940d1d520bac9a8834101c62782754cfad1d52278a788c0e324893aa61058cbc9d0b00cc017919312f10916878924b2e02091484981dd00ee534c8f8421f8416087a122c2eb2496082cabc8cd706c247dc08491010489390e343800d001e1c3c7884e018d0e1c4436b8edf02622f5c98992409baf3ddc6dbcad5102d34966468978804b01340888b65084e0bcc3d48885043604f45f78b4f075a03dc96a8857036a06ec3498e75133e146c6e180e30d860d241c382171eee2b5440b8951132a27545508a7114ba2ab40128a2e998f2aac6ad8a12974f1a4c1028e6e95a3191c56294131555191e7b090b31429190e3d4821a8c6329c46928a688c5b15c458480048223044432180048533587c4244111809a04445508a7105324d24565862d083e222456287a723ce2afa316c11114ba0a649a48a7115422b2c305804d26c610a4b1c4299809a0a6420f862c853304443188a47009a0a64541857114e201e403e8a5d2d1e10b43d387ab1bd603ac8ea91411bae4254663847b174a039c4fc84df008a4d54aa38a2e8c6304440268299150629c4550807900fa10a45688631111228bc52e8deb05e60d1c06880e7125e27e2088c04d0c920442157ca370b8228f2088c04d00fa2e9c14c81111b6e390c2b88079236246b407592431f1637ac15793a523aa45046638dd70c8e48926ebc07d2256507c03a46478ae2432432384df008a0d9c9ef8ea89b6f46c46eb8a7c8223013408886498f4e5a3a088cba700f201f40268db70c9204444468e432d1e10b46f591d51d0a29bc54f8a5b16ce4df456e834f1c02594c5164e8580fa01e40268ba71b6e10b4b478deb23aa390c3248111111a3cb43fa8b671622205c56e8e8525bd3cb65358adf16222b4cab98e859c02594a721c5710b66565c2d584ab225519266db8571174e01e403e804d24aa1eac15b8649225612cc5d24db7853201345318a7915024bdc6c58a7c974f36dc5d38429053201e403e804d1bae3a644428deb056a48fc44c4dd7a6922b545888a809b6f01345d3934920ea3a142778a6a974f013403c807d15a255cc5d38db716ca37ac6e183491baa2bd454f4db7974e) (ReplayFast.packedGroup 6 0x2a8453881031596182c41c80250ae21a2425593c1043b28bc1de8dae82332b146dc8aac80e301545508a7102062b2c9a48070820700f40128103043a140408c421d820600f402a80250ae20444026838f01de022c2178ba50b5603ac74c8885043a087c34484bf0d79087e2178e990f0603bc5d2849d156e2ab456e867309564eb402c811f83f21b42081c055007a291c55080250ae20444026810300f63c1474c888107fa223452e827301d612bc5d28c7927460ce407384fd12c627e459f905f1aa628bc4218044807b01545388aa1004a0444026803d26922b2c08f8071957e479c562403d884e2d945388571007a087c52e83970a9215342f885f9174a2d3406880e713f25c2c7858070872f0bcc5b2838f081e05469b5805880e324bc517405582a2013401280551e0a01c4b75430194e629bc10c8a6882a301c402a80250ae201342138b65218a15342d485b302a2489214fc9f7177e28b2038c055004a15c4026807102a23c14440829f0a021a24843429f809a009402a807102a215c46d3807b02220a7c63c93a309e613f4b40429f804a12bc02a427380f615c425d8c5909e631e20a8c57116ca0bcc2a4827280e30154012804d00e214040a88119895e4a02038cf7700aa0094026807b0ae201c456e829f0602151408c43019fee450214fc04d00e201540128add1eee15c45b2854d023349bc2d4407180aa009408890c509761ea45d293a3067a4cc202ac0250ae2044402680710206015459a811901d610bc077888526c631145d285ab053e12ac25f93ad06820d1c1b38459042a063c0d9813121c21b1214fc57101de16ac2d983011f3217ec6ae91b3181109feaf189e90b8227ba13dcb492aae4d9a02ac103009a0444012857100e2015408c80eb04fe06249278ba50b562d3425f926b04f509fe0268111004a040c02a811901d615c40388e99110a087413d86890d7a3a5c24a93ac84f700940268119022215c40388f7715ba03bc93785aa84870394802421d8e56421208cc04d0222022c081c025009a04442b880710232040a0b7ca45147e086452441198ae206240c293d31749040e0268111004a15c40388e990f62348c9b58ba51cea47546964071801a434202ac571241a1dcc13283df164a2ccc02a8ea518110156215949500223022012c02500aa040c038879f0d1e046428096ed0e8a253c9a14119804a0154026810300e204440454103804a013408c81030f4a4cdc0b94103823201540128111009a040c045816f083a2b549a48e8d0486498c48a827b043a182c56a8b112c0509eea0683490549090e55c962f14822ad441c881716820d243848a0f237a481c426423f815e3aea10ed4f706be375c9ee416f809a04440128119269201549b193cf28e610bc7a8877b001a5a4c305829e8233009408c816f0d121dac786416f8a26009408c87a5009a015428088890d1e5bb43a2934524e10466012804d00aa2b540888ddf011603ac08186890ed6046419b89bf0d7a55cc24a816f043a1bf4380801903be284a10ec08b0d120464a27416fa5be205a081c025009a0444289808ba7861e7c347842f011501560128111009a040c01e927b0f4a14045b494d329ae17e45a48137027e018c0b78962807b05441c7803d08560154a194103804a04440268103023d05be34a8b5c823f109c0b9827f0435040e012811f0fea040a0a8c7a502a2220202ac13d21460154039873718b5040e026802502de040c121868910f6015602a8b6c82df0134012810311121a243b592870e7e59ac5af4103809a009456a811102064b5a0a8c50116d2534ca6b920d10aa09943a0411f822201340a887a5023e1dec01e813d214624fc0398b45127a1cec02a4151809a0444a19888911021dec2808b6929a6535c2fc88550741040e9e1879f0d1e10ac440808b0a02371cb768396804b040c01294068207040c012934915aa04440268151083a22243d8854902de24b496b881716822c441a48701113a284c1a08cab240608fa0b7c10302a2013420e88892dee0094b28816f02221ec49a48ad51d1a4b5c6fe84ef16822c443808dcf0406284a0edc01b15822b1c37e8e4e82df0bcc20e8c831b8505b65888a9a82a3040c0128111009a05440ed841d18ee5bac3d4816f043a2a04ac48a45196e28b49a8816d1bae284c4ef89f6843b00940888103009a31dcb7587a902de076c0a8934915aa09ec305821d2a0252c420e934915aa0d7c9a88dd727ba386c83c864723c509ee088841d2d2609ec1af8dd727ba386c297c219153109ee51292ff18162a645df835313de3cb4505416f82de086a10ec0111249076e0268103004a4d2456a8111083a5bac3d48f5103b628c41af82eb26a2375c19f85d1008a1b843748ba283b74ec440b835506a627ec7968a1682df1074179813d04f603dc1088e6282a30134081802526922b540888a6f083a5bac3d4877b02a2287c1af93511bae28149ee87091c3618c20a8ca6f18164bfc1aa835314d227a47968a04820700940268151020614bc0384103804a05445508a5d159629c43059349020658e20a8c8e50c8601340a880eb043a00949a48ad50222205c5a0834903b601ec0b795ad19da1c045728d6d14aa24345014ae58e020bac03d804d01d62b948e094d31bca37f448691cd01be2782486c90d03d62d2494b8cd69627)))) (q (q (ReplayFast.packedGroup 6 0x37f66fe82eb243d374656a852f8a5e2b746e84dfb95aa1bd438e852f1ba350fc56a934918b629c26c0cc9701ba010c6c08f9f0dea1c7438b871f188a2db26c0c0dd1e320684021837f023a030c32882012a7a010c1bf80dd1e32068410086511b023742100c1dd0402003a6e8c04306fe037408e80c3007236ea6c0c6510ae616b2328c651004a195a64bc04306fe037408e80c3167a2c846c18f190342325c2548cc792ba004264bc04306fe037408e80c3167a2c846c183e7192e5af40314c9789261374642c55d2ace148c43140dd81ce0372641c85f18b314ac30e4b3d86fe031c0d18ef88a432b1455b8b3d157d0436a7a8f4c81bb1484086837f0086037c64180c7020e03741f38b211ef2554c0f3823d00c6116c249937509523c4a06ec0dd0a421c7ca2480510e3a1bd40688c5899070374290871f2892014438e86f501a2465c62c4051804a014262ccad50a5e50fc62c4c5b9812316c2c24c59952637745414c098aca158c53b452f95422a7c2978aa29643077417783e716412db622a8f4d29ea52a2290c0e3021a0dfc02185211812316487784a901be2db262cc37f0086320a290c10d06fe010c06180c7020e3164aa9852109c212a48778c8385a6321262cc01716d91486aa9849307c6018c16a8c5881bb04341bf80430e2e483c10480dd21de12c460484e309c2554c2a1849508f230c206ec71706fe010c907810d01ba06240d080731df212b406384e309c214841f18b73adaa018a086c37f008616cc2e7810b16e61c5c9078cbd192e01ec08683af07ce0f4464183e2992f010c1bf8b730e2e082408590ef0962331c1f18c97065a08b437787eb2ab5325e38b8c96998f2dcc38b8043198e341a104c20905a60932641c0dd00e64d4c25685190aee320a086c10b16e61c5c1bf8043241e04341968c0b21de03740c4807326a6116c256822d0ddd341e2588cdb8aba137a663cb730e2e0dfc021920f092655ba65ed3d1093237c2641cc8319672abc5638acb0e0650fa641cf771905328e38b92fc96e72dcc1bf85b30b9e042c0868e0b194632f44468add065a071c7bb8cc716822b146598ab6998f2ae45578ced159532f620e845e9947042c70585cb0b9e16cc1f38ca3038e512456e943f285e2b145658cb38ade2ab263cd43f158a29c45498acb155a2a843ac8c789947042cabc4c83916a581263cc8370e512dce1bf810b1c16172c2e78c79065a0f9c5b94c798b9e042c2e581eb232e2dca62dc8b50bfa2a5262cc24d067a116a605c07d00f20b4c126806f08b530261bf80431df2138c27081a30a422e961f193b900c52dce56e94a91196323422a48cb91962a1a5b6c03703ba080c1254b5d804a19444434b578e8e378259ac0dd1667068475d42c185820ffc81b4b258d0e37ea58bc565152d2b961f3889110bd277e1b791610009272e38f837b26490efe61f85c9000a29d45528a8722f62a5a18bca3314960c5c53083b105c20efc53a43179466292c1708891176e001453a8bd5062d24fe1e38d80927b21e443d818e925b1a2487086c303da079493e851d00c52496b789366921b1c24a7a48e5a80634c244ec5930b822b7a368c0250da1210ea7a8a6e8ef72a94a7a8a748e7734c451546d18c8212cc85e46438d0e1c446b34631949e16dc5264513851e0a5423044f383da1afa277c01125f11166877806d16ad022e9e1842d0115103e38890e48743109c442439794060d744f343398ebe453a14fc34917f909ce0f2801e82830d644714111853e29ba038ca6f14b635b44fb40558e022062026c9db13cd00960268111004a0014038879f00aa3f6c04584b100090156012804d000a01c402a83fb0222050210fd623146d08764a7873e82831a3c9e1808b085e140478396d11ed101c60268025000a01541fd80710e1a1a1c6bc821d0ae21fbc2f885f90282387210ec025000a0154038870d009a35e434383fb2962044481888d1137e46743d4821d028210bc3f68d9f1cea0844aed923b067e17ec93b821f149a297c6878a58843f5424b1e950914e629244fd8ca314610876343870d0122067463e4141804a001402a80710e1a35e4343804d0be217e45a48d0702623b5c031407180e201340a0842f110905ce38a8d268283009403890cd00aa4fcc1fd80050e2605cc43d821d0fd21fb46cf8ddb042248ec0a0421d82e621ec02a802500e20fec002804d211e432403d821d043e44ac910817a843f1c4c25686911bb64a3a10ed3ad1a2e12b4947417380e201349ae4141939652fa081d57d28cd01c60a08071004a0fec0028111009a30ac008800f02061fa4806414180e2015401280050222013443d871301224acc3f492b5211e43245f44119909229ca081c00d02f6450400681410a0d01c601283fb000a044402688890f5206740068011001e4454389885b1aa601c202ac04d004a222c442842f00aa0094002804d111630ac1fd8111001a01b4007911518fa1c4c6a986ef00e31fa48a04055804a01344458885000a2c9c217819c807b39e4500402582220134012857100aa2a84538803d148e040c56588390c1601c40b9838f043e4a049de850312c60464329821c82e715c403d81730f4a14045ec8b1727fa04d45a486212da249ca10fc21f023301545508a7102062b2c305803d148e20e49a48118843f015401e8a4700e2) (ReplayFast.packedGroup 6 0x4a2a74cc7f515bd3a3e5d1854309c53a3653a860b159d3a0e175929a9c9f169c0c58d669c9336ac5728c599ce63162721c0b70b093876175837724762f04700c211185d36a61be82eb1b523fbc0bf90b69bfb299454a84cf1d4e35ba6fdc4b31b1e422c2a190bc9bd307ac35d804509c9216e67d84b904161c443438e6f1d52475442d82f51cea48ac61c4de18a4e55f430e4dd19e5646e481a4d8185d64f126b0c0af0b0a29d21e4cf1702d21a5429384750792018a683c9bd004a2772673c78b1c05336e31b958299b31a3c6ff4cc7959e18a454a4cbd9aca27a207ac80d01e9325e6b289fc990b1a4c8f592d100ee4aca63cca79150a17fc53b4c2f9e4a026c4844c1985d60d947b78e5d24762f7410892e5002a3d2a605d3170be617dc2d08c098a8e11125b6ca7b0ffe298a59ed04f004a2cce5998c0914c52cd625f8826966730247474b219f4e21ba574c9eb14f2359452749cd94be181452649359d4e3d22103c2071b8124ae8749001074d234e41d883d151d1d6e3ad9226919307b4031472f972a2b32300ca7521520b84525805b152e454455241978c02065a321d1cf14e114be5348a8b0bfa2a62268caab156a494c54f44cf916a2a5455185fd14e511e638a882880af1abc23c8abd00ae1a5c175858b0ba64422264c3af1b99015e34d84c9158e17fc6c282eb06e23c94057805714dd132623c8abd05d60dc4312869b0d5e173c60c888b11222b2452d883d101a21cc841886f07fa29143c18f9b1dca0f7491744a78d1e124e38a8dda88f311e45649601158e1a6c6c2872320f23aca23cc8410e46189440690c32be5114e7a28506888f253c4e6444583161942001c8a911e6158c817859111a6000c253432380860dfc01c811d04160826126824b05aa07d208ec687186233ec20d8b0a822712b424a84de81bb018c5eb8e86807304742e784472692190c23c806301ba00e4021837f0e2e082408982f101862cd40068cbd1d7611142588d071aa6071c2948323049a114c1d783d1129e13243a094b10925132622983af008600e438b837f0412044c0618b35001a11140e38cbd023a173c22393490f521e84a1d8493a80e52b4574445386fe044c06193e48647114c1934113888e190c23c806300720dfc0218717241e04742e785b3064637c408984ad099d0c8e24c8493099d044e223864308f2018c01c837f00861c5c9078209023a173c2d980dd1be2133c24d8b33023a044c057864308f2018c02180390e2e137c29285531be2354c223837f0412173c348849b1ec61bbc3c184c9064608b422d84650842224a264c11d088e11e401c837f00861c5c90785cb0e5e232415f927d20f21f0c49a44478c8611e4031803906fe010c38b920f0412111c29780c31b0612b424984de88f300e438b8e008073190c08e80dd00720f9c23c84d1099224acb5b806292570f9c1bf892b18ea5b741788d8312c614748d4492b81860f9c49549638fd61fb4242492b9ef208cc5da44798072190c021847905aa0b4c031852f01862c846c184470926358426f847d1bc92406446842108bd14be1f380dd06fe010c63a8ebb2dba0bc40d0849b1b0511e601c91970c861cbc0f3806306fe010c126803907ce0474061811317ee302c23c849a888f0f9c64242018186360a01cc37f040202bc01c82f1088e0c9a01cc201015e382c08e85cf0b6600e437a805118f114665398a85152a17f460244cf92d6258c9e688fe807303741bf8201015e3aec0d08643174a010c705811d0b9e11140e381dd007209341698add093625ac4b1890111fe01dc88786731bc1126e24984cf002100e606e837f040202bc75d81a10c862e9402180390926126c03784cf8952336a24dc0dd1781111e10080af01ba0dfc75d84471781111606e837f1d760cb4229872e840304742e585cf0b660374100849d088a382c622849b1506133c53e449ba692512424d8a711596339c550449b8936267c7c38fe319da18bc55d4445823a080426284bf09920dfc02180c30a32111223cc22d08f114660f591c10d82358401d42018c8614bc100892b0186146438e8dfc925703741bf8ebb17820bac22383268c8703741bf80c703463aea297c0dd06fe146438e82eb0836329c94d4519823a11162e585cf0b66111223cc41b1bd111162978add004a2db2100c0dd2246010c1bf811d0b9e0804222802500a211e40368c2f125511e606e804306fe045c1698c0b06461cba222c11d0b96173c2d984450e3a14ba222c37f023a172c2e785b301ba14bc0f5872f12ba3de4222940c8403010c1bf8201023a172c2e785b30226382c5d2852f0b9619442e78043004a01444958d532c9652bc24985f10a46137a08ec0dd06fe010c08e8f19015e030c0d08c971b0211e41008519167a190c6638025037201445d14643967a11e406e8f190342010c1bf87170c8608240088e82998f2e8c38e871f1ba12cf606e8f1900860dfc08e80c308f206841008cc7007514662d784ab19b111e66c080dd2666387464b8043167a37ec01281b900a22b5423c82d500c61574272849929522b745b3845488f3387406e804306fe047401281b900a2030c59e824d0e5e06cc01c81eb03ce534c25484790a32018a70ecb3d00861c5c25884e30aba018c700c1e705aa1cba6fdcc3f192e0374021837f023a030c0578dfb1ba2)) (q (ReplayFast.packedGroup 6 0x3ade14182d69cd70d8c7f74e479d66294a6dac7f1287136a652685c114a5360e530802514a135fe216842f256a00324b7c4b30d261a444b787e90b9203b42d64d73929e1d1268fc0431ff2039c6b9818120113466754885b041633ec5858189068612e49d64d01804a340439f873d24e201849304d01804a1db43b7926124e21d12153c86f054e21ca66dc5bb0cd1332e38d91a0995b1a243b58bb190ba1af44ebc52717611d4e217800c85870bf4a2083b1061e0b0c3a98f7491ff0bf452a81d529b10b0e1618a6891d747645374149829206a40b543bf87ba21dc66d889111160efc68088ff1afe332c050809b00265c2c68c80c51632317417683ab1a3e018c28e85230d8e1fbc39b88eb06ca3a542f448eb8d8e3e9c327940f27e22ccc65688eb13ae2e242a84d7f91fe1b1c68083bf00260bb41ee8d7f120634645cc801307b208540538b809aff340466d887707ba0bb41ec8045077e04cc04e8bd7064e317441088230c3a148c29384e49a330bb41ee83ab0982017468f48ff9a020efc66d888b112221dc17688ff0aea1fbc68c868714ae27cc55d8a6b15362a340cd92389a3323fc17683bf0aea1fbc680801310ee0f7466580af2e1603141d58d1f09822c643478c5d13e629ac54d8aa7151a17ec2e18d189a3f0184144861d18b9332e68083bf00260bb41ee891f00c2017430e934e91ff340466d888b112221dc47f8cad94ee29e47d393f114c62ba62fe8ae891ff0f741768877077e23fc0098365064a0c9c0f6970b01422e6426048ff99b6222c6808fa710ee0f7447f8ccb07fa32b45528a9713fa066c2de923714e9344e1b283269a03336c445805a99970efc00982ed07ba2fbc04e8f0b123d32b61768365064e32b417689c3151a0d9419e924b0f770c94193858d1cd50efe66d888b10ee0bb41ee8d1318ba0fec68f8365064a0c9c064970b1ce60eac6da87230e621cb413687330b1a0ff466584251a0232c42b9847d195a193c2a881f90466082c2a983bf15762a344e187ba877f3e9c6bf83bf1b06270c5484d838f1621d26bfca81150e3a0453d4d1f99b60bb41ee8d7f064e208c68f4d7f9a2631743bb876b07ba21dcb8584c106ca3a2a68fc87707ba0bb41ec80451a26317466d832722fa20840f286bb0d62332c3f7847d09c1344e66d888b10ee0bb41ee885500b64adc08181b5050a332c68f81671a260c9c345882119ab335435e4d1f999603240318327123e149c410971899b7347c1fd8cda9a3f0f7442f88610a561a9c17680131a261e6403190e7013a4a92689c05d02ce247a66dc3dd10be218429586a705da4adc14480630206059c0da891e999701dc03a8073007526be38c86bc90ef0bb41ee837d064e030c06383fb064a26bc35788d10b1921d643b87d310e926be17683dd135d32965328a8b14ee16d4b7348ff911622445298a6111fe0fec5288629107a430c52b90591c2526be96e8ea292e709c475148ff87ba2244529888b14c223fc4f3496b9f3e2e8a47fca5505da0fec5268a510bfa1ffc2e186290aca19942a985810b0a121c05783272372208441184e48d4f0bb41ee885f10c22e345eb877702ba55f40f284c08d0b222c1bb8ae507ce36ac689868508be22140b18f8e8d0b108420f8b2f08ca0a3c16b44cd911e36847db91ab007511663fc93b4871f257c2e68da901ce13342d741158c52420a007cec314d1003622c868500760e3c4d78011001e003435381151b06385c76a46a788b21a1401d838f06b200ec1c789af0022003c006913f102d143628685808cfb19f422c868500760e3c38086a689df1dac344903888731c4421c44598022003c006897300760e3c2778115042e26bc22c834f15d9239e5eb87770ed60f8475b406d89de219c877806d11ce3294179834291cf00ec1c789af06920d847d5881689df00ec1c7867d135e13bc01d838f0cfa26bc40b48dd8aca276a353c9af168119f601d838f0022003c00687f71b063b5221cc6870ddd086e01d838f135e239a01dc0192d2500d641e8cda8033003c008800d007600d400c84390e26086a00cc00f0022003401d80350032086e10d8ba28033006410dc67d004a1a9c0078011001a25cc2fe85cf2316086c996856b21de01b446e40198022003c006871911fe1c7c34286c70cfa009410d8651199625ac4458b270f62347c643800f001a004400c885d10c246bc49d8747075e3b546bf81149a3f00ec01a93f509ba1dc47234ccb8022003c00688ff0d4e3d1c41b910f1a3d23764ed8cca8cfb003c006801100324dec33e84390f16003400780110cfa237421c467d8e2619f246ec21b265a4dec406862f0d8e21bc008800f001a20f400288dc99972e0476a421b8b92086a46fc41d0689086e0078011001a00ec877806d1f0216bc3f68ee12d26332c08a8dbf04362e0447483fd21ea237a665c011001a003c7c085710d4e25cc7709693111e332c60f918b22a23b52770c011001a003c7c08571007643bc32a85ae935f003c008800d12e626bc99685b52d2526be00885b3001a003c4d78f810fda5a4c2e188e923153b5e0ea8222935f0e3c0078011001a25cc2e0969291cf1fc45fe84ef1dae0452277cb4111ce10e458884ee91cf0d24008800f001a43bc4d788e700323b8498b49af8022003470b89af1da93b5e5fe8359069e1162757c05d04ca) (q (ReplayFast.packedGroup 6 0x1a2424c89ae9c5b18a42eb45878c52161a6f7c68f1bde4fcc3b6870d1d0d37be34787711c5a1c3477686bd0d7e1e8c28d85270e8637bc4318917094e264a716c7710f9251041df8ae5146e29346f784fb16e2299444590cd28ad37be3b88ae5149a0efc51b868f0f921f2c39e87830f3e37bc53a41c19c5a240c0e082fb85f601ca8e7c54b031600328dec36d26dd46ce6948acea3631a2435e86bf2602264c8d6d0130a921cfa8d5cea502b6428a6b0c01700262fdc37086be861307e41b880e706861fb418484ab15ed31361c782eb154a29d40028a970bfa15941b888d11ac23c946f68f88871f0bac1b88fef1b7631341c751a9954a2edc54b85fd0b16224438c85ed179652728d2c0131a3646742a687b2a34744fc9ac51938e2e0dbc8c5c895105145deae78a4aa2eb3a9c8b9c4cf109145ae2b28a72a29f1fa48a5c73f0a921d0a787c7a11e1d45163f485730ae2450639f87450a3e14123ddc2ed06ca1eea89fc5750ae601ca895c36717d5448e2119172a1e30b3438282229d1f0e0c5d94b47862e120e1b293dd1c360efc7c48c19090505ee51983bf13fa3a3c1b282eb1d6a4f743f78e1b168e3e24348868f183230bcb85817b17ba402603d807d08613ad6530819b0b863e9c3344e8f94660c5c38990c30b9212cc022810f1d1e1baa25ec5fd152d0c5e53a836f1d6a12f4002805b1d7a0c5a25ece95167a3ad45198aa5152e3e9c2fe84bd14c2224441794929d6b477453a889106f63a541df8eb51f4e3e9406c4eb586f63a545438aa50b6a22445309125000a2a5c2fe86af192d12f6219912b000a3a54a078a8721e2448c69b85cf00861c7ca358eb5002a402403d84bd174543c654b8aa50bfa43c2895cebd154a4494a4885fd152e016c18b5125877e3e96861871f05d6492c9a8820b23ee06240f38431230e0aec7d286f0961f2c3c98b512398865052866c88b14ce18a453a409f813e2eb2864cd8913c53f668668a968fc3310c1fd861b23ba222c86483bf0bf63e9c59986af27e2524488b87e1149a32f453347e1a1ea1f847ec880d1dea270c1fe89db13ee0dbc791878b13e5445e9f889e3222b2894887cd65143944268a88a9696c32d84892510385f243f66f68b46a1ef39cc42f50f594462a244ed89eca1e32a5c2b29490a1df30b486b90e9885610a400650d7985a221497090d18c9a0032866d15113f943261fd861b07ae3b14448852b08224c7285cce951f4d230e96d889111852d166ae8b4500e542de1e38dcc926b24d455c492b9d7e24aa859c365238207ac85482eb239a318c078859f1bc942a61758365239a01e40c482152475429e8e082eb1a1a424c8e6810b23ed424e3438c810d7e14a48df5087a642118a842d4fd03492ee62bb8bb8a09f09b4b4e467d8842107c33e45dd8bba2b2a727c5ad1c9e16a281cc9fd0f0e27d2818c9f70b8a29ba811c5530f8909fe13f95baa02b2b6c39e892709ea0032808c6870e1e4002806c29303e140068388d669f571c447d54ff793fa27b449b89ea9eeb1fb487b4d4f8d1e1e7c6b98d4e845b08b45454df980721c547fb92ed200237e47b4c68f0a3e49847ba4df980723fdc976868f1ed214a46fc87ed05e24ce40394df98eda018402f92ed0d1e247c06480a11bf13da601c8ff725da0c6c1b98f69201a0c9486b878185261e02806c2f100e6032402e8781092a37c2802cacf2caa2122800c7151796223c0a6868f00b6367c6fc87ef00e6219428190410a564d847b44ff78e2a2f2c7cfc44926a13e3e3148a669ebf2ac454c86291515390641b884a9bfb2b1c54889bb14dd315e5458dfd152124663d0852f8f46003220ac41500190c6e01c815e833f34b4379819f00dd08063f586910d26080463a415f87ce0dcc0af831b0a5d21563768e6f0f6514be8cb815f26c2315a18dc2f118ea0c94062829300c614ac62b415f8e2e057a118c579030b15dc039415f8462057c0c282eb07ce0dcc7af8c750fde1a44aa99384846b12cc2d8418586e61fa43f68575253631d473980c882bf21541f383730d1e2c640c280c502be0c943f781dd0ae624620afcb1910aa06140af80c5015e1a3c80c876b1f0e0f9c1b987ed05de0bb418d89191a5a5b0443286eb0dde01ec3958485090e067c22d8235174616cc29745879f5221ba297cf770a5e190cab6452f95a63b0c2c185870a5e1594116c7031521067e0c68e40830b1a3c80c8b1907ce0dcc19683272dba0bb417889191a5a2194377819f045a0612118d19705d608c2432c68f001a35a488142319f1e2c64062868f10ca3e1c2e883e706e60c943f781dd123211dc23e86eb0dde1e84118855f09c93e3e432888d07ce0dcc7c78f9f1f571a1c94d4f9f9be212547c54f8f9ce6027c3be4865911a14a428f877100ea3e3c3f587ed10ca3e2a7c7c05f06e631d4064809b27093e2e3f582ef05e2541a7c3c7151f0322445e540778f0e2b1203ad37526a101ce039807700ea00327bfc7ed0fd6009444685091f0622027bac72b0dd53da6175955a830b05ac0c2845a9ea32a1c4db8a749e9704c42fb4f498c0a36c27a3c63715293c4e0128a769e232b2c8ed8acc9737223c5cd4f0d95321c145054f0b95161c145044f07952228b454f8ac71e0b17fc8af4ef9942e3acc5044ee1905a4c247cf4ed58c96193425990a700193b0e534870314dd) (ReplayFast.packedGroup 6 0x55cc12c83af21da142c09283dd146d04963e887cb071a0e2c12a812484b3003c4088f7714de0c6c74c879514ea00946288a4d229255cc4318a6704b237843624259801e20447bb957303d6281448d89e904af030c094c363064d049e6f08862824b095c12c800f043a2b7c5378a6b126226d44ba87c9024e049409488b3117e127c6d24795843a29ac00788111eee1a245368795149a4524ab987c91c0e31748f54e0794ce08745358a6d0f2a381a74cc00f10223ddc3448c510fd20c6c52691492ae6018402e81ed07da57a419580c3013a026c4f48f011d3229d2780c0250c393a6653385fb19c61874311862f27a63c0218dc00f10223ddc8a4957307ce0c6c533885f10c629bc4468a751d3201840f694549d330874535878b1c0f003c8a487cb169a37d4532431b801e55cc8a488111eee1ddc3ba93c513d2087474c827f28aa07ac6788a04843b003c4088f77229255cc537821d149a476418d87750eee28143848e06a463137c27095670ba2150c6144e07940a360470351d9801e20447bb8b25001e20447bb9573229208748ec8a4c9c0f204470351d98d0e0f9c43185270e1e26bc0318167232d087600788111eee1c3c0079231140a29bc8ec8a75004a29948a48a6710223ddc3439573246e1bbc376849d0f0649140f2924f0e8e1af423993c1227e0872927c7091a79491601286870d7e32043ba8bd708e643b49e09245096615ea91bc00f10223ddc34391492ae607e491b86bf19021dd45eb90ed092a49141088072a48b0bc4062832aa46f29bc9188a05059a003c1ac870924e948c6007957310223ddc8a48687081e48363ba920ca3b310cc0078a6710223ddc8a495730f92219c44b86a729be28dc08a8a64925b1a9c3b591af171a001c0b4892c9f1f03140394e0784fe33c44f449af8eee13ca10ece0714c5003e5378f8f14ea26bc538800f23b248c4a84888b104e087487790d70b9a5cc451b421d9f1e29d4918950914e2222c00794410d0e4764012821d246e490c1d09071100e1942921cded15c548de5388f8f14ea48c4a84888b288228dc91b82dd140948de4d78a4d2462287c1d88f8f14ea29c4a84888b23b2085c7e4901aa463003c53890c314e248c451b83bf27e60bb4007868706323e3c53a89af246d48fe2e487b909661ea45d1523785da406c1d78365169e5c2c19352319f1e29d401289af149a003c538821d14da1f2c810888b14e6133c3a58d4aa3b3003c3898a709f1f26bc5268a71043a29b43c387c9225a34c451b83fb1f1e29924d7c9af14c629c410e8a6d23b229d47188a66935f29c400789af27e6224482949af94e226bca8483771e5548be3e48d30935f476453a8a7114ce087453687c9176e26ba8f3c02527e63924a2051d994e2003c866c7131735003e538821d001e433453a91d90b922e6c20e871924564fca8ecc88f2b2a209c38c9440a19b08748f349af9da22992007ca71135e28145378a4d059a29ac37f821d11d629b48668a71149a476453589af140a0874445922f14de29b42bf800f1b8b17246e2522f9116299c4d78a0514de0b3410e922b07fa3f3481b89e8a457222c913c88511065bdc912c54f0ca147665378a75043a4762866d46914e526be4d79441219a350a8f3ca6f23b300145328a6d0f923b4453350cda7e651041df8a37000a29943e4888b112247624d7c21d14de0b740028a6514da1f244d7888b219a34c453a49af94de001410e8a6d0f96542453984cf03d61d2c9c88cd6862318a4594421d935e0874a8493f30d12479c1f18311075e582480d4311862248360f59306a3e3232419251e7a3ce08749f9950923e20bc438c9609241947c610e93f30e320874a8489af27e6479c0f6806323e20d9419380c5241b08749f9950903ca01cc0f580450d1226bc906522180e648368599203822612b42af85431fb547ce17682f124fa11d403951f186fa4c628f3c21d19fe5422848c45f08ca0ab416b421d843a26bc7a2944121da217c8d787990ee6059c8484c3582ce0ddc61a51e38b92308a848d44123ba3d761b28f5ca0431c4cb664f458d121dac5c6885d02d2018c1489090843b26bc445889114ea29bc5268f450f061e2c535868f0e26422c37686eb095a4084a208ffd066e1dac0f48bbd043940865338a630c5e1f248f34f45912229344458a750f923d143b591f128812ef6901868907f64b542828b5f0a921f845de4f45912229344458a75135e1f248f994410d121c6419b86bd092a478c90190211e8a141402d8a36a4071a243a1930113264b543f08b5ea3c7222c53a87c90f9600148f18a64a3e71f248f8c3bf23d744b451b51e7877e420c51b51e3a19a21ba8eac03514dd37be3b8885d176b2dc429384ee935f26bc6f7800514ca29ac8ea87e90d1229a4a2085e906ca30fc6a18e9514de16cc4458b6d14ea3a0449b81f901a22ed28eacdef135e017c0308e8728821dc457283bf146e001453287c923aa4c045b8888b23b34334b0d51d5935e017c0308e87288247541bd86af1eea37928eacdef135e017c0308e87288247541b28c630b9e33e28eac771077e2b9402f80611d0e1c7c2f491d51cbe1c7c1df805f00c23a1c3b893010b1a48b427a8b71251648ec445947d2a95475600b848124f9397e38f80050bd20d946868cf90142397c2bd4e878e3203724d7d3f30eda))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c3e5913f18c22a0a046c00f0fea200c12b8a2f05da4d241ee8f770d4e07ac0f281ed18ba2d34046850b112e13040ae80630a3a139c39d89730156254c7ca888892e7095c00787f5100628bc7bb93490d4e02346f2473b85da0f7443c887b24f225ca273d1370e861cf495d879f0f4a51ec0068183068d130612b9349001e1fd44018a2f1eee1a9c2858897011a07b462e8b4d152617ec17683dd03ca2a843e787cb17de130443d87ef0e7a44fc2738a830c4a175a285c00f0fea095c7bb9349100628bc35381ed18ba2d345498aa10f921f2c4468acd0c52142c60d8bee8a17095c00787f515424d244018a2f18ba2d3454986290bf61f3c3e581230bb102360f682ed07ba079434492a70982028c04e9197112e256c213808d04e1095e61a850b001e1ffc39d8a5528824fcc1df8a3f0f922a6412b800515162db408a8ab096db222c8d78d4316da0ebc42f87990ee6059c7ae4257801e1ffc285944127e6095c558888b2041095e007850b0ffe510438993f30e760efc63185c92806095a61ac50b001e1ffc39d8a5528824fcc1df8a3f0f9230d45588e05225930d6285800f0ffe1ceca2093f3004a222c6a18ae516da0ebc60fcc8310c12db687d940495cb0fbc87b473b801e1ffc285944127e625548f3873b1561255644883e712762b943cc877318691cee285800f0ffe51049f9889104b22aa460f85c9153238c45b6462d9f6e3f84722800c8a17142c3169509111637144aa462d92aa003c401850b0c5a278c2e68a33144a1cec79a8bc48e77003c40187c90f9600148358df3144518b6638800f1006142c51989550e76188c51286290c5a288a638c50b001e200c2e18a248e77003c401850b146654243e4873b1446016c5db905a8e77003c401850b0e7617f4512473b801e200c2858a332a1209643e48c7111223bcc3ca873a98e3142c007880322292556285950904b2003c40188d113c625544ff8a25168e32d43ca8891111631c451185fd222d32d600788030a16289465a8025144617f45a38719144223444f185b91736443a65ac00f1006142c5128a2b144209647188a3298e328cc02d8bb714362874628c2cd080640da5a3ca211f8618bc0128a3292ab0b7400788030a162884a8487c90f9622444458a25146618bc4aa906b10dd2556343871b0f92376c179905a8f2b37bc7a2450bac121e54285800f0ff627ec38c8a850b722d1c52f8aa303365b344aa8894968f142c38c83772342003c3fd8a8515465094285871906ee4684b2a87190a16096400787fb0f921f2c6018e3110de0ff456087830f1648ec5ee86891572084c8ce80e90121255601285188f9b1a1c1bd81eb081e093c14781eb223d142e285879586ca3caa354c5c90e32363c25987b90a862e8a285c36505d65824745850b0e1a1c6c35490a9239a03c405387ee8a170d94b048e8b05d6142cb668c6312aa429c02281ed0f2a3a1c02f83ef064e0314910479590ce1f243e586870d1200146088b208d5b125c031468581be090466a80728a17142c6a28a868a17003c401850b0d0e1c341b282eb1bb65b348cd888b154a23440bd85fb0bfa2d1c54b457b9bda194a298c18d0ca1142e285871b12aa0b72285c00f0a161a148d4450b800a003c65a888b154a2a5c2fe849f91a20e3675a89fc84b32a7c00787fb158e1ffc5558803145a1fd45628259093e2a443148625071a2b24540888b1b39127e3118025000a4204934438d8c5218945648a81111614c41b2838c88731c3491f438d9d1620a489f838c84b3003c3fa8ac50ffe2aac38c8258871b1aa46f24259801e1fd45628803145a1fec563831b0f92096218dc88b2d9909661df8a4515923e0484642578f921f2cadb887284ab21747f2885e845f08bc21c421d9526190c2738e2c824b44fc658410785de0bc4039400f801e55cc1758a67001e041c53a821d102204940288a650c5229ac3e487cb19ed041e0078811024a3ddc38e8125043a003c4088a6f04aa45240288a6b1eee55cc12c8257149a0d7c8cb841d111a31147ef810708bd095e50281250dea0b347738255001e4524533821d102204940288a650dea3ddcab9886306360e3412b8f78871b003c40881250dea3ddcab986ad03ca379489f8ad518e10c6e2fd957d02521ab40f289e91bca44fc7de8ce284b31e0c475876b0d122d7c39f873d1bca147424085050a8e187403e8b6510a255f212ac00f2292087453588111eee55cc1ee83ed07de43b45eb82550f0623ac344928b0e7a253c28d906d2d920c7419f4255801e4524ab983e7149a20447bb83af024a1bd410e8a6b0f9a1f2438e8a05203633041ac88111b763562094c0c70251049618d8a4d001e20447bb9149024a29bc3b58a6d0e8e087453582550afe281212ac00f10223ddc8a48125241a55ca092c00f10223ddc09286bd0636095400791492ae62044a60425586362934007957310223ddc09290e5140a29bc10e86bf03ca1af45338255123627a40128de506c644fc23b91cd01be15ea12ac00f2ae620447bb8125004a087453590e5140a1c0435f81e50d7a0c6c1fe8de5227e11dc12a857a824b08740078adf001e0c6c4088f7718a209541fe812484ab003cab9924d149a204412a4257801e55cc408825704ab27a413f9284824b0c6c74c879514ea0094532800f10223ddc3448a6d2292) (ReplayFast.packedGroup 6 0x234c01283fb298d239e52c883b14c1234e3e488d31d323ef47588f7d1f862a3c7cb88e69f871f2474c83bf108228ac7e189f5014a45445364fc391a63a644458fcb1f793df63e4842711a5239e50483bf1446239c8528a8a91cf335444583bf0e1a1a1c9218ff505e6456421388e70d6d3a667be8e9915813ef646987c911163de27cac3ab120609c27bcc2f3084e0e84441854f2dee1ec494e82b512b60eb41f080a30285234e4698ac310822a5a7bbc45914d13d7600680e50b5d3d1645a8db09e6b0eb495683a49de702f452f44938fda1fa42494d719ae227f2777ceef13ce454c4f14eef9dde0d441a68a029ddf28741ab89fe9dcf003c53a8a6b1016561a75ad05f2d893ac654888411579381670289fa9d33210454a4e45949a01345294cf799ee2a72716ca4d13ce40fc50e4e078e963ac2702caa313b629ca6f7d13f25ce45126f4c7a50f4e00326f0d473097634726e7cf4f2c79369654c8a9d0e922a7a62ccb6b18b21eb267bccf714d912f625e8a7499c7338c5354c6198c2338a6acc5fd0cd535168a88a2c9a732e0c445831699ef27d454791511455338e4f98a8d1536387c5144b87840a2e1a66ac88b21dd330634384b31fb62c8c89f864293af275c51d4cb59f42505a641d151143913ae27592ce98e329844068a4e91fb1a3c5e9879f1c32063432889d30a96347247cc80f0fcd22c600680e308363eea3d6c85f1cc209522add4730f590b1e24682c70ab645ea163c34b11f223f445088b1058e589a630ca8d0aca29aa61aca090aca28125f9ca870ad62a5a4b9c97314f52db6007958696ab003c0004b178bfa355247fca1d140628d417088fe93af286c51b915113c925ce5108973140d26ae5288403147525ce51c8679149d02b6056807292a72a947ec8a7491ab220c0c6888081d3276c4f9403781d200da3e7c7cf154a203453c47cf9faa4f6c406900e8f934c0c5218845151d1cee58b8a748d6f275c42e46438b921c4c2598b090a9e393a308c88f1355162644284210019161e039800d01fe1254b7c450b85d636ec0738e571f390b9e175834117e605f48424257abea0cfc108827081bf282c4ff835513c21fdc7d683490036095c1738025000228041798fef140e037c50b83d712fe04dc09f85871dca2d342854587804a28645098e311421142e58c8ea502a6542a06fca0b06923eb44ff835513c20b9c012801b0fee095c0008a0105e63fbc50385bb14262c4450795f51cae4c6c19f800d01be084494882191b9e2832173c01b13fe1fdc12b82e71fde1ebc3f682f51e820ed62558b5485cf006c4ff87f704ae284c5058a070b760ed43f582f305ee0bd47a08a0100020b9c50b8219141a2d0424a858885cf006c3fb8257111a377c441854f0ca2068417343b594162824503801b13fe1fdc12b83b489cf22346ef8e570803489444143b58b76006c46a8ddc876718dc8ed432185e6116c174828307490ba61799321067d0b9e231845f00361fdc12b828d223a4c84173888314310b9e00d87f704ae0a8405a8a0084af10742088a19043b0a84500408d942628046af8a10801f003c40187f504ae4d24517808d043a09661f382eb28a5049e3b5868920da0b9c093421d811a095c00787f5100628bc9a48f7706420fbc8768bd71dde095c00787f51eee4d244018a2f04b2023419083ef17ae43b410e8aa114ba0ebc4fc8c2105d10876aa480c3254e0872190c00f0fea200c12b8a2f05d609647bb93490212190c52e808d154226544a88cd706560c9450a834906c60b344fc827f2e16066c1908a4712361104160840107660ed483b866e86431a9c5a78896843b1264361410b85de47ca084c025112e537a046c2572692087400787f5100628bc1908b7f001e1fd44018257145e0bac7bb81090d0e2a8410e802515260234541862515aa190c0f6934914ba1c3c06e83ef02150c8600787f51006095c51782eb021202349a48f770eea2f5c87681290ba207ac02286bb0d6e1a1c9188de90962559a084c257001e1fd40469349100628bc7bb81eb05d60c840848bd70d621adc35d81291bca01142e890f28643003c3fa8257011a2a0c550821d004a2a4c4018a2f1eee07ac56a82eb03ca1f2418e91cd01a23772084c257001e1fd40468ad51506200c5178f7703d62adc550821d004a2a4c31287cf0b1e127417586432692079442f8863111a2974084861d021704a46b289f882130bac293852325d20d8c19391cd0212042c26e408d84ae4d2410e8025011a3ddc00787f5100628bc0f281eb227e139c1758de517324a9c35886ab01da0c741908863015a05740a2864d2541139e12b8f77001e1fd44018a2f03ca44fc70d44c19bca192489f95ca843b023412b8f77001e1fd44018a2f15424d2412c87cf0f962b34260878b0f0e2adc55f86870ed60872260c257001e1fd45508acd011a200c51793491eee1f3c3e584c1157e1dac344821da622087498044c184ae003c3fa8acd011a291c4018a2f09ce0bac26044e7801e1fd412b8acd0f9255da260c257001e1fd40468803145e3ddc0f6934907ce13045498b4d10c61ac42738e971a71139e91782588983095c00787f515421f242e98586811b095c00787f51eee02343588803145e379412b800f0fea4d244018a2f1eee07b40f2808d0ed60f7487387750c22190c54981231542)) (q (ReplayFast.packedGroup 6 0x2a7c4458ac920c600145488629107a0b1c54082f101ce0dc41798c1b06810b1e5638fcd20c6157c51680051522162c5378a5b156a222c5648a9f24d220f482491990bfa173c07989d1129a0dc461f88d1105a284c55586f503aa0b1c725455f8b16296c1788877148a43ec44588e1159115161c185cf0e2620c2265c88b104d11361b880e7033e1fb4606913e833f0dc42e68ff915ee12ec226818d033e1fac474444d8f5e11320cfc5cd15ee12ec7fc818d11d22c2c17a82f7033d120e9b6841b0dde400419e8c1688a70d5c7ff444d9a5a169c73a43d3831a2c12178c01b158a0bc4564880d1502172422642f180362b142298ab5101e2a042e48c3f05e20f4c3a38a2d2b2a318c61183650e32222c35590791ea617a42b984832b7a109c72f44838b1a2fdc39f887b2475114e00d8ac50e26114c5cd8a5b0906173c540802515222a7c3128a6f0bfa27dc0cd85b30cd1120e00d8ac50e262e6c52d80251c22318c4458f0688a7006c56287130b920bc41e993bb20a620b4516888b237248fc83c444d80362b1461f820e87a7006c56287d314de0f4c445888f158e58641f6cdb114b50f4e0128a9100362b147df89f722a22a7a178c01b158a1724178882717061c645098aab14de085c1078ac905e2006c56283d31502203c55a87132d9a28b464e8fc913ed0f4e00d8ac50b9220ac1b283711bc628b2178c01b158a1f4c007888b158e5864424420f80362b14405880d156a2a04102c71303eb12cc0878d1b227e026a081cab10ff22b3a064c3811129016e002805b070a3af204dc6431851016e064809b0146009402d800f199903264e78103070203242bc80130136001438a80a304160bdc9c2824722c2023c0fa8b491815040e1c080050206113410287eb1cf9081606480050e2a0bdc6ed410397aa0012064c0c9000a3ac438a84ad15e103260028eb10e2a00940398ba7040a2c8c37687b307a601e425980f11ce9026e0028715004a46ec1bd809b1d62032483890bd099612b490780728193026c0648025000a0bc42fa93612de6083a064c0050e2a0094642810300be032410742f18136001438a80252e16083c0818025000a026cb85820f0aee3ac4051908f2671083e7c58aeb00e5040e01284f7190902a653a8aa50e522b3a04dc0050152004c1788103123e026c92541038146009400287151a4e3e7c44a40a986f6001438a8d27004a028c03081e701520bc4a1483e3112902a602e8061004a03245d288948147028c5a6820f015215141f6810303ce0deca14832d05e24d82081c0050e26040a04fc3ed104a207c04f413186ca0bac8ab89090fde1b749364103841e01140518b4d015215141f6810309060014012805b02620bac3f78eb11f123064936970b0dce354c2fc40a9841e028c30b8619169a0014012805b0e1a1a1c3bb86bd03c60a546cf80450fde02a4354855e8153367c01280a908e6366c85e40a99b3e114c03980a90bf1157e7b79071001a42f423993ac8a8b15142af8025062d157e2a282170906083c012805b29da1b442af89ad146e279451e892912da251450d455f8a8a120c107802500b6157c00288d30f9e310c645880d07e91b4600285450e2a120c051820f0bf629344f38a53143a2cbc2b8896f0da22c22597cd55149d1f3e1fe840306de39f468b90888abf296c564973314891516051820f004a016c2fd94810fae04c43e74483841e028c30b8b4d18f622445d0828f06d6119422e817f165d115e38689ae82071fb42bb85790206078403942958d0e1b5a051c0a3041f418c0024131800a1c4c2b88b09021e1b42051c02508ae00140988295041e00547c580a287eb458cae440a38af20054009802500b60d941fa8c2f01461c546058baa87eb00945ee8b812936312a107c20f08ae04c42bc8005004a016c1fa85f7208217c405480a3026a120a283c36f22c1120e0128713090634bc3288e5d23be3b82241cf9d16f90fd622b802500b60a540988015000a0fd484a848325f6141c2a28be90e2a082c37844838a3e4c4a14ac131052a0012107c131000a083c14ac687137d083e42e8861052a04c42bc8e7108ae0014012805b16d648f43be8173208214a42929053041d115e0988579000a009463d889117aa2184738804517422dc429485252082363c5ea820f97d2195a098c0050e262e740028eb10906009402d8e970e1a04c45eb84572482218c35f87ef041e3982098c0051d2e1c3475884831e5204c41088e6e826300142418e971d623304022805f0abe363c2418e97000a3ca43868eb12c9a3ef476f8131160a39d27dec483000a3ac474b8f290e1a00947b791a49e531c3475880731b3e41042f8900120e212e43284cc1800a1c340128cc11e52367c82085f120e21942794c70d03be2e9c1028b2325e6497426187b31e52092274bc0050906009402d8e971ce6218c0ad85f50bee419c2b885771ede01cc72e8e749d2f009402d80051d62120c22b8e970fde5934697857700e639d4a3b84309d631a4434980729a5f009403c8f6f1a5d120e002802500b63ac44318c7b1606321402f84f71cc203240398f8b09062bae1bd8aea890700940028b03190a13dc03986931d62218c02d8c7b1cc23e2c74b84829d630014012851f0e263216758916f190a114a7bec4b91ec53ac62a487b325f601e49688d6891a7) (q (ReplayFast.packedGroup 6 0x3c8ba40c58ed61dbc870876d0d120d94ab291bf0a6a0f8c9e28327018a42ca2bccac7159e2a14156cab9006a2a5214cd3d714d506e623282ad08bd02fe012829903720a6400c86890e1a536c2bc8377238202fa2bcc01905321c34012876b0a6b2254b66429980321a2417582991c3615e42bb807303ca08440e2872d24a10a6600c86892ca62b543b58299158e2b2c55c839d801e2c4214cc05100321a24b298ad505d61dbc3b682990fe22ff45a08349073a1c2494d86fd141d0afe7468aa48533009455b8ac50a6a2b3205fcf5900e501b64df8f9900e50066012876b030a08843a3806d00322b2c5238bcd145d006615f800f017e00943b581850ede1a2438686ab003226fc14c94272aba15c4241836b22ae3d0469695d10c8a31f214cc7470ed600940c2800f04420a643a38025030a1dac8bb87cf1a52195a00cc76b004a02fc344876f030a1c3435587470f9e053400c8f59106103268b080c9171d20c6105954123251f3e51e8a251a522a8a15fc06d001e02fc3b58185057e1ece01287b31f96372c44a47b3804a54847d994b68d5714043d08d731cdd0afe036876b0e8e1aac15f86af15951aae01286aa80db00943b5874700da1aae5198a31144a195e65d8a1e80db00943b58811017e0614110876f0eda1a2415f8acf154629cca0891d119f630c480c854d00da195c5df89fa8caf082c1b68d19150a300c1fe91bc857f00943b5800f030a08843a3967e817f00943b581850eda1d1c32b86ab1022526405f827f162227cc514835527d102fe3a380bf14d62ae4b098aba817f1bf43bd87290dfa2044a4c8893003608843a382bf1c120ff405f837f29d6533c77342bfab56212a05fc747017e0afc87f47298dfa529a368ca9b121e27ca355d4e1158d14d655085351505195e3b581850e8e00149f343a98f5e32ac039439d86920e747418a12873b0d641ae8a5b1b0227da14bca75191a2a1a09ac13500e50a267c7832684430a5c7b38a4882d70fcc0b5418587f6061210dc709143106160128747030a086c5508acd197629c210dc185004a1dac1109499051243843b687470d121b4435594990436006c3118137004a5334905919e843704dc1d7904f004a0ea40c6839d08d2195c10d857117fe07021cec18d075e0e74481800d17b236da1cec5df04ae0e746db8745057650aa1d4c3af07520e9c1358257285636da368d0e1026e0ff436883af16c51b46110876b004a52640c287470d57212c76688531d1a0292321d0a326ee2da20c2c2210ed60a24870876d15462b2c0c28a728b3b095c5cc4185946204dc2ce94cd030a297c5ec834f2a09061609b82f322460034774842502d20eb43998f4b23d206122ced04f25b6297c1a7937c8513438409b82892146413c0b485f505f714049094289a1c204dc5dc82570ede1dac5a2828900e63c5c0b385791295088687081370ede1db48e18221209e1ccc17d85f9177215e403942fba1c204dc3b691c3209e0bb44818ee905f60032110c689044259d217dc2ed29a62e62144cb4529a614042fc815d027e018c278807284af0be417d4201801a1e84048415f953e2b1453785c105120b7c12b8a2d07ce0c943e894f5102e1bd40af81ed03d6284c1ae870113ee2ad4094820101b9057e1f38ac515562b743838a130072057c43144d186ba205a144ca6f05be095c5168c750bf602bc5628a9f05071f943e885c10b09095e56282df05c229141eb841112fe450c091859d111a2a7c56482570bf60a24141845b03223a447f78a8124d2336a144c5fb0fbe2d345488a6f0c5242d212bc2df05c229142ce888d15922a7c208914307ae2b1443182570ed62aac6398a1300521344537425785120b7c55e8257156a243c93389f71fde2a022cec41107ae167442f86158a56117c22e8163051e018a163c58b0c4a0b1c93443458d1e266c6a743239b5614ac42f43078fd60d0c0df91cc8547031c8cb417582ea29bc0078057158a16eca7a88170dea0d24151803905d60f9c5098129064a1c1c3808aab156a1a1c0f680dc854728b402b8ac50b76385c509858b02ea0c1c9348ac9001e205c1a48a6f29ea0a8c56486f500ae2fac4ae8323156a2b745948abd0d120cdc3b5885126025ac439f432384164e141a282f506450c1e0078057158a205c1a4888d083a377c44184e70a9e0bac17b8651088a28b40d08e171202284c1f580cd1d7505d65378057158a16ec00d8ac7060e00945488625205e2ff40688349188a2fac0ba8a2c860f58642af8ac70b16517c537800f00ae2b142dd926911262ff41a48585109a336c0578307075e06445168ce9065a117c01c82ad855a4cba2afcac7106e236c163c025152105d60ba8a4480af418c30a82c70706173c83188d11556190c2af8a2d1f621abc1758a9f00ae2a040738dbb1fde47342248c5e8c870e0c71b455f91a2418c35782fd0b9e0b1c1c18bb3158e0bc4564855f28e22fac0688a9f15024154537455f87062ecc0738beb24510b1e2af8a2d058e296c8318a9f1e0a18522afc8d11556157c163884720c6190c54080051522015c54f464385e60dc42e78e6b084e38ba2afd0630abe18560028a908abf0b1c42388d11b0a291452d8bdb0c0a29ba163cac7058e2a042af8a2d1b3a21dc445838e8abf2b1c1638a810c2a418c55a82fd1f9a222caeb8ac71f9a) (ReplayFast.packedGroup 6 0x133451c865313ca24a62e78e8e8ca728dc0028b17147507ee50d8005147a28d43d689d6804328dc0028a3b148228fc2b28a3d0bfa291437b888b001e24a44d6896d12aa350c87d8a35140227942e18fc70b0a160405b80b10916008401186530eba07ec8834c198bfa28f25d9c3830b9e20be7818bb314911eb65228a410866001451d87ad1832292a3d6c2fd0866222c3d687471d5628fc4178a010dfe365a60ccfa9181718a4405815696c7171457647c996c61f225ffca49044200947a74bf78416051c1a34bed89f249f25f3c5c90e26318a5eacf0314912f366b28a3497771c1c5a04ba7883a0d9c22e4ba5842200da5c8c4071cd910163c9840510e12e3e1a78aee970744c44244b7d88b229120c9c63503252dae08e91e096c70094a634b4586da172c68f4b2f8e0653d2596c6910d26554a591c1ed09324f12589cac5001e3e8c65047279116220a369c6d30e4d035e3ff80d69617211c76048ff9dde23fa582c7f12a5920d6391883495e3200469f4aeb804a3de2161c4330585274e2de866c939f170cabf4865802e21924e6c867279505be157816e937f003ca8f4977819a576249fc34b127d25be0c392a08a7b5a2429e494b820e4b9249ac00f1b210d163cf83449247203449148399072352a484c79f28950ce63fd833890070bd44bb431590060c52480c1391ee10c362e1830c838b0bbc0e2412985d604a2461c8c3059d23d64068ef481b3009406c48dba27e4a523d7c02528f11ca617991228c9b0bac73545878f3e35da17bcb2d0461051e68b80cc8267499405140cd85ea0332039c13300e504e609c807281db03b403940c1818201ca061c0c300e504fe09f8072815702ac03940a1814201ca04ec09d00e5033617b8072814f029c0394015802a03320a1c0150285004e00981468aeb004c0a140f1802603c2120c2eb023615d4326864b00de09022bac2eb023615d42c3824186821ebc1208de48ca70d5c8934587885e01ba2bac2471d160bac08d807b00fa12bc36c93790b0e31fc0f5821487f32734528424785d6046c73580e71b7610bc21693a11f42305c3298215162601ca08dc7ed0aea44fc2b9824706860d04a0f8bf728e63e8408d8f75034f12bc2e585ae823744fc3f6824706860d041fc842f0aea10741018f2b019a069c39485cb02351ca60128729152629c45178aa122a227e2394c27f1dde167e007881687f31fb412383410aea109c1a1913f283e3e84a39841d07fa15cc5fb8203001e0fe41928f2b095e16bc2d985cb1dde205c2cf43f98fda091c1a1913f283e3e841a09473084e10741fe85750ae62fdc1018211075e059419483f91e56167e5178a4714ba12bc55085af20be172c4fc43f99f5a003c1fc872915690fe61fc8a0f275e295a1fccfad15e9091e46d859f227e039c7458bed01de039c833913f001e0fe44448cab267623d41238a2924924572123c00f11ea0d5440e824691eb27cc4f0952913ed0fe689f841d085a2eec1fc89e313ce0d3c4f4937d13dd0fe61fc8bbf143a0d6c474d37d144923861a78a6b001e2bd453748db8b3e44fc0738e8b17da419c077800f0ae615d43f689f914e228bc46d8a470172399452e8ddf083a2b2c6558d2b06a2285246dc025084e3cdc79a4877a01210c415d8dee848f28a43688ab683bf077c38e824690a716bc2d6864d0c9637ba40ecaf50e5350e43808a128c9317f447a43998ed603141cc8aca898301f403c86510c910e665638729157106a6021881c82932a5c53a8f4914c1046653b91ed150d03163a3876b017e03140658149099e003c1cc81190af2130454a8a8903522942260d0d9106e1304518457994e620dc5324119899e003c2bc81188caf2a545518625150915e6267800f109228c455184c1950a5c44b774399899e003c1c08ccb1d4e21242bc414981961c6c06280bf0ed60e640a48a31152a29cc551915113f51086a7c8cc7126905263b580bf099e03143a38657099a0522197ca5117ce27b2174d40f02af21bcb1595168197003c3b580cb018a1dbc870876d0e8e0cbc5638ab9142e562c96186ff23960dac20894cd25b6055c174845a87e7015c4fb432f8e8e1dac05f80cb0cad0526007832f001e05247598a50835337648e3416b911e368444088850f4a108401d40cb8ed602fc30d80c521c21a2406588d10e3217245cd83f31fea125403982f70fde453405580a7239a208c7f08215068e496c21381a902d5032e46880ca865f2a2486c8848829305246ec8a228293003c75940cb808a02fc06583f302920cba1f9cded1b4d0cbe38c80c50ede1a247fa90eb00fa1e944e9826f11121d14680909509c5052638c80cb018a02fc344842724863fd48758ee126ad032e42780c5017e43843b6876b065e44fc46880cb084e46aa065c57501961fb430d874707e6052403d80591c564c3c3c184c08d6b2a8c52f819b13f5130626784c1158e2ae450b910514bd0cbe06286890fde3e6417b8073065e1c647fa432f8d6a11cc416832f0b59213e4478b9090633c1c52d44c19e9e56ac42740c585d60312235c00f150a3acc53b4447801e516a0e2c1e503890c667a78848818b1a2406287ef06321dbc3b683652aca46fc8e090a9239a029c859807308d61204418842d088e1302418c26f00761e943a247cf8dfe38ea355c00f22e5031617580c48caf)))) (q (q (ReplayFast.packedGroup 6 0x2e41fd8d850cfe16cc4dd467f9a2e20b21e6ce2501ea0fcc43383cb20d2411cb7d83c7148a0fec6e68d848797345c63185c90796345c1b282eb01ea0bc402b8c110f062a045be83cd0de2082c6178bdd07fa19fc54f43cd81ea2a04712849d1a062a7a1e5c8671a2e211c29a8c110f06345c343920906ca470417596cd01ea219c46c83cb079a1f8c2248bc1006e02421e6c2f12aa602845e083fd090619fc54043cb98221e0c2568fda81eb345c1e5882d06e203d21e5c5cf01eb1e1c54e87871c122b0443380f520d240e43c8879311a638949a585c3032636bc69483cd07961d7c4a44d29a3da34a462f8a8e81eb219c81c8d171c22411c1bb882d0b661e1c70485c914fe003c712934b0c5e03d2708ce0910ce345c21988951c225b348344e118f0e38445088e0901a62b02708c8671c1210cc44a8787158230440b99069232a3892704cc1120c6028c6c28e251c12411c3c388672072236494192389c13028c6c288671a2e466c7c0838320d240e4712915111b1367684180209b0b2a443c38a8e9a2f027c3898c1092af39cc60f48eb94b629643c28a5691ab246c507469d91d629aa04fcd9d1b0a222c7e6809e85cf2c7c792409f9b0a222c8ee809f0e261c645538aa90f0a2aaa04fcd850f061c9c2138021164e222c9608c75083a0ff446a869b0e260b9c1b28c2315ca027c67c81f1245a03c45c042e7a1ba3bbc1738abd1422255c52c42e78d3a1e1468b41b985d60b9c0dc841b21092e464068b909bc7539c77c8de327f617fc54590a51445378ea738ca127f537669f08aba9ba332dc86e4dad955211645474d859b5a1c4c6088ac9153e367c0128a910bfe1c646c2907911a621226d6c7190e26367c6088dd115862aa40128dad151d374638c87131b3e30443c28abb154e00945468dad88b22cea6cfcab9158e1e145604d9d95924f843898aba9b37562c55c4d97a87a50e26c8c2f301ce3fbc8e6830704da484c0d393770a8e1d126c7c70d1f89360e1d78d129b031c0c5644b5196a2240c2f985f70a8e00325a8c13d16a1325638b8c9483730f9c0dc83249aef18943178d828a5f428c7cd8dc7027a14ba0cfc71318521fa40cf4d1385d6344a029c0610eea014a6b9d0450b96039480885a888532204441842918e935165488d4507e535966e68a8e9a9f1d640078e3c9a9744fc7b280c29a7f05643cd4d2f952239e45284d2d8cf20082695c0ab1a11349e15d959a8d3b1a7452d4d1794ae19e45074d01952242945474ce98fde3c947ba80a1268e4722177c2ef21f9336e3a5857e99a718145ed4795925a1e5214cc847001e2acc14c8ca099a329b44fa8a2b184a2842666c9ed01722992603d4e7198200844339427199a57fc6038a20999b219c7e7929899971c546184cc185e25892642c867143a31c41504c7fa25a008263ec69101d931ee2038edc98eb192c8684c5f87f60082629c80d1db5312e68e80ed067a1a443794c1b8c8a19040064c19a57236d2603c80d29dd2f561b68bd495f31fa457c913e97ab039c5879317179b12e40664b8381ce084489f90448c7f18fc90849d78832106c006496d85d653ca4a1d3750c9923760688a851546553c6ee482f94ea1eb61528aa48f371e6c0c185748f3758840c181428a231994334851119a10a26629879b22d907ee71a833e807b1c440284021801e20bc01e802114922ffc5c140218042418c4f28a37105e28f40fd8a3b01461eb434782f716b2194c175972283f728f40fd802120c6174c1b289d683f728f42e9802120c62794389882d1052466c2e4888b146a3e9c51b882f1b1100f651b882f00421a1c46889e5007a28f41448a1b03f6237451d41fb807a0084343871303f6028c17b8456807b0084389894314962e6c51a802517fe292451e803d18c63d1450d403d80421c4c4a18a4b173628d40128a3b105e00f24a1cbff11a227940108a37105e26b44b68867147a170c49285c914725144406862f0cd2300c1538c07172e2f32492c7131b5a384247ec94311f9115e05f806d124a1afa144c8d10e1a115c17583651d063a1c8e0804500be0fbc9018288979b066c20645318a8e14c25d9cf2b0d520e04022406d8d1e01b25bec36505d6084419f8b8114870624078482f905e28da45cc1b303dd20be2fd8a3d0bfa587c51d87ad804a292c01080a30d1e194c51c880d0c5e409c38987ad046242fc68d47ad8d1e01b42568d5d0a063d8c45c92248ca71c4c2b8809a8c6f051c25341fb80421c4c09980a3148a2d7c6828f59075e07ec06684a683f7286c51a8a01059a0d2c4688cd2804328dc0028a3b1832001451d8a3d0c6e28d40fd89e5033628dc2e186690c4a28e4337855300421c642b2800f13ae16042438dd08c6f07ec0028a3d0c6e0ddc4eb4637948a008438c8005147629048d08f2b149600d451c41fb91a2008651b80051476008452581fb13ca18dc51e85fd0c522f340028a3b004229041b58a4b105e172451c8035148918de0fd89e5146e170c51e41fb83f600845208bb317aa28d451e838f0f5a286a0fdc021149629040028bb31f52202c51d8a390c6e055a010c005147628fc0108a3d16fa292201ec5b30b9e17244f28a3903363012010c0051482222c522802103f600f46a18c58807b28d45218785147e1d2401e41fb947a392449489d6804328f40108a1b03f6) (q (ReplayFast.packedGroup 6 0x12cc377895383f243c2300c17f0206418c1c6ca61146627f41c683fb00420ec4300438d967a2a9425e949082ff2ac40818a33100205fc4948ac9189a2b3a0bfc103146627f40bf813312a505fe5648a19020628cc1a88ab1154a2b3c798802107f605fa081c10317ce0e32626c3cd0eb20afc424438d8206430c5d2810e82070bac0818a61154a0d94674838d1c5e505400284bd0b9e3e9c64b438d99d2040c1df8aa5001e29d4a0a8005097a31341c64ce986ca040c2e48e2f077e043c1c788778bd244fc69a8b81247603bc43b4cd199a22b3a081cab1154a2b240878955159e040c3ac8eb3000a2a5a668c17f154930de69a8c2e97d30ddc20d8c3724ae2fa261bc2eb06ee2fce78a834297d303c44a54ba58d1e20221e6c3cd1ecd1f8e7c787e296771cec2c04b03815e344a561cd83109920261b282eb16fa33a23d9cb39209d184e39f87430a92141224fcf8d0f69113e1d28425084600321e6c3fb1d4d032600785cf102200141fd90c301921eca198cc0314ed0a661bd8ece821f043c53a417f88b22a5a0bdc89106ee0f9c22e846502fe113c0d2410f958605ec14c8331062e0f345588b9d158602a408743cd954a12f439d83cd150e46a424f43cd8b92318c468949086632a948608ac885332a945618ac927da20220bdcb0315861c645588ac90e922a9405488d3126a2b3c38f8ab115921d243898abb1d3628cc1b2810f112224a40dc410f94322b243a48e7914c102a6087829901ea345c3c180a9150e05ec1988a8482f7043c05480f5079a29e4543802514fe1d2c69440a98c2603d40bd88472a1a234c05446139a2e0a643098b359afe0dbc0a38e7c9613003c475c8b51941184e0bd8d170c262c2447588d91736294a584c84705320f3407a8d170f061d1ca86874b20f229647ed8b25111e2cd24dfc36b251e2fa425689d7019a57d419f8341174a0032475c17b108e03d446988eb004a02a2475cd2902f51b9e03e80790ca241d2309c43302f6211c07a8d170c26009444a88272d9a0fec2e7960a8c2705ec2198847021e03d468b861317e63e4c44a88272d9a173ca48461382f610cc14c87830dce109c216842f01fe003c30946e785321e0c68b9063008a05ec0878883111223ac3f487eb0d0e1a4c3738b2d088a3e2403e817b116a043c04783cd086603dc01095ab2036343c66846e78fd60d1c77d86e7104625aa475c4330f06234c37586ed241202448e7821117ba201c00788b52c7905ee087829901ea345c3c1880902f62e6c19890630d6a2a8c83189fb0b7a146246acd7f26a105ee07a88090532345c46c8acf062e2e7483189fd14ea12f46aa817a901300940518ace8b9b2c9c1e987268b53030c0564331964e1c9c445842d031a20a400683310a961bc221cc6250cd90f2e36081b31fe9067e2a58b26821f067c1b582991a2e1e0c6148e95021d067e68b8d8d05321e0c0cf87e92115067e14c87830f7210e414c8783033e3b54584419f879610e401285a920f2067c1e68de3203d16a65f3829888730f2c0cf83cd01ea2b3c00782bf19410f2e14c80f51a2e1e0c69c83ca833f03d468b8ac314b200945478a9d08720df42e684cb033e2b0221cc0f515862a7452c82990f06234c4fa8439145616a4560872719aa0ff482f80208b5300947bd8d02887327d41e680f515862a740128a5905321e0c1bd91b914220b3481b83fd0e4e10e46d68ac085330f3407a87831bb20a646cf888b164e16a434ed2c118e916a61e685a90f0a29fc1e685a90f0a20244fa80f51bb2009454782991b3e345c445882916761a742fe8d5506ca4372404c0f5079a376414c8d171b3e222c7e445a981ea0f346ec82991b3e345c44588270b9e03d41e68dd90532345c6cf888b0f061c9c1fe8829167627cc5ce88eb0b520dec46a45a981ea0f346ec82991b3e222c57580f5079a37643c18d170532367c5ce872707fa4e7a14cc299137e0f3407a8dd9004a16a43c188d30c2223ac40483cd0f0a345c6c28c3713e936163c180f5079a376430888eb004a2cec2d488d30336009434e85c30cde1edc49a49bf879a1e1459d8d8511a6394c4df4d8581ea0f346ec80250b52345c3c186110cfe3744010429985320f32694c8d3126930160078ec8853303d46ec8025053120266d890dc8b532cec7bd85ff0f0a2a321f6cdb1226a3dea0cfc8d310120fb43c190dd033e278a1f6c5ff1a2e1e0c60283ed21ba28740cd86690b9212cc61486230fd216a21f6c3cd11a617fc1f68d02980b16cc2e18c049a0728ac6d88a58980b345c3c1869d185212cc3f4810f1daa16a21f6c7fd19410f3607a8d170f06234c564802515222a7c1e68ac70bfe30145168b9b07d9301607a8ac9004a2a4454f87831a2e0f3456385ff07e619fc52d819b18c616cc6818c051501340e68b8c6301ea2b2454f867f0f060f345638025152217fc0078f8516ca109c2d08bdc8cff0ddc8d043cd91165b3454f80251522015c1e6841f94de17f493b43cd8e4e0ff4593888b00ae10a463a841f28c10f2e0878c2881eb345c07a83cb158e2e740518d8510ce0bc41e683bf00422364314908c879b219c83480f507962b1c0518d851c4a15941f98e1f11b10f2e71280f507e6219c1e590690172211c1788c110f060f347b985071d5216cc02d8dfc879b0f341b58e2501ea0fcc43383cb20d2) (ReplayFast.packedGroup 6 0x3d6065889523c60ef426780cb03a6025c00780c91f4e14d43898f4d1cee03d416880af158610821dec0cb000a065e389853481eb11540648ef3000a074c007805715222b1c3028bdb0042065c3c180f50f760f6c1b28cf90bd216343f48b38832f0324178886e8197025c06480cb0dea1c4c002838d03a611547a684cf077a10841e68991129a27445098aab07e62a4455a87650b8619cc29b8193032e4e4c60a8b36879b353c553880b0f16476a1decf4d1ebe0f343148cc721962a321c6c3e711222554174cae5183d0b464658fa7189e0b42065c09706ee363441685cf01960bac5f4820fa47630dc5ee40cb86ee36340658097041d0ab64eb8e1c841f0ddc41685cf1b1a2e920e9cea707f60882065c0c9012e3e041bb80cb1b960bac5e5804503a6083c3118b7d1c3a53a461789d708925c2c5c084b1064a48b46a98b490be9083e06480cb01ea032443a83fd1c39074e064809720f2003c2678e3d07f1032e002800f20f2232c2678e3d055a2b1a04bc0c902c20064469809706ee3cac10780cb02c2025c0a4801903a5083e04b81610292006400281d38e320bac1bb909303da074c59289bf0a4a1dfa04bc1490032234402288d3001e032404b800507f60e340108001284e33044068a2114fe0ef49ca40978032234402280c9012e0e347d3873b05d23f440a4801911a2011404b838d01920fe407a82e911ea083c53f874b02310ba607a88d31641025e0b080190192025c17443cd952218a454f42e991a6032e7d393f680330f3400c816101961a240a48719001e0e8c6e5836b07660ba4a1343cd8032058406586890292003c00283fb0ca6509a00cc16101961a2400780c9079a00141fd80191b96194c0108b25090e00043eb880d1faa28844f593a708850f360b083cd01971a2438c8377238210dc06586bf0d7a07b424c849502160f8c3f18062886f1c641758377212607b45e281d3164a26fc26295670f423f6a0e9c71906ee470424c849507c6074c03143cd8d12058438c800f01920e8c6e5836b07660ba40108001101a3f545108a07184a27aa174cbeb05d2023c3b694cc82c305240b088951b890ece04d84b31a3644fa1d1c71901960ba20b0c8d10746052400780c902c203d41e683fb08ae0fe41d98a2d1442288c4918a2a87f32a545638a8512462b021d9c4bd07f20ecc54843f989c60fe421b44e389c629b44918a6489c70f1c89a8d64897b298c52790b714ed115e406820f18e22a14510939714fd0f3606480f50042509c6608c85225a2034510913514fd05861d181490e321a240b0800507f6006422b8b250462346c25f892482c30e8c0a4800f0192058401094271982321420183cd16da0a846698a22879b2034510893f140d05860a48ea70d1223441d18719019232c41798ded05d23fd43a380c521c2121c24a8073014e1ca41008425075a0e9c39683af02c23f6c0c7849d0c460f3440690f915090f3625e83cd13c628842dc8fe2879b003c1e644bd801e212c53943cd90962a141e089fa85d31a2417443a38292178a1c6c7190d0e37ea139c689017e09cc18442e98a221afa0a4c0c902920ba41c683a3079a234479585c90e32180407a80450d5212f45378a6d140a138c53544bd8e32180407a85c9008a1aa425e892913fe282461a8e1f13c124a638c860101ea172479580450d5212f467b8d4518c2138e179880b0cf61bfc366849d12d616bc36c84e317460ccc2a9855d25aa0e944c991290d7d12f60228a9f153a282c5298a9b059a202c37f867b0d9a127481184e2879b032438c814905d2180407a88d31f4e23441e684bd0e7617f453b8a911c622a3a39dca6f14da3f5469846018d120cdc3b5851193261af48d68742879b3e9c59983cd097b2a2447a8a78879b21bc406900f1fa90e8e38c8b9c871b1c645ce800f02920084468804501920004405880d071a1aa493f438d801e0e8c64242e98292003c0648bb7000a0fec3438653004232140008403101a234464541498e320efc0a48d050145052606483bf004220fc38c81490d0e3e0463185c902ff3e9c17441498e3226bc74383ef19fe1c644d78e8700be582402281e50292480c1758c6306ca42a48e685c924ad052638c89af03ca3a1c1f781d282071a2419b876b26021af48098499092a01f442886128193040c38c810f0d1205fc35e86bf09321254064814903da07948768e8703a73e3c689414982061c6408780c9195a2244344817f0d7e1af424a8499177a46c400290630ca60e32064c1030e32043c344817f0d7e071c35e84950932286456781d31466264c06489fd06a22dec01083fb0c25032656783cd019217b40a441d38206043c344871902fe1af424a86bf020e079418488d103a50c2611887ee83a7040c0878a75154a27f42e186890e3205fc35e82bf090e003c59d417f8206043c55287470ed602fc5678ea71269040e0bf8ab11432040c5198601159e074c1a5835114c224a44fe41d394322ac40818a3302fe29d4002873b0c022b3c564810f154a12f455d86fb03aa4f6c2e783711252298416681d3281e0c2411141d38e762a9425e8a7527b628645198abb0ce61bec0ea880113ba25644ce94fb1b222a1ca0a8fa71922089c0e98b8b0a2118065528005152e1164564417f821e1a3c5648103146628640bf8a6106961c4c55881d50c02))) (q (ReplayFast.packedGroup 6 0xf2e01589d90032085c1e589c089e700ac4ec801913a2270410b8705138a0f2e86189a1008a1aa44dc85bd136a0bde3058fae803300ac4ec808700d2019c032804b008e022402489d1003225043ac87050f8d006600c802b13b226a43fe83170d1e0bdc1d786bf0e8e02fc72089bc85ef0bdc4e88019062e1a3c043808907961afc3c187470f850f2e00c83170d1e1afc05f8f690e890bde4d4802b13b20c5c3478087010a13cc37683cb05ed13ce00c83170d1e3bda1e5c68f062e3c6c00c81bb079609949c184f30f421cb46f586c5027204bc35644f38d1e1bac27990e100e604bc25b800c89e71b1439e84730a3604fc93043cb83762c6c1374019842e01a403380650096011c0248019128207cc0d989d10056276418b868f010e02243ac87050a6e1bb217bc9b1078e0d2c220401993a226a410b8993003200ac4ec83170d1e021c04482f713aa363c1e587470dda1e0c3e140198d7600ac4ec89d105ee275410b84f3004a0062279c68f0e7e1d0c3d0901285ef1ff4099c35311c500ae18b8133138a32b401589b11122042e4ea89d10e122704a7a89b4805704cc4e2868f062e1dac35e8337042e10cc15189d506b20bdc4d7810b005610fc1ee8c5d0a4e26d430e89b702ce26e425e9358887f0cdc081802b80564c4217bc217062e04cc4e282a3195a18040128896854732b4445816082670c5c15189d5026626c417b834906ae20b42e789a085ef0c5c15189d5026626c44e88705010e021417b83bf135a270421f847108060ebc683808701122474042808910c6217c2fd888b01920f4e314866a85ef2744382869b042e5062099d19b02663e041c189b5138226f44d4915113410a8e4e887050fe60f4c4d882f728720d741a989a113520a8c1f3879885ef0f4c4d8869b0d1e085c279834906ba0d4c4d089a905460bac1f38b192b1e1fbc19282f70b1a187428e874289e70f4c4d8888d13ba1fcc4e887051e5d0f4e4e8835915dd0c5e2aa85e309e60d24387868f042e0d641ae8353136226844d483e7232e4a4c17583251632395c2c6831707a61b7c94545e38e1e15544e095fb0bc317044da44f389e6155638989d48a6f1e0c3e044f38092012c032806700d2011c3878ba912810f4e34786f315b60d0a18bc68f0dc2084410980c3001a13fc39e42d7952a314c54242c98d1213ca15fc2eb23a50a5e0648442821f15c414b40c981920c5c564810f01920afc1648ab113be334215fc9fd057e29d40878aa50192277c88442bf821e03246078a32852b22540b9410f821e2ac40648317057e074c567800f1b722b22087c0c9062e2b3c14a8a33021e1a244e54295908e17242e782bf29250a464ca895116010a1683883d28437220c86d87a50889078e23082d7223a01f403c8b5c819f0e047674027a27e415a00fc2eb1b7645fc7f740158bf600940138acf002a007c064810f0d1202fc87285e280a30db4047403d83d60ebc66b401f804e007a00ac025004e0054028870d0e222b347b68ac911c62862013c025169a18640138bd724be08c401e80510d0e386c6c7871119621cba01ec027169a497c30c8025007a14dc93581ed03d20a1414887eb0d16028c5668b95027e0eaa028c02500a21554064401f804a2b3c5668a750f5a00560f1801f02ce17840678687002a0ef2070c7110435033e07081e3003e059c2f08349004a32640028ebf019e2b3484b919f2232275a070c1e3004a28cc14a8ea901c1033e06780152ade03341a045e1993208c22aac71b00a103860128554807b009c5eb86c4803f009400f80bf007a043c566403d803e1d1c01281e31466467c1aa89fd007a1fa43f5868b0d1a55bc056931b026a292c5eb91b2807b00940f18a33052a204401e80bf0e8e1b5ca1d8acf0fee52ca00fc02503c628cc14a85fb0bc2007c0f48b4d159e178c0708acc8bc700941fd957a8bc30094343855581c200145664295819228641a98acc83c70d2401280e1159a032438d8829000a1a1c2078295021e37e444a40e19022009422140278a4e0094552800f14ea15543f586870d662aec0028acd0b8203845198027150e323437e8ac881c343b48fa8324804f00942aa8687000a2b345528a750b82121c2fd85830aaa009c5a6877703c6009453a80af017203844fe4555804e14de5a6802514ea003c55286d7135e032450c8a33159a0d4c6ea40e184621fac34580e10b9602b42f085aa8a2315543138664897b1fb4711913e88872b242218acd0e061dea221cab1159204245668a75154a53d46c586f50e122aec50c821b828e2daa0a0c687271504265668ac9154a04247b6821b0886144455882bf14ea2b3c7599005152e4fbc5b38689017e0502221d4791599086e0848acf159a2b24552950d0436170453a421b959e1d6455886890e8e3db45668aa514ea2d040a0c6f50e1228648728442821312f417e8a61112e2b345648aa502121444558800f14ea170429b90ed2cde18740b38d8b15761a1c0a085e316ce103c10d414182824c9a2f1c6bb092a4f1a29bcab10eea12645928d8b1575144653a8acd15921c0ca7a8aa489c718ac3244109897a2b345648aa5021213165588b2f14e912f65668aa5233e29d49be8acc88af1c746564443a33e4df221bd03310b90fe6afa963706810f6e5048a231af628ea1e6c0170d2e184a1dec0cd0fdd) (q (ReplayFast.packedGroup 6 0x17322cdc59b130117364c8878b0da916ee32689608b3725d438c859912ca11c44bc802d005e257c4b085c30b360ddc22989708b3711c479589788b3311c462189788aab0904a8945438b16136a003c1eb000e1b12238c47112fa15ac407802f0066166c312898088e3203c0178033004a26742388995130216ec2cc44db8b6e3a12238c6c7000911be3878687096630a437784db190206cc2a1913f1c9d10e61b287ed0fd2202461791cc87a7298c2fe8a78879743d45324135846204d405643b385d6082c9a88361249638d45968326862f3d3c4228a9484732d1c512412f88560e9c1d28ea5027204bc58c8ee910be222c13281832786218c58c80630d2a148c29387ef227e11f418b834706821744974823909b50e161368265027204bc27c8062862f0d1c1a0836d00fd0ab609190b4853f498479c419f9e8e2a12044cf3b1c790216347879f1995020e375819f0b990126030894e808f133c6d8404185e6129a00ec019003a33ac02040198092268402389d500321abc4d24049809226e40428089053e2702024c049008e275400c89a5062e0dec1c289a9134200144de80831381012600c89a5008e275415691610b6627040428089062e26e4024866c862f00644d280471d2a2752156c019134a011c1b789d4853f01244e9425b801e2bd2034d13f00cf12cc6b940658e3a07ac19287eb18d6041a028c07300c5012e19f8051068d011e4e0804726fa26d2024c6250c5e341a023c9c10bc2274414f89b1069e26a41ad89a100322694034806700ca012c0238049055a096c4dc864d1b760ff41058c490f162c443e58b1c84b7096c156c9c1010a022468382ad087226e2156c29f13620d3c4d4835b134200644d2806900ce01940258047009236ec105839d18910a7e4e882ad13b2579c00c89a5053e2d043fb87f31352271417bc1eb04b10ab64e889c1053e1784a1b429f8032269438186fd138a03844e4410b8e3a3a0a00cc0190215089617992c6810f0bac6374083801e3fac4da40198106276411289dd1a0e2704042808900321e0c3298b2680330194033804900d2011c02580191892021c4e8422580ca019c0248069008e012c00c8c4913a21bfc85740878dfe427a041c019010626e44e08087000a26f2043c085011217fc312866a810727440328067009201a4023804b0032312437f8083215e2772041c9c110ce341c2ff8837010627440328067009201a4023804b1e563ccc4a0408381060d944d440838106274411289c50e320194033804900d2011c025801918921bfc14f81c713a2021c04487c70f8a1d1c83080a8853f274411289c50e320194033804900d2011c025801918921bfc7ab8349105908960328067009201a4023804b0032361c62441f385da33fc91d81b3042a01f4158844e810727044238085011216cc237866f004a133a00cc019053e275415689a901061fac02480690096019c02380651292085c042808913a2429417b89c5036e1c347fa81ef0d76018402e81f313b2028c9208317137a17ec4ee83d3138107ce0f989b1055a089218bc88b0d6d0bde1e5829f83e60ab44d482170fee274438494a283e7274415689a9053e27543fb81f311c50a7e15689a903e6020c3f687eb009201a40258067008e019400c894905ee2744054909b0e1a0a7c04d89b8853f0a7c447889113ba0c5c4ec429f810e022414f42f7842e372c4e88705138a2ecc324429f853e1f02156c2eb01050a7e3a387490e9627144ec870d176107ce04181f301060a7c4ea834b13620ab444882f713b10ab6041829f13aa0d2402480690096019c02380650032252441492011282274405487490bc50a7e1a981f385d626a2041c3b301062754024804b00ca019c034804712821c1c3f9855481070124025806500ce01a402383b312820a7c0e3808303e63d5a112c4711351020e02480690096019c0238065003225241d98941010e022404186f513a202a43a487c081070124025806500ce01a402383b31282020c0f9c70513a1020e1a483b3053e071c10b8087010608940fc82ad0d261a440f9894b17010ab61a483b3042e39bc75e89a106a20d5c4d482ad13610ece30983b3053d194e4da86231ab10ece3878687038e085c044865313aa26d404b83b310ce26e4683917b1381194e4e8870f0d0e1c2404380830dde07e41124613842e12c425989d10c92184c4ea4649936a26e40428089012e219c68389c10bfa18942da86668c270a7c0e38709010e020c7ab822506920d640fc89b113ae0cfa12dc25b13810c5e71f89c0853f0a7c4d4831713aa27443fb81328bc7021c04486f50f8114de445809685ef0d444d0844d137227044da85b505ed11c61e3834b08e113ce343903a853f0a7c1e5c9d5062f00644e8804900d2012c033804700ca2524054808701121f0c84f87470e921bd47eb89c4853f0124025806500ce01a4023829f12820c5c4ec87f12bce2eea14fc31713b2579c90b829f21250c5e18b95e70b3d0c5e1a48359064a0f9c4d8402b9eb6212200cc02b13b20c5c00c83cb09e614dc4ea87f10aab27042f08b408a6f0ddc33f882d08df16cc4e089dd08de18bc2e489b889e714dc27989d48a6f1c244e843cb805627644d883cb13aa1fc41ac88e313a10f2e01589d9010e01a403380650096011c044804913a213cc1e590b11281) (ReplayFast.packedGroup 6 0x258c12b434585da44ca147c07d00f219420d2c88d10be21840d291a70a260a3c5eb877703c7058c20e861506ce078a147c88d068a0a3a289cc2d253e4c5444241a5911a217c430834503490a3e012828e834b10740d2428f92ae217a0d2c88d0c2a06941af8a2e834b223430a852b034a2ab45eb877702c611841b39474834b2adc3a3869b1ce61df414785130cfa06941bf96a88cfb5bdc8148886868b223443085fb10be1d1c5c68799155a052c0b1895f145e0d1456e8ab714e22a844b2867d1f6e25824b2c0251526159422f8ab70ce62bc44ed8a1506fe27e24b0cad51366135a1a2c88d1c322f4c20b93150a8e152c1a2495f911a21843cc8167057d25666f68f6a87df059c1f78326919b2e844664955a6b648ea11ec9ed0c4a27ba0dcd62b004105ee1b28259112205ec11e81b8929b013c476443188621e943a946a985ea1aa24a5c3ad056203da49fc0cd01da4732482c0212b6e100c49f47678f061e2c39380c88863557c218472d8e5a24143b349498e9229524a2c0cd068d2506345956f060d24fe4008a1c9253109c8aa8b4e92471a3c3d08744858f0b1c540491d91361efa464c651001a4b8c44247bd919251523a9c42d0ea51aee4fd85c71a99197e34493010d85191e7aa881a8a67065444d45299022191c40d450f8d2e1d0a14ec5290d7651520bcc6fd02f220ec3c5880b0a6621ba0bcc7f110761bf43c5880b02f234c45a088490f7a197c28741798dfa0a7441d878b101623dc437880b0eca05e4b95429d90761e2c405829d28d101de054807692271a2c34680c2917f1e0c7548c10917701f41b389d715f522ce17988b3001922de34587ee9167109407b407780ee2afa455c0e7240a4a7a454c78f1da51d5e118813f0bed1d563ab87550dbd229e5508a832c2a18940128a92914b0794863443d878a10f23cacfe70e361e52451cecb14d522863d686de89d71d9436f4291a5b6117200cc019052100b600c802d09d51036016801908191d6e00c875a800700b400c8002839700640e546d380321b4a44fc0191155123e00c802d091d035e016801901ad226e016801916f1135e00c802d09ad2076016801912890f3e00c83ce804700640168022903300b480347fd803200b47c847e3805a41da3e3c02d11491f06016889e8f7700b445147ad805a226a3bdc02d00322bfa3b2c019005a22fa39dc02d003222a2035c02d003201aa397c019114d1cb600c88ba809f00640274705803222da376c01911411b7e00c88b28daf006466f46d5941e28348658a128d67294c6bb8a4e8d5b2ca406443cd934614741e646538686194c19f46a98686290c19f466d830e4892329c42f01e119263a2854722810ba601283e7111a0ba2309d1c92aa5178e1b98064862f0c5c5ff45e18e1216ee3808ab48b37041c2cd402f87ce42440178bac8b5720446db459b81860c9a154c2a91d6d1666532862514cd15667a7884c84ef09dc5404545902220643238a1312262aaa287c50f0ab1136e4088ad50b3d119650387091501114e0078453140e238c5404453801e26dca1c8c9b140900c63a38eb2805f11941479090805b00bc4b28031131200b44c2871109b500b64c88975005a265422989610b8a4c32285c4b30e2e0d9c9c58b0f1a3631f2283c3671a31136e01889890d0e25d4016899508a625842e2802f12ca003c5df881712d20d247414453805e25944ba8031131200cc229402f805a26540178709132111c66b086ee88a700b44ca801b09b625e2017c975005a2654692802f133a00b44ca80311312114c1ae835306b225844b489710a1619344be83fd1c1e2602229c975001e00b44ca88190b822602017c47112d2114c4b2802f12f225d401689950062262428389810b82150c48989848a8712cc34387b90e1e1ea4377936b1acd141e01689950b760d6420e897088e3114c0178979005a2654018898905fa1b6a229c031131200bc805897880671c5c5ea402f92ea00b44ca801b0a8500b60168971006226243898981005e009433f888f12fa25a44ba91510a8a2582017c47112f226044ce862f101a00cc90d8974805b25d4219803113121c4c2388979005a00bc4c085b50a0e25a4861836512c2114c4b28b35224a0a52283c97500622624017892f20c62582238c031131207d62e487130a0e07d2018c47112f2166c0188dc5006226142cc89650df616ac1a483651b7a25a22d5c03108e225e42cd86388b331664018c00f132a264401889610bc22c42018c031133a11c44bc85ab12ca20741a9835912d2355c4b845ab93221bf423889790b9600c44ce94390692039c333913f0b56347c4ae8c7480ab0f44176913d263e31d2018c61308e225e42f180e70ca61fb489f866712ca1c0402a864906920d0c0d3847112f244fc0188cef0a8e153c4c68b69261d199e1b688028ca7178c23889790b962bdc25584af019a19244b2836d2556275c68f46498c26178c238897900aa0d241ac8fef13ae25c2309c9810b8225d22f1c9610bc22c444c845e18b8e26022ddc35d0b75166e4c889810b3626546c589748b3717842cd8985133a202c0188033187a11c44bc86f50df625941b78d8c8bc3166c4c28025111625f44cc898108b226422e6cb3904da5b8a2cdc59b12d217344ce80251116223c4be899913023c144b845cd901616644b280310066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ec54088cb08b23c4a02ac0e30351011e125828b049900be0238a8b016228240bb8a91005e29441668055151e02a46d9405581ae015454a888b01a6218460f816702f6344c511417b80aa2a5406b888b01a6218460f815d10be1d1c0588a09005e29440bb8047151607541a58caf07622d3c01040d3816228240178a5100aa2a540bb804715160ebc06987470ee243b451181d5069632ba069c0b101ae015454a888b008e09545b8858701a6288c87d85e90c5a37b421c40d381ae015454a888b10ba17ec17e8fcd0c5a2ccc1e5402f81ae015454a888b016200bc49d816b01a63c5c5d08b710b0e086a069c0d7005e133402a8a95111624ec42f8c1f0ee6078a017c0b11412011c54580d700aa2a540178d01144500be01782e880ab2a4406b80471516211c3fc875901a6133c0bd8a2300aa0c620bdc847099e29945488047151605ec18b8d6e82f7081406b80d3152202c45048047151618443cf8d871519034e4238a91151202c4504804714a20b340bd8317070227b40698997206e288c1d783fd05da0e9c1d2858d2e160caa1c0ca91016228240238a8b0eb20e043c18d2e8703211c267817b062e1f6c52882051522011c54587590ff205dc54480b11412438c34f8a23038e0bb41be91c506520c9402f80af194a352c34b85cc840b234c0bdca91008e2a2c3ac8935151101561bb888f178e44f402a866d0c2105de05880471e162a4206bca8901ae2992017c89106ee0f9c01791af02c6307a06bc0d7008e315a0abc5c92ab1035e06b80c902ae0efc0bb954d071d05de1df802106ca2a440bb8a5102f6466a0bbc9ed01623144504415781922a4402380b11e16035c54587ff141224e451185c9172629440ab89ed02ee08145464177859a1e2c648875d125e308448d93930f8a05dc1e287e282af17245c98a51152203240588a09008e2a2c2268371151a202c3c583db26fe364454740d79f4e29dc064804715160e0454680d708f62a5206bc80d008e2a2c3ff80b11022035c1c6867d07b5035e5468a91016228240238a8b101a24e406b8a23077e3ea40ab40d78f16203406b4381819229dc406804715161ffc0588a0920c627b4270834906d60d945288a2300020e040ea802101a22a4417984e507fa254c1a344e58162257a270d06313da1c4c0648a77101a3e9c0588a09008e2a2c414838101a213845488b9d14a20d5c27283bf05e6288c1a181d512a513966ce8a5089c302c40238895091703245f580cb180d0e06064905514ed02c654880b115120e04064836f0c6e3a545478e3114ed0e06058832f8e2a2cd2058ca8d016235440588a9101921e2c4058a8914ca1abc4f6832f14a2011c54582171272207451183bf18fd0cbe05883810e3e466a058c4cf016229920f9c80d210502c605886af13d902c654481f31446138454a83bf06f602c40b98f8701ab222c7d240b183e6288c1bd80d50162138454a81f31446162c7d3888b1a8502c65468a91008e2a2c0f98a23065e0dec05880d59d2a29da058c6f70ce61ffc49c8563101e396c67a902f1f8e2e2c24580af016202dc06a8d0d0da6071c67944e183e6288c19780471516303c2e48a771522138454686f70eb21ffc5bb8cf5038e02bcabc44e189c2011c54587ff010a234c01544e1808e2a2c3ff80c922362a4223dd0cb15210cbe2d98c0e83e707cc2e18a8883e71c7c0f98a95065e0e048cd432f94a2011c54582171272207454441f38172011c54587ff1a82161453b87dd1d2a0e046d783c714a1011e298804714a2224453284cf03e60cbc1c08e89144617b474a89ed1a8229da197c531008e29444478096849f11ec3bb41f3808e29440f983771e5614c40238a5111222a5444780c914ee3e9c40680cb0e32178c0f583e323b63c8405441f3804214c40238a511122133c54a8cb71445041658386bd09ca0414649877e820b1af427284e10eda41ea023c32f020a03245448047144658244f68a650a62222c267824f14122a4454a8c21123636241d783b707fa188c01093c303e50cbe08280c914ca14c444584cf15222a546878a8e849f011c5118719020a0324544853111162a542198c0f06f607ac2e48a6514ee093c26986c1277e02bc4c540478a620414064888b152a10cc02387df14ca234419740478a620414064888b008e2a5233bc68d0d0e2502082c10510ce10cc44a85308663264c867424f83d61c6c1bd824b049e0aac8808cfe820b10cc5448105077e3ea44d583310866219c1e0410590ce10cc08283c198860582082c867144610cc0b08a77101a219c7d38a890d36085c4b388d113da0d340cd85b314ca33346aa83c1020a18242b686768a630b7429880968b3b029c2ce4531a0ba27b4298888507fa2a445448e5514a20b744afc91b141114c629886870e1a41c414282dd2d9a3f2451189ed21ae29dc2228e751fea121c1e08a6492af133c4264531951a14c45478e5514a20b74504895700422a445758cdb1529255e6e282dd141239545288a910a62489c1fe87192d9a3f7451145319caa1a2446180c505ba18b47f084310a62489443f818b030e2f746998719236110c61d0843091871a2438688c31c3114c644185310e79086e2668da1083a086a461c28517a51df600080208eef12d49e4467d95260b3e76282cf0a56104446144319fc2220421888848a27) (ReplayFast.packedGroup 6 0x86c563809b159e2abc6e583839d022ae214fc2850706086c07a8acf150a203400781f9044a5462142c21b159e067c5428a5f0436035c567880d03a6026c84188f510e629243c18d9b01520ff431b82f319721c4c34780f5013e4824256829f01220e7c0a6c139074d027e3c18921015101b68e48d0880b70fec002836f00b601b4105871508f2129c347814d013e219444a818b050a002a1c6c68f19610a2e60e8ff881b3152c1a1818d00dd026e10d838d0b920a2c38c8d8d154623441b289fb146229cc1e584870136133c4e7409b8e3215c406c868701350f2e10d838d0b920a2c38c88d10d6a36349848aa308de40d40028553099e331c335438d871a0d94518836f043623444fd8acf150a20340078a731546355400084cf07f629221c6c21b071a09cc38c918a871b086c5678a85101a366ca12829983a621ba145c0cf012d09ee70591cc8437086c0128b9b14be09ec78f89fb0cae2a8c2678d8914e509ee13d821b004a36341b883651462133c702427b804a45ac017421b8e261c7c13d888f06d618e40b5c28b043605aa145c41d111e489a13dc71315721c64563871f142e297c13d871305320a2c4108a5f0e3e285c38c8aaf09820c645188d2d098200946e18215065337b47cc4319804a0bac2f4838d19fe0ca418c8165084e370c5ee82150f36428a1c6c5e90fd216341bb923b10f61d1439f851f0f010dde0d9821486331fa4175802519fe0ca40b294a12dc60fdc8df87a5050e38ac3a142998532297c3898ab90e322b1c38f827b142d0a6614588210e261c7c38c82990bd244fc2b983190f4e21e443d87a512aa3eea18cc71f0e261c642f487e90612397c2c681e10e8a4b3439f4309884e3e6a14cca5f0e3e285c518834b0e322abca98828b10422b1c69689531b850a2e38f871905161724611862d297d0a2e7e68a85154627ec2de80250d6a146213dcac120f215fa125d0ad08bd08f603c842b01ed03ae34585731bfd02160758fa707f6092c002870d047a211c6bc80850c460dac13d820b09260474ae9427b81d6025c12540eb84aa003c11e827b01d5092e11e80eb04aa003c12580c904f70094475424b847a092ca01423d8c4602140b58fa7000a08f4139c0e1012d08f6042862302d603247d383fb004208f411c82552bfe500a036c49300d908f612a8623010a05ac7d3800f019220cc423827b020e09cca0187591d5a08f213dc0050d1e0fec04f8bb91aba02fc38690430d79092e4338fa718be092c43380eb101a29e48fc8fd48497219c7d3805b108e03d4a77423d810a211c311823d004a021402d80ca847b001401283fb06ee1a3c04f8107064a0c240ee80ca813f09ec6ae4085813e22d404242058d121c343cf93c31fb63bb4930873d13361d149778b6524e102c621780fe810b092c14c828b013e1acc042820501620d5cb04823c8163092c04f80b105163e9c3598085040a0954166831903ce10ea18ccfa70c460ff49e1935711121e9c006857b2151092e04f802f0d6620dc12542998d66027c0178837108e31e4125809f1f4e09540428a7905161acc10281e7059a265cb0489ea8517027c12a802f106e23bc3fc87591092027c45a40b1816209561638a9e8163027c45a800f194203aa042c09f005e20dc042822f016223bc38d800f051618942b5880f063208e41bd81eb053209542d980eb0cf61f9c16f8329015e22d422343198d66027c017828b0c4a2a7c04280b111de003c38d883712ce0c641f6438182b61e6a18cc5b30d12031435e8487116a34ec2cc428b810a027c05888ef0e3600bc41b86b3108e31e41458689018a4394125428b813e00bc53c8a81001e3b2407542558d12031435f40b1813e00bc41b86b3108e02c44188b0d047106a60d48d1283cf0ebc1db8d13004206a62138b4f1a7e2f72058c1a9038e0214117809f005e02c4312856f153d06a61bd809f005e20dc35980b10c4a2a7c0d483af076e0c94176802083531d6497840b194f2021434d88470161021604f8255035223bc3fc8084835307ac145408584aa027c7d3808501d61acc423831903ba079c0f590790352008441a86e705da0ebc793891f1f2a0e940ac809d0856050a18cc25506f6027c7d3808501d61acc423828b20f206a4010883505da3372145c71517561f342698c8084ab027c7d38085005e20dc359884710620fb411c409f804a027c4238894849b495caa9424b9b6208e2117ca9b03c629f2102ca0b03c6281a0d4d3d511dd027e0d4809f0d660084007853a8353027c1fd86231f4e2214440842b11921e9407581a916122a7a0d4c84703c611aa075ca9d03c629fa04fc09f0c461d1c0d48a9f0e961d6454e8a990d1220a441386bf0d7a03ac3448205004a00140b084bf045d0816311824a83531acc163874b03c606a4102424b9f4e220498087a520250816010800f1e7e2f6a0f1c62f0c4a0324012802e8353188c53f80eb87f63e9c442888108561e94464409f813e3e9c31182050e2603aa04fc6b30352078c0108025005e17fc3128623058e20e43a5875914fe23bc461871b10ce1bd45038431013e48520d4c1a903c608161fd8fa683c7188c1d041a98d66188c01081a91f4e03ac386926929c62a620d4c021001e1acc53c8025005e334c2cc417b896a3a4a0bbc367028e082c9c040d386da55bc1a140b1950a)) (q (ReplayFast.packedGroup 6 0xa1661d839684fb1254083425f92264efa10dc7a718e904c65a28667227d04663fa85c509a104163fb82a0819f2df421c8130812f34d435440898d261a44061897a810b14542c0405b80b600940178837019e1fec042808906e2025c08c8427083a21f4010920111fa041208cc0850112016c04b811906e200940178837019e086c1798dc307f20d04108854b0a8e55bc7ed86911c7224d210dc089010a016c10d888f089a00940178837019e182c3fd88492dc2373c3a3870d0af60bac3428bdc8437016c042808906e200940178837019e2f4c9008f5b12690466226837110f248947e486e126e1025e042808906e2016c067860b0ff6025c3cf87a90ea60fe417582f32a0104167ad853b0209025e02d8097083a2d9404280cf0c161fec08c40979112016a044c08500b6025c0eb82050112074c447888683af304c63a408980b6021404b81d7004a033c1028b65011108163d487ab1a461d4c0068e7526d644fc02c8bcd0b61075e2f58c7503ae1d4c3d481d283af0d941758c4317ba48ec1208e0083a71d4c0d4cde1097644fc62585b0823b1e7c5ac93c31bc244fa08cc025005e20dc7c282052dc1025e042805b004a00bc41b80cf0c161fec8668dcd10920ebc3a380970bd633fc0d488511f0a1e7c82840978ff6033c305805b010a4334012802f106e21243a38dcd075e211c418811d1b9e11641b7895b293e264c279408583ae021408c882300b6025c0e9816b004a00bc41b80cf0c161fecb708dcd023a0ebc0d441d7810a046441181d3012e016c012802f03ae0bac7458dcd075e0c9c1ec91cd215209320ebc0850232208c02d809703a605ac012802f019e182c08ec0250ff637346e783af05e6109c7508b4e8233016c04b81d302d600940178837019e182c3fd8847023a0d241b2836f02320a248eb8db11c5a109c913411986ca016c04b816b0231047602d81d7085a025c0e9816b019e182c3fd91dd10521c6408c82eb19f204741bb8b0b0ca6083e21c85e883af016c04b81d302d64774414871902320bac10741d38b9e02120b5c88f23ba05aa042c05b004a00bc6e6805b012e213c0428025005e20dc067860b075e074c08e95ab055a2d3a08ec025005e079c08e41d380b6213c1d7808500b600940178565019e182c3fd81d322a20f1c0eb41d383a6170c6c48585160628720e9c1010b6a33d40578d131221025e02d85c9109e025c012802f019e182c3fd8847187e04641b28c23023a079c58585e90632419489f411980b6009401780cf0232047652d845914a9046602d8025005e033c30587fb106e3acc4268db12812527a082c60b04be296a04bc8d100b6009401780cf012e1c647958b9b06ca320c4f3409780b6033c08280970b66170c4b383f313e627841448cdb13e9041602d802504fa00ba04bc0cf0866016c012802f0aca182c3fd8847012e0bcc213892b1886011438c85c902321fa46b581048233016c1798025005e20dc067860b15c632c446d868b0c4603b415680ac812f033c219805b004a022630587fb1b9d016e067821b010a0a1402d8089012e032473b884703a6182c3fd93f710de0314344878320d621347da8db1075e008482c8c6505e62e64752836b17d60994053847716b5025e0648e77108e074c30587fb1a1600ac43787830c161fec71e884d1f6a36c43a383af0042416463282f31d4a0dac5f5822504d60e9c48582148113032410d805b108e074c09d405b80b6211c10d80cf0c160324142811d0e1a301c044836b044a1b74370821117d60fec01787fb1962029c2408e391d65022606780c90e1a086c423860b050a047460383fb03a61fec044405b819e182c064821b050a047442381d30ff6046404b805b011302244184119908e033c064821b050a182c08e836b105a16cc04b805b091600bc0688937150204643ac8a7a823b211c1b7820b08f2225408e8147191d047601480210e2a04743504285908e0a1414f8173052a4d4438a844907650a1642380f50436032473b8365010a0b4438d82851d050b4610d80cf108e232c06481d32a060ff41f8421b84360d9474a829f908e03d210dcc43019e032442381d30c161fec426821b053e3efc44a909900424604903421b908e086a14fc0cf108e001401780971a1645446b842998c52476a142c8470d1227320cfc0651be212641f140cf833e0a1404b9711108e0b740678894851300941d14285804a0a14512819f0e3243545cd8f4514a50a160cf96090e32211c14280f50a6a033e07080ce850b067c38c80250cfe00bc529827d83ce37320cfca99033e001413e419f9532067c13ec8b5153e1d6486a8ce0833f211c012819f04371724492419f908e009402d80c881f31844447836b074208945f5854f1fe5033e002802f0c0a033c552888f0e32371433f9444819f2a6c43390171016025c067808523b5033e2c58c89019d026e10d809b0b922a8c49280050841035e3398289272621bc438863b081a1d9473c82cd11ee03e204dc0d704362b3c04d805b87f6016c07a8c0681af086c5678a85101a2b1c0e98a7301ae067c142871f04fa00d455c82d7093a027c437428584362b3c542880d158e074c539809b01ea28c414289fb01720b4410d8a73050a27ec54295550b722b3c0cf880d0b221274389809f150a086c567819f101a0a62142c29f050a) (q (ReplayFast.packedGroup 6 0x44fc136822d24260f3421083d90f6901ce3b98b5303ee01cc3f4913f0ae609b41cf8ea52426256c19e84af0b5e0bbc324407396a62c641798cb117ca1a54398807307550b6634a893e80830dbc74a83c7108e1f8402083fb07b2173c21b8c3f103e0bcc2f182d91732490c1cc86891d3e029a16cc3c70d5e178c04787e100820fec1ec85cf086e30fc40f82cf077e3a741b7802f05e617a41fe8cab1dca0e9c16c921925aa2d4c26984d90aba14b401d84f9006d17a62f480c88bc70f1c3f0804107b20fec01780c9107a0dbc17985e28abb218c1ef92d5220248642ae84f509a614b22f4c83d2a05178e09d834087b3222c21b84e880830dbc1fd802f0082310c1058f971b860ff406489c30b8a298a1e3c09b00b60f1c5348a6f0eb20fec01788370d550f1e04d805b1cfe29341fd802f106e003c179895700b60ebc1e383d9143d173e1b780c90b9e2a6c54e90b91651173e01780c90c52173c5368b2914d5173e064802f0c5202a41df883d0b87384c2e145c580b6026c17983bf005e15940a4906303ea4fc42e2836f262e034449b8ff714f2173651083d313b5171605488f51ba5052617986870e1a376c0a445c38aca2a6c5148ab30bfa276c4f988d1153615942fe89db13e62ad455390a50d5e283a274c88b15d50fc60108a4687b7032456643cb89da13a4450425f85d62fca116c6971a8d03ee1798cb116b21a4c348890101da305c1a3402f805e2a4c07d8a5107b6288c1e5834906b20d6c50489ed0b860bac00780fb07e200bc5498b410dea08b412f921e845b00bc1168a928b8703ec528802f15260f6c51183f103d62a2c3f9822d168116f61b182eb21da04a48f845b984223c9489f8bd10185156e201801b0cba420a272c68d0d0e244cab7836304f511be326875301ce192c0d3437385da0d8c2138129169e1e6c1a04325895e0032099c417278503ee2378a91005e2a4c1b98a230fee03ec0998a0881f71394546832501f629dc2ac8a970ab616e40058a8e8b7300bc73d8a928ab3469c63a40fb864a1394546858b01f6193a192c4e5151a00bc54983731446152c54b855914ee0c941a98a0909ca2a340148fa91512166660183fd0af7051c8f0456f8552116a2adc4e5151a188c2a58fa70ab30c942728a8d06e6288c0178a9306920d4c1aa8a0913da082c0738803274a44fc9b685b0864b00bc549837314461fdc192454b911a469c615858880171a3c1058f0f13ae478400580cd01de2b6c9c3453587ae223420b913d11062d84912453195ae2c4228fc88d0ed62e345d08b710932197a272ca65005e2a4c54484e529e9146644693a888df11bc54a451595ae13ce0078b4088f70bac1af864d1782116c077908486e711ec0178a9306e62a34272c6fd15210dce1b98a9089c30d7cb4244cda27e09b48a7449382b615d2177c54f2abe195211ec187047903ee0178a9301f6075c56b8493079603ec0eb802f15260d241778a0904160fb452883db06b6133451189ed0ea621fc175854b09c2347406943ed883a223446f818b053d0bbe0178a9306b20d4c1ae8a51144627b420e888d053e0bac72b40fb805e2a4c177820b14120f2c07d8359152a377c52842ef952200bc54982ef14a2377c0438a952932288c07d83ed28710bbe0178a9307b6288c17583cb06920d641ad84cd25ee0d0c2ad8a0913da039c3d484e105de034a270c691273212dc37943cb951200bc1e58a92889f0bac3478cd9227e08441368f0f089d124e2498a9489a30d8c5f7970b22f913360178a9306b20d3c5049351144512fe179844f07030e041d6441586d20bcc1fc4385857606342a7800c80a309ac1328385001a13d489c80508827104c20a4479882211e21b9c02f15260dcc11644a7ae164e0a1b9c02f15261c24504819f86e6067a249c0fb17f911e65e08bdf0f362c52237c02f152603ec3f8832594ca205c0178a930b822a220bec35f05d6275c22d908502fa25b207dc02f15262a2407d8a09064a2a2c383847888732b5c5a04325805e2a4c07d8a0906b22944544846f064a0ebc1e88a650fe2182c2ac432588de00bc54980fb14120bac1ac8a5106ba27b454483490fe2211c21c8327064a04a4057891303ca1ef4532859b092e316c245c01f01ce250c326936d227e3e0c2d840fb88de122c54581eb005e2a4c5448a650b82211c267834905d6124c528835b13da097c07d921e892707ac66b83af005e2a4c3f88e890ab1122e0178a930d3608b423dc02f15262a2423cd4f514c911be2378a2280ab068402a446f805e2a4c1aa89ed06a628245328479005e2a4c3f88a890b8253d437a8bd508de2a3223cca65005e2a4c1a98a09069e29445448479151a00a47da8a3a88f329940178a9314ee16dc3f8846f96222a42235c71d03d6097c741444795ae2ff221cc02f152617045324431874a0eb41f0879a88430bcc15a82b90e520e941c0834688030e041d243ed805e2a4c38483ed14110fc6544802f15262b5c2e3813113d90f6e1ed8a8887db00bc54986fd045a2a347968a65177e27b21edc02f15260d3c1e5d37d14c90e8e162806a822f2a2c0128ab081830dfc0608116873f0be4b554397896644fc2d843199542381c55f42d78e1e1a1c259913f01de03b424a8d6909090b46a4c8afd2bdd01ae03593b6855b0bac5ac429f880231da14ac3491d06) (ReplayFast.packedGroup 6 0xec0dc40b58076008404d84cf00b603e204fcbe72186204404f83db016a222c06a83652d9a4804067409f813e0354503813b218627aa09dca4f012e2a0401d8c510041035605a803b06f603540b940f9801e5b1a05acbe70136016c531809f8076008400780f9013e026c267805b2d8d027e2c580f9005e025c01d80210e26027c52696cd111603247ea8114813f03e401787130b16430c9f88b331022027c18d83da813f025c38981e30b16203405a809f0b2102263f5808881f3430c0128365032e4f7415680a2812f025c1b280f9007603cc29e40d783ae08140e98888812f2a7c06b8097019200ec010883f14a6100c09d8a0b02922a649118a9d2a061a3c07c80f30cf220245124149812e032406b803b0042294c201883f2a062a7c900870d012e032406b8a79101a00ec0108a53080620fc09d889505460fd206bc03b0042294c04b80c901ae2a6c405814881af00ec0108a53012e032420180f90276282c1ab8be7144a0ec421d82cd153d025e01d80210276282c07c80f314a6299c02d809b111620a406b87190e262a6433c8a2505d6097c04b8c2e81af299c02d80d70135052680b912c827704ec74a80f901e600ec1bd853c827704ec0a481579aa2026a09dc15700760084064883f0276294a0abc32f14f20324406803b0042294c201883f153e18dc1fa40f993de1abc07c413b8806540a07cc0f90276055a07cc0f9144a282c1f98a530076008483f80c881f327bc861815702762a6c1f98a53007603e401041578136052602d8a66827758044f741398762308207cc2b3019103a61b280d7911618e2062c1b504f1024652685fd14a5023e07b879b010701740ad944680e706ec1c08eb880831a1c658403b87f600ec04d805b0106010406b8a1e8083031404783fb012201cc194804105e60d94854825f24ae167461740d7813600bc267915e818b035c01d808307f6010401784330136016c41b8a6f018a0d9450f8b0d02c229a2062c7130866462a047c3711d7a035c01d809b07f601cc02d8a63005e026c02d8a6b23aa0322041c3fb012201cc19480d70076026c02d8041149a0dac1128beb010655bc34a808f00fe031422a408f87f6024403983290076026c02d8a4d06d62fac041956f05e61a543f7847d0902395c20880d7082a2b6c7ed873d1e7214943278550810700ec04d805b149a0dac5f583fb00e600bc41b800f011e4e0c1d7895680e7035c01d809b00b601cc0418a4c80e710cc01d809b01ae032402d83fb099e01cc01d815701af00ec04d805b07f603e42678a4d00b600bc41b800f1b6221340f38a1e812300ec04d805b14de0fec02d8a6714da3014017408386d6026c02d81f51e561152039ce33143d00ee01d80730152234c1df804107f60bcc0418c47248602441fd8fc1019205243304083807601cc05488d307f6020c27480c91f4e1982041c07300760fec179808301ae024644584271106024411e922481af1714064409191160e82041c3fb220501ce1fd803b16660b3c1df8041005e0e24039813b0106024478f81390e4e03247d3940f01ae29bc1f98a2d153e2c5c54040d781ae03a449881f714d503a62fe8df720d61e2c07440d7907a2a647868a0b1536405c06b413987f600bc1fe842701923e9ca078c6c816b23d4574409187f6024421184208123010401d878307f60ca4041821501220ff421380c91f4e21d2048c2f3068e0fec210804102763c7c022808300760bcc047843121460e9c39b80b525aa1fbc053906708ee126c879955f10460e82041c13b07f600ec59983bf005e020c064906327e2024406889371fee29e42e68a6281230b3c09d82f316b21a3c1fd803b1bda0ccc041864f20c602443d08041008a0d041a386e91746208c21b830725aa148c293928e81230bcc90486eb012212b409c80a7074e063c1f081aa81071a3c3cf8082813f127404f43338d1e04ec2128423040104ee389813a860f3bac60f42ef88fa1b8c053834682770fec01d8b33077e0104017813b0d2e1a54177888b1042032418380b52ade0ff44e18a7914c60f4c80742ef82761a5434b87e900820efc1fd82f31f9a10dc2fd88c105de588419983a707c20cf2199c03b07f62ccc1df802f07fa109c19980c91056270c644900f14c50cf621b83fb0c3a148c020813b0fd21a5c34a83bf00e63f3446082ef01a2321c022803b27e219c437a8b33059e0bcc21880b50e6e209444184dd281e127467197170ece1b32177c43705e602b40ae8b190f3218741ca839b16e20d1c3a08421042904ee02083fb007600bc17987ef1bda04ec8e68821086e0bbc1fe84270bd10bbe179834700fe085458c826b227504ee1fd803b1bda029c23e8477027602d41b888252612208492b84dd086e01ec7fd413b87f600ec6f680a7084a04ec7e69256816b01041fd82f3086202d4135821482770fec017888b019220f401d813a83ef29345028a1f14d2298c0ea848e80e700ec1df804107f60bcc92187950c022e64344876b10421c3403f8343014e120423b84ee80770efc02083fb007601cc38c860080e701cc66a84e880e70b3c1e0803b877e01041fd802f03ea00ec46980a909d2032483986290b86311a01dc5c903ea0efc02083fb00e607dc6588be50d2a236c0768977095e00ec03c8425027234ca01dc03b0caa222c7f041f7899a)))) (q (q (ReplayFast.packedGroup 6 0x179c037813f0d2a0324ae18025044201bc09f86950bce04f405a80110576583c2958f1705e656ca05ac005004a0884037813f01922b2c8f78aaf0d2a179c09b87db0f96153426384870a4e018c6ca95a680df179c0128221027a04dc56782f904da1a5c287852b1e2e02fc56380632b662abc149904d03f201bc6e3838280cb028c012822100ca04fc2f38b6880cb001401282210146095c3e58acb016a05a40b3904f154604d40328a5f2ade32a44fd40b5804a088405a826d0d2e1eca05ac005004a088405182570bf61f74565801b046202d42808bd90bf22a14311809b1a6e02b205ac02504421ca400640a3800a009411080a3019232ca051c005016a2a142bb85030d2a009411087dd1596006c5dc86230146063417983a707922e2424240a39772028c32840b5804a088405a8bb90e52306a05ac025044202d4064c13d026e15dc2818695030a364cb07806309e2003205ac0051965025e0028025044204fc5658153017e47bca1f8a73000a00945678acb0b82434a02dc0250442016c032823108d217dc20984fb0a06095cb43406594e60094110806508220014012822115962c545188bbf2ade27ea032c02504421a542818bb90146062c20980b50021016e04b805b015e17ec3ee87cb0b0a29ca02dc231004a0884032802504420bcc02d40b584d6583c29586a280b7009411080970146104c5dc805b075a09ac60d405b800a025c1188a85004a08843ee8acb003602b45dc80a308260e9c1e4805a81472ee434a918f017e348204dc00514e62b2c54280af02a9025e0028231004a08843e58acb0bee13ec281825716a24b6c8e18a5f23f628c2032c2570159016e11886230bbe164424e84c70a2602b202bcad7287d013610581470d0e07ea01dc24b08c500862ac854a800b0014026836b2342213c38985c902d50016010804d0e3203241b58273173a3cac002809b005e016c53191d514d5008602b80970042503c032800f00761df2032c04d0196015e010804d0e3e2e740324021809a0dac38992f5004203d41758bcb0766082c7314021809a0dac97a809b00b6299c04b8fd514c6032402b803b00421664a7740978b9201345c981f500cb026c02d845480af00ec0108811108a20fc04b404d80ae00ec010804d001e028c2e48c3f00ca03240008cc1101628a452b8a0f2c3a3f72032c0650146001402d809b009a015c01d888b1b8a18b462c40a98d3a2202051c1f50099025e017802507b501960268057012e00ec010806514de287c5268a6b07621134621958080cb028c363881110160f6c05482f1009a172402b80648153310c02640a38d8e013402b803b14de172461f8b6d00cb281437f80650996222c38c862d2885019602b8a1f149a28141a5803b013651bc144821e809b00ec010800f02720b840518005005e2ccc422804d00ca298c535880f11a2228c3f34065809a028c02d809b00ca5804a07406580ca0134079803b00ae0404357897280cb016c04d80a3012e013401d80211022078cb15960107b5013601d80210146001402680c9281e3e9cb15404d8146001409c804d00ca0b7444580b480cb028c002802f166604e404b806513ce293404889da80cb04e4007803b004201944f58a63069a0522032c03b004204e40518005005e211459982e1001e019453588a311f1019609c80a3009a016c0ab404d80760084002802f1666015c04b80a90bfa013447f89db00c90136054805b0136222c01d8021000a2ccc02b802f012e17f420f879524560ff475a804c8153025c02b8005005e107c52689e901d22812051c0970076008438980f9005e0094064813b00b6026c0518637054602a209dca4d1a2a298a07cc7130076008409c80971022418c07c85fd01220f4c53783b11a2a0f6c59a958081f3418c9f885d3012e03e45268fc1197903e683180f90136174c599803b0042211402b80970276222c0648fa702c2403c2018c0082c3174c5998139009a025a09dd0630e2604e48ee813a82930b844f5939d149d04ee9f885d31666391401d802100ae3bbc1d882e1001e16041618fe9061d04e602b8a1f00b6026c09c888b012e009401785fd047228747e690c88273015c11c8a21143a00ec01081f3019103a604b803b02720082054c03b00ae00840548a2125d6293a054c03b0042032441f8057012e078c4068001120a21ca032c9e10cf227c202bc05700c9027e012802e80cb027c054871900ca5b340028537016901960548719013e0dec6a1806503d60014b9b80b48153027c07489f314ae025c1b280a91d2a0014535822f005e040e2fe8d888153027c553809f02062acc52b80a917c503a604f810311a6025c01d8149005e04ec02d809b06ca0bac0b0825f185e34d435480e902e505861b2805b0136040c469809f0076477474a81608293027c002413b827605220b9cc0b019105260818a6d149a29a450280a926fe29ba09dc3650ba6040c8ee8e9514da02d44458fc10d59040e01d8021013e0014017884500ae02d409d8103029247740b0c88b02fe03220a4c00512b2083a081c03b0e32040a09dc057013e00141b280b505d600ec74a8f2b01d221da07cc00f00b600ecb638020819f24f46f44057819e0094017837d012e310402b90fb1116026c02d8f7681ab066429940cf813e0014017803b071e503c04b80c90c52) (q (ReplayFast.packedGroup 6 0xd24037820b06c238a41b6912b12de1afc04b82d1001a1fa42a7854d0b62001407c40a585e6109c0478347014a06ec158839b01ed029600780a50e8e0ebc037801110950296047810f01920bcc2138341068e1b840528e0c8193001404782f3084e043c71483ad06820d1c012896f01d2085403e80c8821f0bcc21383ad02b6023c1a08349068e01bc012810f2736082c1b6912b040625bc04b8143001a153c2a680ab0b6200140128f4317fa045e0028138821f0bcc21383ad011e0d1c08b8135021e25bc6f5865116c9043e1798427011e0d0473a8687021e1afa09ccb13157d04d621382f3004a01ec03e80e9042a1ea4343907116c9045e1798427075a0d1c012813501d2045c03e90c5042904d6179896f02a22d0a08bc00505e6109c1a080c981924a72087c31d066104061478b64811f109c1798025011e0e041d2408f811e109c179802501d60ad45b2828f01da168c3458cb081f33d0c5fe40f58d1611dc36140eb81ee09c402e879a811f109c17980250196099c04740cba7b203a2047c00505e6009421380731b860d24037808f0742032c073889908f2526407580f1800a09fc5fe40eb800a2afc7d195a2819700141798427004a01cc6e1806f011e2d941d080eb0146512406540eb800a4cec44c818317f1032e1798025084e01cc6e1834901a22ff40028025005e2a0c4538de68147001456a408f800a0bcc012842700e6370c1a48011031631d4078836906c6111c7d184d480df001421382f3004a00bc565801b0146032c5b2806f01d2099c0dd8c7511ba0d1a037c42705e601bc1a3894b05e6109c037834701962d940518ac1004a023c15883a502b6050c055800515960bcc9cd8a17084e0d1c1098ab90e0207e400d828f01d612749fc40eb800a0bcc213834106924e24565408f85e6109c03783410196383404783a5014b114404b408f8196028c179842700de3834012827100ba02940a180ab26b101be21382f3004a023c213802500fa12fc1588dc3069201ba065c0a3084e0bcc06580eb01ea456c07b40f5804a1e6c02e815b1cce256a075c0050f062b2c21382f3068e07e46f587a903b62ae2065c0a3084e0bcc01280e90376032c1a340e9874a124c1d640cb800a0bcc012842700e6370c051933b15720ad4006854f0742032c07480f106d22262074c00515962b1c37e80e70d762a8a071c0051131032e0028acb158e0bcc012842700e6370c1a4836129322bd2051c42705e6009403d80790146062c0c184bf01c603bc5b291e511660e9c06280731b86398cb7b910101964e3c388935104922b9c26186c481970014563834915962a144fd85bf26d2285a051c42705e60d1c0518b65100e061c8fe40a385e6109c1a396f70dd233ec0a88ac70146285a064c4511131028e0028acb0e120014a528aca8023004474c80252875026e119965880cb0bcc00b842b01d637946eb84770d8607ac03f8dc3063a24a200ac2570299004600280111d4e00543cf802f106e157c55c8acb0af2362c86c401580220c5c03280150d2a1cfc135809a802b00447538317002a095c8b3809b800a028c0088ea7005e20dc5658c7515ae026c3e593b0802b0014008802f106e026c5578065002a2b2c18b80bf0d1e2ae437c94a6817f1cfc028873c814b00141a3821522562262051c011062e2d94753409b80220c5c7538b6500223a9c18b80650d121cfc1358c750e7a151c328842b012e004418b8ea700ca1a2439f80150e7a0144135841705e62d947068bfb1b7e3022032c011005e20dc18b8ea700ca43841cc809b07aa04cc17981d709823ba407f409b80223a9c18b8427012d019600883171d4e109c5b28097000a0044753831705e600bc41b8acb0fa611e405293ff040e44ac63a80d100c9025e00292b080cb00145658a8515ae377200ac011062e0c247534011804a088400a809704ae04fc136869700221d1417d8e588023001401280bf002a00941108097027e095c09e8137002201940c289a30bde0322032c01500220094110813d0abe028c04b813f0d2e095c09b85d30fb6019404d80c90e8e1cac2f893770a9e14bc24f81c71655032634b96792322018c0068af31f19026e012809b014700141ed88331595026e2b885d300ca157c381809b1066529204dc5d300ca00942af8703021d025e0028025088620cc00a8011002e025a032caaf1066045a02dc4850972093a00ac02500b6028c41983db0aee140c2fb8015156236043d78b6714e9016e00280250442095c04d805b03820e9c1d5904f04ca08c45a880cb001a2f6456a80c900c9032e118818d031217e4b3b80ac81930094110825700b6413c1188b51014a20cc1ed801514ea2ac42e08d81287d016e002802500b602fe419844280b7001404d80250442095c565805b14be01bc1ad834f13f628c405f80c9046216a2037c005159629cc0378aec80b7026c012822125b613ec5b4806f00b5032600280250442026c05f8729159655bc01b80ed13f6003454284690b7e019205fcb6905f6428a04dc0250442095c04d85010e6a1ce439583ad28fa1094006409b804a088404d85f90bea08c4136850f1e2e413a04dc0250442095c2a7864304621d5c2fd8385075a09ac60d8445015a026c4198296816b0d6c4fe40a38a0615dc2fb80a300df00145658aa30b8229ca008c0250442) (ReplayFast.packedGroup 6 0x386c44487a90dc237ac4638477006e3114071411d85d60cfc1b19351023a285c4fd8149023229ca08ec2eb067e0d249a88453011705543a5815280931d1c22182eb0d1e1e7c39f8049241210b45d7826905de2d62024c7470b0e1e7c34780491c1a109c05f8bef08e90126347879f0e7e161c175809f11fa11d43f7811d090211e43a9808b08020124ae544798d1e1e7c39f85870a8e4d5c27a89a724e257a402e8f0088eb038c0e08c4518ea3022235c4b31a36009a234c249102d118e00d8d6288a344fc26690e91d49110e5168135144a110c23182cf08a1110e09a8ad7026a003c5a084430dea1c2413382cf0692119602689fe88c704d4512854304ce1146a7a8a1e889b223431685350a3d110e2cf81348373205c0dc40898d0e0222218c693042207ea15bcdbb056e1932032c68900c90e0e00b8382864310441904373836a0dca116c7c92b9102fe11680be82f31d2c0bc43298d160ca218dc88d063510ae02e8d928843174c32a441f8ba61872009c5d3002510662e985748287174c0a144158ba6186a207c5d31bd9102e2e985088803174c28241458ba60512017c5f7005d0fee2f8802e87eb17cc017413f827e00ba1f9c4fd005d0f6630c802e87ab179c0174137826e00ba09ec13d005d0f4e2f2802e879b13dc01743c98c2e00ba1e3c645005d0f06280802e877f190401743b38a0600ba1cfc4fb005d08c6118802e873715c40174395908e0044586406f908e01ba1c7c847002236c21c3cbeb2706114420b912b05e60d1c1d681bb056208544bf8bd3005504b6331812c870b2e1444f438386c6122a1c0c84716090df6406863e86f711d47bf432186d20c821b9d50928690a7e20e829e86e30bcc494436f87121a821b5c36911610d9620e84e686af1a3c80a4301860204e20b7c16f07e1029605280a2804b00941b9411d83ae04721a7c0611199034e06680d2803f0d8c00f43438ff6334a19ec6d1021d0806347820086671c2c1f8432fa94e052217ac4192439032e17a80ca8653041c272417b8d2a05ea191c71711a905de38b817682170d84085431d86be25b218dc3e706450c6678b8614862f0ae465a43098e2e35fa183c3611d050bee38e840a82271c3c08942279002089a17cd6b3029109b61bc846a80a309b402842f188ca04ea164c76f0591071634681c485bb1a4c5c342db9d8604e2168c687081d0b3e99481348587164c0b542b58c62056a157c2af07e10ace8f781488547539409a42898baa05aa13fd30502a909e67aa810084e72b7c09c426795c204d206fc0df02e5092e29c801084933eb41a48249069e0d544f3824b14ae011e0218046849f17d4017424b84920d3c7d6835513ce04c456b87f722d109267d68349143a0d6c4f1824915ae010c007804722ba4b7a023c717008d092650e835b13c604c47d6423d8bf200ba023c20b028e325402391871cf908e60878b2902a908ce345868d01d908be0a9810f02e61bfc0f3422581ce233a04acac702922c4455c4005800a0252110c00515a1087e00288a6834b00140d2420f800a22aa084c005021100660028018840b00147dc415f800a057a0fbc0050bb907d60028f1083e7001413f41e7800a14820f1c00526c5076e002918483a70014b1d41c3800a0b6a0e0c0052dd506fe0028afc83730014a0341b5800a530a0cbc0052951063e00294b6831b0014ac8418b800a54820c4c0052891061600293e2810300140404183800a3fb20bfc005070d05ce0028a1482d700145504161800a25420adc00514b90566002889682af00142e84155800a2afa0a9c00515890536002889282930014565413b800a2a0a09cc00514e104d60028a2e822f00144fc410f800a2ada080c005155903e6002872081d7001456e40e992ba10645e08000819703bc60640c598f60a9c3b240998ad602642ec40a5800a04c413f409d98ea44fc8c68888811f12bc25587531289020e29d8eb3147901ce63a887d1d8d01be008884c805701bc21382f3004a01cc03c802b068e507c1588213074a0eb4695815b028500ae002807300fa01bca62842705e6009400884bf0562099c6e18083100a039c04784cf013a00ac002806f298a0bcc4fd8aa31952297c6e093fe813b00141a494c506c25082047c00500de0094a62802f15961d447598aa0810701cc012807d084e12fc15a810080e70bcc21380c5074e0ebc037809d05e600942138083011e01cc6e183490196070c3f780eb00de0294074800c814b4b2c05240c585e600942138083011e01cc6e183490196070c3f780eb036a060c3cd948500be0564965953f000a01bca628025005e4614a1080c481d7109c655836d20ce0e84179802500e6323c07140e981de37b2064d1ef1b2d02760028ce4811f03dc0758400810701bc21382f3004a0d1c047820b040603dc4b78d2b0106050a047c00505e6109c1a08349068e01bca628025005e023c3f781bf01ee085434886e5013a2d9463a809729d24c6c8c28f430a8a031600294c500220c64565408f800a0bcc213834106920d1c037808f042a3ae41d78ce5014b0014a629420811f0bcc21383410692009473a913f08a6001408b8aca80df109c179808f068e029475c895b169e0ac477180c500de085434387ef0d8611dc055406f800a023c1798427068e029475c895b05623b8c0628b4f0682))) (q (ReplayFast.packedGroup 6 0x8be3ec822e85bf0b7c08082fd05c205fc1f8811b1b862d949ac8b3f2311122e1e6809f02d6031408b82ef027245441efc101026a07ac1b0855484f7027c079815b02d6031413d8116879b027c062811701e6056c0b5821f04f7040c09c40c5827203cc17781010e8e0314051837d07be028c0738131079a1f6416f82e107e2109c13d43df87b61d1c1778101018a16cc051837d000a1f643ef83df183a11c689f8ff887bf0bbc080868d07b61d1c06280a302d60df408782df02aa1fbc188839a86fb1a1c38780690f7212cc23840c585de022c1be80c501e60f7c0aa447d87364d621efc3df08f9070635381c107e111f63ec83db22c6054a1efc14907b6056c16f81010e8e0ff420192ab07e2039c326834703f205640c2885f07be4b5445c85270d8a1b0c37a868719de043a1e6c1ab02690df606287d905be0bbc08081ab026a0b841f8842701ce4aac0a8827b868e07e411741ab86c6091a062c7d90fca0b7c3e882ef020205ac3a3813b043e03140d5813506fa0f6c04f85fd0b0a16042ca80af090e03448da8363009209ea1bec0c5035604d417780f310ce0524080837d043e056c3ec908307e10df60ac86a68357087c09d80f302b605ac0aa8161233206ac0e5815286cb126459241cb8e9e1d3436f41ab843e03cc0ad813b02d6466417282e305de05540b087ad03561d3c0a941ab85ca0b8c10f87d90fa205ac0b081ab013e06540e585170911072e02789070ed106ae3f287df0bfa06aa0cac21f1a620f6a062c21f027603cc0ad816b02aa05845cf8755221a0fc442387d90fbe055401583db1c7e1e5c06240f385de040423e80f309420fc4170813506520da409c82df02d60f9c8cb82590b7a091405781e50b36125c1c1813b0146072c11883cd079206520e5c7d10bfa33d2079c47d02aa426410f80f3013e0f6c3ec848e81e711f484c82df02d603cc1b283db00ee122a079c16b027217f423e90990146087c09d80f30fb21f943ef802b07b6026481782a7172e0df40e5447d88fa12860458148893f087c594449b9c36352449f4493a74e04e223ec74708f9123e698815288fb11f41f882e1026a0d7c1f388630bf604e40f9954288fb045c16f816b07ae10444bf886310be0e940ae8e91111a0f6c03b848b08fa0f245b9856e88fb0f5c431835f08fa04d2245c7d90fbe37ca23fc13f07a622da23ec5fb0fca276c09c42ef8d360bba23cc3c900c511d60a18419018510be2d98ff901450cae1ee8ea317de5c2c193832b06c21632216c62903af0bac0eb43c7878e0efc006441585d60d8c32682b71b76039c72e85b887170bac1fe840326a219340ad835f17823804270435190761f9a184d151022d0b661a483511fde045a15cc85f10ba0f245d042b182d6056c82f8679022e00cc0b9426986a2045a131c83b16e908d6896815a841b183472141d78c46087c1cd87ef2bd61a4407682348383056c17081350fb205ac42f90ed10ba04541e441ab8796175a0cac3fb2b8a00ba0a2c199032a13aa08ec2e1080620ec43a8725071503fe4ed811681f312847f1409d809203ac3a3844305d603fc15b811d00f20bbc04e82b9267a0d246d280f913ee2ad455585c7198503e61778aef0c8d02763a3811d00f20adc2169355008a03e417588891106223404e83470b42169c4b5409d856e011407c82eb041a44fc3f7869908fe02742d9896a813b0bbc04e8c3b01d6206a03cc42d26aa01e403e82eb013e1e9caf08def0fde1a54076893f068e0ac475187410802017c28e814510c60c7c056411d885a4d5403c807d0e8e41e43d3862d2bc2038c043835f05b201fa07fc049088631d407f90790c5a038c0e08c4501de37a207fcc750e8e004c08e87b101fe153417780eb01ce16bc2d984f2823b31d44448753023a039c0d3411d8e8e004c07f406d86c20bac4318cd7064e0fbc0ee913f00d903fe17780eb019f07cc279409d94b6252452c40138c5a31d46ef82eb013e02743d28de910f601646eb80ef06820d841bb821509a2005c34b81bb0e86100402f81ab0026033a04ecc7505d622245b28753013a1fa48a7913f0e7a214413184f500c655f4af4409d91121d4c1758f990fde1a5407684af0b610126024811d0ea610b421787a904d202c456b809d01fe2aac3f98309035308845a0409d823a01243a987a9085e10b404e80ff04d202c456b930d155102c63a987a903ae06a204ec44306461d242218049023a09a420e87530f520ff40588a55141a2a641ac891b13e2022404e8ad70a5102c608e87530f5210b4058426982aa054c3a987a9085e10b43a480ff02010476024811d04d20bbe0aa81530e920402134c11d08860bac0a8935104272b5c11084f2823b0474221874705d6054470d80a3013e103c0078b250932121c23b95e921da02842fd83270692136c09d8d3b027106e64f7846313d50476024844305d604741098885110605443d49225088a375c1a093f10692003c0dc4213a2b21d4c21787a901fe41e208ec049023a41e4217887b085a03fa04ec42d0ea612ec6f0809d0de50226349869105d60d8cab7931701110476024844305d6054408e868720f105460eb90c5111249540a8800c823b110c024811d0422084c3a382eb013e41e470d826910f2038c23a8415188a029c22290670f1a03d42a090bb128d09a608e821120f2) (q (ReplayFast.packedGroup 6 0xcfa261d07f0269024e1f8813507620b840498172889f0f7422744bf8aca123430142639632098a25dc137209d0aee34387111d52216c15d81ae82ff468c42d821102fe39d219fc64d065505fe19f80e702fd12e6b48970b21cd02de11880b6896b01dc43a44a5893e05520a8c10f0ce60b8442281508943011c08b43ff87fe42aa1a5c2f30159051633486650a22155c0a2408188860d241a580811b85123e124943888f3063c23c448b826e0e9a23fc033022d03ee6588693196203ec3488423084a03b45e485b088f3087c841404786da011a239c6f504420db4218446d8a364b52225c0eb28711026110832301d50fee200874487bf269c49143cf8f0623d4437862914f10e46017839107e90efe51e88d922590ee6841904710dd01e66af8a38802701e400943aba44605ca1bec15910c10d4e53083591431079e0c481e681ef1fb41018c8e815702ac07b431182d60c441ed435187820fea1a7c19d022d03960d080e4863f0c7c8a582ee863f1fac34a813f07550c5e6ee813a85df0994ad3841307aa1a8a16fc6090772160a160c26b0f4e1cfa131c73d073e018a11fc14900222122107c56b0bfa16d4817858501a208fa072c0e50b963c620fbc13707e907be1cf83fa83a70fac06e41cb826e00ba0dbc6ff0dfa05ca0cac2fd06a6037a08fc15502a6031610f8d30816f04fc1fa40a99a82045a03dc88d1bbe107405483172749001617780c5000a0f6c04f8155108201ec087867b02a61d3c3a6811d02d604e42fe8565001e022c0a48747023e045c0f981b71bbe056c0ca8585013e189c31580b6836f04e404f816b0c4606545bf819da2a204d20cac16b027217f40ca411f82aa043c0a9815d01ce172c3c2867b18ea083ca0f8173227e1bfc2d6849d023e023a0cac16b1b12056a05bc1170272058405c80b707be1b7c0b9876505820f3c610415d8b96039c23881a7283e1ec43a98888829f159442085d7216a13b4248814f129905460c48d990275047609c800f038502c61b191c1003d02b60588150806f1a1c38880f31d52082c67d86bd0f5211cc0ce8753019a00dc1a3407b85de040400283db013e1d1c592816b090e003c09c80ad197d001617781010e8e0014343807b026a057408e81e50e1e1afa0aec07b05d604d208ec2ef0272001403d8135023a1d1c08080ad001e468c3a3815d090e2c920aecd3b02750476433816b0e8e17ec305814910c60f9c0e540ad83e60df4051407b815a00140aa886705de04043a3807b07e2022c0a98149030a04740ae818f03290576343839b1961047617e86870e1e1afc35e89930d6e149c42c841f00ba05740f781b7075501ee17e80ad05de040400286870272003c433816b0e8e0a840c7807b0bf6182c2fe81490736218c42e8da7077a05645d0849700a501ee1778101000a1c3c43380ad001e0a840c7811d07360bbc08080050d0e1d1c35e807b26b1047600282ef02021c3c08e41c19992045a08ec15502d618a408e815b10ce02b400782a105de04040028747038232dc0a441c18d0e1af40c786b700f6468c0e0844b086101ee0c787ed019a11cc7be90bd0dde0c5c03d833b182d07068d193591a36169473a40ad85de0404002868710ce1d1c388808b02921af405681590d6d04761d8811c815b0bbc05680048183125406e81a3018106be1058854815b03840804005818a0bbc08087470382001405684a110ce056416840ad8e8e0bbc08080c5015a07040028155021e06bc1eb886307b20f2403181e9069e098440a8be10fd611fc1d341af85de040406280ad03820554087849f07360014179841106ce0d046198cab046603bc07683c701ee00341f98137096a0fec8158484800b0fc40028867036a06bc11a41cb8e8e17ec0ac885c8393052430581f6835f0fc406281550272043c433849f0b1606d40b581530e9e1d340e485690ace2ca44e386330c6a05841fe84090ffa1cec00c88f3094a261c0fc81af09c20eec09a41c98cf6003c1a841c182aa043c33d8867036a04e40078262815b043c0aa82ef020205ac0e083f10392127c188839b05e632c4571868b046624fc09f80ad07ea0efc1e381d3275502b61cd8ae319621a2c09f82f3046602b416c831f03963c7216cc39b05e632c4571847f120622cc1e384af0db10b46969885f03970f2496a41c9838205cc0aa810f10ce06d400780c505de04040e58b2907e204e42b4816102d618cc2b386350dae127c84c8117082207244c3422f8d163bc20e4c6230ace15a42b082f302c2127423686d911e237fc3e0813505b207246d141cb8cf60d420e0c155018a003c09c8867036a00141778101046a219c0da800106be043c33d8867036a20ec17581c30fce158459f849a81e71a3472640c5818a045c079822f03961f643e88139038204d400083db02d6056c8ca814907e21f943a382d08383072c1ed80f305de04043a3808b02b207040a4422f811605240e580c50fca1d1c117813505c20b7c1f843cd87b211e216fc1350272045c0b582d193b617ec0c2422f818a07cc09c82ef0292072c1ed80f302b61f643f287d102021d1c16881eb000a08bc13dd12d07e108be62e917d0bf62c7a0e5c48b013e05ac13d86270c56188c1e680c5022e03cc177813903e60b7c024810f013e17f40b987e50fa205540b08153045e07f43b28e430395) (ReplayFast.packedGroup 6 0x94195415988122d9a08ac2db09e503ee124859e81db0e6c81640b782260fd41ec80628127182428640798736369c1798cb10d1608cc09f8079016e0f1c21193aa80f30b4442c82d8803f0a1440b40038212056403c816b0006024c0da80ed003e380c168401f803e0564076892d012606d403c800f08ae062a076c093036a000c08480fb1bee01e404981b50006056c084827b003e056407640fb81f6024c03c81b5000605ac0ad801f0212188c314839b225a0fc4089811507b207da08ad2d5003e05643cc4113879207ba07dc0790126043c08080030272054c0b5815b02c2007c0ac8109001e028c09d821f0ac600d42c78255094604d48cc822706261e742464093803e0564049870f1959000e00f81590f06044c001409380f2045409a801f0d1e000c0ad81590212024c43a8c9f07fa0fc4179816910de20f407d87a30f42003409e90a3074e0eb411892d50e720f240174169827205ac3eb818f01da17f44ed811701ce39d40134093822a007c03c810102b60564084809300f205ac084862902b6007c0ac840301da0fc2049c16b0c52087c09c80ed026a0fc482f81170066024a08ac00300f205ac0848159003e0954314815b11ea327c09d844f07e1000e03c8101022a04240ac801f00f21e0c0a9878b021e1a3c07d813502b6003c0b4800281f720f441f80fb07e1000e00f807902a604243c5810f0d1e1e4c3c88783027205ac0ad81d707fa100c203886b07e232e417982870bfa000c2b289db227e415c08b400382d604e42fe80a30276158c4ed8002850f3abc13183e10915075e03c8109027205ac43987d7031e075c2fe89db022e092e2598d1d004d075e03c801f02b203b415883f082d304d40a9878b021e05ac10f862910d221b407683f10316417c23f4115803e01e4084816b02b6056412a86290496054c3c5810f0f060ab41758169031e103c439811507fa0fc49a8832b1dca13941b181f10ee246fa0b4d13f0422134203cc159003e01e465686f5001e24b424741138ed621745c681690d121cfc39e828716e2018a03cc079077d03b621b83d907924b543cc4079803e05640078079125a32b4124970880f301e40768469149903ee757826307b210da076c079003e006c08481d701da44b414980fb147e113c08940fb80f2075c59780fa85270424076807903ae03ec00f8159165e29ec47a8255022503b603c81d7003e1a3c3c180ed29e909568d783d9079243b43cc41d785b629a400f868f0a2a356c9c58a0481f701e453785c1003e03ec149801b021229bc0ac825510de092c089c24926f903ee3c1801f0d1e076c076c6f51862088203cc01b003e0564084800f00f21dac4968b8d195a21745128711054228f45da92d480f32a645338a531ada356c4f780471415007e0ac8109003e056c0aa807700f206d408780ed062244b416883f081db042400f815b00f203b40a9813902aa05ac03b810101d606d441d81612b5244b41f8833f026a488c2638131103a045a076c155093e043a03cc0790212007c03b8155000a054c0b5815b1c6204ec15d8173059a1efc3e186f50aa611ac26c80450226033203cc01f02a605540b5810900ee056c718813b00f20fc42018c9f0c520e6c82b811720be075c09a4079803e05ac0a9810902aa38c409d810102b60eac259871705ba2be49c5820b0d221bc407d80ed282e108c5fb401f80f20df400f8a4d14b6362c52b401f80f20df423e84b9003e09cc37e870926fa283c0038248803f01e423e800f09e650e40f980a30492001c00f44b9801e0df45378ab526fa0e4c124800714250df60078a53153e2a6c588839306f911f603c83bf81d613cc6d480eb001e50e4279835906fa53d40528a0486fb029450541db90862a7a03cc01b03b60df403c8a350212411c52987c9001e139c43782bb0c520004175847c80f30df43438079077e35b425c937d29ea0d2412486f5052a470403444b9877227ba1dfc00f14ce32a44f483b98e1e11aa03cc1db00f10df60ed837d0212133c25c801b077e17041dc437d8212133c1be84b994a611a652d8b2f14a90ee65b38d6d04421c0c82584ca86fb0424267822d153e1704149cb671ada1bd423589f6845b006c2738079803604241df822d052638c403c42938f9209541dc8a4483b705640ed86a704920a4c007837d08d217040f980330512528a1bec00f14ce29bc526943919521c244f480331409076e149815906fa13940ed437d852639cc0ed83dd05da0df4295841f00c60e6c95195eb0fde12e434880c283b7042400781db08d200cc0f9429382b2003c56b82930d4e11a2149cad702b2003c149846909cb0f7442f429389d239cc295829285a34b4c16883d917ad0a4e2728ad7001e11a4031829305da46fc1a48aec89d32b5c007837d08d1139e084904711ce1acc437437d87ba0df2272c10914da299c5378e3114c5137637c89f089b715943038e14803f16f400f8775093246d220cc68925aa0f8424c80530832428a26cc70f0966346c8d140078e3a382c0f5940b02ca5cdc5eb8006809b0d243878687009a3eb414289af0b7a017c06e44d5808e114a269caf515911346259906e83f71a3c38b820b028e07ea246c77b0eca1bb43ad848d21bd133e00d8e252079132e896804713c9076e11081db098f54bc0ad81550756040219fc3fd05da))))) (q (q (q (ReplayFast.packedGroup 6 0xec41708f3d07fe10ec22080b901660ff408b8059039a2cc202cc2cb02c2006423380cd00b204ec07392ab068e05cc0db81f903a2088a02cc565025a45ea01fc00f013e110c09c816b09b61c8c2fe856502c200fc042872c807f003c0ad813902d60fc426d82e1108a043c2fe815302c201640c1834d01be045c01f81450262087a02cc16b0bfa056c27183b105c2058479e83ff01721f8c0a281170f9e087c0988172807f043c0b5815302b622a4098813b023a1b2c11b402d804a1a243b5800305e6109c772802d07c2037400180250ed61a24016842705e63b945cc8037007e001c04f809b0662106445c8059081d00b61798b4f025e37a405f40138006027c011813902d617f40a9856502b6058401280070886003c0aa802d07e20b841d884e300d60b2c00984410a223cf41ff843b03361dec05983fd022e024c3e081cd061d024e04f81551082119c34080cd01ea1f9a035c003000e110c011815b005a0fc41d882e102aa027c09c816b0bfa054c0b08025001e004c79e83ff0172051408b8623043e035c0ae4013813e21040ad844303060d3406f81171e5a043c33d8131002500b6001809f004605544208005027205ac2fe81530aca056c012869b000e110c433800f07120bcc213802d09c6144405680ab01260b2c220843b033601ac08b825301aa3cf405980f50fce1a0c04c40f581f63cb45e1817281330e2404f8155108215940b087e70cf61a0408787c70696235c095809881ab0c1414040ab884e0bcc0ad8443013e0d240408183069a037c1a086c7022e4aac06880fb062d024e04981ad001e000c04f80070886008c0ad813902a605ac1c4802509c617f4288869b005a02b406a842705e605542b28f3d0172045c07a80fb0696010407c86e708ee02aa07dc155000a043c0c4857f255605ca07cc003084e009400386871e5a1c3c56c40f58d0645c2049c00f0006027c00384430046056c09c815302d60e2427185fd0a2202b44d9809281ab0b941718092815b136c04f409382aa17f42b28161015900b604f8155108217f42b28161075e0f141e18b4f12b6048c12884e301aa03d43ea89b30b02161404985db01f20c2c06b802d036207fc08740f990820f2c2ed40f5813e0554420856522e219ec087834b013103562b283030b0902b61e580ad0912210439788d70256176a056c155000a05843dd80190e0a0b143c485570f8502662fe8c670275024e2fe85650b0a058410f8093029d00fe012833720da1a243b5800305e6109c3f780f5007e3a9423689a2807f029c1a38e2900fd00de012800700061dac3cf80371ff900960018007004a00fc05181f30b6604040ad844302a6035c08780eb0262039c0b9818303aa0b34111809d03f2023c026c853043616ba01fc025009a000c04f813902b6001c221800f007e0d240c1834d01be045c098816b0bfa04ec0c4821f03ed00fe001809f000e110c012815b020205ac026815301d604e42fe8867001e138c2888099007e066421e83c5203a110417083a2807f05ac0a9809f0bfa14440ad84e3021e12fc0b0889b044e45443828117115e00fc098817303aa08aa04ec005228e055204cc16b013e17f428884e302c204ec0c4821f02a235548cc8ddd22f60fc408b80d10aae0bcc2138341068e226c1b681f91dae05ca026c003004a056c0038443009a060c1a684a101bd01360018025000e110c04f816b027217f4080815b01ae04ec10f91991aaa013408b8047044101360b581530bfa14440ad84e302c204ec10f8d5522f619a408b855701aa011c0b981d504560e14111803f0eca0a6c45683c30dd900960018007001e092401180a3014a1b6ca104023800e03ea009c2e10385001e003800303e611bc05140078006001c01182eb015a00943b58012804b01340018007004605640b982eb015a03e40874023800e000c04f804d027215940ad816105fa003c080816b0bfa0bac056809d02a603ac08780250c5a004c58c8857029604a4011811702e6066c2fe84e30cde34f43c7898f0fc5009604f816b021e15940a9815b02c205543c28fc70132009408b82b718ea057204cc5fd09c6144448e40258aca0832011c36105d65bd2003c003013e0bac01180070132040c3b5892d173213042078215004a049c21f4103809a043c003817301f3056c00281550afe054a04cc003009a04e404f816b0bfa008c2b28687001e04e4003870f135e037402f85bd02ae01142c084872241008e001809f009a04e40b585fd043e04ec0ad8161001e04040b483f1108a07bc0c4810f01f219cc08181730df6054c8bd91830aae008c3ae87b7028a07f436740238132008a081c04d027204ec001809f02d6087c0f7818902b60d840818117041f000c04f81390bfa003c0fbc6690322083a0f7c04d000605ac10f815b0646027c09c85fd05d615940078103022e0d8c0448de5081e0b9a026c003009a07bc23781f283df028c026412783de1ae424c90ed024d07be1758b990d12197c812848104de029c39f887b068d00961ee802506e1028670581eb01ea02820acc36103d609046dd9512809b01340f782eb02b2003c40b8b6706921bd48e08007050a47342de87750d0907be0268159001e29345358393000e2812026c159001e013440b41d785d60d847d54159800604560ac811482d30bac00183dd084e) (ReplayFast.packedGroup 6 0x18c0708093156a0b1c5944063801e0442021c76b0d1200940218f7280ab003c00080070036040c46280070002040c02a802f00060bec07083cd00c622fc3e48c270c4618bc0768a631b16508a031c0030ed60ae407080250d122d7c06a8ba107d20fac224839f04c649f49e4955f244a03dc1a8405580aa000c0178369001e001c00d8063153a34c48b1862307fa038454d8b110b66196405140558002001c081805480c7003c01780070ed61a240218062804b1dac0018025079a0f240554055803628940828a3c8003001c00d883d00022a7c5168a6f0c52170402a80ad1c2e284a02ac001153e29bc2e08a2d005e001c3b586891c2e010c5094001801e00bc003801b00aa000404782af01f5023e00183690cee0f5c179832100b6068c4c98bd7030a1b0c24c841e80c7006c000802f0512018c51e4055907a00bc0038003018222fc6fa8a6701c20b0c5b385b301460154333808f08e212bc21040c1805e001c3b586890087000c17d871d008603cc35e80c1092a55ba017c02f13ee001c00180f505ee284c1ae8a9f26fa29ba088c103198103d6088802f800e000c07a82f7232e09641af970b03ca07b40898231079a386c24d802f07ea151c222828f13ae5912089c00301ea465cb85897f000e09640f681e506be0bdc175801b107a03e4089862910de1e1c712890d1421044e4f78a670232282a07cc00307ce1dac3448b5f24fa0fbc28e841e81eb07cc00780f901e9040e001897f05e6016c09b813d17ae06141e683d507a60974130800d027e12a411740fb9fa6280207cc1f3000e000c07080f901f6099c27940fb81f62efc6c589f281f7243c4f440f983e6003c0b640598d12000c38e833703d20f3402c40f58026205a06ec9ef144a35d453340d58d12032c00183670ed624ec5af8ba107d211241d48cab17d9032e00183d708223a9409240ad917e21ba055c68905de0f04215405983a62d7a028c1f3102d001e001805115562a7c3f98059000e29bc2e080390351001e0288aab145a45e4001805100b20da40af8aab000e02ac5408abd0cea20ec3f9932314dd02ae01980eb03b5001e028800300b22aac3f98a9f01562b5c003836903f502ae001800b14de03aca7a405980a22aac3f990310352000c0558259232e01448188aab0fe6077402c80cb000d016600180ab04b20774028919720622aac3f98059000d02ae088805180a202ac06a8a9914d202b411094f481ab000c02880ab04b21c0c01c85151b762e0c05b40ab8156088406a827901ba27c2072c2ab265d03560f980ab0fe606a2055c0ab0006014412c919703ba035413c80cb01bf003c00340d58fe61c0c21c80ab000601448cb825903ba1c0c065800304b2506c1f381c716ae01b2065c02926a2492c03a820b0f920ff45969553096e47fc37940ab80a2032c055827913e2035411080dd99e2283206ac051019602ac13c800304b2465c0ee8059073a2a9a065c00304b2465c17583e702522c64ac780ad0b1a032c0f0850f0a3a4f12065c58d018607c434a80610e86107c1d940b7856e0ddc6dd409b813602ce4eb83f8815b00e400140ab8e06033a04ec35f05d6026c4eb817d2bea4cba04dc68f0b1a452c1ef900c810b032c48c406b878e02da02dc0030822450a02cd3512496002c20d824c80a3006c001944100a20164035805b1552026c51f8001010a03ac5a085c114d102161b494410416021437a8147008611cc104409b80364264472405b80b20144a20801b0e06016c41f8001010a304421c801b0cce44fc97f85b30515016e38180512882000c04d805b14360654577409b8e060164001805106d2510400d80851822026c3e4886f163a188ca8783fd0b96196204dc70300a251040314085803600cc56b881280d70164028944100362a6486988d9144a31cc505806b0cce00cc89f828b0b66267a035c70308710166001805106d2510400d8059153201ac51f800114d217040fd800680d70144a208003010a03ac014822080b30144a20801b000601ac00080590133028c049c0e7011e03944ae832480d75104028870300d60214a7a8a36811f199c2e5913f15ed0216001909915ae2fc2035c70300a2510400d800321a6018c51e800125fe16cc051800b0cce44fc80b828a80c7000c02dd0990871014602d89f1144e2efc534404d80060f5c208897f05e63a94772914304d60144026405b83e60166a2092fe809b04f409b813f0462003458c80630d2a1cf42a78112807f27a41aa8a1e806f0e6c1d9805a805b00b4012c00307ae0094ac784bb046100b600183d707b20f2458c806304ca0b54b3e831e804b000c1eb88632b1e072c1d983c10e66095c2099142802748cc06f400781d62d02001c0130b660094001809f03e6028c06b80e70262001c3b586890059001e003815b02a6004c0f980a3026205cc166800301ae043c0db809c805b0134255808f095e01fc0dd81b30a1e41b4011c51b0801001e00380030886092400980a31b52035c01185c111c1008e0078b6f153d004e011815b02a6211c0018007004a1a6c009803702d600b401f809f0272110c1f8810f001e01640c1834d01be045c09880230006001c221815b001e027c09c815302d6004c01b810f005a0fc442380250d3600fc02c834d022e060c06f83490276062410f820e80b30b2c2fe851109c6)) (q (ReplayFast.packedGroup 6 0xb60008a31144a598c516402780020322012c001069206541aa8177028e082c0fd86930d22478406983fd13f627f44fb90391dfd00861109438803b0004001816b22220522008c60b05fe0a0a005c0030ec5001e9918003802200060018001000e01640da818f05d6096400581e5227e2e64016400b8002006c003805905d6002c00182590b1a016c1f8818f07b606d41c583e7003a00bc000801b000e016425a83da803b000400d816b000e01641ed842d0369001e000801b026a000c09c801d036a062404f888d000e05ac03d8308803b007401280030042009a00ec001004a063c00e802d8002063c34387b909661c3c85e8d1b0a9e0b5c1cb40258002006c09a8025022e00b4000801b000606d40c4803700f500b6000801b004a045c0058003005a223401091a706d2107414f81a1007500b6000801b020204d40a9800b02e600d40c740258002006c09c8001003604d40058173193a0402002c5b303e610bc57b80e706d203647f840018002054c0b5802500b20f6c01681551da200040168155004a01641ed8005000609640f2835f0016054c118849b018900b60008025000a000c12c81ed03ca465c057835f05d60f9c3448b5f0bf60f34007813901f2159406580a30b090096002800102d6002c0018135004a027c4468519034a04e42fd8ba10aca2dc429384ef004e01ec07f40278006146400081a51742149c6ef888d083a220c2a7800b013611143438e7500a50096002800102d6054c1ed802502aa009c09d8ed10002002c03c802c804f00041ed8025004e0552012c001000a002c00e8025005a00041ed883d000a1a243b5800312fe0f3c05f40258002002c012802d801e062a002c001001605cc1108101005a0164a20813503aa00dc00282050d3d00de0018ddf111a1074441854f013e219c0b5800b1fc22f4c003836b167a04e470f8116805b0004005816b02a6000c1ed802d07ce096401b807702aa38c4713813b07fa11ec07284e0806f00041ed802d05d6002c00182590b1a016c1f8883f06be0f9c0b58153005e043c3c58037027602dc12f8c2f19ce0e6c7cc403799fa05aa016c0010202002c0b98153026a00b409d8035803a00d2016c001026a0404005817302a600b401ad0a502a900b6a2080010016062c02683db107a000c4bf812302d604e42fe8c668017002c016818f00860622016c001005a01541ed402d800200dc087800b094a002c000813b02a600dc087878b043e00d4016812107e10166000800307ce069201bc001001601541ed811f00060d9c0fd402782d638c40a9400b8016000c02a802680334df454c400b8006006417b80010016000c00c83e7034a0f6c0b58153007200dc087823919ce188c1cd91972d6e01b4b85923d047900de285800280170004001801907ce06940b583db02a6002c087803919ce0e6c17591972d6e0bd4b85806a8017002c001401980aa007400c8037057606d201bc0190002007409a80030272024c00081550576043c30f800306ce0f6c03b816b022e00dc8a8871d0736369c41d8b2910e2188c1fe83a90d1612ac24a87ef0b621b042428b0701de0cec84a83f304ea137c006823b0579006600180270002054c08083db003a05540b58139288220ec00281350006142c049810f01d6045c0f9803707e20b846be85690ace006426b403780060d9c1eb841112fe0bcc6198cab22863a44b6a8270804f142c0da401d8002000c00e80590d12032c007818b036a009c02c8689000205ac09c876b022e018c1cd83bd092a00da031c0010339016600e800102d604d4a20813900b206d400081730202000c031802786d2009c042824a80c7000409c8c9d022d016600081350006062c84c830900990076000816b026a000c00e8093000204e408b915100b10076000815307b6000c005810f0f1606d4007816b020203ac3398063073601341f8801d01ce03a41e38932803b000409a816b07b6003c09c8003001606d4087810100c601341f882e1107e03ac0a9878b022e07cc05c8d7d0ad2159c16f801d003318341dd830d0326073c319909d003100761cd8f990002054c001800b021e089c2b480b9009a0fc4170867306ce085c2c5816109ae1d6c00e8747117a20640e79489062a121c2be83af0326218c06d83cd01fa0b540c8845b1176275c1e384af02f65542031c00119ce054a000c06300060004047831b07ce36ac446809f083e01740b190910692114c0478003000222346d5831b013e107c0b383e716fe001c17484bd01561fbc13e809c81571fac358957c813b000c000888d000e023c18d809f0fde041c255848506f61524205409b8006223420e829f11061134b7b408f8002110c0078063032a16ac0018001111a001c2218063032a003c03d805080c7000402ac0031bbe223420e88830a9e010c02a96f70f62489411282d324b20cd45d34055800622341b3841d1bbe220c2a7862d1fc237a449d844503020c641a08ca708be245c3a1851d1741010e00183671bbe008410583ec800f3edc6d08c750b1100060008ac9001e51e4003853f143100be1af82eb01360272003c0011592000c552800701c22aec6c58a74800f000455284c5159100060018007005e000419482f7232e09642de81e50eea030c24b86bd07061bd428a4001805e001c00d80030002015454f8043157a) (q (ReplayFast.packedGroup 6 0x9400c80e1009e009403480d700321c3c03b802b0dce0bcc72b8908809f05740b94025800e054c09a80ad004a027c039869b012606240274093800e01ec0b58025013e17fc00680730692046c066818c80e7001c0b5807b004a047404f403188b20402008c41d23c10036034809f000e01ec056816b0022003400c868700d21e7c03b81330e1e1ee483884450ca2061c1c3400d800e01a404f807b015a05ac006801181163aca006c019000e05ac0348011083a062403d80ad0c5a1a240188139012a04f41d780b905e63a94039927926ae08549b9800c8063027c003807b02d617fc20e80ad01264e947f881bd028e01fa008c0190d36001c034809f02a604d403d80ad02d617fc0188011009f028c10f813b0272159403d816b0bfe058489780bb1b921d7c3b0804f11da15b4248403180f602b404d401180d2027c003813902d60d3c003807b027201dc034809f02d6006405680310992004204dc08b007501de034809f000e01ec098816a8017002c3bd4069800e04d403d816b00d21f5c0c7807707e24264249811680ef05ac0a8807a80d3009400c8085000e05ac1ed807b015a04e403b818b00d204ec08f8e3f08220bcc003807b0c161a1c09a87831cb20aa405482f306d24c6c72b81590eda0d5a034c0ad000e01dc03440958c1601ba03bc00702d6009400c83db012a01dc09d4095804a141c00c407780f6444c7544025800e05ac1ed815300f6043c3c58057015a001c0da802500d3062c09a813902d601ec305808502460ebc0744025800e0f6c0a9810f0f1605ac03d802500af38fc09d4025800e00640b5813500f604e43058093022e32dc1f891510139004e4718034800f004c02b8077024a004c03b800700d20094651819480d3001c00c83b901c2114a033ceb300761814533401380261074221800700ce15ec0ca4067825e004c06b800680a31c3c03487b90966172c63487a918ea3d72009c067145a01441a4801315ae001c0568b410dea0b3c384846480cf0144012800680a304bc009c01b012a2d5402881952c5a004a028c0ad00a2001c00c801b012a02b440b94390512019c07d839a812b142c003400b813603dc00586ec800f02b400380ab00b2044c04a40cd8d4a00aa05cc367186600ac20e812118ea4d5a055c007015a02ac51482a322b902ae00380ab06aa27dc4f981f3248d02ae0558007067a02b457a40ab800e2a7c48789f6813b1044090839b2d160fcc345814880231a24160841708a231d444482431bd1001e00380110886065405685ab003210741b4811b1fde0ed40664011800e006c0568b55002206545148a2d143642642984011802202b40b14011852e001c0568cc115ea036a003c37f015a001c04f8443083a32ac049801100560bcc619931b1cae55bc6f4800d0d2a13fc39e8747003239fc001839880232b5c056801100b20256588805a80232b5c05689150bfe13cc1398cb70665001e0568007145228b40498530800f0254056816721322b5c48a809502ce42640af829715ae0e2400d84331cfe182c00884f3000e2ad4a1180b901560272003cad7015a2c445408e3f0d92001a04ac0ad01262b5c04a416781262b5c0b382c309e5059e56b84f304e63ed41994163a13216aa0afc0ad012616aa0aed23304d204d20acc411052105467da8138829f080c0ef414d8bfe299a096c12d00ad052e1c98034800b001440b414989563bc20a3c7471b9105163438c3119f60db47348f22827f3d441ed4009884a002209ec13507e204e40e0807a826f4fc47b04055936e0152098c5ff0319007600e8138825f02b42d5412da6fa018a07dd4790f721e0c14c409d81f6103404e8668825702b4094c0a5102d049e51a8a4107262802092c90f00d503d67db842921d2086c07a411d8202054c3ac80c50bfe0472091c41105e642649c183a51d220aa4230412185e644ac17a8c388007000c47d40018002072208ec001047d025600080948233000c62a411380020be2015c0010055025e00080968223000c728410d8002367a083c003172104160018404820700046b840ff80023bca07ec00103e903ee00182a681f3000446540f780060ce207ac00103c503ce001838081d3000c6d740e5800656a2071c00105650376000860e81b700041b940d98002115206ac0011e99034e0008cc4819700046a640c980020cba062c00127e503060008196817f0004b0f40b98006540a05bc001294102b600095088157000c5fa409d800605c204dc003179d0266001863c811f000c58e40858002053203dc001029101e60008a5e80ef0004518406d8002038a035c00113f5018e0008a7280b70004563405980022ae202bc001154501560008a8480a70004310404d80020fda021c001155d00fe00087788077000c42440358002285a017c5ab102e00cc818402d8002365a00cc00100060064080814902a61d6409c93f31a2205aa00cc0010032287c5348a6f171e29346398a05060202640f94019803203ac01694f5153100b600c80eb005a00bc01a8249032a53d4279809901b900de00080eb021900660008019143e0b6c01b803f032a00cc02b4037803229a45778a6e803300040018037155e50045138db114aa00640ca802906de05ba01bc02d006e09240ca820b004a051c6e04037805e00d657782a5153d00be00082b3065d) (ReplayFast.packedGroup 6 0x4d4492590091a4e082c1a481fb265608b2044c07301fe0d6c081407d808a011c003826d006f00dc06c4075a9ea0352028c6fd26c90116003800500ea01440228091069202140f9802b0f7a01f4343808902ae032c37a849920f9022600386871d1600bc89f870f090501f602881f3000a01d404a800f01962c449b2405180ea014402d80350e120322028c00705d600141a48051016601f472b807500360a5c044809d0a2a1bd417882890e12080431790a0813b2a7c0ba8a8080a3001c048832900ea00141a4829700a22b5c04cc09909e6026e029936481332ad45378a9f00a653d2028c00705d63fbc073894307fa01440d3409593ee0d74509409180ea088404881f315a5024603a82210122001c14b800506920bac7f780e712860ff40d380938c460462048cad715a501d60498297000e4d441fe807504161c5c25880910de1024e00382eb00720a5c00283490036024ca05871d03d60c1c1f191f71e423bec1fe80e4812700e407580d50206171c56940918f06023a044c00705d63fbc72b8dbb01ce0ff41088119227e188c60b4083806a0d7403540518c460142040d2c50b6e0ad41ac8a0480ef27c41ad8a5480e702d4530406f93e60d6c52b406980f20d6401a40619406282c21a8a04804f001c0028285056e193472e80ed00c2009c90b80b0804f009c030c0330fe20abc5ed8da8801b00341ad84dd13e50156506835d13e1014600d920a807300e400340278fe24ae45a0402194160d744f74013800e30e418e4005800e0014013800f0042016c0eb8012804f008401340338c0a0532010c055000a00cc010805101e10176003809f0e1e1a1c3cf82c91dda4944375894f096212b41fd402180aa0014019802100361ee43c18bfd052e36a489682ae80ab114c003803304da03c201fc0070e1e1a1c01f8231042207949288ef7038900ce0028db50442015401980f080ab1fc45fe943904ee0b6c57785b714f500fe1568006804301540028021000e00fc0cf870f0d0e037414e87bd1926114c259846b236d0086003805500421dbc3b682eb278a03c2010c0050d1e1fc40bb802080ab03c4003800505d6022402a80070e1e2c9459186be80ab001c01c82211b69013e0418e46807b001c1af8241010d0016002803d00b2016c0898b4a807b03c4002c00500b2016c37e80c8800b00f40028019088d00f660c80070fe209b4225401d88de001a00cc1ab000d00160078019000a01e402c81290295006602780050032292c53083b71b9a29d200cc0050032013c3f88005003a017401e8817072602946698a04807b001c00e804f0fe228dc02a86050079017600387f10122260c380803d140501563f88005024d014e00386f50e021bf41838a12809f20bc223800500321fc400e839b005a260c37a8701009e014c5028a032216282a029c00703d6502c705826d01a61b1405b81652e16014c1c8404f800e1fc405f8a01007b00f403740198fe2290400c8a56800b001402c825b00b500b61cd8689004900163f8800509a62aea002c447003a00b43f88004809716ec5094005800e0e6c1758004805b021401683fd005f001c175835f00561ef403084e11fe22f0407791f7210a07ac843402d9dfe383c80b402b800e0d7c175805d07ca53f4a059090804b3794003401d81d600b200cc3b71536156c5ed400d94ae29545298ccf13cd002e17e8007800e0034363801d00f604d40ad81530016060c1a68173022e00cc00c808107b600940274019803a001c09a800b030605cc006815b069a045c0a9807b07e20064796804e8033007409a80070016060c0b9800d02b60d3408b803308f20f6a005c01d02d6007400583db013e001c0ad81351e0a01ea005c007003a056c03d801910ce063c09c8153026a04ec0b08107013204140054025801a1a1c00e813b10ce063c3888c310f0600941f8814502724fc42b1802a804b001c00e8234803300740a9807b000e056c09a8019005e05cc166804b07e245941fe8024809700740a980070986056a017c00d000e00740ad807b0066216c017811707fa0fc4710816a804b001c00682f302fd00760038249003a23a450f401d800e092400e8063004a0152015c2f31d52082c67d8e69093a165a012c01d00b6001c006824900321a1c05694390e124e2c01a401d803a001c124800d09aa04da00ec00704920064006801d00560094384804b005e150c50c404b803a001c12480250e1200640068543012900ae00e800704920064006886700561c2404a802f140a0ee45b189e0805f3aa467d8e6910b50076017801d00e500be003824900d2114c01782f300561bd4034809f001a01cc00c86871d52082c67d8e69068e012c1c783ad0bf63c6c0d791cf0e72093a017c02b00d2027c00382490036003409f802f0e12024c0238007049204da034c09f00e6006401580770e1202540348a19140a46541444095803602540498a18812b00340a08018812702b410e4077813e01cc5648a6f232a2a7a017c00704920034056802f198101ce0038249149a5c3c003800d14b600ac5268709140600cc5df89e680d30e6c04f800d071a0aea027c3950201007685b8a6e801b003403d8007037e02b400e400d800e09240958007049204b400685e10057001c1248025815a50e2006ca0f1426282c50286fd0b8250da003c00d000e)))) (q (q (ReplayFast.packedGroup 5 0x400c1fe8427227e16c404981088037004c00580468027004c56b800b00da001400e801b0136025404c401d884e0e8470680732449006e00581090026036406a80f9086a02f2009c0370026002c00280390036008400e8fef02120ff46c88c111df900de04a8013801601b40028075006e03d4009407581d6027c03a80d8800f028400340a983ae001a052d1b5000d028ea05800680cb0194003409d84be001a04dc329000d0256136800681230a54003408f9f56001a046c7bd000d022615f8006810f021c00340839eea001a040cc2f000d01f6705800680e7375c00340718cb6001a034ce8b000d019e6dd800680c3470c003405fa3ee001a02acbdf000d014e7448006809f3114003404d86be001a024c2eb000d0116193800680730bb4003403387a2001a013c1eb000d00861b1800680330de400340139eb60314033401180c2281a005c007000a0bb41e88375002208a44528245064e017c061800b013e2f1c20b8143068a06842b74011800a00e4005800706ea0f4404f8bc7082e0d142c682a9065a116c06381a108e9002e01c8005010a001c1ba83d10822117415494aa800b001c00283490022002c14282eb0032004c3f881eb1c16502c0698165075e0134146814f01422e6413f8ed900e100660058011000a01e41ad806a8027001c0138011001607cc0028077050a0c8c676806e8017002c0038011004e027c0028013003201a419487f10112008404d8049009d008600c80050692004c0088027011e007612380068033001c1368013800e009c00e8ad70229004600380050692009c00c80870482001c0028011002600840138c4501a2027c23181b906ba281a00cc0050022004c02a8083012a07cc10c4013800e004c194802705d6395c62280050692006499f933b25b1006600380130652004400c805301362ad200cc0270026006428a4013800e009c0088c4501ce084a008c007004e00141a482eb188a00e40ec80070072004c9f8802705d6004406f4013800e009c175801101d6021c0fc841d040e006c63a801326ae00cc0218059021a48d2019c007004e0bac103841d002631d49ab809f006603ca013c091004e00140228073050a01f4044835300360ee404092c509e61c245018403011a270c01f409180e601140028a3506b22802013c007000a0114039828500fa0ca4044809b004e023e04084f2804f00140228073004e01a203ec007000a01140398353050a01f420a8005008a01cc110808115a5022652d8359142501f603480ff06b21b52039c007000a011403e8089069207ac17591f700e6042c3448efb117e0ff40474089800e0014022807d0112) (q (ReplayFast.packedGroup 4 0x1400480210dea002c006805b01c61c240f98687006a014c048859e801b004400481f3001a1fc400e801e8023003400481f300220a145fe4011801a001400580210dea002401c804d17d610c4040400d801602a400481f3001a2ff4010800900ee1c0c0118a5a801b0014014800b8042002c02c86fd00b5002e0108011001a027c005802104e6004c00c400d801600840048005001a01ac02c8701006a014c03c8d6d00c500664dd80af00f9004e44e8020801b002c004829703e600645fe400b805a004c0068bfd0042002c37c930a805b008402186f900b1003601080090019001e04f80cd081e033421386890072001c03f8097068e37a403280a68043002406740198012008414280050692009c041806f0d4a09fc00c817900470d6c4fb4021869200240348005007200cc029804500aa4724aa9809c803b00140198009009a015404480690c262faa00dc21100e1006652b8a5902f2296a00bc689005a32c489f84cd002e029401189a2802700140198009094e0222005cf550013001401c800900b6006407180130e12002c01a401980120322009c0eb012a0046028804a8017006404740098026002c03680050036002400e810900220084144870905e2296c21a8a6e8043004c28a80098042002c002803900ce3fbc07380090422) (ReplayFast.packedGroup 3 0x27c00781390c0a00ec00480050002004c0088747011600641f88017000d006600480050022056c000809f068604e2000c009000a0f6c007816b002204e40008cbb001a0014004810f02d61e2c00987470116005c02b4013801200140068019018100460068005021e00740268011009e007c0db808703f2004c01e81e6803f0124013809500bd004e008809f009a021c00e86890026009408d84c1081e085200ec00d000a00240088019813e00c40b54013800a002405184c9027100460068005010a030408783db0f1606d4008821f01f900460048f09005d00360028152801705ac0028009197604e2004c07b000b))) (q (ReplayFast.packedGroup 2 0x1c0208013081e00040088927000e1c3c59282010932125421280610029005e000803f000d004e00080110072001c00d91a280230004008805d000d004600283f1001200140008085000e00fc09c80110686056a008c001000e00ac04690e106c9001e002800d0012040409c811102d5000600480050002) (q (ReplayFast.packedGroup 1 0xc007935f0271000e04f8003000a002c1ed4001800200140aa400380020024002808a800300140048017001e04e400087470005000600080170022) (ReplayFast.packedGroup 0 0x4004800d000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h120 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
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
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2955 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1537,Z2333⟩,⟨⟨Z315,(R (R Z3258 u123 123) u125 125),Z315,Z315⟩,⟨(R Z1079 u150 150),(R Z4128 u120 120),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1684 65),(R u57 Z2505 57)⟩,⟨⟨(R Z551 u140 140),Z3773,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1274,Z1892,Z2656⟩,⟨⟨(R u71 Z721 71),(R Z3963 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R Z2138 u170 170),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z967,Z4053,Z967,Z967⟩,Z1570,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u65 Z403 65),Z3320,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1126 7),(R Z4144 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R Z2564 u178 178)⟩,⟨⟨Z579,Z3905,Z579,Z579⟩,Z1309,(R u70 Z1944 70),(R Z2695 u120 120)⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,Z1468,Z2203,Z2844⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3122 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z995,Z4084,Z995,Z995⟩,(R (R Z1613 u64 64) u160 160),Z2419⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,⟨Z1168,Z4160,Z1168,Z1168⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3925,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z835 65),(R Z3999 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,Z2235,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4101,Z1035,Z1035⟩,Z1637,Z2444⟩,⟨⟨Z504,Z3602,Z504,Z504⟩,(R u57 Z1223 57),(R u100 Z1849 100),Z2627⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1403 91),Z2064,Z2768⟩,⟨⟨Z876,Z4015,Z876,Z876⟩,Z1517,Z2306,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3002 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4039,Z931,Z931⟩,Z1549,Z2340⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4132 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,(R u121 Z2519 121)⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,Z1283,(R Z1902 u69 69),Z2665⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R Z2143 u170 170),Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u148 148),Z4057,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1575,Z2385⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4148,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1773 100),Z2568⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2727⟩,⟨⟨(R Z790 u112 112),Z3983,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3179 u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4088,Z1000,Z1000⟩,Z1617,Z2424⟩,⟨⟨(R Z469 u106 106),Z3390,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1176,(R Z4164 u120 120),Z1176,Z1176⟩,(R u100 Z1833 100),Z2595⟩,⟨⟨(R Z632 u69 69),Z3929,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1375,(R u71 Z2000 71),Z2754⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,Z1497,(R u100 Z2257 100),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3228,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,(R Z4116 u106 106),Z1043,Z1043⟩,(R u1 Z1644 1),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u91 Z512 91),Z3632,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1235 57),Z1860,Z2639⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1407 91),(R u57 Z2074 57),Z2779⟩,⟨⟨Z884,(R Z4021 u106 106),Z884,Z884⟩,Z1522,Z2313,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z939 91),Z4043,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1561 91),Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3303,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4136 u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1716 u36 36),(R u121 Z2528 121)⟩,⟨⟨Z563,Z3896,Z563,Z563⟩,(R Z1292 u154 154),(R u6 Z1921 6),Z2677⟩,⟨⟨Z739,(R Z3971 u120 120),Z739,Z739⟩,(R Z1454 u157 157),(R Z2191 u171 171),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z4061,Z980,Z980⟩,Z1584,Z2389⟩,⟨⟨Z425,Z3359,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4152,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1778 100),Z2574⟩,⟨⟨Z610,(R Z3917 u106 106),Z610,Z610⟩,(R u91 Z1353 91),(R u7 Z1965 7),Z2733⟩,⟨⟨(R Z814 u145 145),Z3989,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,(R Z2222 u123 123),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3183 u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4093,Z1004,Z1004⟩,Z1626,(R Z2430 u112 112)⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,Z1191,(R u100 Z1839 100),(R Z2617 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3933,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2005,Z2758⟩,⟨⟨Z856,(R Z4007 u120 120),Z856,Z856⟩,Z1508,(R (R Z2272 u106 106) u112 112),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3233 u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),(R Z4120 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1661 u161 161),Z2488⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,(R u121 Z1252 121),Z1879,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3953,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1411 91),(R u121 Z2102 121),Z2787⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,Z1528,(R Z2323 u125 125),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3076 u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4047,Z952,Z952⟩,(R u91 Z1565 91),Z2365⟩,⟨⟨(R u1 Z379 1),(R (R Z3316 u112 112) u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,(R Z4140 u112 112),Z1110,Z1110⟩,(R u100 Z1731 100),Z2537⟩,⟨⟨Z575,Z3901,Z575,Z575⟩,Z1297,(R u70 Z1935 70),(R u100 Z2687 100)⟩,⟨⟨Z755,Z3975,Z755,Z755⟩,Z1460,(R Z2195 u171 171),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4080,Z986,Z986⟩,(R Z1608 u160 160),Z2396⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4156,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2583⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R u91 Z1360 91),(R u7 Z1977 7),Z2742⟩,⟨⟨(R u65 Z828 65),Z3995,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,Z2227,Z2865⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3200,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4097,Z1022,Z1022⟩,Z1632,Z2436⟩,⟨⟨(R Z495 u27 27),Z3469,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1213 u120 120),(R u100 Z1843 100),Z2621⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R Z2033 u36 36),Z2764⟩,⟨⟨Z868,Z4011,Z868,Z868⟩,Z1512,(R Z2299 u173 173),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3245,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,(R Z4124 u112 112),Z1057,Z1057⟩,(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨Z532,Z3690,Z532,Z532⟩,(R u121 Z1260 121),Z1884,Z2649⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u121 Z2109 121),(R Z2800 u120 120)⟩,⟨⟨Z898,Z4029,Z898,Z898⟩,Z1532,(R Z2328 u125 125),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2956 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z926 91),Z4035,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1538,Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4129,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),(R u57 Z2506 57)⟩,⟨⟨(R Z552 u140 140),Z3799,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1275,Z1895,Z2658⟩,⟨⟨(R u71 Z723 71),(R Z3964 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R Z2139 u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u148 148),Z4054,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u91 Z1571 91),Z2382⟩,⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z4145 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R Z2565 u178 178)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,Z1312,(R u70 Z1946 70),Z2700⟩,⟨⟨Z777,Z3980,Z777,Z777⟩,Z1471,Z2209,Z2845⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z3123 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z996,Z4085,Z996,Z996⟩,Z1614,Z2420⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨Z1170,Z4161,Z1170,Z1170⟩,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3926,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z837 65),(R Z4000 u112 112),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1492,Z2236,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,(R Z4113 u106 106),Z1037,Z1037⟩,Z1638,Z2453⟩,⟨⟨(R u91 Z506 91),Z3610,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1225 57),(R u100 Z1850 100),Z2630⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1404 91),(R u57 Z2067 57),Z2770⟩,⟨⟨Z878,Z4016,Z878,Z878⟩,Z1518,Z2307,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3010 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z933 91),(R Z4040 u112 112),(R u91 Z933 91),(R u91 Z933 91)⟩,Z1550,Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3291,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,(R u121 Z2522 121)⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,Z1286,Z1905,(R Z2673 u36 36)⟩,⟨⟨(R u71 Z730 71),Z3968,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u157 157),Z2170,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u148 148),Z4058,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1576,Z2386⟩,⟨⟨(R u65 Z412 65),Z3351,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),(R Z4149 u120 120),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1774 100),Z2570⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u70 Z1951 70),Z2729⟩,⟨⟨(R Z791 u112 112),Z3984,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3180 u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,Z1620,Z2425⟩,⟨⟨(R Z471 u106 106),Z3412,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1178,Z4165,Z1178,Z1178⟩,(R u100 Z1834 100),Z2597⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1386,(R u71 Z2002 71),Z2755⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,Z1499,(R u100 Z2258 100),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3229,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,(R Z4117 u106 106),Z1045,Z1045⟩,(R u1 Z1650 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z513,Z3639,Z513,Z513⟩,(R u121 (R u91 Z1246 91) 121),Z1866,(R Z2641 u123 123)⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R u91 Z1408 91),(R u57 Z2076 57),Z2784⟩,⟨⟨Z886,Z4022,Z886,Z886⟩,Z1523,Z2315,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3073 u64 64) u188 188),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z942 91),(R Z4044 u120 120),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1562,Z2346⟩,⟨⟨Z368,(R (R Z3311 u112 112) u120 120),Z368,Z368⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1720 100),(R u121 Z2529 121)⟩,⟨⟨Z566,Z3897,Z566,Z566⟩,(R Z1293 u154 154),(R u6 Z1923 6),(R u100 Z2681 100)⟩,⟨⟨Z746,(R Z3972 u120 120),Z746,Z746⟩,Z1456,(R Z2192 u171 171),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4062,Z981,Z981⟩,Z1587,Z2390⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4153,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1780 100),Z2577⟩,⟨⟨Z612,(R Z3918 u106 106),Z612,Z612⟩,(R u91 Z1354 91),(R u7 Z1967 7),Z2736⟩,⟨⟨(R u65 Z821 65),Z3990,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2223,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3184 u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1008,(R Z4094 u112 112),Z1008,Z1008⟩,Z1627,(R Z2431 u112 112)⟩,⟨⟨Z478,Z3427,Z478,Z478⟩,Z1194,(R u100 Z1840 100),(R Z2618 u179 179)⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2011,Z2760⟩,⟨⟨Z858,(R Z4008 u120 120),Z858,Z858⟩,Z1509,Z2276,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3234 u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),(R Z4121 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2490 57)⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,(R u121 (R u91 Z1255 91) 121),Z1880,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3954,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u121 Z2104 121),Z2788⟩,⟨⟨Z895,Z4026,Z895,Z895⟩,Z1529,(R Z2325 u125 125),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3077 u64 64) u188 188),Z35,Z35⟩,⟨Z954,Z4049,Z954,Z954⟩,(R u91 Z1566 91),(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u65 Z396 65),Z3317,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),(R Z4141 u112 112),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1744 u106 106),Z2541⟩,⟨⟨Z576,Z3902,Z576,Z576⟩,Z1303,(R u70 Z1938 70),Z2688⟩,⟨⟨Z758,Z3976,Z758,Z758⟩,Z1462,(R Z2196 u171 171),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3116 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z4081,Z989,Z989⟩,(R (R Z1609 u64 64) u160 160),Z2398⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4157,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2586⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R u91 Z1362 91),(R u7 Z1978 7),Z2745⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,Z2229,Z2869⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3204,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),(R Z4098 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2437⟩,⟨⟨(R Z500 u27 27),Z3472,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1214 u120 120),(R u100 Z1846 100),Z2623⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R Z2034 u36 36),Z2765⟩,⟨⟨Z872,Z4012,Z872,Z872⟩,Z1513,(R Z2301 u173 173),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3246,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4125,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u57 Z2499 57)⟩,⟨⟨Z533,Z3691,Z533,Z533⟩,(R u121 Z1261 121),Z1886,Z2651⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R Z2112 u106 106),(R Z2801 u120 120)⟩,⟨⟨Z902,Z4030,Z902,Z902⟩,Z1533,Z2329,(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3000 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,(R Z4037 u106 106),Z928,Z928⟩,Z1543,Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4130,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,Z2511⟩,⟨⟨(R Z553 u140 140),Z3816,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1277,(R Z1900 u69 69),Z2660⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R Z2140 u170 170),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3098,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z974 u148 148),(R Z4055 u112 112),(R Z974 u148 148),(R Z974 u148 148)⟩,(R u91 Z1572 91),Z2383⟩,⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1129 7),(R Z4146 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1768 u36 36),(R Z2566 u178 178)⟩,⟨⟨Z590,Z3907,Z590,Z590⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2704⟩,⟨⟨(R Z787 u112 112),Z3981,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1476 u125 125),Z2211,Z2846⟩⟩,⟨⟨⟨Z188,(R u57 Z3124 57),Z188,Z188⟩,⟨Z998,(R Z4086 u120 120),Z998,Z998⟩,Z1615,Z2421⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨Z1172,(R Z4162 u120 120),Z1172,Z1172⟩,(R u100 Z1830 100),(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3927,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨Z840,Z4001,Z840,Z840⟩,Z1493,Z2239,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3210 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,(R Z4114 u106 106),Z1039,Z1039⟩,Z1639,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,(R u57 Z1226 57),(R u100 Z1851 100),Z2633⟩,⟨⟨(R u70 Z676 70),Z3945,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1405 91),(R u57 Z2070 57),Z2771⟩,⟨⟨Z880,Z4018,Z880,Z880⟩,Z1519,Z2309,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3011 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z935 91),Z4041,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1555 u27 27),Z2342⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3294,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,(R u121 Z2523 121)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,(R Z1290 u154 154),(R u6 Z1918 6),Z2675⟩,⟨⟨(R u71 Z732 71),Z3969,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u157 157),Z2181,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z4059 u120 120),Z978,Z978⟩,(R u91 Z1578 91),Z2387⟩,⟨⟨Z417,Z3352,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4150,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1775 100),Z2571⟩,⟨⟨(R Z602 u5 5),Z3913,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),Z1952,Z2730⟩,⟨⟨Z792,Z3987,Z792,Z792⟩,(R Z1480 u125 125),(R Z2220 u123 123),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3181 u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R Z4091 u106 106),Z1002,Z1002⟩,Z1622,Z2427⟩,⟨⟨(R Z472 u106 106),Z3417,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1181,Z4166,Z1181,Z1181⟩,(R u100 Z1835 100),(R Z2615 u179 179)⟩,⟨⟨(R u6 Z635 6),(R Z3931 u120 120),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1387,(R u71 Z2003 71),Z2756⟩,⟨⟨Z850,Z4005,Z850,Z850⟩,Z1500,Z2259,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,(R Z4118 u106 106),Z1048,Z1048⟩,(R u1 Z1655 1),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u91 Z516 91),Z3641,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 Z1249 121),Z1869,(R Z2642 u123 123)⟩,⟨⟨Z686,Z3951,Z686,Z686⟩,(R u91 Z1409 91),(R u57 Z2078 57),Z2785⟩,⟨⟨Z889,Z4023,Z889,Z889⟩,Z1525,Z2317,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3074 u64 64) u188 188),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z4045,Z947,Z947⟩,Z1563,Z2348⟩,⟨⟨(R u1 Z373 1),(R (R Z3314 u112 112) u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1722 100),(R u121 Z2531 121)⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,(R Z1294 u154 154),(R u6 Z1924 6),Z2682⟩,⟨⟨Z749,Z3973,Z749,Z749⟩,Z1457,(R Z2193 u171 171),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3110 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z4077,Z983,Z983⟩,Z1588,Z2392⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u71 Z1152 71),(R Z4154 u120 120),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2579⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R u91 Z1356 91),(R u7 Z1968 7),Z2738⟩,⟨⟨(R u65 Z824 65),(R Z3993 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,Z2224,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3198,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z4095,Z1013,Z1013⟩,Z1628,(R Z2432 u112 112)⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,Z1200,(R u100 Z1841 100),(R Z2619 u179 179)⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,Z2019,Z2761⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,Z1510,Z2280,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3235 u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),(R Z4122 u106 106),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,(R u121 (R u91 Z1257 91) 121),Z1881,Z2647⟩,⟨⟨(R u7 Z701 7),(R Z3957 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,(R u121 Z2106 121),Z2796⟩,⟨⟨Z896,Z4027,Z896,Z896⟩,Z1530,(R Z2326 u125 125),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3078 u64 64) u188 188),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,Z4050,Z956,Z956⟩,(R u91 Z1567 91),(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u65 Z399 65),Z3318,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),(R Z4142 u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2562 u178 178)⟩,⟨⟨Z577,Z3903,Z577,Z577⟩,Z1306,(R u70 Z1940 70),(R u100 Z2689 100)⟩,⟨⟨Z760,Z3977,Z760,Z760⟩,Z1465,Z2198,Z2824⟩⟩,⟨⟨⟨Z141,(R u57 Z3117 57),Z141,Z141⟩,⟨Z990,(R Z4082 u112 112),Z990,Z990⟩,(R (R Z1610 u64 64) u160 160),Z2399⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨Z1158,(R Z4158 u120 120),Z1158,Z1158⟩,Z1798,(R Z2588 u122 122)⟩,⟨⟨Z622,(R Z3923 u112 112),Z622,Z622⟩,(R u91 Z1365 91),(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,Z2230,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4099,Z1032,Z1032⟩,Z1635,Z2439⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,(R Z1215 u120 120),(R u100 Z1847 100),Z2624⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u100 Z2038 100),Z2766⟩,⟨⟨Z873,Z4013,Z873,Z873⟩,Z1514,Z2303,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3247,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4126,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),(R u57 Z2502 57)⟩,⟨⟨(R Z549 u140 140),Z3696,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1269,Z1889,Z2652⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,Z2122,(R Z2802 u120 120)⟩,⟨⟨Z905,Z4031,Z905,Z905⟩,Z1534,Z2330,(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3001 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z929 91),Z4038,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1544,Z2336⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3262 u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4131,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R u121 Z2516 121)⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,Z1281,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1427,(R Z2141 u170 170),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u148 148),Z4056,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u91 Z1573 91),Z2384⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1130 7),Z4147,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1769 u36 36),(R Z2567 u178 178)⟩,⟨⟨Z596,Z3908,Z596,Z596⟩,(R Z1318 u122 122),(R u70 Z1949 70),Z2707⟩,⟨⟨(R Z789 u112 112),Z3982,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1477 u125 125),Z2214,Z2847⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3158,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4087,Z999,Z999⟩,Z1616,Z2422⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨Z1174,(R Z4163 u120 120),Z1174,Z1174⟩,(R u100 Z1831 100),Z2594⟩,⟨⟨(R Z631 u69 69),Z3928,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1999 71),Z2753⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,Z1494,Z2242,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3211,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,(R (R Z4115 u106 106) u112 112),Z1041,Z1041⟩,Z1640,(R Z2457 u176 176)⟩,⟨⟨(R u91 Z510 91),Z3613,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1234 57),Z1852,Z2636⟩,⟨⟨(R u70 Z677 70),Z3946,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1406 91),(R u57 Z2072 57),Z2778⟩,⟨⟨Z882,Z4019,Z882,Z882⟩,Z1520,Z2311,(R (R u57 Z2929 57) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3013 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z4042,Z937,Z937⟩,(R Z1560 u27 27),Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3297,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1715 u36 36),(R u121 Z2525 121)⟩,⟨⟨Z561,Z3868,Z561,Z561⟩,(R Z1291 u154 154),(R u6 Z1920 6),(R u100 Z2676 100)⟩,⟨⟨Z735,Z3970,Z735,Z735⟩,(R Z1453 u157 157),Z2188,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z4060,Z979,Z979⟩,(R u91 Z1579 91),Z2388⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4151,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1777 100),Z2573⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,(R u91 Z1351 91),Z1958,Z2732⟩,⟨⟨(R u1 Z795 1),Z3988,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R Z2221 u123 123),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3182 u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4092,Z1003,Z1003⟩,Z1623,(R Z2429 u112 112)⟩,⟨⟨(R Z473 u106 106),Z3422,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,(R u100 Z1837 100),(R Z2616 u179 179)⟩,⟨⟨(R u6 Z638 6),(R Z3932 u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,(R u71 Z2004 71),Z2757⟩,⟨⟨Z854,Z4006,Z854,Z854⟩,Z1506,(R u100 Z2269 100),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3232 u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),(R (R Z4119 u106 106) u120 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u91 Z519 91),Z3642,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1251 121),(R Z1876 u5 5),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1410 91),(R u57 Z2080 57),Z2786⟩,⟨⟨Z892,(R Z4024 u112 112),Z892,Z892⟩,Z1526,Z2320,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3075 u64 64) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4046,Z951,Z951⟩,Z1564,Z2363⟩,⟨⟨(R u1 Z377 1),(R (R Z3315 u112 112) u120 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,Z1725,(R u121 Z2532 121)⟩,⟨⟨Z574,Z3900,Z574,Z574⟩,(R Z1295 u154 154),(R u6 Z1925 6),(R u100 Z2683 100)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1459,(R Z2194 u171 171),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,(R Z4079 u106 106),Z984,Z984⟩,Z1592,Z2394⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4155,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2580⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R u91 Z1359 91),(R u7 Z1976 7),Z2739⟩,⟨⟨(R u65 Z826 65),(R Z3994 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,Z2226,Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3199,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4096,Z1019,Z1019⟩,Z1629,(R Z2433 u112 112)⟩,⟨⟨Z487,Z3446,Z487,Z487⟩,(R Z1212 u120 120),(R u100 Z1842 100),(R Z2620 u179 179)⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,Z2025,Z2762⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,Z1511,(R Z2297 u173 173),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3236 u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1675 65),(R u57 Z2496 57)⟩,⟨⟨Z529,Z3689,Z529,Z529⟩,(R u121 (R u91 Z1258 91) 121),Z1883,Z2648⟩,⟨⟨(R u7 Z703 7),(R Z3958 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,(R u121 Z2107 121),Z2797⟩,⟨⟨Z897,(R Z4028 u120 120),Z897,Z897⟩,Z1531,(R Z2327 u125 125),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,(R Z4052 u106 106),Z963,Z963⟩,Z1569,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨(R u65 Z402 65),Z3319,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),(R (R Z4143 u112 112) u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,(R Z2563 u178 178)⟩,⟨⟨Z578,Z3904,Z578,Z578⟩,Z1307,(R u70 Z1941 70),(R u100 Z2693 100)⟩,⟨⟨Z768,Z3978,Z768,Z768⟩,Z1466,Z2200,Z2843⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3118 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z992,Z4083,Z992,Z992⟩,(R (R Z1612 u64 64) u160 160),Z2401⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,(R u100 Z1827 100),(R Z2589 u122 122)⟩,⟨⟨Z625,(R Z3924 u112 112),Z625,Z625⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,Z2233,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4100,Z1034,Z1034⟩,Z1636,Z2440⟩,⟨⟨(R u91 Z503 91),Z3517,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1216,(R u100 Z1848 100),Z2626⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1402 91),(R (R Z2061 u112 112) u120 120),Z2767⟩,⟨⟨Z875,Z4014,Z875,Z875⟩,Z1516,Z2304,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3257,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4127,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨(R Z550 u140 140),Z3756,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1272,Z1890,Z2654⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,Z2128,(R Z2803 u120 120)⟩,⟨⟨Z911,Z4032,Z911,Z911⟩,Z1536,Z2332,(R u57 Z2954 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
