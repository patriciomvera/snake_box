import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2453387 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101167217803412) (lf 68725987057741) (lf 3178785)) (node (lf 99516339658901) (lf 103916399583387) (lf 57731273269289) (lf 15704342535)) (node (lf 106113677910169) (lf 140200686117023) (lf 140203773485287) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 8389615707) (lf 16912449622))) (node (node (lf 1237127) (lf 1515577) (lf 69825364451415) (lf 1187973)) (node (lf 100066162565254) (lf 68723839311917) (lf 61030211084363) (lf 12885426193)) (node (lf 55528894308389) (lf 292768064666533920) (lf 1153052362330144944) (lf 102266795671606)) (node (lf 11879686309) (lf 13893198023) (lf 140754468831420) (lf 128658162139236))) (node (node (lf 1417373) (lf 66524279119897) (lf 1876069) (lf 15301640197)) (node (lf 50031738724379) (lf 139101174472861) (lf 15906726117) (lf 16643981329)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 8121131109) (lf 12483035194)) (node (lf 12819226795) (lf 1810581) (lf 140203706269886) (lf 12819226795))) (node (node (lf 1695919) (lf 106115288703129) (lf 4353927054535982596134) (lf 12214919222)) (node (lf 10805829787) (lf 69823350956087) (lf 69826438324327) (lf 126454038577176)) (node (lf 26940786647049) (lf 44535120453701) (lf 545000433883349080) (lf 139650862661696)) (node (lf 3557187619) (lf 66526426882121) (lf 3227907) (lf 3557187619)))) (node (node (node (lf 1089541) (lf 34638441930775) (lf 138553297830044) (lf 3309873)) (node (lf 810733705035423876) (lf 855787295844155546) (lf 66527500509225) (lf 17046683655)) (node (lf 2617548835) (lf 140200551866543) (lf 140203773485231) (lf 102266661453876)) (node (lf 129205167055019) (lf 15906513101) (lf 8523833403) (lf 15435874394))) (node (node (lf 684626317392527492) (lf 66524279136309) (lf 14966964382) (lf 12080021509)) (node (lf 3246879176145877778452) (lf 106115557187757) (lf 130857723322538) (lf 704529)) (node (lf 99517413499043) (lf 106115691421873) (lf 1153051262549885104) (lf 12214550582)) (node (lf 15906218149) (lf 16040714439) (lf 2089087) (lf 128658296356966))) (node (node (lf 253969) (lf 66524279021593) (lf 3984965149814424109092) (lf 15704342533)) (node (lf 6241394717) (lf 9298023808194401697964) (lf 139104127639781) (lf 17046683665)) (node (lf 127005338443943) (lf 55530236715075) (lf 7852564533) (lf 136351925076026)) (node (lf 16040583343) (lf 14832672917) (lf 17249067257) (lf 16040583343))) (node (node (lf 401425) (lf 136901614280857) (lf 131407277777095) (lf 589831)) (node (lf 10671579287) (lf 69823216705583) (lf 69826438291535) (lf 139648178307096)) (node (lf 3837174991453258285064) (lf 3246987285079943315464) (lf 545000433077911608) (lf 15301640264)) (node (lf 3959840787) (lf 53332287234073) (lf 3244301) (lf 3959840787)))) (node (node (node (lf 1122437) (lf 4353710855362368028694) (lf 69825498701915) (lf 3285391)) (node (lf 47830836387863) (lf 35738222026805) (lf 16712016103) (lf 11274616849)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 16040960233) (lf 12080332852)) (node (lf 1053944579064430763) (lf 8707854109071898132676) (lf 2072701) (lf 17046683738))) (node (node (lf 630801) (lf 31339772715033) (lf 436900846807679008) (lf 12483338298)) (node (lf 119309428007063) (lf 103916399665309) (lf 1941613) (lf 786449)) (node (lf 125906229469349) (lf 106115691389089) (lf 958515) (lf 128655075131446)) (node (lf 7449468971) (lf 53331750395977) (lf 572022031244836926) (lf 136355146301546))) (node (node (lf 1302673) (lf 136901614297269) (lf 130307497435301) (lf 16912523388)) (node (lf 14832345243) (lf 9298023808193998979228) (lf 15906676941) (lf 100065759117336)) (node (lf 127005875298467) (lf 1630279) (lf 8121147447) (lf 12885606464)) (node (lf 11215908654132681342992) (lf 423386749323493398) (lf 141304224751809) (lf 11215908654132681342992))) (node (node (lf 1450129) (lf 136901614182553) (lf 1071984270166769830) (lf 737287)) (node (lf 14966579351) (lf 106115691405495) (lf 17114718443) (lf 105564391079976)) (node (lf 101716705222823) (lf 58829979623499) (lf 136904835801273) (lf 16912449608)) (node (lf 4279914871868140961812) (lf 16644776088) (lf 3211535) (lf 4279914871868140961812)))) (node (node (node (lf 73735) (lf 104465954168982) (lf 53332690001951) (lf 3219847)) (node (lf 84023517546408279781031942) (lf 68723570860077) (lf 15638241449) (lf 12214255633)) (node (lf 29139809902627) (lf 1581121) (lf 16040927409) (lf 128654940913716)) (node (lf 11879686315) (lf 14027448523) (lf 4612235521360850026556) (lf 16643981408))) (node (node (lf 1679505) (lf 35737953542169) (lf 6778806339) (lf 1089622)) (node (lf 7969822186296669536392) (lf 106115557138605) (lf 68726792478797) (lf 15435874321)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 1007667) (lf 105565599039546)) (node (lf 11879702695) (lf 1810649) (lf 140754603065566) (lf 139654620758136))) (node (node (lf 1433735) (lf 101717107875993) (lf 129757741613220) (lf 10201653272)) (node (lf 12684861589) (lf 35738356244511) (lf 139104127590605) (lf 10201251864)) (node (lf 8486322024707295297670) (lf 56630151028807) (lf 7986798679) (lf 126456722931776)) (node (lf 12953460905) (lf 1777753) (lf 3162371) (lf 12953460905))) (node (node (lf 1220629) (lf 1531963) (lf 57731273498697) (lf 15301640199)) (node (lf 53330676293663) (lf 106115691372719) (lf 16040911055) (lf 11275075624)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 136904768684216) (lf 15301640278)) (node (lf 103916265447573) (lf 1810525) (lf 3326223) (lf 103916265447573))))) (node (node (node (node (lf 1335429) (lf 103366241058964) (lf 68725987057693) (lf 3277089)) (node (lf 10537345173) (lf 105015911211163) (lf 66527500738633) (lf 15704580202)) (node (lf 106113677893785) (lf 105015911309487) (lf 131407411994831) (lf 138549740404776)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 8389615675) (lf 17046683734))) (node (node (lf 1368199) (lf 35737953558581) (lf 69825364418639) (lf 10200743941)) (node (lf 1253401) (lf 68723570810925) (lf 131407546245323) (lf 12886089792)) (node (lf 55528894341157) (lf 292768064398032928) (lf 1071986469257216176) (lf 105565330604086)) (node (lf 12685025453) (lf 14966972619) (lf 140754468700348) (lf 136354743648356))) (node (node (lf 1679517) (lf 35737953443865) (lf 57731139264549) (lf 15301910628)) (node (lf 10404368998033204142098) (lf 139100905971885) (lf 16980484331) (lf 16644186232)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 8121131061) (lf 125356808634426)) (node (lf 16040452267) (lf 14832836805) (lf 141304359002361) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 136902151184565) (lf 4353900032388126785574) (lf 12483354682)) (node (lf 10805829783) (lf 69823350956079) (lf 61030076833839) (lf 128653061865496)) (node (lf 57727649128485) (lf 48933166964805) (lf 545000433883349048) (lf 704584)) (node (lf 3557187603) (lf 48934106505241) (lf 3350935) (lf 3557187603)))) (node (node (node (lf 73733) (lf 4353710855362368127014) (lf 1826911) (lf 3277119)) (node (lf 1237015) (lf 103366643761306) (lf 15638257893) (lf 17046757502)) (node (lf 6644080675) (lf 140200551866527) (lf 140203773452495) (lf 105565196386356)) (node (lf 129205167022243) (lf 14832738501) (lf 8255266907) (lf 15704342618))) (node (node (lf 756683911430455428) (lf 35737953558569) (lf 17047478430) (lf 12080685108)) (node (lf 3246879172297385738248) (lf 106115557187741) (lf 1071986469458493610) (lf 1187926)) (node (lf 125905692565667) (lf 106115691421857) (lf 974965) (lf 12214599734)) (node (lf 15906349229) (lf 16040845519) (lf 572024230805094494) (lf 136354877866086))) (node (node (lf 385041) (lf 106115288719541) (lf 4280113054993776934948) (lf 15704563818)) (node (lf 10805813403) (lf 9298023808194401697948) (lf 139104127639757) (lf 17046839422)) (node (lf 127005875314855) (lf 55530505183301) (lf 8523817079) (lf 138550948364346)) (node (lf 1450033) (lf 120960776175764) (lf 141304358969537) (lf 1450033))) (node (node (lf 663569) (lf 106115288604825) (lf 130857454854342) (lf 1105992)) (node (lf 12819095707) (lf 69823216705567) (lf 69826438291503) (lf 98967321215016)) (node (lf 3837174995301750325256) (lf 3837319124235667931144) (lf 544999333566283832) (lf 15435874376)) (node (lf 1482805) (lf 66526963769369) (lf 3260685) (lf 1482805)))) (node (node (node (lf 1220741) (lf 105015777091751) (lf 53332690034719) (lf 3309935)) (node (lf 47832447000599) (lf 68723839311931) (lf 15638257833) (lf 11275477032)) (node (lf 11476983971) (lf 9371810785588751548590) (lf 17248936173) (lf 12080382004)) (node (lf 3288703013) (lf 5436465223) (lf 563017031416119388) (lf 15301640288))) (node (node (lf 9887797121271134814212) (lf 66524279136297) (lf 436899747296051232) (lf 12885991488)) (node (lf 88520954912905) (lf 139100906021045) (lf 68726792478821) (lf 1187936)) (node (lf 125906229502117) (lf 141300197744825) (lf 1007735) (lf 136351656640566)) (node (lf 7449468967) (lf 12396644407632502292496) (lf 4686022498755334094910) (lf 138554169589866))) (node (node (lf 1433745) (lf 106115288719529) (lf 129757943210180) (lf 17046683653)) (node (lf 10805813397) (lf 1564735) (lf 15906676909) (lf 102264782405656)) (node (lf 127005875364007) (lf 47833655337027) (lf 8523800679) (lf 12885639232)) (node (lf 11879702697) (lf 531476438982516758) (lf 17249050817) (lf 11879702697))) (node (node (lf 1712273) (lf 7084382990303170461848) (lf 130857387475110) (lf 1106010)) (node (lf 14966841503) (lf 106115691405487) (lf 16040943823) (lf 11274879016)) (node (lf 128105521160359) (lf 13826097355) (lf 140754200363224) (lf 17046683720)) (node (lf 4279896855820162596884) (lf 549490837760467018) (lf 3244303) (lf 4279896855820162596884)))) (node (node (node (lf 188423) (lf 101167352037526) (lf 69825498701903) (lf 1089543)) (node (lf 100615985504407) (lf 68723570860061) (lf 136904835899561) (lf 12215001142)) (node (lf 55528088969251) (lf 35738356228129) (lf 17248919785) (lf 136351522422836)) (node (lf 11611234469) (lf 14027448519) (lf 563013732344234044) (lf 16912449632))) (node (node (lf 1286277) (lf 66524816023605) (lf 7181492323) (lf 737285)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 68726792478765) (lf 15436226662)) (node (lf 8412526040113757855876) (lf 7121298999747529801888) (lf 811059) (lf 12482838586)) (node (lf 12819243183) (lf 1777861) (lf 140754603065534) (lf 139654889193596))) (node (node (lf 1695879) (lf 136901614297257) (lf 1062977070777794724) (lf 11275395112)) (node (lf 14832607389) (lf 69823350956091) (lf 139104127590573) (lf 10201284632)) (node (lf 1384489) (lf 56630687899719) (lf 7986798647) (lf 128655746220096)) (node (lf 7084346957107568115856) (lf 53332287348809) (lf 3187075) (lf 7084346957107568115856))) (node (node (lf 29138736029715) (lf 4501284810151336230954) (lf 57731273498665) (lf 15301927012)) (node (lf 53328528777241) (lf 106115691372703) (lf 16040911023) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 3984911095072614334532) (lf 1153058409375531192) (lf 15435874390)) (node (lf 103915996881045) (lf 53332555817037) (lf 3227925) (lf 103915996881045))))) (node (node (node (node (lf 1335431) (lf 846777897163456660) (lf 16980353229) (lf 3162411)) (node (lf 12147957909) (lf 104466222637226) (lf 66527500738601) (lf 16644104312)) (node (lf 725166411895472272) (lf 105015911309471) (lf 131407411994799) (lf 139649252048936)) (node (lf 102815948431523) (lf 14027432133) (lf 8523833451) (lf 786522))) (node (node (lf 1630343) (lf 31339772813353) (lf 69825364418591) (lf 10201636888)) (node (lf 31338296188951) (lf 68723570810909) (lf 131407546245291) (lf 589841)) (node (lf 99517145063587) (lf 292766964886405152) (lf 1153052362329948336) (lf 12214403126)) (node (lf 15906250925) (lf 16040714443) (lf 139104060407996) (lf 138553766936676))) (node (node (lf 1679533) (lf 66524816023593) (lf 4280131071041755430980) (lf 15435874309)) (node (lf 10604478619) (lf 139100905971869) (lf 15906726093) (lf 16912449553)) (node (lf 100616656707747) (lf 9445602263833815416992) (lf 8389566565) (lf 126456320278586)) (node (lf 12819226791) (lf 14832836757) (lf 17249067261) (lf 12819226791))) (node (node (lf 139273) (lf 101716973658265) (lf 4353927054535982366758) (lf 12885426183)) (node (lf 12819112095) (lf 69823350956063) (lf 69826438324303) (lf 136349643374616)) (node (lf 3837174995301750325284) (lf 57729796874311) (lf 545000433883217976) (lf 737352)) (node (lf 3959873587) (lf 66526426882073) (lf 3178765) (lf 3959873587)))) (node (node (node (lf 172037) (lf 4353710855362368126998) (lf 53332690034775) (lf 3342673)) (node (lf 47830433718291) (lf 104466155389082) (lf 136904835916005) (lf 10200743953)) (node (lf 3422871587) (lf 140200551833775) (lf 140203773452463) (lf 12080185396)) (node (lf 837765199746654370) (lf 15906480325) (lf 8255266875) (lf 16643981402))) (node (node (lf 237585) (lf 35737953558553) (lf 436900847076180048) (lf 12214255621)) (node (lf 3246879176145877778440) (lf 139101174472891) (lf 129758144315562) (lf 737297)) (node (lf 125906229436579) (lf 141300197744829) (lf 1007733) (lf 125356540198966)) (node (lf 3288719399) (lf 1712209) (lf 572024230805094462) (lf 138553901154406))) (node (node (lf 647185) (lf 101717107974313) (lf 4280131071041755185188) (lf 16643981317)) (node (lf 10537361557) (lf 9298023808194401632412) (lf 139104127639725) (lf 92369177608216)) (node (lf 100617059360931) (lf 15369609413) (lf 8121147495) (lf 139650460008506)) (node (lf 35737416622121) (lf 52232641372183) (lf 17249067201) (lf 35737416622121))) (node (node (lf 1187977) (lf 136902151184553) (lf 130857454854310) (lf 704519)) (node (lf 14966579355) (lf 69823216672799) (lf 13503516619794991923246) (lf 100066832859176)) (node (lf 3837174995301750308872) (lf 3837319128084159971336) (lf 141303956185305) (lf 15704342600)) (node (lf 2213861519564692815892) (lf 66526426767385) (lf 3293453) (lf 2213861519564692815892)))) (node (node (node (lf 1351813) (lf 101717107859607) (lf 53332690001999) (lf 3252619)) (node (lf 47832446984211) (lf 33539064504365) (lf 136904835915945) (lf 12080021521)) (node (lf 93469629776035) (lf 9371810785588751548574) (lf 16040960177) (lf 125356405981236)) (node (lf 4094009381) (lf 6376005711) (lf 563017031416119356) (lf 15435874400))) (node (node (lf 1286289) (lf 66524279136281) (lf 6913040483) (lf 1089608)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 59930565189709) (lf 15301640209)) (node (lf 6641602578041397330052) (lf 106115691323553) (lf 974899) (lf 138550679928886)) (node (lf 7449600047) (lf 14027448525) (lf 141304358887615) (lf 139653681234026))) (node (node (lf 1695889) (lf 106115288719513) (lf 129757943210148) (lf 17046741118)) (node (lf 12684894365) (lf 35738356244535) (lf 16980484301) (lf 105563317338136)) (node (lf 6715398561535624495238) (lf 56629748359235) (lf 8523800663) (lf 12885688384)) (node (lf 12953460911) (lf 531473140380385302) (lf 17249018049) (lf 12953460911))) (node (node (lf 1543675923) (lf 9150449853405433594024) (lf 1908841) (lf 786439)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 16040943791) (lf 11274993704)) (node (lf 101716705222821) (lf 5436448837) (lf 140754200363192) (lf 737366)) (node (lf 4279914871868140847124) (lf 549490837760466970) (lf 3260687) (lf 4279914871868140847124)))) (node (node (node (lf 581639) (lf 855785096552431766) (lf 69825498701855) (lf 1106053)) (node (lf 86871620378758) (lf 35738221977645) (lf 16712016041) (lf 12482723857)) (node (lf 29140078370853) (lf 2398355985748246003744) (lf 17248919729) (lf 138550545711156)) (node (lf 12684992683) (lf 14966989007) (lf 141304224653533) (lf 17046683744))) (node (node (lf 1417349) (lf 31339638497305) (lf 7181459523) (lf 1089626)) (node (lf 7969822190145161560200) (lf 139101174472885) (lf 68726792429645) (lf 15704342545)) (node (lf 1368103) (lf 9445602264933595545776) (lf 549504033510670386) (lf 12482953274)) (node (lf 16040468655) (lf 1777813) (lf 140754602934462) (lf 16040468655))) (node (node (lf 1433759) (lf 136901614297241) (lf 1892455) (lf 12080021511)) (node (lf 1302559) (lf 35738356211759) (lf 9298226494919463764140) (lf 10201333784)) (node (lf 57727649128487) (lf 56630687948871) (lf 7986667575) (lf 136352327729216)) (node (lf 3691421747) (lf 66526963769431) (lf 3195139) (lf 3691421747))) (node (node (lf 29139004497941) (lf 4501275802401721630746) (lf 66527500755017) (lf 15435874311)) (node (lf 53330676293657) (lf 140200686117047) (lf 17114718415) (lf 126455112319016)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 8523849851) (lf 15704342614)) (node (lf 103366442524836) (lf 68725987057755) (lf 3227927) (lf 103366442524836))))) (node (node (node (node (lf 10872733828) (lf 1499191) (lf 16980353181) (lf 3178801)) (node (lf 12147990677) (lf 104466222637210) (lf 57731139051561) (lf 16912539772)) (node (lf 864779649745649808) (lf 140200551866551) (lf 140203773485263) (lf 100067638165556)) (node (lf 102816082649251) (lf 14832771277) (lf 8523833435) (lf 15301640282))) (node (node (lf 40134926082057) (lf 31339772813337) (lf 17047478478) (lf 11275378728)) (node (lf 48930482233367) (lf 106115557187765) (lf 130857723322570) (lf 1187912)) (node (lf 125905424130211) (lf 106115691421881) (lf 1153052362061512880) (lf 12214517814)) (node (lf 12684992677) (lf 14966972615) (lf 1153060608667254972) (lf 139653278580836))) (node (node (lf 918828892453732484) (lf 66524816023577) (lf 4280131071041755430948) (lf 15436128358)) (node (lf 12483526811) (lf 7084401006900703232156) (lf 15906726061) (lf 16912621692)) (node (lf 127004935774371) (lf 1613893) (lf 8389566517) (lf 128655343566906)) (node (lf 16040452263) (lf 14564237461) (lf 141304359002305) (lf 16040452263))) (node (node (lf 270353) (lf 136901614280873) (lf 4353927053985891008550) (lf 12886007872)) (node (lf 14966595743) (lf 69823216705591) (lf 69826438324271) (lf 138548666662936)) (node (lf 3837138962656239321096) (lf 3837319128084159971396) (lf 4464643554372395663416) (lf 786504)) (node (lf 3959840803) (lf 66526963769417) (lf 3195149) (lf 3959840803)))) (node (node (node (lf 303109) (lf 4353683833214512447510) (lf 53332690034767) (lf 3318163)) (node (lf 30238650343447) (lf 1548349) (lf 128108608659625) (lf 10201735192)) (node (lf 11208532131) (lf 140200551833759) (lf 9372022478413690945710) (lf 12080300084)) (node (lf 1053937981860438178) (lf 15906611405) (lf 8255135803) (lf 16912449626))) (node (node (lf 368657) (lf 66524816023607) (lf 436900847076180000) (lf 12214902838)) (node (lf 3246879176145877762056) (lf 103916399665325) (lf 130857655943338) (lf 1187930)) (node (lf 125905692598437) (lf 106115691389105) (lf 958563) (lf 126456051843126)) (node (lf 4228259887) (lf 53331750412361) (lf 572024230804963390) (lf 139653412798566))) (node (node (lf 9961593105864873607174) (lf 101717107974297) (lf 128108474179749) (lf 16644087928)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 16980484325) (lf 98966247473176)) (node (lf 127005338427555) (lf 125358017388676) (lf 8121147479) (lf 12885491776)) (node (lf 35737416605737) (lf 531476438982516806) (lf 17249050873) (lf 35737416605737))) (node (node (lf 1319057) (lf 136902151184537) (lf 127558852591782) (lf 1106006)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 16040943847) (lf 102265856147496)) (node (lf 97318121824421) (lf 1663051) (lf 141303956054201) (lf 16643981384)) (node (lf 4279914871868140961828) (lf 16711884953) (lf 3162383) (lf 4279914871868140961828)))) (node (node (node (lf 1613957) (lf 104465954168998) (lf 69825498701911) (lf 3187075)) (node (lf 47832447049751) (lf 68723570860085) (lf 16712016101) (lf 12080783412)) (node (lf 1351717) (lf 9371810785588483047582) (lf 17248936169) (lf 126455917625396)) (node (lf 7315365933) (lf 7449747535) (lf 563017031415988284) (lf 15704342624))) (node (node (lf 1417361) (lf 35737953542185) (lf 7181475939) (lf 704517)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 59930565189677) (lf 15302008932)) (node (lf 8412490009117514285188) (lf 106115557171377) (lf 1007715) (lf 139650191573046)) (node (lf 11879702699) (lf 114912791199888) (lf 141304358756543) (lf 138555109113976))) (node (node (lf 1302663) (lf 136902151184567) (lf 127558718357668) (lf 1187975)) (node (lf 14832378013) (lf 35738356244527) (lf 16980484269) (lf 10201137176)) (node (lf 8486285992611741450374) (lf 47834058006599) (lf 8523800631) (lf 125357211287616)) (node (lf 12953460909) (lf 4353854988144777674774) (lf 1157564759124410560) (lf 12953460909))) (node (node (lf 1812111379) (lf 9150449853405299277976) (lf 66527500755045) (lf 1106016)) (node (lf 1318945) (lf 140200686117051) (lf 17114718439) (lf 11275026472)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 140754200232120) (lf 786518)) (node (lf 103916265447589) (lf 549490837693218842) (lf 3293455) (lf 103916265447589)))) (node (node (node (lf 1122439) (lf 104465886920854) (lf 52232909938767) (lf 1089553)) (node (lf 100065759912070) (lf 68723839311925) (lf 1925227) (lf 12483436602)) (node (lf 55528357437477) (lf 292768064666533936) (lf 1153052362330144976) (lf 139650057355316)) (node (lf 15906218155) (lf 16040730831) (lf 140754468831452) (lf 126459138850916))) (node (node (lf 1679493) (lf 66524279119913) (lf 7181459491) (lf 1089632)) (node (lf 1269787) (lf 139101174472877) (lf 68726792429613) (lf 15704662122)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 8389599349) (lf 12482986042)) (node (lf 11745452199) (lf 1810629) (lf 1153061708313116862) (lf 11745452199))) (node (node (lf 1695903) (lf 106115288703145) (lf 4353927054535982596166) (lf 12080701492)) (node (lf 4228112407) (lf 35738356211743) (lf 1957999) (lf 125354526933016)) (node (lf 57728185999399) (lf 13826056326) (lf 2039929) (lf 138551351017536)) (node (lf 3959857203) (lf 53332287348761) (lf 3219847) (lf 3959857203))) (node (node (lf 10182728842672787832836) (lf 105016045559979) (lf 66527500754985) (lf 15436144742)) (node (lf 87045020344130017658339344) (lf 140200686117039) (lf 17114718383) (lf 128654135607336)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 8389615723) (lf 16643981398)) (node (lf 103366442524820) (lf 53332555816989) (lf 3277083) (lf 103366442524820))))))
set_option maxRecDepth 524288 in
private def p2453387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c48585cf02c21afc21b88e708ea111a473c6a702c21afc21b88e7088d2446270845e91cf1104039807108f21aec476852711ce137c47b86ca92171afc46c86c691ef105c2d548d98a8a23da0b0c8d90d86244c485811712221a4c090869702c20c761f7868e82c31a8c349891500f21aac08b83d904862474045809303fa1a6c147821905a6246c12180af02c20c7248bc027048602ba48ac1170401242e48986a3121623643618221122e1a5c12882690d361a3c48c869f05aa079448a820c923b0f64054891b81fa1aca48cc8d90d86242c48986a3122e1a5c134868f04ce1a4c2b8856f0442045c22083d900e21acc35380fd004e02bc03c82030566230a48bc5710442045c038806d02421a4c12d827102f61a6c347813d03ba083c48ac0930d55244e46c86c3122609b4131869302421a5a489c8d90d86244c23a841e92272364361841f022e236436189110d26048434b844100e201bc01c80370ada0d141a182bd09ba124446c86c30ada1a4c48586bf086e01cc038805500a61aec29284df0a1e118417e81410d352446038806d093a0602487c28f121b09440fe490b91b21b0c22088ed0d552426038806d04b60602483c541120b153448248d987b22362482c4770ac1240e220854b0a9a1b2c35d89030ad211d447349038aa21a6c2a686bb04420914349807100da052c0bb490189c2118247fc24b0689236608b88d90d5523f6124856891b31504038806d0a9e23f4349856108ea23640c048fd8a8223ee242856091ef15fc47b44458696111247cc34906a60daa47bc4b30b2923d60a0846291e712442e7857491e301cc03884b10a5123be47386ba91db15542ac86cb0d76124447348eb8b9e167a3eec7dd009d23a6205842e91cf01cc0388039006e13dc40a84dd0a4506560ca8193064923960ee820c91c701c403685410a921b0c34b849d04ce0602469c07100de08ec11488d30d45238614883208faf08ec0ef82910fad205603980710b8a20522f2c5e50065237e21b807300e212c429484f708ea117c35d48dd851e165a46dc2970b2d2366110884891af05fc0a5869a8bb7091c2b245d98bb6176246ac35b079d234e34d880f85fa0d0a309c29f0b2d17de11f880e89db013c27685f70c1e184a468c437059712cc22242c9859601041644215821e0854100483b8ba6233c41684d51075233e2d185a1080e21aa466c2531197052c0bf482d858220b21c2c389070a114a0a7c4fb029e11b2464c253042d231e27d8526918b13dc35d48c3806e00e403984dd0a5123063b984870f4d22fe23a8015002e18d424384570c8522f616085a2917708f401380ae917322e43b584870df922e623c847b0de522de17e85bc916b09142b448b3827a05a2436c3e110d913362c385ae81af035c1c784cc9163076419e48af8a8608ec42448ad87ba1592455c587111122a62a688a788fa1582452c5890b5d228e26f85aa914312242b4489f89ee11b244ec2e7109d226e1ec8564913312142b1489784d215d244ac13d0435224e170820a912313c43fe48898aae2222447c4970ae92236170884e911709a42bb488985c216ba305c5f50c22182a443c13109321152442c2db0b5d220e16185a09103090442843978a9615921cac395072d20ce12f883290ff0a9c0fe45f984be076419d45e3809e178c2fc480d8a8e203243ec2d30b5d13a62a984e890f709442bc48798566169243bc4d1008d21d615e85a290e7152c2d744e989d216aa438c4c10a4521be14f832090db153c2b0486b89aa1332434c2fd1069219e1ad844d886a118a224c4490a5e1132432c2f10431218e0a5846c90c30c1c143485f8a1616e242ec1c500c5216e1fe842e90b312442b9485784a215da1cbc3970b552156131857690a7154442548518a861592427c417109b15542d7484b8a7e1592424c54f0ac9211e21085ae908b094410c48438526165a420c4db008d20fe24a826d0ae920f627b85ba907710142cf483984c615d23ecc2f70fb120de20885ae906b092c10c483383b20d12418c26d105f07640bf482d857e011a415c24d043520a6007800d03e5209e1338578904b15042b3482387fa165a0fac2570ae907b60f6853103e920862e3859e903f095c2bb481d84c60d1240dc48d0ae5206626485a0902f098c20fc5d50ae90d762ac841f06ba0f3a40ac4f70a4d204e15e83449023094410d480f8a86159a406c1df052e07ba405c435088d202622b8455071a134c02347ff87521ffa403c50d0752018a402c18b095d200e0a3849508dd200627784ae8fff072403147fd8b9216e23e9c5470fa51fee0a084608ff317142de47f78b8a13f42dc45dd8bba00023fac5c50b751fce049820c8fe3050410547ef81260f4a3f6c4f10b751fae2c087848fd30adc26547e7895212bc0d58383008d1f962e285a08fc7130c2d247e189e212a23efc5c50b3d1f762f885df8066177c2f345d98bb200023edc0010066176430b85e4899b135c02344cb899a132c02347d9854e0a1a3ebc54303dd1f562ab82e70b591f4e14f85948fa3156422f45dd809e177430c85f08f9f17c4027456b845e158a2b4c56b0a5615a23e6c14b08dd1f2e09282008f9308ec39147c78e46091437647c58f861ddc1f387628f870f741f087668f831efc391823b0e0d1efe114822f0e151ef63bc83dd0f25) (q (ReplayFast.packedGroup 6 0x32c19f45e78afa26fc272804f0be218642f389bd097612e401949c787d615924e2c0ed050d035e2d080d70b45270e26284c7008d17be2f7804e9383067c0c7492d86b624b24dfc403054a165a4dec5950b260a941518401006526ee20e85ae8c1f01f415281f08bdb00cc30785ec937310841e749b383ba157404989b2935309b44d449b78afa1652305c60b009d26d608982849367089c10749b18b0226be1fe8592935b062c14249ab81c2032c08248a787c2229a4d4c5d5134f12742ba49a5893615d24d1c49d0af12686098887e933f0a3414280cf0fcd0f361e6820e90ef134c43b499d8296085a3eac7d50b5a266e16d8722933326642ab855d0f05266639385550e6d265e390855d0e7926562a785510e4d10963d785550ef50c560a8821e86270c5402e831285db0bb421285ae8157024c1f183d4815302ac05480fd0df2009c3b3499386be0e6c1d485229323101c2028046931f010c02282c6931b0bec04d821887130e241db498b887611824c4c1e5130f0b541054985893a245a4c1c11702d126060f2897f8ab61fc242ec02310b925f627f83090b7525ee24b845a92f3077c0ee872092ef10d421b87a88bdf185c2f7497586b625ce206896e92e315042b0490383be07ba407c5c70442240c407869a92df15641e7446582821192409c5d110261a5a4b6c1dd0fe525ae2e4857292c715fc4b148f78afa23da4b4c57d0b25259e277846a90e301cc03884ef10e1259607e832092c712cc2c949618baa21624afc5d510a925762be892e92b7122435343978a7e0e5a4a5c07300e212c4292852909de122c35f84b30d6d24ce2c285ac91df14042dc48cb87ce15a22cec59d0d6e232c361854112961acc49988ef12b21b2c2a586a711d60f9c2b049598b8a13dc2dc48ef91961b0c35986af0d761534355840d07ba23ba48fc07300e2137c270852509861afa465c94b0b3a1adc1dc8933006e00d44ac891f0d9616f42bb85730b72088424e85110d261684147832711960b1c34b83070a920484495869a923f252c35986af0822161c4ac83b9123e216435d85530b55247e039807109be149448f84c30d76138435f49598b9e252a266c4110999252e01a80390811249649886968b3b00d401c859d0811248e26f85ac8bef0fb42b4459d8bee255c36189230b3a12642e984750d661a9c4928692924717dc0398071129517de26f86af0bee13c427786cb0d76248c3594957899e01cc03885cf12ab125c29449238822154c2c385aa8bef133c26f86af00e601c435f858b0bee122c27b85290d96173c36186b30a9610442d545f7899e01cc038805300aa1aec28785c50a521acc23a849709321b0c35386930a9a0f9c49185f70d2d248e267807300e2171429484970d861a9c1f384990d2611d43f282bd1245204e038806f04c6204a481c22111a6240c34b45f38be6013a4a8c47512a1254e245845292a3149c23e88c4929f133c3f248df80e601c423a88de929b13842d5494b899e14924a4c2e70b5d251e2a08446902b11d423e88150d7525162e388b6928715744a0c40d07a524fe14f85470b3524c6037806d04d20fbc498493d8b02164a49dc68f010a098405e48db8b06236a429c22f10a5210e2c188429273160c14b8598926f0f94424493589ee13c435d843b0d7d24ce02a8051085124c604280bc925f0a7c2a38596901f01c403785c7101d24b621d845e925707740f7492985a616ea493c3e70d4d24961f38923916a1a8a490c5490242202a2cec07300e2149c2ce8522923f01cc03885cf123b1244293491b824207ba224c1210891246621a853c920701c40378221045e204c35148f18ab22352477c8d50d4d23b607e842e91bf149c29484f7099e1aec23b86b68fdf15743f748cb8aee0c9c02980510566215c188457180e601c427884c30a4915b6259844682c3058435341fb80e201b412d88ca82c3058435f84370ae2111c35f807300e2015402984b103f615b4248850f0a4915c62b8844111da058435f807300e217242ba84910d760d6c40584b10a4a137c46f45db89be16e22b8c1610d7e10dc2b7857111e2111a0fdc4b311e2173c36341f983f21a3c1ec83ef0d861aac35385410a9e120c2b041f982c211041ec807300e200e401b81fb03f21b1c26e85db0d8623bc23a89030a51245e133857492071aac23a86b300e601c429185c909be1b2c35f857f088223b447b48ef8d7e10dc0b086c711af151422345db8d8e151435f84370bb61b2c223854b0a8a11d424284770d261aec2b2807100da088411a88d68bb71afc21b8441088e11d423b88ee83f3176c2e281f91205244e0a884729217054423745db83f2176c481c3c50b45176e36583d90bb523ae24186a683f707e41ec86bf096212cc36387e50d9607ec2edc5cf0ba61b0c35185410a96176a471c2db106d07ee0fc84b10d7e12cc2d086c683f31afc1ec88e30d86240c25986c7121607ec0fc88e711d5242e47186c3051e01e40b0890a9207238c361828f00f20584481890b8d2e09040f649038a821afc21b81fb03f2239c22348eb8a820af435182471206159a473c07100da11d424281810d25238e355828f1216238c25883c511d5238e359828f1216244c03c88e70a921a5c0fd82bd11c61a8a48ac2db109d238e07e86a707b2238c48b869292271afc2c586ae91cf) (ReplayFast.packedGroup 6 0x1ef650586fa87270e4c3de871d0f6e282c38147bd8f7a1bac38d89e711f51ef652087bd149d296617582e90fb9293e0ef853c8f7b10dc52786930c4e1c0437f8a3f14621ef2527c68b149e282c3ae4a4f886e282c524c64f0d8628fc3d84a0b847e1ef21c9ca0114820e4c31c87830f021bd4355870f0d161d4451f877d13fe16ac39384e104ae13b43bd439394820e4c1ec8a0b0f361c7438187bb07be1a2c52b8a4793fe1cd2505c3d9148e1c4c1ef86cf14a6282c38f4a4787b2290452383df14921c142d78a0b05b6295a524c1df148229645278a490a7929663458a2b94ae282e5208279145628ec5054a578aee095c12e86d4948f1e7431f86b30df21a2c3aa8a3f0f2e16ac27088590f290e4e5208393148d29561f78a5384ba15da524c437147629221c9ca4107261c7c38e884f0d2e18ac17382db0e0e1c2c12b8a3f0aea1c642d584e109221c5a528c9150e150e4e52083930e0a1c0c34986270b5e0b6c41d86f0872729041c98a5303be294429e4a53909e1eea528c437109e294251dc3ef14752926371868f0c4a28fa1c9c1df148214f421a83930f761eb434582e70ebe1cd412b84ed892215d21c9c437086a29041e783d301be2934524842d072613b4528c6550d961ed451f8a4f8d161d82276c01d05d213b42d54a49879e29045244a4d80d6019c2184a4987f20d4421b8a490f6a292e261859e949310d434585ab09be292432386bb12ee28fc3ac4a49892211aa523c79b0c7e1acc37c87130d16077c3aa8a3f0f2e10dc29e4a3f947e101c20284cb105a1682522c7930ef210343c346af8d5e00142fe4a4384ba15d2520c5890b1e1e4251fc59f0b460b042654a3d827a05aa51dc26f0aed28e64ff872a946f01fc2f08602946b1c44206870e94670a3c4814a319462091411d86ea94631bc411f870a945f28bc119823f0e0d28be37582290dd928b611f8564945728ac4cd468b85221a2a515c5890b0e1cfa514c589133528065008a290f0a10843bb4a298822105c3ba4a018f3a1e0c20687909337266c5004a278f320ff43c6499f8316267a3dec5650ac61ef42428a1c944b021c15d81fe9447024c1eb4a0b94161ba2510ca210dda09243684a21846a08cc3664a1f8e6212cc3964a1d8df20f9c3794a1b81da031250cc79d07fa1e4250bc0e7020928561a684589427070c0e3811494231e8c46c87b0941f270c2534a0d80c20e8c25786870319282e36989ff0da128261f187ee940f16042bf878a920310ec2a98900940b0b6c1738722933716bc4ff899a94071ed425987a6859725dc1654a018e72222439049ff8aae252247ac7a70e0a1ebc39b84350ab623d2215c01500260802213c42b00be109a4fec5830afa1d324f8c0f1013927a64f889e893f703c4050402b80da00aa4fcc79307fa1e1a4fbc6db01261ca24f8c9f10eee0f9436e467793ea19dc2c98595052e1c4c1fe871093eb16042c1873e93e7066425449f187ba0fac36c49ef8cb627b61ee800693d717f41fe865a93d31e643bf83df0dc9279e389870f07ba1c6a33fc1110cfd2796367825d0e0d2636090880c927b1cb412e86de914f08040ff81a7026d19de33b893d0e7d1a2e0ef823712351a1e253819f095d1a162ad867a8d0703f412183248cff066c09a467b83ca0b5411587f08cef1d04339c3fd0e7d19be1ef87ee8cd7047c40540d78ba6035a333c54d114d198e29f898c800f18e400346618c66199a32fc62f0cc1194632886768cb718fc33946598c9e19aa32bc6550cc5192e325865e8c7b18d432d46218c56196230ec6250cad185e32386168c2b190c30a46118c4e1842302c6310c0917f631e85fc80c7188403145fb8c4217ea00fc011003d00ae008802a8053004401440638c3a018a002c00500c5001e33780068ccf199c00346618cc2001a33bc687000d19ce33b80068cd71a1400346638d16001a32fc683000d196e33580068cb3197c00346578cb2001a30bc67f000d185633d80068c23196c00346058cc6001a2fec673000d17ee32b800680b30164003405780ae001a012c025000d008e0118006803f007c003405b80b6001a010c021000d013e308804e8bc318442f040018c2a00022fac6150bf917ae30a85fa8bd3185c302404f8bea013a019c5e9006517862f58032800317840004993804a264a307c5470c1d0bb62ab82ec93c7151c4df49e18aba02aa47bc55511ed230e03888c2913b162444e498d8a96158a490c2551319236e2a388da91bf11ec49048d38b8a237a457c22111a5201e1ee88ae83a3009440340ff80d2074203fc06701fd0036006807e8133006c04c43b380d60eca4efc57d0fa52776131887e9343097c4d0438980e60e22438c48b10e115c62e2857083f712540fd435f804a0d7a015c01f00550ede03983b68113004c04441db80e2076a014c01f0051041603781048fff00943ff409d8042027204fc021013d0556011815481430084050413b802a04ea083c06f020d0566011815882af008c0ab434f802e0d3a09cc015027104de00a8136826b005409a49ab80de26aa4edc0fd04720c824ecc04505a1275e16985ac93ab0d6c210896e93a7130c2d040d7855a035c1a249d182060d124e7c3ab073a149a1cfc521073e14a24e6c57d0b59272e21085aa939304f44d949bd84da2692440c3eb1101186609784548be3))) (q (ReplayFast.packedGroup 6 0x1ec29d81e1088e112c25e84bf06921f6a21fc5d5087d29360028020949313bc2364a418026005c1e549e7869a254a420c4890cc5136626c88408cef08fc11b875c80ef01dc1bd871f0e2619dc4f384110e21279e2ea865c91f712442bc4829848629f214dc4030536165a33bc37b0e361c4c3758a410e19064e0b58169032603fa307c37b00ee1c742e7860e8cbb0ba43854629848603f4191460f86f61c741bd871b00ee183c2e98a308c1f0dec38d8a490e250fd616d896486f701fc1bd807f00ee1eec2e783f48c070d6c1eb43f580fe23ea1a9c353079d01fe03b807f023a1be42e7879b0baa1d542c48237052e1654258868b101a1e4c08b8a2a86e3213c37a411d86e2047450085890b5e0b6c51b875286f312342bc437180fe01dc2e785d50ebe0ba4208878e85d30b6c452411d80fe175403b407f823a293403f42918982114a08ec07f023a29dc37c411d852208fc08e807e852301fc3078a7900fd065e24584cf08a9030e3d884370f4501fe03f879b14021624174807680ff162403b83710b5e0b6c03f819681830ffc06083f480ff01fc3818781047e030a03fc58906e216bc16d8077052201dc1b88378809f01fc027860286f316242d782db145a0f9c1bc437788620ddc217437186e209f21c9c5d30e450de62e9874e86e30dc41f384110ec90dc6516882885d316bc16d85d30ea90a462e986f0832f1edc2e9875c80ef09e41b889fd00ee1c7c0cb87130e2210441fe827913fe16bc1c9870705d60ba416d870b087e1c5433b859706f20a6c53d41978dd61c4c38884110b5e0b6c17482eb0e360ff413c86770b2e065c14d8a630522092433142918d2a1974314871313ce0a4253fc3af06ae0db253dc6950cba18a425f8a7a8cd712fc3354a7d85b6180253dc5df0f9e124427487169493297c2b24601852625921cac697000a18821bcc4bd087e1c52148c2910bde0e543008379149101de1b8807706f7286446d407786e20dec03b823d047e089453d872b0f32295436e4a7b80ee08f4112837114f628dc3948a550db529ee03b823f06e2293651388da80ef0dc403b837b8df2047651b86f680ef0dc403b827913fa0474500837b14e9047614b8903022e1e64532879304f219dc2588a4c80ef09e41b889fd00ee28dc35686710c76047203bca79146e0b9c33886ad0e52295403b86da94f328dc3c6829714ca1e1c13c867709620a5c4818117149b198c23a8454946f0ff446d4369875e0d5c1b44a1d886a11ec22549e3800a18420d8c0050cb104764f185af0836107446d8401023a177c0d887ce876310041d84829882e1bd2307ca1d10950e562ef83950f9d17a627087aa8bc30ebc218427d882e1dfa0c1c6a90233105c5264077852e077c307811d120620a417482eb11b6100403b827d1052183c20085e50bde106c2f481190bc2060a424c3ef0db10e5620d8291072a100451b84308bff0df41db45e18bce16aa13dc3e70d49030e1ee884880ef077c08e81f10bc201dc2ff80c2836316b40ef8297036209ea53bc23f0f321be433184890ecd29d64c687928523106c1484a73909e1c3a538c4e10f2d29be089818c94db022c1e94a6b8ec20b5439b429580ca01a40b64291872a10b208ec295023a240a07cc29101f20c82534c4c114cf122c22a4a658242240a531c4890e1929863aa86850e550dee24b837a94bf0f9c386467d8d7219f43ee4a5b89121da2528c02706c703f4056436186c60d842164a4980fe10ca523c1170fad29061f384890ac10ec61d8842c9473115c22981a902692456267851e8f870e141db47bd8282240221fc49703e910f628f83fb875a10b21c9c5af13fe0b6c38381f50e150dee2d789ff05b61cac0fa875486e30e4c5008a410f860dc43cd87810f76125c52381f5122a1d7a1b8ca0114821ef43ce87050f061e4438f837107b61dca1b8c1df147229443b0823705221b2434486530ae60fbc374877301fa009c52487b50a7a02b445d8903087a10fc046807d022e04742ec845708aa17941a384b107f60dc41d8837a94931324524845294a307d439b8a3b0fde1ba251cc48d0f5e23543b947bd940229043de87130e1e28e41ed870c9473294451c81f513fe1c1a51cc48d0e2e282e478870c8f7b280452087bd141622143aa4a2b892e1152505c6b30c7e28fc3cb894d0f2a12340fa8a388f7b28045208a0b0f7a0f641ef8a41122a28aa527c26f0af5282e5008a410f7a290448a8a0b14b6293a52ec3a906bd296e1e78351114622b2527ca4f0876191c35d8759099e125c229834d0ae620b41e185a69417133c24b845314162164524c3c30b3d282e50588d50e9e1db431a86a7147d282e32386bb0eb228fc3d448ad891a11aa3e1c3930f861e6c38e87b70f0222b438147c38f861c6c4f38a0b14621592505c62b0d2e20ea3e1c7c311f71ee43ce87050f0622b611f88ac8f87280452087c30f7b1aac31c85af0b560b6c26f8751147e1df427087bd0ef51f0e5008a4111f61f0c31386930b5e16ac16d84df0de228fc37f843b0f7a1bf23e1ca010f8523ee0ef8a410a791f0e52085af05b623ec11f87c30ac923ee2d584df0eba292427087ab0f7b133c24584530a3e11ac1a6839b076d0e4e5008a4107261e9438a87a70f7a1e8c32186b70b5e27fc2d582db0e5a1d5c12b8a3f0aea1e8427084910f3d) (q (ReplayFast.packedGroup 6 0xbc431885890a7218fa44dc5cb0ae918be20585bc802b018c0088015092a298a29cc06300060b4c17e8655109e001a298c2970b290c862e085170b7905760e281568213000c1ec8109004e18f2084c0ad01fa18fa00bc1090c9e005c00a849708ad042631a80030212184444d815d158a15a2106c13d043d04362e6810c82bb088411f8abe821b0bf42dd4109802e005424c845681c3093410040a7821a04240f740638006038432180630cb2029c1ec815d113615a2070c00300c619642a0862f0aa2029c1ec815d0ac9018e190865500c618cc31782e1000603843158013002a0804134861d04060a3c0ae820c8643029c009801501c218ac100856f00c618cc317803d00060c8416982d50c0a16ec4be85bd155213c40c780ed05190c8600180e10c56004c00a820104d21874101828f02ba018c319820d92ca18fa053c62f014e15442ad85570c9e191c32a85c910b1029e00180e10c5618bc05381e50c0a083432885310a72004c00a820306562372106c013002a0acc10140a781c218ac03186330c5e004c0018015014e0b543028203056600fa053c0a702bb03843158221085504762e78858814f038431580630c66004c0018015014e193c10082030c7e09a414789650c39029e317820d0416038431580630c66004c00a8203051e0c8418f80a702ba15a2070c11d0c5e018c31989eb0caa0b84070411d87b218e403186330c5e1574111800313da04744e340f787de02da070c62f0c72157408e862503ba018c31982230076004c008820d011602dc07b810701ca038447049eb8c5e18e42ae811d0c4a018c3198223000627ac1ec83ef13d927ae00186390c7e27ec32c854307ba27aa4fdc11d0c4a018c01d8013002200fc2e18a99016e02844fd80ef0b7927ae03186330c5e18e42ae82230ac9238603186330c5e088c001832111c20a3c4f54a418b0e1044444418983120a324f6c8510cb1108e0e4831682bb072c09e8011002a11d40ae817b0c4d0d5e2118357079d238611182d511c127ae14386048887110c2b145e181c6028220ac4950af10cc620a85e0823b000c003863f0c5e000c2ae83df012625042fe40638006047432780630caa18bc31f89eb0662187431c840987be10224f5c63f0006001c1ec8409138f0fbc3124409882e024c2ab83d2807f00ec01f8409148116de0a089b285e7127454d411d823a004c00a82f30c560a9c10142f38c5e018c32a82f30b6d22c627285ee9137005c00a88b08b6f000c308889b0c86005c00a85b7116311d422b489b890a16de11485430aae158a195c00313d50bce17980630caa18bc31f800313da08a42ab884a85e718bc03186550aae000c32882f30c3a220431f42f384d604741568011000600540ec8a9b065605dc24982f302b10cae2e988b0823b18bc0318631065616dc4e38625000619643288003158e188411485430caa0b9c0f285570026004431f811d04d60834045889b0171271e00186590ca218fc32a855700062b1c44086208b6f000c195865100c619543178ac70c42271c11385b7000d271e31283ef066116de31883b985ce079454e43318026004413780bd01720404050432b8c62000c31f832b0c4228dc2fe432b80c6195431785570026000c00a8abd0402196411082610a7e271c30e40638c5e004c001801515962b44195865106620b4c2db82f705fe0c0403183b90c562a86100832704050ee600186390aba0e9c31885830a8e2b3c1dc8a0d0c950ee60f2853d041610ec09e84730c8d0cc62e68acb0b750cae56585c70b762b444fd862f06562b0c3278003158e188411386251592171c5608627107e0884008801505fe056419a8176865718bc5658ad10c7227ec2e3840b00062b4c32c85bb13de2a8400980110656168c1dc80b9066202da195c01300220cac19380b495a7000c563862103ba18e42e385bb05a62a7451d862495a32b2c5664acf844208a4112864f134e189a566c5cd0b71025e04b83d2959718bc5548acd0c56000c565865913de15440018ac3158e212c3284acd800618bc5548acb0cb201740088015159a11d427b861702b211fc31381d902f52b360018acb0cb227bc2a182290aa2159a565c3010006172c2de840b01e2039c31f8639159219bc30e4ac98026004413780b4957b004c00a8abc958f004c00a82bd04052b161f3863e958708841148abe958308841128abf885618aa55ec26304010b6617b85bc81f30b6407c42eb8b120bac4dd4abb831212a2053c0f70116004c00883d9014e02dc3124ab5890618f254dc011002a2ad254cca991536041a55cc03b002600445554ab78476214255ac1d903012aa627f8aa8956711ac23784fb02a92ac60a0855b08c12abe138857692370a7c48d4aad88421fba555c0bd0172038c08348a3914611aa554c4fd00c52a9e23c84350fa30d6c3e84aa589be23da551c257083d2a863f7861c953f08b454ec55d0fe52a6e07285bc9533039c0834a97882e28a254ac08503fd1376021804109b92a4e2ac83d4951b15645464a9186b62782547c2c3058a011a546c35b151712042314a89853e07ba543c287033a0a32542c13108a92a0e2a2829f046e0484540c44714f714ec0f74a79860e0a1232dc6b3000a196a151c545054612fc2ca4a7784a2085a531c14b04b605f20f0c29f047215140f681ef00fa) (ReplayFast.packedGroup 6 0x1a8c220803708ea1214349826b0272239a01cc0350d86152c2a081fb0d4600e43638089119a1a9a044c6b300de01b41ec83eb127500e60fd86a30b3a21aa01ac1fb0d4600d42a2854910261b1a01ac59d03f61a8c2208035007221d41a785d501110d3e1a783ca90eb07ec35185d50d5621d435381fb0d4620fc349848702c201cc038849109de149a43ac6bb0aa61aac35986a707b60d6c30d460394461a6a044ca3b10aa02220fdc6ab0c061a9c43a899109be270c039807103f61aec21a891f08f21b1c24e85451212148c08b89c68c0721d435986030d1e264426f86930486286c35d84e1123e1afc3638a7d12ca1a7a50dc05509220d7c2354603938621d412e86030d76267e1f788fa8c07270c43a825d0aaa1acc20b899f00de01b41f780bb0d4e022c301499f8d661aac1ed86a690eb1b0c2a0854b10ea1aec23b89ee90eb1b0c2a585411322137c4e1887513dd249e49386b290eb11d424288748273267c09c4991932215543554a0f886a11824c8c6ab0d66014c0288055082e26442d549fb8d8615044f7c6b313db249c2b049eb821e04da4e5c24511311fee2ab843508f61fea492c5491249247e2e7891e938f12c422348998a8222624e1c69b0d66014c028805514821aba4cfc07100da0604087817e91d708bc2a088eb0ac526462c386ae930f01e40f880850d2d260629f856092cb015401c8373100a17ea4a8c07300e2254249ac54b119b01c4036805300a201542b0884b08ea11f4241848904421aec35b8693119a060434d813104520e52499c57d0b5d247626f893508bd2466147859891c301cc03884f71239233e2468574917f044c14647f3845a07743f94895825a080a43bc583052616523f9c2e10fe51f3624787cc90eb218c349486b8ba621d20b9c21f02e60862165c5450595211e17085b0907701c4036814b04b205fa416c2930e4120260ec85208fd3127412d85748fcf0acc142415d8436057410c47db8aa624ca345c18b0959195610081fd01b21952335c1fd055f0abc15880468cb308040fe845508ae03641c686558356011a327c28d019e286a325c3e311e1191e2d1859f056e107a321c29d058a168a222c545097a111231fc5450cd518e62e5883e8c6b1a6c002865e8c67174c0ec85288c631d7c3a589870e69187634780050c3918ae0ee855d0a922462312c1dd0446082a310c217043603bc04e452f8a5e29ea30fc77b13021cf230dc05300a201541e7840d0d5d000e0018a8e8c17000c52644d9800613622fec003147d14de001899e80b3000c02c45358006283a02bc00300ad0086001802080b7000c02d40238006008a012c0030049035e00180d68997000c4c8444b800621da224c003138510ae00188ce883f000c435437b800620ea1b3c00310590d2e0018808808f000c02342f380061f9a14ec0030995063600187e882cb0e341a741238b0e272a08fc37f06e5018e0cd818c80770af42e9803b09ae168201dc5d3057a168c00185fb1321005e06880c48027105c2164011823e046c3ed4009893a15ea001c009000627bc31c80130022193a009c3d9000627bc009864e80230f64031863f07be189412e8ab88013005c3218063000600ec00880090c4a097412c837a8213141455d400980c6004401d80170c86000c004862b04a209341bd403d8a0216ea00ac5950a6e111a004c0110076005c32180630006107c00b86430012048c001854905e6191c01d829d03de14d42b2864f002a184431f81cf0d05002600180170c86028c1798647007610ac01e865106ce18fc07e80170c86000c00a8611024218e42a4861f0c360024248811d021218d445f8091004e22ec0b28a7f02d205b403e834b035a1f7201ec01105e6191c0f58319007a005c321803b000611241b3c3670cb1112600b86430006005430888bf150500f600b864300c6000c25884b30c9613bc01e84398926218a01ec4ef00c600f413b849112ce11b40a981db132510ae00180170c86018c008803b083f198412b825306f7196430884850ad10d9e55a856885e718fc31c8559000618d41ad85fd05df10341e741ed8c160bba071c5490d1500fe152807d03d9004601d8003007e11d400885690cb1004601f80e3002e190c0318003085618842a480110c720bcc1b3841f10ca086431882fd06f6155432a441f8006027402e849102ad0d9e031821704360bec04e403f81c600fc20f864e82cb005c3218121000611242258a1d096210dc323864b09de259c2368351027a0d9c0b283ad0396148a1a4c3490872112a313c08b1129181609e817c865710841e940e38c66000c07180110c72187430286550c4e18fc07e84170b9e1944195842e8c4f15d431a86390006124430b835b0c7e105c4b746058006038c31c842b0c4218cc31f86050ca2170c2ba85fd081a18d447884910c8d181603180170c86000c14f832b11b62364302864b0b9213c429cc3070b75041e2c3884681c7000c32c803f8076005c3218635090615a201dc003044200ec32c842b0c4200fc11d8632807f000c01d8659002e190c01f89070c2d00fe1108003007619642158621047e189c031899d05fa14e201dc221000610ac310801111c1004e031881f0ba200fa008c0630076004c0088a5507de02f405c80e3007e174408348e18c3a08f411c862705e6198229cc65500c6)))) (q (q (ReplayFast.packedGroup 6 0x115c1c6865491a71cac0a08794855f00d415748cd810209840ff429d806a0a7425448c5806a278a35fc035043611bc35f846c918703cc4e248b586b20ebc1b648af87b623c2451c8a30f7616043c848a38afa161c3c74177805205da321c0350c86167a449c1411515002613685d5001122361d08372910f14342e04875891611b22ffc4e10e3115ae11a87068aa315442b543fb87f6149a1ccc3990bfd21c60cc81da90bb051c0be482585ce16ca40cc1a7050920562be85aa90271c240f28706901f08b4401c2d50c01182e01a860a8fb7096c146811302ad1f562c7862a8d97163c29e46c78a1216ea361c035000a194235fc0ef0ffd1aee0e381fb806a07ea35bc4b309e21df234fc3190d7501fe0f5807e893f154c35b42cb893e0b2a330c2270d3d00462a98660801f003c00846bb8aaa2a5a03fc5a900fd1ade2c2894c8cfb1524540404f80ce013a322c6450cf91ace13c8a288d5716243ea46a78a9616aa351c55711251a7e2ae896c86630f6c19843578aaa0d5a14dc58305351a6e26889e68183163c060469787b629fa1b4c3db06d11a4e1d58a0c8d1f157451146618876244231fc47b0c7d189e2a289628c3713843ed41078aaa041a195c5550655185e2c489fe8c1f06fc53740638222018a301c035000a185a2fdc2371319167601a80050cc115c6380814b0f55143e01a885c83f70014011407384960bf410b4035806a1a9a038c0ad0c4e05a2028c547053e00de111892a806b014436380370d8607ec28785c90d9601c403980350d6e125c29184df0d6623dc35540378d560144363855f0d6600dc0fd807300e215c436585d7154a14922b8c54f00a21b1c29f89ef03f601cc038847508fa2314291405183f60144365859d0fbd014601a86b712ae1b0c2a580510ae10156170805382821892028c0350d6e255c361854b0d6600dc35183e703f6014c028805508ea12243498a85156e0e522b8c6b3006e1a8c1f381fb006a1adc4f785690a86091434b88870d2500de01b81fb0baa00dc287c0350d6e01cc0388954806f15c436380370d661b0c29f850f07ce17344a586bb0a9a23322b8c50f0ae21b0a287c1fb0d86143c34b85fb0a7e1b1c15e859d0ba6169a2fdc50f0d2e17ec15e85d30b4117ee36586c30a961acc1f388cd0d8d14c620883fd0859143e36181eb0a8614c436385710d96152c0fd86c7006a1adc039807100a601542e985250a521264245860f0a1e1a7c15688188ae31acc1f38815101e15a2298c6c30d660f9c29885cd12a222bc2b445318d661b0c2a183e7126a1b2a274c543072911962a18a2c863b0c1c10b41fb806a1adc25884cf006e1b1a0b0c497102d02262be888c80df160c0b0403781121b0c01b86ab00de1aec2ac86a706b61acc35381fb0d1e0fa430d41fb806a1adc05bc49b016d07e620d84e8832b0214132820080df01bc01b80350d6e123c02a835f09ee11aa037c03700aa1b2c409806f0bf60d7c40186c282c3151c29840b787de09c42bc406f8afa14fc2c940378d2601bc01b895b0d8500de349806f016e1aec23a80350d6e21c401b86bf0d9615fc35980550d56155420b835f114502de24086a680df01bc3618089811214fc40985928113014c02880550b021aba037c6930d56022435d806f06a200d435b848d08d6137c359803711ee1b2a037c69301121aec35586b30d4e01bc34783e9004e00dc36584170aaa0dac1a38603006a1adc01b86cb0d5601bc34786b3087e1a8c5528243006a1adc2468457022e1a9c01388b308d9022601a86b70d4e1aac1ad855900e601c424b80890d46175421f85270d36137c2324089806a1adc24b86a706b61564037868f00e601c404486cb0b92247429340898d6603f41f48417102610ba037c0350d6e014c028805512620fbc1ca849712d61b2c03689df0d4501b62ea8a4e8073172c51d4035811200d436585c900aa014c0288875072a01b43638089104a00e4347806f14aa28ec2bb869b032a1a8c11081dd053e261a037c08900720c72036c089006a1b2c35580370d7615c441280390d1e01bc036805103f222d4349847b02c2294c05b41f9811200d436585710b3a167c028805503f215cc28881fa916b022401c868f110309c44d3487580721a3c4988088826f044409b419580de01b402880b7814202da044c8250d86065404489ee9077062c2544089907600d436580890b9a1a8c0ca86c30a9a1aec493849310e920ee01a86cb0112173435181950d8600e434788810aa2153434d86bb1076249c43a488193f6065604486c300721a3c01a86cb08ea11dc24286bb0d2620ec2e6869b0d46154447540898d8600d4365808908ea234c0ca408981121b0a43ac8b50d250226493882501121582435c145042d209601c868f0a82249436148138d66014c028805507fa1aba1f5c4f10b9a0d3e17b85ba807300e435d86a70d66014c02880550d561abc150c40d0c95065601a86cb088201cc038852709e2230a01cc0390d4d04e60ee820e807300e401a86cb006e1b0c09c85cd0d46091c2fb40158542065400a4139806a1b2c01b86c309ee01cc0388527092604e434941fb885216e209cc2490d660fa401c88250113153c3554039806a1b2c24186c3006f1724470403580aa014c0288039072a00d4361854b0d661504440868f13da00e401a86c303f6) (q (ReplayFast.packedGroup 6 0x16363a6858d0f692ae62a78ab90f712aee2a787ab0aa61ee255cc5550efd2ade021804505992ad654787370ab61eba552caa50a7e151c38d4aa9876e1492552c7b70a861c7254dc54f0aae1cca0c3c18702292a66184830b0009294e3cf861b0f4115fe2bf8a52952f27f42c4874a94a7294c3dd4a8f8aa6155c3974a8b874a1492540c7c50ede1dfc1ed879894ff153c2b04a6f8a9e29bc3bf48d391a61be253ec54b14f7092c0fe4a6f8a9e15643d540118f421de43cf876906b60042516ca2d084a1e0a531c56114bb14fc2a087a494a715f42c287b286670ccc1978524949f098454a41f18a8a07c2526c54f130117a62f487b0948f1e84270879e92e3153c4b84a3f8f761e0420b879a945328a43bc4a338f2a105c3bd44258aa610924bbc9770f4210ec3cf457f8afa15fc3da4a2d8ab21092514c4170f25288e511855d0ab61dea511c7270ab21cba50ec54f0e6615743bf40ef81de03a41464a1b808601141674a158a8e01da509c54f08ee283a102c13104be0812506c13f09c611824ffc0050cad27ee0ec849302fd0666292851f036e066424c81da90bb049442e49ef828e26324f6c46b08e6123c0aa49e7877e15a24f1c48f08d9271e0e28154938b171407349c389621f4a299c0ed051a230c0ce818e8a5714ac299829f1045269e12c8995861e264604d821c91971224465498d891e11ba4c3c47309f213ec002496d85e20a1a0ddc1bb0a490fb624483ec91fb12243b943ed87da23f24b2c2fb0a1e092c17c860b0435141628285030c150696293851f034a076a4abc28f1239255624485f68feb13dc3fa493b89ee17342df4099849a2672003c005000d01d603a8098926309341c648e387360d7a2a7c54f00fd22c60968200913f0544011488582a2008243fc3070b81074e27a81d30a4520de27388b08d6f09544324687892618ca327c3010b7515364be85bb09fa182a2a5c2bb0572011a28cc6870c1d110e12d8578877f0efc36a822f0da10efe12382350e450d062c6858b0e7d039e21580e70b42167c2028002838317442fe412b8b46167c073c4d5000501fe073878300fe1e04095893b0cc5064623a8934825701fc3c0864f0e7a1dd4095870f146e1dda095c12b0e4e088403f87810a7e1dd432781c10c422a541478190838304ac3938221000e043c0a282010dea021412486d8825708840038229046a08cc38786d90dea02143e540e7825608840e0807f0f0214fc327873d000e1dd43bb83fd123a26c446d828f0e1e039c54a81fd05fa0494510412b838201fc3c0853f0eea193c39e800702561ddc1fe891d1362236c147870f01ce0bf44ca856281cf12c42e685bd0b760eac27f86b7000a1de4073812d0682146422a41c18ea201fc3c0864f0e7a0a4c29f8775032324743bb412b88ea21fc498889f0ef501fe3ba864f0e7a163c1bd87510886135420f840700fe1c3c00185a30b8a28043c1854b110901fe03f87790886130c26b837b0ea2255c3ba864f0e7a163c00381c1126212140c8812b0de9070639e823b0a9a291c0c8c73d022a064450981c10fea1e0c2a583be88870dec3a889570eea193c39e80070886132c1e0877702521c3c11d88370f061f940ce81a7022a24c42a6c5630a9a26540a8877a906f163c2a588e2825304a4161820288870dec3a887750c9e1cf42c787df0f06152c16d88370eed0efe0ef823b0fae110c29e412b822e04943eb870e80ff193c39e800700fe04b438781270dea08fc08b89570256132c2678a330b4901fe03f84cf0b4a0efc22c42bf8a1a16ea03fc64f0e7a255c162870f057e036c2678a670fbe11543bd87830932154c03f42bf858a1c3c26c895508aa0afc3a8823b08ea258e3e2856892af001c2a085430ef21c3c09682c592ae0b0c162895492af080c4ad83c109b21692327c0070c9e14fc2a085430f021de438782b3025a256c26c895692b7021c10142a985560aa4023495788b20d341df85a5056f0adc15a804692ab011c26c8a1492a3252c215894d856a132a4a5c5c50c8d193e327893b88ea21fc3bd8931126b11b452e846e926321fc3bd8007028e1bd4244876290ff11f43b1464f90fe157c00385630ad2152c2a689950f061dec183831502a2193c495860b013627a2495c50b0b820e9c239464f860e061c443864f14f121fe43f8727045224ac387487f8442001c43f870f047e08ec37a8751028a23ae178821690ff0884003887f0436085c31082f1010a1d4447582450de921fe110810f028a21fc37a82450ea124ae110822f046a1d4436c82a71529249e16d8106924b031402380eb056a0614142491f8a8a151c38a491d93ea208a488c9110df611fc3cf491188ee121437e46558f4a12143814035806a1952335c0350cd5191e01a86468cb300d432c4003806a000a26cc03509b117f601a85fc8a6f00d429b4535806a14d2002c0350009035e01a80d6899700d4265444b806a112a224c035089110ae01a842a883f00d420f437b806a0dea1b3c03506cd074601a81d0869700d41a54029806a00a23ffc0350ffd011e01a804685e700d4179418d806a063200bc28b050a03ac00b4909806a07ec002802508e123ae10081250041239e06a8a948adb091c1f2856883e310dc2b64177806a05da0d8c035036101ee2a3807b03e123862dd86bb043d0e3601a8131150a) (ReplayFast.packedGroup 6 0x1afc4ce4ba189ee2422443c309110d2e7e3af82e10e692e761d383ab08d52a1e543828c973706f40dc846c973306fc0e1846c93b3010c4ec43a1874a0e844894b97830a0a2a5cac6bb0a1e1ffc23640238046009423745d18ba220fa35dc46f0d7611aa5c4c3a5074211aa1d4c46d075211ba168c2d10509015602a87ba96b322e43b48b590f3d1af604986d48d03075417c8b888c93192434086bd0fb92e4e32086790d6a1f7202ac7ad0e3a1d7c38180550e6914a6294851f037a076a5c8c4b30e312c662e787e896272c6458985ae9633127c58c49a584b626925c7c02701592e36111822b0dd5239611188e485a306ac1684b8b8042008c10d4b8986860cf406a8104956311ec5584b878f8614a25c2c47b0c352e0e2e48984908f16ac2be875f108e1cd25c0c04102660d2a5b0c49b16c12dfe157866b03fe04cc0408046950f2a1c0c748478f7628fc423453b8456050429d86a296fb125c14840fb81f610ba3edc2190fb6087a5bdc5af0b560b4c26f853695ff2bfc3804b7985d21d525bbc7230fde1b52492c6df0fde1cb232ec65d0e3d1b1e492878087130e2429042ff85fe1b1a5bac6e90fde1cda470c30d0b9223825b9c8f10ecd18f6002863c96e309c44d24b0b8b9e22022f3c5210712149a14cc5450531139e27385e6802b151400a453381e614ca466c2bb119904fe2a9813e899b153c2664015897e0052492c5591615031e49280c695d3092c57445618a9e1582299c05d0a651fce2ae87f285c7154c171413f88f604fa531c54f14c5283621d8a0c83c7156c449407b83c601ea34fc2790d3d25d61ed89749133153c44c49cb8a9e272a232c54f08c9159e2a785668acb153c2b24a0584f228125afc31916bd1efe0f587be96df0e9c1af4a978b522a5a212c5a9084913ae03380690649138e264845485c70b8c27585b08287138c0a1898a96032c043974b6d83462dae294839f076d2da60988b0296cf04b432c4b65882e127a5b1c26f0ae92d8609882670cb12d7e5ad822d0d9d2bd657a806309592d7654f86dc8c0b09442ba41e183c2113408b860481570d6c0554a9f85aa2a7a5adc223044e1b5254fc1e5153d0e3e1c783870a512d6624086fa96af28fc4bc4b55844a08f43684b5380de1c7a0e2c1c502b12d463b388f70ec52d3e43b8760969b172c45b4b4b961a1d125a4c8290db102e6042826907de02e2469c8d308992ba64b28ae88c37240430d813d05a629da5a3c5ff0e3d291e52387a696171d2c3818b0b0ebd2d16112871a96871e5c07e86e281c304c4070431180be0c425a0c30d0b812cd659a85bc85e70bcc0ce82cc967f0bfc18086c295e3153c5784aff8f562c8c57f4b3d8f8a29324c0c54f08ea260259dc06308b1238627f85ba8d731ae414dc29b0d491536183854d11c12ce60028614966f0c342dd4b3589fe0c3c3614b3384d60d0a52cc75904761c5a08ac18b0229034e06980d503fd197632e8708853701ac03286a906b60db214cc299053526de20084bd12d10a6625f8299136d0c8e03380690645283e00185a485370a6c52c413f827e13ac5074137833604da598c245048e1b32597c5e307ce183638982290e55178e38682290e490dd62f1860d06e90ece11f82490d9d0dd61b5836d06ea0eca58fcb1f0f712cb63b8835b0f012cae1da852496530c1418180049033206409a45618ac215a429f870304921b9a593c75d125e1c6a592c75d053e1c6a502ca0514d52c8e2a787ab0ab61cca33dc73b0de61dac392867b0e9d2c863a088430ea9284650887b695c72b8c2d54b1f8e660b843ae41f1824207c23e3c7c7045e08cc3784b1d82aa2c5258dc39d0756149258cc75b11121cc2008c0110f4d2c5e2e4897c95c313fc2e68ae0962b0e9c1d5847296271d64170872e9623062c1464a538e5a1d5c1708a52949f0a9c5274b0f8eae12cc3ad4187830e0012530ca610e811b4e03b86d282a7054c10b4a158f761d3450a871e961b1e7c37e875901c61c5a585c67b0e692c2637d87570d0a1cb2530ca610df12bfe33d8732925b1d9c3bb8795125a1e5a56ccad915fe1c22583c09b0c152b8e2d78ae309c22c1a535ca6b0e992c1e3a282db0eb12c1638f823b0ec12c0e12681fc96031dec3f786e095ff0a7c39c4afd89e216fa2f8c0cf0be121462a7885095f71cf4393875105aa187a57cc72511e21cba57bc1e50e652bd625381c309592bce11482410da12bc623a8a6295df1e9c2a087b895db1e8c2a4871a95d71ce4170872092f31e043d688f10ee1204e4bc881295d3086410b8021029a182a165c7a30f620b2c3db45e18e760f9c3a040b9817a178405c4ae78e860b6c3ab4ae58e960b6c3af4ae38e8e0b6c3ad4ae183aa149256fc72d04521c52330c6610e691b4e39086ef0e121d1439e85b70da52b7639e80930da507260e485b895b7093c1004ad9852e0a4c38541bb839206ea56bc79b07ba1e0256aca5d0f4615143db4ad3855e080a568c5430a821c5230fc7270c3e1bd2567c54b0405158e2a7856295971eec2a987ac862301841884ac982822a32563c077157b247c55e4ac5954a01da2ffc5ff0e2d198633086e695871cdc114871e9583092c4534abf89c216ca55ec7a50a921c72425c54f1095207e2ea881e8f931ecc27087ac8f7f1efc39982230eb91efe3df87c88b1b16342c485850e8d))) (q (ReplayFast.packedGroup 6 0x1d4c421873e815315f42c8859711ea20b2007c49111e62ed440b800f01521d54395879d0f361fac500888881532ed4500800f11f6267c24883d911e62ed403c8817124602a407d86bf0ec102a605486e681f7124440b807911f60f644cf800f124615f4217884f0afe2ddc52083bc801f218c00740a58aaa0f5a007c8fb133e12444798bb500f2205c500856f001e1e743bb855507b20f3c1a8890b1715003e248881700f223ec5da899f14020f644918491102e08b403c88fb176a23cc4cf856f14020f641b086a10cca1d7c36a87570de21d843a78753004e121c1d8842f01f623e4195808b011a029410d800f11650d86248822d00f223ec5da88f3133e28041ec86bf0aaa10bc07e86df0dce1b5c36684870a8a10bc1e7835106c2259c4688b428d7f23b4374456f87b215bc39b8bdf0f0515be50083d91246266450083cf06a2266442384df08d50ef607e86d0823b2eb43aa40a98ade1cd203cc11d04a208b41de8491133e23cc40b8079113e1afa03cc87b07b2094453b884502a2022c453807914322acc1fe86e70e0602a43af4ab38eaa1be405486dc94331b6c3a986f70153090c05449f794321eea42ecab30eed0ef6431811d823a124441383ef023a2e0c13388f309220ef442e873507fa1ca242ec491102e04745c1826711e60ef4133802910ba2acc5ae89f70ebe0ff43a94b5d8dce0ff436d4ab38f020ff43ba49f78ade022432b456f88121eea1dec82707b21cac36e877701261e741958784823b0fe4248881716ba04745da896b044209a41ec83bd13ee1cac36e87770fde102c5d943bd8dce1e6c39a878f11721e0208ec3f916ba0ef447d8269023a15bc471c6e70e6a1eec20487808adf0ef408e83fd023a124440b87910e521dd40448752823b124408e43bd8ade238c1de820291c71244116893513d6043c0d081a913262aca2b7c22d092215bc0d389eb126915be471856f077a08025f5c3fd0f2215fc4994be98eaa1cac3ce879b14a30b8449948e3851e12442ba8221102e0fe45ae822d1402238c4b38a510f261e5c46c879a94a30fbc52889f787fa27da528c6e70e6a19bc3c049f787b21d943ba86db0ea61bdc4fb8a5096bb173c0954aeb9642164c31384b10f2e13bc084846d13c612a2535cb5d0e8120b6391882d0e69238e1af88e300c22fa2502ca6b140a2baa50fca1f0e69280e50187ba97cf1e1c3c784b30f151aae4fb87748aff1ca41708752845b2f9c5ea84f70922008c5b38251025a299c28989990ae6133c260857f09be13441a58457102e0f1c1168ad30d552f9e5f3849100462d840a7881711c60d7c5f4c4f903492f9e011812d14ce134426084cf09222d9c128834b102e17242bf8999010e08b45698a011335248e36c877711da1d42463cb9b118d008e24880228d7701840ed421197aa13e435d411d823a1e6c43d872b0af225ac3ce82630eaa0b844cc89230af2098c3aa887b12d609a4110872b0dba1ddc049879d05c22664236813d0421248e3f5892297cb127441348f58aae266a355c6ab15d616b245cc0930aba0f7c4a04037840e07ac3d387bb0a8a00dc3dc84831586158a01bc1dd0f4e1eec2a280371172088c14f81ef0242268c38248b9840e00dc1f787a70ec2267c00487af117223d41ad8782806f1e9c2a4827104de097438287610e6e048401b828f053e1eec21587a704e21c1413787610242152412e8737006e0a7c2e787ba97c704cc0234be1821e24d25d2c8bb039e01f42ef40fb87fe03ea54ec4950ae9218e24a8ba48fff03c421447cd90c61f3417d87fe82fb04940a2817c8c53073416b8628889f1f4c3b0422d810e08b4101812d0cad08b65f086e902c21d845f1844f0e6e08b402182af0e9a29ac0f28a9d0f05113e043825110f608040ff844f01b60f2a5f1c1610ec22f84374808700860f643ce80fd17c61cdc12881ff00061e44500885b0f752f8e3c183d917c22f7e5ef86e897c302dc01588e7810e09a41f788e7017906f65c38061037a1f0c28f4b87873e2e1a335c1ff0cd6021c0d4804697bf28043f74bdd845a1b924f9c4c713e614825edc13308a90b3e30581fb059d2d062848b40950b123c5424bd9860e16f25ebc6f104921b52599c2211095143628685b8820304045994b3789fe2cda48bc495122d2d763bb872b16ba1d52269c4d30a452f56245846a94c329843ca4afd86022b362e68afc93c7044c0aa48b78b9a22da0acc10f02b1269e27b8acc9057066c0c741d18f9a052c2a889a703a115460a589e28753051c1d4441988ee1542097c34b025e011a04bc419012d1aee24686ba859f0e5441588c483570cf41a182a90a9606ac06a82ce97a71e5423e876697a32f043b58bcf89061e7a5e6c1e50aba14f2584c9110ac50536186814d043d0c96584879e8397072c1924a9f953e1d62579c7bf0f821c6a2b5caf30ad61b3a4b8c9710f492f2e22a8523036e018a5e4c48314fd2f1e3e18522978b11f42b44bc394c62f0623b847d0ed12efe3d689070f492ef61df85649777178c2418ade97731ec43d184b30f6d2ede24184850de505260a489e2976b17242764bb389ee1ff215fc30d057d2ec611b86cc975f10d40f14bad8e562d743a04bab8a8a1de254fc6e10ef61d1454f872e8d8f1b1c3d64ba985fa095c10c4ba189222e825d3c35f0d752e960a5825b1747) (q (ReplayFast.packedGroup 6 0x112426184b109be13d425284f309de1444289851509e2001407580e502b20ac455a82c90f4a1eb42b7828b064e1c743d687a501ca0d1446f870302f609b43db417b85a61e943d687350e3a088446f870304d60774105813d08ee202c08b817a851710d439a828b062620cc55887028adf2b5455e881d0add0b2627884ef0986112426084f509e60014262815905622ad407280eb0a2a144c25284b105a60b243d787370af608842cd83130e9a079431a88330fe21c1231acb530e99166e26184c109ea129427784f109e600140758449098a0564145457b868a0c9e1458312859313c427784c3098213d4279800505620b220bdc02902f50b2626f857d156a275a158ca2d05a6137c18282b105920c144fe84df05a616b43a642c9860a0b4c25884df0a22144c17d82b105922d3c18289fd09be275a158c7bb15962a5c15842c995aa181455e41598a2a144c28884df09620b4c14788a302b20bec18282c90c0a2b5455d8595056316b43dd4159851e2ad431a82b1157a166c15483270af60fbc0ac86d285630ac415d83128c6b228c1478ad50c7a152c2ca87b70f4a1eb439a871d045218d231ecad511460a3c18982b10b2a2b543db87a50f5a1f0431ac4770ac5166e55a8abd14022fa42b78beb0b3515be2b787348c3b12a41d284ac870712a4257838306e518562dc85bb12fa03cc002461184a621920c4c3030311182e15b85cf080a191a036c3ef00d9180e45c8790862f0a2c14280eb062d04161f08a6281a7034c08245b783160a2a2d8c45508a604cc1a680468b3b2c74002438d891e0e32251c383111a128a17ac2f50509016e12f8059028e049424981d902f1016602b805b00b20012251c4a308d50fc61f883ca8a6b147c1cc84a68a3313bc02184c50a460df429a417f8296124c5244159893a0fbc3f4802902b205fa27dc4fb09f200121f5c4f90b9a23bc1f583a3162a1464400459793621d5229dc53f0ac513a61f385648937043c0aa4465820e082419543c18906165a0dac5ab036a16ba1cac3dd085d0b3e24d889a85430c3c00242118ea61bdc071878683f724943bc41b1862216ec1d585bc8253132c1e08128833f018418b403b85a6041a00bc5cf056616842d18017033e132a012c41105d1001e24281f0800b007c0d887eb0422001c462801f03621fac00280250b3a00ec2328394804b001c462801f0362091400388c5003e06c43f588a10c79001e0fd8005004a001c59c898d0c060a8400f81b10fd62f1431e42a1854216740ad801f0362001411782ce800f007c0d887eb0422001c4ff85c501ce0e54150859d003e06c411d85410a75001e32d801f03620a842ce87eb000a00940fd800709be13a4117856908ea11c440a8602800f0a8400385b089d3182c00281fb0cbe086c00f81b10fd6088412684e90ac916c600f81b10b3a153c305800503f616c416982e1043e197a003c417000d0a8600f81b105421fac35f801f03620a8429dc7eb0ac90a8600f81b1000a14fc2a1865100760e52108c6650d85007e31e80050c2a2ce4357861d003e02dc308401f800a001c012861516720844301835b054218d400f859d0b6e27fc29d81e28d5f1abc0034615800e185430e86af8b6e27fc15086350fd6024c19586ae8c2b16dc4ff801f0b3a0a8431a80070c2a173c36180890cb518561f78007054218d442c860306b62abc5d788c48b6f1abc00382a10c6a1fac2db8b39092e25ac1f7865b0c3a10343f745b79742180c002800706b60a842e48635086a16dc308888113c218722dbcba10c06001c1ad82a103c618d200fc0070c7a16dc00f82a10c6a2e8430185d515222d8c30e401f83f6001400f8831118a0a8431a85b71742180c0a0855b08ea125c31e861510ce001a2dbc1fb000a007c41888c5054218d42db839504c6003c42384970c7a1854003860308ea05044ff855710cd211e0fd8005003e20c42db8817072920c624e88308b6f16dc4ff482f8922259a2dbc65b0baa28ec30e8005000e23141508635004a07ec2db8603092211c426f837b11ee1b0a150c007105e187432d884717421abc30182a10c79211e32d80070c1607ec4ff821f0d5e0b4c2c3884e905f09740028b8a8fd71fac31e482d884222aa40ac47d0c791fae00383db0cb5199629f884b0d7e19942ce46bf94fe11d41108005003e07ec35f860308fe20bc30846bf8442001400f81fb0d7e27ec30846bf800a1194119839515d2197a332c0051096214c12282cf84760b3c32f4631899e1f7a313c5d313a5165e1f38a7e8adf1d7c3cd87bb14821e3a21ec267001d0f5e13889a2877b238c3cd43b189ee24a20acc15903010e26318874b03ca1cd2054c5e7015206920a7c8c7173613ec1c440fb8b021ca203cc40d0e51008e007826704a201e41168491102e008c3c987eb15d5008e011840b17662802054c3b7008a076a011c02300f2124440b80fb01521d8407e842f07d21dca054c0a90eea124403c896b07b213dc2e489b1096210f2054c0a901f7003c13480230dd2124411686df00f2189c371889116de259a054c00f04a2124440b83df01521c8c2ae809312821d4a054c3df00f223b2011c491102e003c12880a90046053c2d48a01133224d407d805f06be11ac1b0c4df102903ee0898317136a0a3415880c48153003c1288491102e01e459080a90822) (ReplayFast.packedGroup 6 0x10fc2768721132e24d41108add02f503d642387090e96219c1ba8743092217544d48575154603d437782210e42204c4cb8add041e04f452483d4911b09744cf48678ce621362ea8a3a8ce7211c38486730e72027c3a5881d125d211e1ba809f045a1d2c3a188338a8a008a3a3c251001d19ce3a0809f0ce61d2a09ac10f02691cfe506835c8e7b17243f4437586ea1d021eac1f10e8d0dd63a2873b0e7a25d439f435d87c60d6c2ac83d506ba02441ba4443893a110a418c27107de268a40ec9f50e9520562428a7e867b0bf4129833c858b0b14405c12d00b11fe62a38a8889cf151c27346138a92184a0f7c54703dd1fc61ef8430814b105c0524603951e2c4a1c5c585071502260448602812f157404b43c18a820f02091c5550245050e2ad81428a03140425343ed8dce1c0c1f6877082ef049c0bb47eb80c201742148b408fab1e3c3cd840d0f010bfe3b185590ed503de5cf87ba803f172c17f85b90b7a141c180801e8107020c07b47cb8e6a1e043738a910ee11f2642e88da8f83288c5808af907a623c404986d68e9b1cac36e87ef0eed1bc6210872705c21d42369cb6700b11b0e4f789ec817300ac05c46bf810a2b6a357c3ef0af1167e1fe8968845708ac0ee891a856b274c15a818d0996167a349c3ef10351a061f7857686c7090c1b1467d81e62e5233dc8e707de021455546658f2a29c43ce465f8f921514523465b97561e02329c7a70a8a1eea0fdc1fb0da21c1c11c87228c8f1cd450f87070fa61c8a03cc72b00f21c9a31ec3ef04e21052305c46d02e2149a2e7c25b082916ce13387ca8b371d6c2c287608b1b027c192450d84e22a72284c5bd10be1434279c30b00090c9650383250f650d0624b896a866f0cdc36a8bb10d9d0cde19b823d04721bc219bc70b04861baa192c58b0f1d08462838509000907ee5af8b5b0e1505d63b085550ea104ae01e850111de03cc21481b10d260e9c489409f86f60cdc04f8491025605d439f87450e7a25d43a04175813e12740ba84f303f6084438841fb89e6027c248849d02ea2c340ba809f093a04ac27983410b9e0c9452a81fb0b1a18d43fb840b11e20f641f1859a8b1b0d6c18787f9081625bc32583db0db907ee0ba809f093a04ac27983410b9e0c9452a858d03f5166e36f86cd14ae038c367458d93aa0f6c1f186dc8257027c24e81750b9e039c0954325864a13ce2e780e6815702ac36644d795921c3a213cb4d021a2ea427e87fe87531dec480877c86e3038c3a9432586f6027c248849d14460cdc33d8337013e124424e8175064a0cdc04f849d06e20cdc04f8491093a05d45a58337013e12741d487230e0e1bb407187208753027c24e833706b610d40f186f70dde1f543754325864a1d0a1a0c3710ef104ae0958768866f173c305842a862713843e841fb8e3e1e9c3a6876101c61c12095c70d0e761bcc071874e813f173c2ba8221013e0cdc20f86530b460b04147812b0c8e130c2588175068207ec1898ae686e31c3c27986f486270c4c38586f10e721524532431385b61c2418986ee8683027c2e78653025615d419b841f0b460b042b983ef04e6081c11084d7098612c40ba8341148a1de43d3893d0ed22cdc0ed85b3015213dc325879e86830d041b886cd0dee1be438286f30dea103459b81db0b6602a427b864b0df90dc609583710e3e1c3c3898a350d9e1c3459b81db0b6602a427b864b0e2d0dc62d1828f0c8e1524090890301ea111a1a0c977086e1ed459b84f712b22e7405441fb868216a450081fb06e20ea421384f38e7a038c3a84427868221321d4c793109e1de21b8c711020e1c3a189c5490242240c07a867c83f70dc437c40f58dde121c39d409f866e107c2e786530b460b0432387e909e60c4c261858d0ae60f64585812b1026035406781750b36280421381fb00b2027c2a480f5075225dc31e43a987522e9a31ec9990a7913ce2e7857307b22c2c329812b0c8e1fa44098337083e168c16084c302ea06c41a086350c7a13dc4bb8a2309e6288c383872d0a9214f2279c341102614f432d854909e5196e3878713146a195e3f786ce8ca70cdc328c4d7099518f62dd80f30b7118d6002842909fe1ff22d9c9cf0fed0e3e07985ba86830d043a3858f0f150e2e1738abe866f173c2cf85a101b610145b6804682eb173c24b84cf071e15d42cf85a101b6068c19b804707160e1c4bd81750a51166e38f86cf0e221c3c5568706871f133c24b85cf0b3e0e3c5b541b9838e06e429041bd970e06f422a457b8b960d3a2b7c05d0d0113d63758543146228bc110854f0dee13d4377807705fa1be451b87030a22251227ac6f9145e28c437582410d9a1bd41ee86f70a9e13d435b45158dfe12cc37d4511821a13f43ff821889eb022c4a044f3948a07ea26dc0f3085106f60de81a103b512960ed852288ef136c5ed4385870a14a21a2c13d12690c9e045832a85930eac21442b1892e1812145ca010b65082e2608a2a83c3052c2498ba2839709644c8419f893a028c36486890ca62c643f4825b0f7617543b980290ec21e0c14f819f0f4e072c3d78a2d06b611e40f041cb82fe23643da419f8fd21e742ea876101fa2c643dd829f093a096c0518029033e072c09386568397072c0c0419f8482089c11c87b90e6e1d842ea87e882f704f409c415980be067a072c4c1098a))))) (q (q (q (ReplayFast.packedGroup 6 0x101c26c83c908b113b6276870b0d9e1c6c3838b8d0dd6255438644ed84e613b430d870e8c8f155c03b461b976a1b3c383871f08121c4a276c7070e2e1b3c3868a910e1d135e497871e88cf1c1c38684d70dd5118e27b835f1159111e5aa86cf04621c1a1e6c55902820f34233431382120164345818b07422ca400280ef06290bee22f8aa3135211d42488977084e004417d86fd0dfe1bcc37a83130e090bee22f8aa3084e12444bb84750b1a0cb42a282fb0f52111c46f8595022e243c38c42fb88be2a8c248881f07b211d423182fb03e21c7a17dc45f1546124421b881f07b2118c3d787730f060d6c4bb84ed05f62a3409e884689db1e0c3d7884501162a4a231ca2d08ea163423187950ef628cc27685af05a6211404589410f1113b60f8871688c7118c276861b03e21c3a276c4e1154d118e2708b5088bf1cb439884630baa117c248883f10721bb43928707090e07c2231c72d0a8a10dc276846304e6008c22f456792ea1c9a279c4fd09e616f2298c0270e7d118e27687230b1a0cb4133846289db117c2c68591001e191a22fc7270e561c9439789750e5110de1cb872d01460cb4392843704de09c413487230dda27942438a82886f0e5c392872d0e6210dc4cf872f08f21a042e4845e88c71f4c383445f8e6e0c4c393439787de1634196825d14aa207c4cf85790b9225dc23a849d005619ec1c3845f072e1d643ad876109c21f443a8445f87de09742bc8475168e1c5c3e8870e872f163419687d2870f1d3c3e9870c865b0414433432985ca26ea0d9c4630366117a15fc24f15290416463810506b6164415f832d12e62f9a15fc3db06590a5e2ea8a5500da127405c4105872e164415f8a1f052e13dc501855709be04145dc858d0b560ca446342978b2204145dc82bf143e0a5c50184ed0baa2c3c1c3832c89db164414b810517721244258851f075a13b428ac3ef10b113b62c88a030e420cb42c8886707d214c45f342f984e613b214bc591020a2ee424884b10b92147c196853b01ea0a5c17c8bb5112e1454390453b8b9214241ce86148a2b08842c881051772124415f8a1f052e0be440b8803161d04161968105161e164415f8a1f0a76214a082c32d0a76219c19685910a2a13dc501853f078229fc08288c68a2b0cb428a84b10b2214ec2b38a030b9a2024069884a8acf16445f3853b0a2a1644258884b01a6076429183ad0a6114ee1f388668a2b164424980d308ea14ea287c3e10acd0c6e2488aa2857f164415f8a0310ce143c28a80d3063619e23d0c55513710c6e248831b08d6231c2c882bf140615544338351065a0ca4320c3db079d143e18d8438857f231c43384b10b221904187830d000a0afc5dc83e10a1e212a320c4b1057e16445f38325118e0c6c4338bb907c20434587832d07fa24bc17c80990c811d0e249814b08e119e64208bb88637231c2c884f71406137c18d46418a2a034c450450f89f2164421c80d2896713ec2878470820b212c1108104876b2f045e743978f3e12cc3d44297852e09e42c88be7072b151c48e42bf8922172415f84f7176620f428f830f073a2e821c3ca4117cd0c6e47b832c85db0e1c1db410597821e7c24486fb0f4212e425d86b50c8219e42a7832d0afa16441948105080616bc2d585e505a620dc176899d143d04162c8839701a60f841948555065a15f425885af0b56137c2168395075a0c6c08283c108ea1d5c0ec8522872f0f841cb432d91b61e4a194c41711c5034e11083b50e86145445588c5177208cc50f88d101a620d4442821681a7234406987430a2a23145dc8233143e0ed4455892109f608842588965065a0ca454a48e391b628a2194c54b06522caa196c3b51156034c110832d152923463a188c51772244446388d114c5236e259879691a3088406983b50e8622ac4628bb90a2a08cc50f854f07ba1afc54a82b913d6085c16982fd140619944e648c78efa12cc3bc48c591560ed406983c5017122ae3a180d3076a145417c823f17721754110868090cf1db42598768902717542764743876a034c11087030e861c7411f8bb90baa1a023a1c70301a61d0c50f823301722ee23a5c08b0f021e6c56b89408e871dc406983b50f4a0f145dc83c10f350f162ea8a54876b034c11083b50e061d7c122823717720e4438e43b581a6088428a83c5076a1d5a1e2c51501a60884259875b076b091411b8bb905f20e46015867a81a70e4428a872104862c3c3a18a1f07221c8428a823d05f209245dc82210962175440f84ed07b2034c422808b076a12cc3d4877d0e961db21dac3910a2a1c841248bb9047a1d0c50f85d50ed20884276879f05f212c406988450116207c1ec874b0ef10be65c8871481a70be417d80050baa034c40f43918e86287c11084b10e061b9c11e824304921c743af8bb90baa215c409896505f6034e0698867121a2a8453e8329076a0f141e38a8b0721219e4f58847813a2042069c5d50572075c06988fe90271d0c50f87030dce09245dc823d0e3a211404582430ebe17543b8885707b2088400787ad0f021d2e1ad8a928e871d0c38182310dcd1d0e28a82310e431b8c25986de869f173427b834e837313dc2458a670b9a21d40dc849a8ce703a406243d58a8629fa1bac3990a4507be08b81ee82f70e8c26d40f58ce6027c1ba80f5091a219c42387090baa) (q (ReplayFast.packedGroup 6 0xbc026802d0062001c322813b00ca1a9424086b880cb0124025802f009a00b401880070c8a0f6440f869902821a54112806900ca1a94240816a82771a940f681190d420584024804b005e01340168031000e19145c9847b053504660ad831903fa1a5408c822104860e44346411983fa1a54003815b09d60c8c147829305a61a74053869905c21b242e485bd0b76230c16440a7921a29dc087815700c206fc1814007814e001c360802f00620124025804d005a2e4c2428541089d001e01780310092012c026802d014e2e4c0038117023204ec14a41198922088401780310092012c026802d014e2e4c08c815f0352003c34a4119800e045c034806502ce04f4110857907b20194035846f06a20db435240a7814e1b0408c822d0d2a088411b88cf0baa1a8208cc119030608b434a809f0d8a258435082bd853e13aa08cc09f0d8a1234033806b12d61ab435883d907fa10ca053c6a50912001c08b8295000e08fc4058694806f04643584007805e0134018804b005a012401b8649014e1a5415e86c106fe1b1400386b5057a1b041e282bd0d82029c34a823f06fe1b14245806900ca198c36484f7147a11b21bfc0a70d2a0af4360823f005e0134018804b005a01240cb8b930242121414a42bd857a0df604f86c4857b029c24886a90d2a07f4350806d0d1a0af449a813d15461a64049855d02710af6110823d133e1a320fec29f046e13aa053c0a70d82027c1be40a7805e00c4024804b009a00b415e8b9303fa1b1429f80a710290af60fe86c5014e2604599865883fb07f4053837e83fb088412281fd057a1a821bfc8a10d49029e13d86b081230cb42c9403781221b1401b80a707ae0dfc22386c10a7e113e358827b14fd111e131875b0af2060e1ec86b103061b221bfc3c506fe1b021ebc0910d8a1a841bf86c10a7e09142b183c589121a921bec37d0d890dfe04886c5014e0df6026804b009200c4016802f004608b42a28b92836f17c433940a7814e1a54026804b009200c4016802f14d22e4c01b81a9027a29220d4c12100d201940b3813b890e1a92053c15b0cfe029c09d81a90dfd067e26086fe814f056c33f80370522114425484ad0a06047a048c0910d6a00dc26480a7033e04cc43c419f89c611dc264845315ea0dfc2658a0e814f056c01b80910d6a1324271867f0dfd024601b815b013e1b042a084850122174c35082450ac5024627784c30952129c290851f13e606dc1be81db06ce189a01bc19f078a0244110803702b609141248233047e1a8434686990d2a0af446681fd124204dc44f80a708d20a721e2c037033e1ac413d8af083db1ac41ed86a8812302440cfc4910d81024601780310092012c026802d006e22645c94037891a1b0435280370122067a01bc48d0d82092401b868c833f22843604037806e12343608221048a08cc35086991242227c053c4730a0a086a01bc6a5091a11d41a886c1006e02461f386b0806f0194035836c8013002401b80a707ad002604f89f7114600dc05380090ec21eec26b8037093a029c43d8090814f1e7401b83ef0f061ba40f68761014e1c7c04f819f0f76022439b40a7806e10f40534397886a1de21b5cb9d0cf90da60f584470dda089c36643458ea610fc39441ef892620220f6c9a9006d06be1e0877282a7054c5838218835b16ac2d686f10afd03fe0318061023d02463c1879d1402211a01bc0370e3e1e743b9878301fe08b404840ff813e1eec01b871f0ca6008c053c79d0ee61e0c048c7af12ea1e4201bc705014e1ed404f87bb006e1e9c46081f0806f029c04f858d092e00dc2588091087e06b2048c44f0f7500de24b809f0f76151c38280370dd208f40f58773004e1e743c183db0d921a240d6843f0ec203f414f886f0d0606bc07f87af145a120403b8697012103fe11e80fd10de0a7c34181af004e0f6c39080ff068e058c1b4880d012106b638280370dd208f43c187730e6e2664548809303ba1ebc1a2820e81ff123430d8934814f07bc0f587050ee600dc37480270f3a1e0c1ed81ed0982082c5be867f068e0dac24086ff0f5d01ee2488a48806706b42a484bd097e00cc2f6860901fe0a7c03d80a7000107be3b987830e0a00dc37488c103da009c3ce83db06da0eb40f784b114021dcc3c181ed006e1ba43ce83db0d1e1cdc1cb849109de2a8c33c84a8872f1e743b9878307b623c43d741ef8e0a23043d381ef11be1eba0f7c705024200dc374823d0ee6009c24888b3149107b61a8835b105e1eba048c29f06c6276c048809303d900de3b983970e6e0fbc05c871f013e07bc220803683df0e5c39b80b90e3e1c14112809f0f7607743d3849700da1d8414f83c50b1a270c3dd81ef08a90f163d3849700da1d841cb873701721c7c04f87bb0416045c028439784ba00ac52a8835078a19ec04f8497133e146c3dd8397145a219c50a489b86f208b44b0827290cf01640c583a50c3a219a443c0eb01890e9625484ad074a0dca433c9d906070a141828303000917764278774811b024404685dc90b3018402e8429110d211e37483df16e921062068430906b0974357445788ae043c51c475b84c6226a33dc2690cf51cfe52e85628e43123422946ff89de12a2375c40d0ea50f8e1ad83e30d1d19e65cc88710a45186e09e898308a904ce26582c3099604cc10184cb0266) (ReplayFast.packedGroup 6 0x16a41a288a300a6125c3c285dd106a15fa029c053045a1c4407c815d892e0992029c0530db502de33f881880a71e241a2815d0e2202dc37b83190b52154c228807701ea014c0bd878b087613843b284810fa21dd20bdc4c110cd014e2a983190e5215fc029415d86320d142d484970f0a03f405b86f704861e3c0ae81bd0e51057637b825110f62d9c0ae83d90eca022c5c740b7868a16a445180b704b61dd43c2884f05a621ac02c40b7816e03e45b0871081f31b6c39487f30ee901f62af804902f61b6c07c807d03ea1e3c0dec0890ee905ee0bd86930f1105ee5b886f703ea1d4c03e800901f20b842ab81410c4a1c4424b889681f303e404f878e81f31ca44d284970c0a1c4424b807d001207d43a989df096206f203ec77503ea1d4c04f878f05321324149878506d61b6c07e84970aea08844b583d902f61e2c31d880f0e52269415886f70e221d9445d868301f218a4198807d039e07f40eb81f3080224fa264c0f5162e13cc2dc436b892e0fbc4b54299853212341b5883c875f1a1437b42998f120a6424b896b0e521d941d5c77515220fbc36d429988160a6407a8377860e16ec1d588e10a9a03c407687da8533269437b878503ea1d4c31d809f092e25ac158878f14860f64388833705261b6c07e80f90c521a0c1bb84310eca0a641d7822282f713040bd8890807b00f4477417b89e216ec0bd84a688af206c4de84c907770eec22b403d86d600f2275c0390db50d162af804883eb125c2ba826f0db60c641a281f50f121d94548877483eb123441c81f5119e09bc36d87290e221dd44e489348993123449a438180c2017421441d38702129a099c4c903a604cc34d8a0e83a71324245819709de067c253867f03360e6426581d309d6018a281cbe108a913ae27585a487bb0f743db44eb8d360ada1eeca2707e502be118897e80d7133c035407581fa090c1b18075015d0b3e24b83dc84db09b416742b18b920ac2273c54512ea1e1a26cc6db081a1b7226bc7250dae1d9c407874e89a70ba43ac447b88f61f0425fc3db0dad12f639a85470e0d12ee3b885450ed112e63cd85450f2511de2a386cf08ee1c3a054c5c90ffa02a41ce81a4895f1e7c2a287ac894b00ac33d447b87be1f0223bca350cdd11ce3b2840d0ecd0d762e3835d09b2101c45e412982520162237c06109fa1292236c02b1555118e042846288d3021412784639162016222dc79b0a8e1c4a228c78f0a8e1c42227c503095d111e030805d174d10ce38981a98e0e06a438741c9885200140e485bc88331514396854504d21b7c3bc879311721e1a132c05902a224d2098c08504ca04c410044158a522dac35d83b6828f051c02c4353869a0d4a1eec81715461c4c38786cf0e0e28d43f743d78dc21e2445c872e878b0f143b343d18ec612043bd43c589021e521cbcbb50b9213dc2318bd50736182a0a3c14712690e4602084d303420d2a1bfc49912610df65f18a7c85430c34150436d810e2b3a1aec5c710421684202836686af021c20f435389a2116a191c9cf00090c5e36f83e50ef10a9620c87ac84131ec438c82290e6107ce25d84b903ad042e3cc877f081a1e3204bca2f0e022d143994095905a1d52044c78501121d4a006c8890ea100061f786d70dba188c0ee854707b614f41a983571282025c04a854703ba213c0da8209040a17ac000810b0a5e07cc152800c861f1e243c28765052e0f6c1ad868f0db50af61cb877a815710d45e6408d83fa075a00dc35b01562a44449843b0dc5001e00d800701190aee00d80070a6100ce00d800700650a6e003801b06b90a660038ba4852b001c00d829884f7006c0038836809f006c02740018036000212fc01b0bb1088e00d80070f9d081600d80070be507f6003801b0bdd07b600385de83af001c2f241c5800e006c27341a988121b3a0cac7550dd61d420c1c61701e906063af870313961e920bccbb714b61bea0b5c0ed0591059e4088a77061e02720afcaf70e9104ee25783a3070501a6034881c80d7174c34d848b06ce2dac2d381d709950076249814b08721f340e584fa803719a4336801b003a19d41ed867100d60f42092c47d07ce2932059c13104be076424c8b67030205e409282051606071401480b30bf1049624c813105760d2a035c40d0ce901a64fa858f0f1d019e51a871280cb062c02c404d80ba017c18183168097174c2fe4049813e1e32018c5e70736149a017c06f01e900b621e8710803326a43aa400b800e002c00c87dc800f1aa4024804b005e01340168031000e191435686b112ea1a92003c0690b52001c34880650d82125403386950306209a033c0650d82001c34880670d32173c03485a90305019e03485a9000e1a4403286c100ce1a8413681830829019e034806b0d8a019c170822310dd01ae032809f0d8101a6003869100ca1b04033806b0d921ac409286c50b86143434686a900d21fc2092c1250d421b2403286c1176a019436080070d22088413382bd0d29049636480650d82001c31c86908233094c0f04069881a1ab2032c6b104f61aa435686b100ce01ac4204037832a049402c400780ca1b04354800707ba1ac2003c6a9006e019436080690d2a150c00340698d9201a44e286c480d30194360853f000f0124025802f009a00b401880070c8a11fc227406586fa046435080490096))) (q (ReplayFast.packedGroup 6 0x87a109c4f709162452102c95909ee20f43a183a7054108065988bd683eb1e7c34082690c261c5a0f9c26b13a107c619d851d067d00a62be85ab0cca25741fe8028839f00242be854703d609e403b8443133507363a8874f0eb225d43aa41c98e9e1d643aa800712ea1d420dec751036f25d43a741b395221e7a0c4cb8906bd05f625488710a4900ce12b82f10066086410b82ab0ce62c440c4815682f717240d8838f0c6905b634286d482d717241bb8bd882d316bc2d582d309be17fc07bc53700b1029e2ea888e80ab1e6c02a86e7014e0fa43b840a78f0203dc3d680a715961eec20b8b2d079d058e193831481ef03dc39a813f8922099207bc20700aa029c1de4055906204fc446884d01ee02e439a80a70f76155c02a40f789221e0405387bb00da03dc083878e827f029c3c0879b0ee20f6c5ab411b837e278a080c10f02ad00d6486820101b22adc17982cd006a141c0ce8373095902be1838536814f1e6c3b8878107b61f544bc80a717061c743c085c9107a0b4c39e850d0cc1029e05385c9015e04045d9883d176a2cfc19789ce820317243d68575154609bc3e540af814e1e6c3b8878107b61f544bc80a989ee2ecc1c080a8814f1e6c3b8878107b61f542488978811b172441e406f803e0234044840b00de098c2ea89851026058451d80a716b2031c17d855b02821ef4004800b01ea07944c584df0b7e0b4c05784d90db101be0338089081628042e582d901ea007c080832d00dd04060338089081628042e582d901ea077c01c801f011a09b40538bb3087e031c511807906d210ec0a0897f05a616fc26f83cd07a2118200fc0890816007c5004089802a17245004071819e19ca011c023001d00562058a01011203d400a8079032a046c0538bb30d0a031a011c22d0832008a00ac0710c0a019c0388605081628045ec8ad901ea001c2b9811b14aa0cdc10380a7032a151c00a89030ece029c52a86dd004e1ddc0038a010c0a0cdc2ba81950242291431782d30542084c18f84fd039a058c43a829b018d00561ec80750826103c08088490ec60b5c01380148237102c50084c90fd201e4038819504f20b542ba822104e229ac080c0750c021b6207cc59108ee116a063c79500ea1dea053c6f900ea1bd2046c7970efa01d6206800680e3280403885910816001c2c0840d07fa125c448865b0121005600a8074811316f42dc830b09fa072203dc509140101c650084910f2a01c43ca840b087622443cb407188ea1ddc20585b909be1f44239405394c209c408e403183b2124c018846a80a30c04080404995a22bb201fc40509960adc0638b96802b17d4102400b8b961f6416c816b0af5001e029809f0f1e001c38880150ea6002c2c68be70fa5002e00586f7000e1c4400a875300a61e1c090809f0f1e00fc2e484f10b7617ec07a830700a21ca200ac007002a1c42003c03f000e13ac01f80070eca01ec3c48775084e2a44394400780f61e240298787007e1724024878500161bdc31d87530eca0224394885704a20f6404686db0eea15641ad802701fa090c21a807106c61a5c47c81b30236001a046c00b0949022604480f500f61e2400583ae81131d9403d8789007e172413c84c906ee1dd43948a910756222c36d407b80a61e1c04f88330f1d0126029800b0dee1e1c2438764807f00a43c2403384ae219417881b712d900a62af80290092228a014c00b0dee014c3c3802901ea00cc388801506e100ce00480530f0e157c024878f0a8a008c3c48553005203d400586f70c7600cc3a982e90c7e04fc421841b083a1004201808c8067002402987870abe01243c7854500461e242a985d510aa1d943ba8a0107b22352014c55f00921e3c02987870a8a002c01485d514761b6c00a871100460a9c3ba80890e520bc405340158eca002c37b85d514761b6c01380530f0e121c2af80490f1e151431d8121047a00541a4816902da00fc09e803311be01ec3c440ad8a8a26da00ac00b0dee014c3c38765090e157c02480150f1d00a62af80490f1e014c3c3875300521c4414f80f9015a23643c540f98ea6014c3c3854500161bdc1158728815b157c02480290ea61c443c787d30962219a03ec417115d00a6004855f00921e3c02987870a8a008c3c4807d00521e2a03ec00b0dee014c3c384e1170a1fec394402980a61e1c2af80490f1e151400480230f12154c5008b7b00b100560f8878a8017002c41886da801700a44c280290fd21c4407c87890e52156c11380530f0e1d9423c878507d2028c03e809f13521e3c3a9840108061dd435580fd11ca0b7416f80150662002c05640f980521e140518917107e218c38887530e521dd435584090aba00241d888e4805b16cc02c402981f21c44051802904ce00b424e817d00b100b63ba80f90e2200b439483450f1e2e0c044ca01061e0222016c02d01f31dd407c878910c61ca404f85d50b9202243c740f98eea156402987870f0a027c2ea85c90ea6002445187f30e52213c12d82d30eca085c23c835b027a113203ec07d11021b6c04f849d13521fa43c785730ea61ca43ba83d901121e1407e880f11d2132203ec07d0e22027c2ea85c90f1e1d4c4ae800880fb2614133849d0baa17245f286af0f0a1d4c50083d911da1b6a029c07d00a617543a940a586a20292029c07d00a6172400440538632) (q (ReplayFast.packedGroup 6 0xc6400f858d0052027c02a832d00de01b43bb80170fa61c3c42e876301721b641f4892280db01b400bc09f00aa007c00a8441065a151418c858d0abe005c14c800717060a7a036c015063201b404f805500de007c220832d000216340148767070e02e423d406d802a01b40008029144611e41ad800712ea234a036c001013e01540148a2300fa031c3ca806d14a20022036c09f00aa00043bd80150882007c2c68029000e17241eb83fd03e9005600080290abe005c14c80150f3e1dec3ca834107de0f5a00ac007002a1de43c989750ed1005604f80550632157c00b82990b920054000802906820f641f787c1013e015418c85c9002a2174491401780660c6400b404387ae1dea00bc0010052007c2c6806f0c0500364d880068003003400084b1002e12340148503126a111c0aa40178002007c196803280030004246800d002e00a4036807b000e027c02a8043005624d4223811b02aa126c281834b0a2622b41af805f02b20284046808301960354144408d803e1634014807d01f20a7a036c007013e0154000848d00da25841ec82cf005201f42a389b10dba02343b340018002001a03dc51505f1010e1a780428003007c2c68017013e2af402a8593013e01542488017001a00a403e89f907fa1c4c37c81dd02420894000806d0ff21d52000c09f00aa005c1fe8713005201f400f858d0fa61d541a785d512c2002403d83d90aae000442e4017802e01540148022817f1b3445c86f4811b01bc5048776801b10f44d480bf0c7a00a403e809f00aa1254046857301120f640fd801f0b1a010c004800d086600a40218999001218f403e81dd01ca04f44c683510f42001a05fc02900fa18f404f8055003e163407c8007012b0cb414f408d800e18f4014807d092a17240048935027a266404680950eed02360fd81a903ba039203dc40b00f5010e24884f71766172458b86150a7606945da8527074e05c4238401f8052023426f8007003e07040ae80091332161c0d6401f808601644d68b11019e1124021805900aa007c0038581162202fc345836f07ed0396351820f0d7a1d42000c0010655023602180f68003160404980010d9d010e02c81690506221c02183a501ca023417b81c1114605a400380bf100a0dbc50083f6811b05a414180eb005202341c1813b112205620b4c2d30052001c02c818b02d220ec30e84df153200244cc8587051505a602c85b7031a062c00381691532141c09d889082d3015400f8581005200244cc8b7a82bb170c15a408d8422108a038c4b90cb612bc27384ba805302340144065822601c44da4029805200ce04f8054805300a412b80a70052057410389a900660bea014c02902ba01940448a2d065a164400480070b0e16ac332865f0b3d01962c8806510ce00a4032891f0012001c2c384b1053d01961288065098a0abc335406580b2019430e8b29024a2112014c591005213044338059025a082a014c00902ba00a43cb87950112127a014c49700520944369402982ba28b40048007082205a401481c882d3001c2c3816882bb057418d80070012161c0b58747123e0a7e4d885950e260a7c3aa416b89620c4c19640338baa00ca046c307011a05aa14dc0f50e910a6600487b8852717144a8422b89e2171411585ba84f3150c27440a58116029200ec375094d001e003878d0f8a0074003878d0f8a01fc3c2827906f60a4c3a9403f880e00fa149c565100e1c44003878d048a091c37b80370db5031606780c484ff086c03f8a0114d908361068a12803b00743c74279800e1e342a085430f0e0b143884125860601c6038828c803b212c092801d0dee001c3c68787090a2cf2139c7c514fd0076003878d024a1bdc12486db003a08d61108462824b001c3c2801d0f1a1d941398729046a1b6c098812484e700743c280070f1a1d941bf812587821e1a00ec0070f1a1c4411d823f0452090437b86db000e1e1439487530f1a1d94092878907820072092c785000e1e34092876484e30f9c454401d803a1e1a137c7c5109509b60388284842f0c1c27e82c90ffe03b410b42678f8a15920ddc4b113621ca207dc05b02620efa018c4f7006101f6392872b0e5201f42b3872e80fb01e404f8735004601f439b899901f60d840dd40fb813e1cd407d826680fb09b407d807d0b922ed427b864f04e509b607d809f09f61cd40dd826788be08b62488a490236259c0c488008377124407d807d045a226c1dd887481f71cac04f80fb0e6a0ff400340fb9352027c39a806f00fa1b4407d83e90e4903ee03e86d111da1c8a03ec0fb0376172424887370e561cbc03e872481f70fbc07d857883771c940dd83ef0ae6125c28a872f0e560fbc445870714761c8c21b82670e6e2244394840b0a561c9c134c35b0c81099e28a872f0e5601f603e87268377027c39a40fb84d21c1c1378723013e1cd407d8729053e12f4411872a81cf039c133898f0ca2132c0d181bb107a1eac3f687b1087609ac41e87ab1552137c3b78b6b08ea1f443bf41bb899606740d18651080e039c133898f04da06ec278829c84db0a84135cb1b0fed06ee3d886510e921d7418881bb000a03cc4ac826b00922dac24c8afe84d71eac21d8b230e361d240ef86cb0f1906ee1db81ba84cf25344a5422b86160c2400284fd09861fdc1d184ab04fe168210bc533117e) (ReplayFast.packedGroup 6 0x1edc45188ef0f8a0082011c7c514c5008648387ac803300043db800f0dce1d7c12389370f01005627b8742802313fc002400f80022a941bf8a5c8017049c010400988fa1c32000c0110032098c007800712be0f6404f805500de0a5c0b0800100121b843ca877b095e1fbc03e80590c42043c4ab890c8013004400c8263001e002c5168009000e205c23a809f00aa01bc01482970baa26140b08015000203d401186370ef21ddc37a82bd0cb6185c060807d0a7a18fc22281e703d218840eb813d04be0d5422640238016002400380110032257c1ec89d50051002e008801904c6003c014829702c2109c03e8023001606cc36f402380220064213807d04c6003c013400b813e01540088019052e109c131800f12be0f640378b01013e01542a280110032109c03e8263001e005400080f50156002a00cc019002200b431c88630ba2002403e802300a900b600c809f00aa01bc0088491154601f44b083d90baa145401686570e1d00b604f8055005a00640088491154608b41968001005d00b600885d50059008e0378022805b004400c848d08ad006604f855f005a0a6400c8427002100662af802d053201f4013801900aa01bc008855f005a0a6401c847a805b00640038015000203d4016807d05ce027c02a8a3714e500b604f801104ae10942d4800101ea17543f480a7158d00660038033005a00443ca87770f2e28ec36e80350ab200a4008831900320aec37c403580220c641e280190df100ce2ea8010805b00a400887950eee070451d80550dba01bc32540298ec61d9c04f8029027e0044426802d05fe0154008802904ae005400080f5006612ec2138ac700b218840878007121a0ff446e4033802210fc014402d93520042014c0750022005400080f500fa15740168039005100b603e80530dae024c4a1800680532524004402780161dea011c0010305005600080f50b1e001a008c011002a008c39e80288047027c02a8011092200542e48515007a009c00383fd0046000456c80f50b0601f403d84d701f20e5c0828598803f290400340158046027c02a800101ea007c00a8011003e00242ab807d000203d4013809f00aa124441a855502ea2d2437a401f8012004400f855710c601f200fc01110c6002404f802d00a9004604f8011003d00b600080f500de1aca00fc01f00120154037806c803f1094004401580ee151c037802300021972008c01107de008c013801f0391004604f8055004e001c1fe85c90046000456c80f50b060d0448f8011002a0cb42cc40118046009c0088a55003d008e01680350b1a008c0008043001228b457180890065010e5c18023004e01c4021802300e201f40418007011a002a038c035013e015404182b1065a008c013800707fa1634038805902ce043c48c890c8107027c041408d80fa009c00080f5153e02fc45c816c806b027c016800101060054128805902ce043c01a408380aa01bc0118a2d001201b600080f5004e134c0038025037900b633d8085005a00aa029c3df097d008e007809f00aa09440114029892202a2013c777013e000407a8755010600a402986f901460474128871301c61e4c24b826500aa00a43aa8053000203d404180a30eee0474128806f0f2a009c2ac806c81071d5400080f5010600243bb8555013e015403782e881072ed43bb8795013e015403780830b9215da041c3d916e5014e029808280db2de4004405380da1ddc000825b00a5020e04f805500de000407a8755093a1ddc03687950ab215d42e4800905b624ca036c09f00da125401480a300aa01bc39e896b07b21d32036c777000203d40048555013e01540378b788053027c36e8755000203d402a83ef00da1be40148795094a1c4c22d8237010601f412e837914e9020e1f7800101ea12444b58647001101b641886dc80531b7402a83ef08ba000407a8029094a1c4c3bb806f0ab217240e74029800229545304027803e1ddc3ca86f90ece1b742ac83c50c96102c03780550b8622442ed892c803f001c00080f5003e1c5c04f8a3700a9007e00f870f000203d404f87c900a9007e003840d0ab209a420686d7013e0f7c07e885b00a900460e680068017002c00080f50eee1bd404f89a9170620c402a87510e1e2d6c40186d88017081c0058011002b000444884f102f50046005815b0002081c2e580390db208c427885bb05a6187a005c0330eee05040ad800101ea156c103877d0ec60f44005870f01721b64118880f07d2009c45a8015141a004200ac1e5011e083a008c1fd0c0e05040c9400b887605040ad855b000203d40f28207044a04e44bf898915f6078c0a180df00720d640fe86d90c0e009c0c940018abe00a403e801f0002288c008806d00161dec3be86f502820f441d482990af6137c4c5400b80da175404f805500de0044014807d0002002c37e8a3b0de60f8c366400b802a01b42ea8001005201f40058a3b0dc2006e45c8006801701b42ea8011005201f40008a23003e28ec005801b0dad002e014807d028226cc0054015802200a403e8001003e1ddc3ca87970df210ec56487668023005400089a90391002e0008029003e01b44d4800b0e321c5c21d84668017027c02a8001003e002c4ee8161102e045c4bb832d08ea235c008406d802a1d5400087590ea206dc0034017822220aa00ac0150882)))) (q (q (ReplayFast.packedGroup 6 0x171410940db89ee21d2068cbd300dd033e2f18054819b2b7c01340cb95860a62063c5e10535031632a8056813713d4038400b816a28c4005823b01361d640a582410daa153c0bf843909ee13ec0ca8b050b3621f40e5409b801608ec3a7847d0eaa0f9c1ea400b8e1a1c3c06280670f8a1c2c12386cf0e2628c405a809b0a5a2b44044800b0e3e07444788a58801728c405a82210d4e137c2a885ff109e126416984e30016087204dc7130e1628c405a8067013609c438b83c10e2a13ec2a840c580ce1f1451880b50296282c52c409b816a08ec12386cf013608844ca821d0476153c05a83050cb9030e138870c81831c7402b823b0ebd02fe291851f03aa0172000c0010bd102ee00080e68173000410440b580022bca04bc001012d012600080488163000408540af80020fc2055c00102bd02a600080c2814f00045dc40a380022c7a050c0011649027e0008a9a813b00043df409580022b52049c0011571023e0008ac4811b0004577408980022a92041c001143901fe0008a6e80fb00042b8407b800219da03bc00104f901d600089e880e30004380406f80021e62036c0010c9901a6000875c80cb00043d84063800209d202fc0010e65017600085d680af00043db405580021dba022c0010efd010e000871a80830004372403d80021eaa013c0010f45008e38e83fd0e25000e0138003004600f40178bc30002010a01ec0010f561eb43e280010f561dac1da8a4c805b1cac1e08724804700f4280836f000600b4278803d0a02010423a8003004e008a020c18908d500f601e8319098e0114020812b0a36128c524860f100101060038027000600f4258804500022b5402087c500a90106000804080ab2efc029c87713621d02022c0450f8a000c01e802700a601545df88530e5a241c397405589e202bc02c405389e2216402984a3100a0162029c4f10926146c29c85b90c2a16ec07983a3100a1672022c0010962000c013804195aa001c3cc89b10f6d00f60008003007a1d7402087ab00871dfc0858799115e1dba001c4f10b8a130c52587e50006074c1b340038b8a292c001822b09e2036c163819d0539000e26185c509e2168432181d3000500f6000802715aa00f43e2804100861e544828792808700f400080410f8a009c56a8007177e010c522840d120a1dea021c0410f8a13c42e68027000e0ff45318475122207641fd40418b9a13c44d383eb0c9e10a201ec02700731d5c3aa83c10e9d00d600083bf0e662f743ae403380021dfc38d862b0f45009e01384f1098200a641d8058804f13c426084a7004e00f40318459023e00e424c8475005200d401987c50fee158201ec4f10982129c0138039073200a423a80330f8a1fac57089e68073130422a80ff052100a627884c1094e009c1cc8bcb09e213042538399006a009c24c802b00522b342e6810d15c22bf4199852500c60cd422c80a101760f1c05a40298002126423a84f10982129c01483990066009c0cc85c504e614fc55286c70d7e1fac031403589e21304253802707460e0408f8b3a806713c426084a700021dbc3cc877f021600a445787aa805b0004003810b00420f72014cbd509160622013c4c10fc1005e00b8027029a0162013c01700c20c1c01c8124802f009c00b853917b203c41644017860e0104143828f002e00d418380270052019418e8041050e0ce414782210066005c016824f00fe00f40c0402d80020c1c013802900ca0c7402082870672088401680330222005c56a82770136061c4958b088083000418380270052019418e8221005a00cc0888185002e2b54074867301a2061c26e80cd125613f443f89f1073a095405883cb08de0d1c23a8b0900020b2a019c04100662182020c30710d6096411080651192005c147803500fe006401ec84b062e0f9446c86e2806b00045084033860e21ac12c89f110fe0194016811101d213f40c34029950e00cc136402780520c1c00b8219049a184410f8145007a05c40b980270a66085c01a8428807b13744e082d0804f000430883070432093410f814b002e2b54003802110fe02543d280270f5900a600083070432088410f80170052055c4da828f1422000456a8b0880530c1c18a8058802f005c183821f005226d453c81bf031e01140208307043e010c0b9812e806b0e742914029860e005c10f8029022606fc1408a8680530c1c14680cf002e112c01e8307043e00a402181c7006900a6183828d043e043c01480ed06421152021c15709ee2f54245887f074e14cc484403d860e087c0a28058802f0c1c0168017060e00cc01cc1c3006b0e0443f4033950e063c0208672805b03bc01440178002005c016887f09ee00bc537830700ca0c74110808b109600043bf810b07a500be0008a80805b00041838065063a088401080f1013a0954127826f144e2c9a00bc001060e001c3db854f002e016401481130e96087a014c285018a0a3200bc30700be017401480f1024a21fc59a80170a26145c22a4029860e087c014887f0a6603b445f402980020c1c10f813d0f6e153c3d984df00ae051418a87030f5a11fc4c54021864a228c2788020804f000426f820d0f6d008602c80070b0201a445180af0e6a14dc402818b027620ec2608001114601a417b80070b021edc3af852d0f4a008428d84a30549008600080070b02) (q (ReplayFast.packedGroup 6 0x16240624039807200ec1fc800709960b0c15f806f00d2010407e89c5053210440378075085d00ee01c803b013a011414d8069138a0a644938006807701040378069005a271414c8097058a271414c80690072169420f8087040607fc1268137008a024c05882e905361f9c01d8006812f0a3c15983f5053501e60b280ae8073271414c806f00be007c03440338dae091c3a7402d844200b401c8033012e0802019c02d0442025c01c802d058a02744e280b50066091437c86f50dde105c16d8078816b1d8412287048117153c13f4039805a0b141108039011602d435f82bf034e02e44f5821a817300b41108096816b088401680690082090c04b80708073271401c409780b200dc0a286208073011414c8069005a15540038421065601d404e80fe805b00e401689c5053100b61628033058a00b201cc035044200e41628097044200d401c806900de011434f829a812f16a4502804b005a1ce403cc58910e5012e0588195045e01e201cc2b3152900b6117802d0e5900ce01c806880230544310400985ce2292002c007001202d404b801100ae012c05c858b03b2001411080bf007a00cc1ae80d7019902fe00480b1016a025c05f801100ae012c05c858b0106001407680f909be13dc14d8825019500460418097016a0014004804303ba02fc09085470b0200440658045005e1192008c1d9000617340288011093204d2066c0090536002403780b9007a032c002800708220392035c39500dd019e07981ec8013002406680050452033c3894009812e126405f80970012019c26f80b503b214842e9813a8013025c002822900621c7c05f8121016a088423a8bbb00121c5c08f84530e260d3402381d900d6040c01080e680cf03740108005045200c438f854f00ce16aa09dc089165e29fa06ec37b016902fe00280dd04521c4c06e80bf019a033e1e080ce827302c449940dd817e025c09080b501ba015c0108049096201bc4d78006826b02a429e40dd83b2107c2e980dc824300142b58121008504be44e8044824b112c08182ab03e1037616081f2817f0014267844b09a202fc06e860d00dd03764cc80cb0042025c05a81d9000a03742b58229016a040c06580050442039e387884f113a0b4c38482a90675037601082210086089c0208103024a0b4c173833b05520a6a05fc0890962001c018822900ae26c40374005816a025c02f87070ad604d40ec8499000a1cdc00385cd00a2004425884cf0e561cd402f8543136100462e681d910120e7c0084005812e04d424c80b503b218b438385a9025e1cd43958139017e137c291813f0e5e039c00283b701ba14640e280b881cf04e404b8135093202d40ec80bf09be148c1cd80e6817f04bc09d4005800a126427d80bf0d360eda09fc0cf00be1cac383854304e104ee01080790d4e017a09cc72b025e017c39a87070a8606ea097c097026a126405a81d900be15ac18c8393099e04bc1cf87c2826b033439580cf0782017a097c5d303b218cc26a841f06ce07ca095c1eb047e026a093c24f16fd040608084588243089c020407f80fe14f200ac0150177001c0378099807a01144ba80548033171431880bb129d005604c802702420a6425880150916299c06d84f717aa00641cd87c280330e44291816f0269005604c802702420a6425881eb002a2a142458a6701b613dc09689c702aa00645cd8bc6824b02c42d741218132009c258811b0916140c02c411b80de046c032411f891e186208ec585018b0314037411b807a01dc24f40f181e201a2089c49902231154085c12700b10416245826481ff0ba414d40f98ba60ab407686870b4e13e417640ed8ba607ba04cc441014e0dec04c8006818b213c022409d85660afa04cc09d00de026414c841100ca161404985aa813b01942508099053201bc20880690b0a12dc25a806d013a0b9413d81d707fe0fca04ec06f0532104404985ae80f7010c04e807b087201c204cc441014e12c42e2837b085602ec3ef40198a162f541d3839b127603e200ac4b10062005400c82fd05420c3407a85c501da220c0ed40198fea00560018019107a0a84285885f074e2f54053832d012a00543c08771018a21b200cc003006202642da801908d2029c196809508721e043b880c501a6143a00cc5b505420bf4258801917aa0e6c07cca8509162e042374019865a1b9c3af80a70f020064062856c813300c400184f70b82026407c80ff08d62e741af40ff89160cb407440f9849e054c5ce802f08ea122c053832d12e100c638980238e1a008c0188089099e0122018c04307ce00c406fc00b0ac9008e02183e70062002c07c80230816256407f40238046010c1f38031001610b41d680df01ff02242b240df81f213dc01880430016171406f851f009211d4287870e8047001c1fc87df004503e638b80310086002c07d80f7978a1c32018c5cd01ee1c4c07c80430e1a0f9c13885650e2e00c404b40fb8e26297c02140f781f2010c3e28a7f0aca11d407b88b681f302241ae804881ef010c00583810442173407b856b012e0764028832281ef0bf428840eb891e03aa07ac5c50409039e0a480e681e7151c2c88021137d03c62c88021125d0186030814e81df02b414a40ed8b8a09aa075c93101f503a61f68056813f027c4cd404d85ea0132073c5510d8503962ad838a81bf) (ReplayFast.packedGroup 6 0x8a023c53f122229fa015c6f904921b72011c00514fd0036137802b001a01e42a780db027a011c06f8001007a008c0dc812d089613441b640478002028c05b83e1005a228403f402b84de02f40068079000e00ac1378090805702dc01e807f0056122424580390d36011c024856880a301741c28414809b23f43824023807a122c2e680db004601840aa404980020f6402480748087000434d854b091600e40238087112a016201fc493028d00f602d800080732e04000403180a6165a011c4f70219007603988690002021410a8ac0801b09bc006801380fe02fc46580b6801b09bc062800d018e02dc23e85f6801b00040988062801701d4425400988d20002002c03d0ed6122437e40018026117400680050012002c000806900f6010c11b823909ee13ec038807d00820a640e582d3012604e2004c00d000a02240118057008601bc00480070006005c01f400980460a640068013000a046404d8043047a0104037822100ee024c004801d0535008e009800d000a04640958713004600340098005023204ac01c854f0442023c384801d91d6221435b4013801a00140098003002e00c4003801d00160004050806a803b003400280130006005c01880070112007409580c0803b003400282210b9a0bf4001801703b20cf41a180e301aa03dc00e8a170b7900fe00a80ac803b07642e688b700a22c6c21440138176022400e800d0112090400986d90dc2199c36b401381ba0034095824100160014044831900ca019c0268a2d019a1f1453f80d100aa0bac072877b0ed628cc3d488f701f213941e78365002600fc21840e588fa1d8c5b2876c81bb022406bc7c5009d033605180c50cce02da061c14502ed007638980c30e2d0036044801d000e000c018800d0a9e005404180170199030602b80150181033602b80c180de02b614d83fd127102460728107014501563a2847d0e7500f623f847d0de50076049800d812201bc003805707fa010c006803d01e201bc02b8089003a0154056401d80de015c04481d9003a02b600a89b080ab067c33f8a68803b122c277801c807b024401e804500de0154017835b05de001a048c08904cd01b603a8bbc803b130400e406789321304088406585e2094c24c8125022100a61788284801b01e40378057001a001c1fe8095004f000c010400d801a01e402b8069053201bc021802700da02c40498029007a024c058805d00d20a6402b82e9053601940348057004a12c406b402589de0424253853507320092032c01501ad00a607d80fd05c6088c06e80ad00cd003603c8065012602c404a805700de002414d802900190196022829900de009c01e806501820a6c04980b101220a62060c09301620a64037805700da03f407780cc805300a402b400985320024047811900bd01965b28064812303d402c40018002030200bc001002d003e000800e8043008404840d38002034a07ec02103f103ee010832881d3000407440f9804206d207bc0010355029e00080a681eb00845bd40f3800228fa04ac001012903b60008978811f000404740e78002298a072c00115c90226000808881c7000450d40df80020e2206ec0210545035e01087d2813f008404f40cf804214f2066c0210b5d0176000805c8197000439a40578002015a064c0010ebd031e00086e6818b00043d640bf80021e6a05ec0010f7502de0008770814700043c0409980020b32046c0010f490206010859280ff0004381406397a2018a014c4b100520cb203cc001012a099a031c0010e7d00a6277802880430004010404f97a229fa024c2610206020405e403f8192013a000c37b000100e61d9809a805b09341c64025892605f200cc22f0e6d00060168001003200b414c806f00d2000401c803f0536001c0998024807f00b40378007007e026201cc02d053201a401c829b05b604740324039805a0a6401f811b005b00e40168049006100e601c874f007200b43858755001609e2026c79d0ee609c43d74039807200b4024c00b0f8a214201cc02d01f600e438b800b01ed00e60168001032e045c01c803f0fae002c0638850807f000424584cf032e1a6c0168105056e1694265803f023e06840cd80b7009a264c0ac84b28073000426789530d3600b438f871300721c2416d84cd000d00e6000802d020a0adc2d284cb080e0f0c1e4811f09da018c2364001805a01240008007006200e403c80270536163c0ef808d007a10d403f409d805e0f3a046c001005a00c403c806900720a6c013808d01ea0312046c5c5107a25640d884da80730a4c000c02d000202340498007007201a405f829a800300b4046807900de01140498a01000e028c02280070b0e00bc02c809d020e2dec16981630001028e2c380a3109d00965168024818b038c03840bf804a01ba04bc79309061d9a046c71f05321d843ce88070f0500e6017803880f300bc01680398092037a016c9c500720b14016802f012e01e41598a05007200bc1628007015e1e9c0468bc90ee5025e02c80970ad205440c840b98742113a04ec1230b5610443bb407982521f8c4e285a5058a027415f835700f102be26681070eed02761628039013a0b142d285a3083e021c03c851b096200e402c895b006e045c0878179126a25dc4a38a52813b1e740d787a6812f15942b4854117821e7a01dc29905b6))) (q (q (ReplayFast.packedGroup 5 0x254040400f800e01bc1fe8003002a0202006c0010175002e000829b007601a2004c065006a0bc44b6800f0025001602b8001800a000402d40058002008c004801700fe122405b4001801a0024002800100461a6c0278475004e00dc110800a8003006429f800900220134002800d000201b2008c53f005200440104029800e008c1fe80968023003403a8029000a00445de4029807a001603080230012005c0024027808e112c0334023801a2cf406380230192091c4b14023967a014c004804d001a03a200bc10b0932044c1a9844b008e0142008c009001a01640c58151002202e408a80310605004e01a8029026e01da007c9ab009500360098009001e000c00b800d0046009c3e3826e800300b4000407794f60002039c2bf000101ae35f800080cf16c40004065949e0002031cac1000101465698000809f0abc000404d93420002025c5f9000101261258000808f021c0004039810a000201bc1ff000100d6153800080670ae4000403183ee0002015c2610001003e00780138046009c00680490025003e0118027001a14fc007804d016a158a007c001004600240138b3d08ea00e429f800d00a212c42688007024e003c040402782620002011c037003305e4029400f801a0ff43aa872b05c202ba006c001149e0026000800d044200640048201006a003c0708b6901b202640d180c300b1003e0078009003200340648247018d003e00680190012011c007803309062932007c0750013003400c80230f8e00240074023800204c4007c00d006e003c00180d30032012404a8031000d0066011800f00c6003400c8a21044217342b7800100e628941be844b0d360d340804023801a018c00c8023001e00ac00383fd0a7e009a00cc001003208d4006401980c6003c00e8179001a012c00c804e803b007400040638002003403180eb0165018e01e806197a2014e3e280e680971bcc119872480330f9c073400f80a600640318053001a018400787c5008614fc0254063807e003a01bc0370001018603f82330195016e05f808d078202da029c001001e0034029822103c2080423480010f8a00340298221001e07841008085114e054404540538002003c0068221144a014c34d837c80a7003c3e2805280ab004402c4053812a0464025c17914fd008e03f8249018d003e011800f0033003400c804b013d006600c8760808f1b7c1238756801f008c006800f008e0126064824500fd011e011800f001a08040048046801f0004007837f01ad008e01180b7017e0f9c07980ec804701243e28022808f1f140234049800202cc3e28048809f1be4119872a809314fc02740238a7e) (ReplayFast.packedGroup 3 0x10400d8044800f0004002806f0016000c0048069000e0ff400a400b8002001414d829900060104037800b00e2003c4148068801f0004005807105360a640018041001e017c11883b90089003e001800d00920152005c03f0019000e0008005012a003c00280010532000c04a800d00de0174005800707fa25a42588025014d002e00580038002025403280170032000c05480830025006600b800100de0a64032805f025e0a6a00bc00100de00ac01c800d00e601ac08c8063124200cc4f5801d130e086c14c8045005e029200ac001016201bc020807511d90046003806f07fa000c00a80108027000405580ce8023)) (q (ReplayFast.packedGroup 1 0xd441328001008a020c058809c800b0004002806f00d20a64003801f00bd001e00181050019001600680430007001400080110002001c02f806f0006) (ReplayFast.packedGroup 0 0xd0006122c00284f717aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453387 : (runProg 6 (evenMask 217) (s2453387,get4 s2453387 0) p2453387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h64 h100 h105 h106 h112 h120 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2453387 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1319 u89 89) u122 122),Z2343,Z3469⟩,⟨Z459,Z1462,Z2657,Z3969⟩,⟨Z771,Z1570,Z2843,Z4045⟩,⟨Z1003,(R u70 Z1940 70),(R u57 Z3111 57),(R Z4130 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1375,Z2394,Z3902⟩,⟨(R (R Z526 u73 73) u107 107),Z1496,Z2703,Z3989⟩,⟨Z860,(R (R Z1610 u64 64) u160 160),(R u120 Z2907 120),Z4063⟩,⟨(R u70 Z1095 70),(R u71 Z1997 71),(R (R Z3206 u122 122) u125 125),Z4148⟩⟩,⟨⟨(R u70 Z277 70),Z1391,Z2541,Z3925⟩,⟨Z590,Z1523,(R u120 Z2780 120),Z4009⟩,⟨Z907,Z1637,(R u57 Z2948 57),(R Z4082 u112 112)⟩,⟨(R u71 Z1150 71),(R u106 (R u105 Z2150 105) 106),(R (R Z3263 u123 123) u125 125),(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1413,(R Z2616 u179 179),Z3950⟩,⟨(R u71 Z714 71),Z1541,Z2817,Z4026⟩,⟨Z963,Z1800,(R (R Z3073 u64 64) u188 188),Z4101⟩,⟨(R u57 Z1225 57),Z2231,Z3321,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨Z35,Z1328,(R (R Z2379 u109 109) u112 112),Z3550⟩,⟨(R Z468 u73 73),(R Z1478 u125 125),Z2667,Z3977⟩,⟨(R u1 Z795 1),Z1575,Z2847,Z4049⟩,⟨Z1045,(R u70 Z1947 70),(R u57 Z3118 57),(R Z4134 u109 109)⟩⟩,⟨⟨(R Z189 u100 100),Z1379,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3907⟩,⟨(R Z550 u140 140),Z1509,(R (R Z2748 u113 113) u125 125),(R Z3995 u107 107)⟩,⟨Z876,Z1615,(R u120 Z2911 120),(R Z4068 u109 109)⟩,⟨(R u70 Z1102 70),(R u71 Z2003 71),Z3211,Z4153⟩⟩,⟨⟨(R u7 Z285 7),Z1395,(R Z2564 u178 178),Z3929⟩,⟨(R u6 Z648 6),Z1529,Z2784,Z4013⟩,⟨Z931,Z1696,(R u57 Z2955 57),Z4087⟩,⟨(R u71 Z1156 71),(R u106 Z2161 106),(R u120 Z3295 120),(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1417,Z2626,(R Z3955 u100 100)⟩,⟨(R u71 Z723 71),Z1549,Z2823,Z4031⟩,⟨(R Z975 u148 148),(R Z1821 u164 164),(R (R Z3077 u64 64) u188 188),(R Z4106 u100 100)⟩,⟨(R u57 Z1235 57),Z2241,Z3375,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1347 u155 155),Z2385,Z3823⟩,⟨Z481,Z1482,(R u120 Z2678 120),Z3981⟩,⟨(R u65 Z824 65),Z1581,(R u120 Z2886 120),(R Z4054 u109 109)⟩,⟨(R Z1054 u69 69),Z1952,Z3158,(R Z4139 u109 109)⟩⟩,⟨⟨(R u6 Z257 6),Z1383,(R (R Z2460 u64 64) u176 176),Z3912⟩,⟨Z563,Z1513,Z2753,(R Z3999 u112 112)⟩,⟨Z886,Z1619,(R u57 Z2918 57),Z4072⟩,⟨(R u7 Z1126 7),Z2022,(R (R Z3236 u64 64) u191 191),Z4159⟩⟩,⟨⟨(R u71 Z301 71),Z1405,Z2586,Z3936⟩,⟨(R u70 Z668 70),Z1533,(R u120 Z2791 120),Z4017⟩,⟨Z939,Z1746,(R u57 Z3003 57),(R Z4092 u107 107)⟩,⟨(R Z1187 u56 56),(R (R Z2192 u41 41) u171 171),Z3303,(R Z1187 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1421,(R Z2645 u123 123),(R Z3961 u109 109)⟩,⟨(R u71 Z730 71),Z1561,(R u120 Z2834 120),Z4035⟩,⟨Z982,Z1860,Z3098,(R Z4111 u100 100)⟩,⟨(R Z1292 u154 154),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3384,(R Z1292 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1371 u89 89) u123 123),Z2389,Z3868⟩,⟨Z500,Z1490,(R u120 Z2686 120),Z3985⟩,⟨Z847,Z1587,(R u120 Z2892 120),Z4058⟩,⟨(R u70 Z1086 70),(R u71 Z1988 71),(R Z3183 u190 190),(R Z4144 u112 112)⟩⟩,⟨⟨(R u70 Z273 70),Z1387,(R u57 Z2496 57),(R Z3920 u107 107)⟩,⟨Z577,Z1518,Z2761,Z4003⟩,⟨Z896,Z1626,(R u57 Z2925 57),Z4077⟩,⟨(R u71 Z1142 71),(R u106 (R u105 Z2144 105) 106),(R (R Z3258 u123 123) u125 125),Z4166⟩⟩,⟨⟨(R u71 Z309 71),Z1409,(R (R Z2592 u113 113) u122 122),Z3944⟩,⟨(R u70 Z676 70),Z1537,Z2796,(R Z4022 u107 107)⟩,⟨Z950,Z1752,(R u57 Z3013 57),Z4096⟩,⟨(R u120 Z1207 120),Z2223,Z3317,(R u120 Z1207 120)⟩⟩,⟨⟨Z421,Z1428,Z2650,Z3965⟩,⟨Z749,Z1565,(R u120 Z2838 120),(R Z4040 u112 112)⟩,⟨Z999,(R u6 Z1921 6),(R (R Z3102 u122 122) u123 123),(R Z4125 u107 107)⟩,⟨Z1307,Z2329,Z3390,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1320 u89 89) u122 122),Z2345,Z3472⟩,⟨(R u106 Z460 106),Z1468,Z2661,Z3970⟩,⟨Z777,Z1571,Z2844,Z4046⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),(R u57 Z3112 57),(R Z4131 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1376,Z2399,Z3903⟩,⟨Z527,Z1499,Z2729,Z3990⟩,⟨Z863,(R (R Z1612 u64 64) u160 160),(R u120 Z2908 120),Z4064⟩,⟨(R u70 Z1097 70),(R u71 Z1999 71),(R (R Z3207 u122 122) u125 125),Z4150⟩⟩,⟨⟨(R u70 Z278 70),Z1392,Z2545,Z3926⟩,⟨(R Z602 u5 5),Z1525,(R u120 Z2781 120),Z4010⟩,⟨Z916,Z1638,(R u57 Z2950 57),Z4083⟩,⟨(R u71 Z1152 71),(R u106 Z2154 106),Z3291,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1414,(R Z2618 u179 179),Z3952⟩,⟨(R u71 Z717 71),Z1543,Z2819,Z4027⟩,⟨Z964,Z1801,(R (R Z3074 u64 64) u188 188),(R (R Z4103 u100 100) u107 107)⟩,⟨(R u57 Z1226 57),Z2232,Z3328,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1344 u155 155),Z2382,Z3610⟩,⟨Z474,(R (R Z1479 u89 89) u125 125),(R u120 Z2674 120),Z3978⟩,⟨(R u1 Z802 1),Z1576,Z2849,Z4050⟩,⟨Z1048,(R u70 Z1949 70),(R u57 Z3122 57),(R Z4135 u109 109)⟩⟩,⟨⟨(R Z190 u100 100),Z1380,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3908⟩,⟨(R Z551 u140 140),Z1510,(R Z2750 u125 125),(R Z3996 u107 107)⟩,⟨Z878,Z1616,(R u57 Z2914 57),(R Z4069 u112 112)⟩,⟨(R u70 Z1103 70),(R u71 Z2004 71),(R (R Z3232 u64 64) u191 191),Z4155⟩⟩,⟨⟨(R u7 Z286 7),Z1402,(R Z2565 u178 178),Z3930⟩,⟨(R u70 Z661 70),Z1530,Z2787,Z4014⟩,⟨Z933,Z1705,(R u57 Z3000 57),Z4088⟩,⟨Z1163,(R (R u106 Z2169 106) u122 122),Z3297,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1418,(R (R Z2641 u113 113) u123 123),(R Z3956 u100 100)⟩,⟨(R u71 Z726 71),Z1550,Z2824,Z4032⟩,⟨(R Z976 u148 148),(R Z1823 u164 164),(R (R Z3078 u64 64) u188 188),(R Z4107 u100 100)⟩,⟨Z1269,Z2242,Z3376,Z1269⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1353,Z2386,Z3824⟩,⟨Z484,Z1485,(R u120 Z2680 120),Z3982⟩,⟨(R u65 Z830 65),Z1582,(R u120 Z2887 120),(R Z4055 u112 112)⟩,⟨(R u6 Z1069 6),(R u7 Z1965 7),(R (R Z3179 u64 64) u190 190),(R Z4140 u112 112)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1384,(R (R Z2461 u64 64) u176 176),Z3914⟩,⟨Z564,Z1514,Z2758,(R Z4000 u112 112)⟩,⟨Z889,Z1620,(R u57 Z2919 57),Z4074⟩,⟨(R u7 Z1129 7),(R Z2035 u56 56),(R Z3237 u191 191),Z4160⟩⟩,⟨⟨(R u71 Z302 71),Z1406,(R (R Z2588 u113 113) u122 122),Z3937⟩,⟨(R u70 Z670 70),Z1534,(R u120 Z2792 120),Z4018⟩,⟨Z942,Z1748,(R u57 Z3010 57),(R Z4093 u109 109)⟩,⟨(R u120 Z1196 120),(R (R Z2193 u41 41) u171 171),(R u120 Z3305 120),(R u120 Z1196 120)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1422,(R (R Z2646 u113 113) u123 123),(R Z3962 u109 109)⟩,⟨(R u71 Z732 71),Z1562,(R u120 Z2835 120),(R Z4036 u100 100)⟩,⟨Z986,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z3099 u122 122) u123 123),(R Z4112 u100 100)⟩,⟨(R Z1293 u154 154),(R (R Z2297 u41 41) u173 173),Z3385,(R Z1293 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1372 u89 89) u123 123),Z2390,Z3897⟩,⟨Z506,Z1491,Z2688,Z3986⟩,⟨Z849,Z1593,(R u120 Z2896 120),Z4060⟩,⟨(R u70 Z1089 70),(R u71 Z1991 71),(R (R Z3184 u64 64) u190 190),(R Z4145 u112 112)⟩⟩,⟨⟨(R u70 Z274 70),Z1388,(R u57 Z2499 57),(R Z3921 u109 109)⟩,⟨Z578,Z1519,Z2762,Z4004⟩,⟨Z897,Z1634,(R u57 Z2927 57),(R Z4078 u100 100)⟩,⟨(R u71 Z1144 71),(R u106 (R u105 Z2145 105) 106),(R (R Z3259 u123 123) u125 125),Z4167⟩⟩,⟨⟨(R u71 Z310 71),Z1410,(R Z2593 u122 122),Z3946⟩,⟨(R u70 Z679 70),Z1538,Z2797,(R Z4023 u109 109)⟩,⟨Z951,Z1754,(R u57 Z3014 57),Z4097⟩,⟨Z1210,Z2228,Z3318,Z1210⟩⟩,⟨⟨Z424,(R Z1450 u157 157),Z2651,Z3966⟩,⟨Z752,Z1566,(R u120 Z2839 120),Z4041⟩,⟨Z1000,(R Z1926 u166 166),(R Z3104 u122 122),(R Z4126 u107 107)⟩,⟨Z1312,Z2331,Z3415,Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1321 u122 122),(R u106 Z2372 106),Z3517⟩,⟨(R u106 Z463 106),(R (R Z1476 u89 89) u125 125),Z2662,Z3974⟩,⟨(R Z787 u112 112),Z1572,Z2845,Z4047⟩,⟨Z1035,(R u70 Z1944 70),(R u57 Z3116 57),(R (R Z4132 u109 109) u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1377,Z2401,Z3904⟩,⟨Z533,Z1500,Z2730,(R Z3991 u100 100)⟩,⟨Z873,(R (R Z1613 u64 64) u160 160),(R u120 Z2909 120),(R Z4065 u100 100)⟩,⟨(R u70 Z1099 70),(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),Z4151⟩⟩,⟨⟨(R u70 Z279 70),Z1393,(R Z2562 u178 178),Z3927⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1526,(R u120 Z2782 120),Z4011⟩,⟨Z926,Z1639,(R u57 Z2951 57),Z4084⟩,⟨(R u71 Z1153 71),(R u106 Z2156 106),(R u120 Z3292 120),(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1415,(R Z2619 u179 179),Z3953⟩,⟨(R u71 Z720 71),Z1544,Z2820,Z4029⟩,⟨(R Z973 u148 148),Z1805,(R (R Z3075 u64 64) u188 188),(R (R Z4104 u100 100) u109 109)⟩,⟨(R u57 Z1229 57),Z2233,Z3372,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1345 u155 155),Z2383,Z3696⟩,⟨Z478,(R (R Z1480 u89 89) u125 125),Z2675,Z3979⟩,⟨(R u1 Z806 1),Z1578,Z2850,(R Z4051 u100 100)⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),(R u57 Z3123 57),(R Z4137 u109 109)⟩⟩,⟨⟨(R u6 Z255 6),Z1381,(R (R Z2456 u64 64) u176 176),Z3909⟩,⟨(R Z552 u140 140),Z1511,(R (R Z2751 u113 113) u125 125),(R Z3997 u109 109)⟩,⟨Z880,Z1617,(R u57 Z2915 57),Z4070⟩,⟨(R u7 Z1116 7),Z2011,(R (R Z3233 u64 64) u191 191),Z4156⟩⟩,⟨⟨(R u7 Z287 7),Z1403,(R Z2567 u178 178),Z3933⟩,⟨(R u70 Z664 70),Z1531,Z2788,Z4015⟩,⟨Z935,(R u106 Z1736 106),(R u57 Z3001 57),Z4089⟩,⟨Z1168,Z2188,(R u120 Z3299 120),Z1168⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1419,(R (R Z2642 u113 113) u123 123),(R Z3959 u107 107)⟩,⟨(R u71 Z727 71),Z1553,(R Z2829 u56 56),Z4033⟩,⟨(R Z977 u148 148),(R Z1824 u164 164),Z3095,(R Z4108 u100 100)⟩,⟨(R Z1290 u154 154),Z2243,Z3378,(R Z1290 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1356,Z2387,Z3854⟩,⟨Z490,Z1486,Z2682,Z3983⟩,⟨(R (R Z840 u89 89) u113 113),Z1583,(R u120 Z2889 120),Z4056⟩,⟨(R u6 Z1074 6),(R u7 Z1967 7),(R (R Z3180 u64 64) u190 190),(R Z4141 u112 112)⟩⟩,⟨⟨(R u70 Z271 70),Z1385,(R u57 Z2490 57),(R Z3916 u100 100)⟩,⟨Z574,Z1516,Z2759,Z4001⟩,⟨Z892,Z1621,(R u57 Z2922 57),Z4075⟩,⟨(R u7 Z1130 7),(R u120 Z2040 120),Z3246,Z4161⟩⟩,⟨⟨(R u71 Z303 71),Z1407,(R (R Z2589 u113 113) u122 122),Z3938⟩,⟨(R u70 Z673 70),Z1535,(R u120 Z2793 120),Z4019⟩,⟨Z945,Z1749,(R u57 Z3011 57),(R Z4094 u112 112)⟩,⟨(R u120 Z1198 120),(R (R Z2194 u41 41) u171 171),(R u120 Z3308 120),(R u120 Z1198 120)⟩⟩,⟨⟨(R u1 Z370 1),Z1423,Z2647,(R Z3963 u112 112)⟩,⟨Z735,Z1563,(R u120 Z2836 120),(R Z4038 u107 107)⟩,⟨Z988,(R u6 Z1918 6),(R (R Z3100 u122 122) u123 123),(R (R Z4123 u107 107) u109 109)⟩,⟨(R Z1295 u154 154),(R (R Z2299 u41 41) u173 173),Z3386,(R Z1295 u154 154)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1373 u123 123),Z2392,Z3898⟩,⟨(R (R Z522 u73 73) u107 107),Z1492,(R u120 Z2691 120),Z3987⟩,⟨Z856,(R Z1608 u160 160),(R u120 Z2900 120),Z4061⟩,⟨(R u70 Z1091 70),(R u71 Z1993 71),Z3198,(R Z4146 u112 112)⟩⟩,⟨⟨(R u70 Z275 70),Z1389,(R u57 Z2505 57),(R Z3922 u109 109)⟩,⟨Z579,Z1520,Z2770,Z4005⟩,⟨Z898,Z1635,(R (R u57 (R Z2929 u41 41) 57) u185 185),(R Z4080 u107 107)⟩,⟨(R u71 Z1146 71),(R u106 (R u105 Z2147 105) 106),(R (R Z3260 u123 123) u125 125),(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1411,Z2594,Z3947⟩,⟨Z686,Z1539,Z2804,(R Z4024 u112 112)⟩,⟨Z958,Z1763,(R u57 Z3015 57),Z4099⟩,⟨(R u57 Z1220 57),Z2229,Z3319,(R u57 Z1220 57)⟩⟩,⟨⟨Z433,(R Z1453 u157 157),Z2655,Z3967⟩,⟨Z758,Z1567,(R u120 Z2840 120),Z4042⟩,⟨Z1001,(R u70 Z1935 70),(R u57 Z3106 57),(R Z4127 u107 107)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2332,Z3425,(R (R Z1317 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1322,(R u106 Z2374 106),Z3545⟩,⟨(R u106 Z466 106),(R (R Z1477 u89 89) u125 125),Z2663,Z3976⟩,⟨(R Z789 u112 112),Z1573,Z2846,Z4048⟩,⟨Z1041,(R u70 Z1946 70),(R u57 Z3117 57),(R Z4133 u109 109)⟩⟩,⟨⟨Z161,Z1378,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3906⟩,⟨Z534,Z1508,(R (R Z2747 u113 113) u125 125),(R Z3992 u100 100)⟩,⟨Z875,Z1614,(R u120 Z2910 120),(R Z4067 u107 107)⟩,⟨(R u70 Z1100 70),(R u71 Z2002 71),(R Z3210 u122 122),Z4152⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1394,(R Z2563 u178 178),Z3928⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1528,(R u120 Z2783 120),Z4012⟩,⟨Z928,Z1693,(R u57 Z2953 57),Z4085⟩,⟨(R u71 Z1155 71),(R u106 Z2158 106),Z3294,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1416,(R Z2620 u179 179),Z3954⟩,⟨(R u71 Z721 71),Z1547,Z2821,Z4030⟩,⟨(R Z974 u148 148),(R Z1820 u164 164),(R Z3076 u188 188),(R (R Z4105 u100 100) u112 112)⟩,⟨(R u57 Z1234 57),Z2240,Z3373,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1346 u155 155),Z2384,Z3756⟩,⟨Z480,Z1481,Z2677,Z3980⟩,⟨(R u65 Z821 65),Z1579,Z2858,(R Z4053 u107 107)⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),(R u57 Z3124 57),(R Z4138 u109 109)⟩⟩,⟨⟨(R u6 Z256 6),Z1382,(R (R Z2458 u64 64) u176 176),Z3910⟩,⟨(R Z553 u140 140),Z1512,(R (R Z2752 u113 113) u125 125),(R Z3998 u109 109)⟩,⟨Z884,Z1618,(R u57 Z2916 57),Z4071⟩,⟨(R u7 Z1118 7),Z2016,(R (R Z3234 u64 64) u191 191),Z4157⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1404,Z2583,Z3934⟩,⟨(R u70 Z667 70),Z1532,(R u120 Z2790 120),Z4016⟩,⟨Z937,(R (R Z1742 u97 97) u100 100),(R u57 Z3002 57),(R Z4090 u100 100)⟩,⟨Z1174,(R (R Z2191 u41 41) u171 171),(R u120 Z3301 120),Z1174⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1420,(R (R Z2644 u113 113) u123 123),(R Z3960 u107 107)⟩,⟨(R u71 Z729 71),Z1560,(R u120 Z2833 120),Z4034⟩,⟨Z978,Z1852,Z3097,(R Z4110 u100 100)⟩,⟨(R Z1291 u154 154),(R u106 Z2265 106),Z3382,(R Z1291 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1370 u89 89) u123 123),Z2388,Z3866⟩,⟨Z493,Z1488,(R u120 Z2684 120),Z3984⟩,⟨Z845,Z1585,(R u120 Z2890 120),Z4057⟩,⟨(R u6 Z1077 6),(R u7 Z1968 7),(R (R Z3181 u64 64) u190 190),(R Z4142 u112 112)⟩⟩,⟨⟨(R u70 Z272 70),Z1386,(R u57 Z2493 57),(R Z3919 u107 107)⟩,⟨Z575,Z1517,Z2760,Z4002⟩,⟨Z894,Z1624,(R u57 Z2923 57),Z4076⟩,⟨(R u71 Z1139 71),(R (R Z2059 u100 100) u112 112),Z3247,Z4165⟩⟩,⟨⟨(R u71 Z308 71),Z1408,(R (R Z2591 u113 113) u122 122),Z3942⟩,⟨(R u70 Z674 70),Z1536,(R u120 Z2794 120),(R Z4020 u100 100)⟩,⟨Z947,Z1751,(R u57 Z3012 57),Z4095⟩,⟨(R u120 Z1204 120),(R Z2195 u171 171),(R Z3313 u112 112),(R u120 Z1204 120)⟩⟩,⟨⟨(R u1 Z373 1),Z1427,Z2649,(R Z3964 u112 112)⟩,⟨Z739,Z1564,(R u120 Z2837 120),(R Z4039 u109 109)⟩,⟨Z998,(R u6 Z1920 6),(R (R Z3101 u122 122) u123 123),(R (R Z4124 u107 107) u112 112)⟩,⟨Z1306,(R (R Z2302 u41 41) u173 173),Z3388,Z1306⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1374 u89 89) u123 123),Z2393,Z3901⟩,⟨(R (R Z524 u73 73) u107 107),Z1494,Z2700,Z3988⟩,⟨Z858,(R (R Z1609 u64 64) u160 160),(R u120 Z2906 120),Z4062⟩,⟨(R u70 Z1093 70),(R u71 Z1994 71),(R (R Z3205 u122 122) u125 125),Z4147⟩⟩,⟨⟨(R u70 Z276 70),Z1390,(R u57 Z2506 57),(R Z3924 u112 112)⟩,⟨Z580,Z1522,Z2771,Z4006⟩,⟨Z905,Z1636,(R u57 Z2947 57),(R Z4081 u109 109)⟩,⟨(R u71 Z1148 71),(R u106 (R u105 Z2148 105) 106),(R Z3262 u123 123),(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1412,(R Z2615 u179 179),Z3948⟩,⟨(R u7 Z703 7),Z1540,Z2806,Z4025⟩,⟨Z960,(R (R (R Z1794 u97 97) u100 100) u107 107),Z3052,Z4100⟩,⟨(R u57 Z1223 57),Z2230,Z3320,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z443 u42 42),Z1456,Z2656,Z3968⟩,⟨Z760,Z1569,(R u120 Z2841 120),Z4043⟩,⟨Z1002,(R u70 Z1938 70),(R u57 Z3110 57),(R Z4129 u107 107)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2333,Z3446,(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453387 ok2453387)
