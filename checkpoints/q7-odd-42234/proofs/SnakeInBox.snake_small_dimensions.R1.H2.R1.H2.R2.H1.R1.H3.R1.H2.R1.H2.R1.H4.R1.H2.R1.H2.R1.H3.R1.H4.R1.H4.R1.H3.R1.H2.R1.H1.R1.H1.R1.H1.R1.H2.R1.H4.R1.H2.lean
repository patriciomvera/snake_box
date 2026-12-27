import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2469825 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2040025) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 109962437656616) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 122060220711062)) (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 139651399532616) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 4058562945784431853606) (lf 468418346611163204) (lf 127558852591782)) (node (node (lf 1946378261) (lf 1106016) (lf 1946378261) (lf 1946378261)) (lf 104465954168982) (lf 6375989323) (lf 8389501005))) (node (node (node (lf 1597603) (lf 2072765) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 12080382004) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 122610379350171)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 32438613270563) (lf 15301640288) (lf 32438613270563) (lf 32438613270563)) (lf 5167947843) (lf 53332690051105)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 14832607389) (lf 11275477032) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 1712209) (lf 8523735147))) (node (node (node (lf 1122439) (lf 17114833089) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 136351656640566) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 6241869853)) (node (node (lf 3422724115) (lf 3277119) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026932878649892996) (lf 106993846205060452603936802)) (node (node (lf 119307280507017) (lf 15436128358) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 129206509461699) (lf 1117020816129425576)) (node (node (lf 14966595743) (lf 1187936) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 680003) (lf 131407411994831))) (node (node (node (lf 368645) (lf 3178761) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 14631305306) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421873) (lf 138553297830044)) (node (node (lf 1946361877) (lf 3178833) (lf 1946361877) (lf 1946361877)) (lf 15906218155) (lf 118211393167559) (lf 15369543845)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148056213) (lf 13758980293) (lf 130857723322570)) (node (node (lf 725166411895472272) (lf 102264782405656) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 52232641470535) (lf 60480387940400)))) (node (node (node (node (lf 286739) (lf 16711884985) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 125355600674856) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021045) (lf 136903761928345)) (node (node (lf 385031) (lf 3277079) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 126458199326806) (lf 128105521160359) (lf 128105521160359)) (lf 5570617411) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 1089543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 119310502125765) (lf 66527500755045)) (node (node (lf 4093911069) (lf 15436144742) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 7449862223) (lf 110016824868412175078228012))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 16912449632) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 436900847076114464)) (node (node (lf 1253401) (lf 1572997) (lf 1253401) (lf 1253401)) (lf 797232803100295312) (lf 8560262142083443769480) (lf 7047028777)) (node (node (lf 2214846487) (lf 12215001142) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 6510223439) (lf 7449927759))) (node (node (node (lf 1122313) (lf 139654890193088) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 109963645616186) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 8389402717)) (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 119309428007049) (lf 16644087928) (lf 119309428007049) (lf 119309428007049)) (lf 33538661834773) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 5839151123) (lf 140203773452495))) (node (node (node (lf 630829) (lf 3178765) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 15705047146) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953575601) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 3195229) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 127007486173379) (lf 56631493189671)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 14832771277) (lf 130857655943338)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 51682885648454) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 1794139)) (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 139652339056726) (lf 128105521160357) (lf 128105521160357)) (lf 3615931174303144902723) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 1187973) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 114912455614601) (lf 7047274569)) (node (node (lf 6241624093) (lf 16644104312) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 16040730831) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 8523595838) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 12886392886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732412989545260630046) (lf 122060489179290)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 136354743648356) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 7181475939)) (node (node (lf 252215324504653832) (lf 14362386518) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959857203) (lf 12175328513094859710530) (lf 128108608659625)) (node (node (lf 4228112411) (lf 1573009) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 6510223433) (lf 69826438324327))) (node (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 8389369933)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 56630687883331) (lf 486445941139456036)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 7315497035) (lf 495455339820105770)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 6241804309) (lf 1076488969238724782))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 117661166649416) (lf 26940786663433) (lf 26940786663433)) (lf 12953559217) (lf 53332690001951)) (node (node (lf 810733704834072708) (lf 3195235) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228259887) (lf 8486430125394151096454) (lf 495453140528185382)) (node (node (lf 120407194820755) (lf 1572999) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 15906611405) (lf 7315742797)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 122610110881991) (lf 2040037)))) (node (node (node (node (lf 1335431) (lf 8389361724) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 12886376500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 423388948615217178)) (node (node (lf 1695889) (lf 3244321) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 128657491050586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 1144036915530088606)) (node (node (lf 100615985488019) (lf 11275378728) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 128107668906181) (lf 8121032805)) (node (node (lf 14832345243) (lf 17046757502) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 14966972615) (lf 1135037413930401964))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 12214599734) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 68725987057755)) (node (node (lf 1712273) (lf 3178813) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 136354877866086) (lf 129205167055019) (lf 129205167055019)) (lf 918844288368394372) (lf 6913024067)) (node (node (lf 84122774184073) (lf 1089632) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 6375858207) (lf 14362484822) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 114912791167120) (lf 69826438291535))) (node (node (node (lf 7379454313395251101828) (lf 3227907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 139103053766813)) (node (node (lf 1677893651) (lf 3195211) (lf 1677893651) (lf 1677893651)) (lf 7315365933) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 32437539397651) (lf 1187975) (lf 32437539397651) (lf 32437539397651)) (lf 270245118056103956) (lf 6241755205) (lf 131407546245323)) (node (node (lf 10625473221738958618640) (lf 17046839422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 6174687252) (lf 7449976881))) (node (node (node (lf 1417373) (lf 3244303) (lf 1417373) (lf 1417373)) (node (lf 3837174991453258285064) (lf 126457259802696) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 12953460897) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3309933) (lf 47830433718291) (lf 47830433718291)) (lf 7449468971) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 14362402902) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913847318) (lf 5436465223) (lf 59930565189677)) (node (node (lf 3615787041520735256611) (lf 98967321215016) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 11658900734477227950124) (lf 122060287959238) (lf 1876149))))) (node (node (node (node (node (lf 155655) (lf 2039993) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 117659019165736) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 136903762043081)) (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 119861129461846) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 11879702699) (lf 468414498119122952) (lf 130857387475110)) (node (node (lf 4093878299) (lf 15301640199) (lf 4093878299) (lf 4093878299)) (lf 101167352037526) (lf 7449731147) (lf 8389500973))) (node (node (node (lf 873787397950718084) (lf 16980484317) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 15435874400) (lf 58827831877675) (lf 58827831877675)) (lf 55530505150531) (lf 53332689952801)) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 8117414157133615939732) (lf 12080021521) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 53331750412365) (lf 7449960527))) (node (node (node (lf 1237127) (lf 17114800321) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 138550679928886) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 68725718605901)) (node (node (lf 1812127763) (lf 3309887) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 139653681234026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 1876069)) (node (node (lf 119309428007063) (lf 15704342533) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579237) (lf 129207314800843) (lf 1117020816129196200)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 9150449853405299277976) (lf 679955) (lf 131407411994799))) (node (node (node (lf 630789) (lf 3211529) (lf 630789) (lf 630789)) (node (lf 127005875364007) (lf 1572960) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421857) (lf 1826911)) (node (node (lf 3556974613) (lf 3211601) (lf 3556974613) (lf 3556974613)) (lf 12684992677) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14832738507) (lf 130857723322538)) (node (node (lf 864779649745649808) (lf 12886147096) (lf 864779649745649808) (lf 864779649745649808)) (lf 103366643761306) (lf 52232641470487) (lf 60480119504944)))) (node (node (node (node (lf 548883) (lf 16712016089) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 126455112319016) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021037) (lf 136354006221000)) (node (node (lf 647175) (lf 3326231) (lf 647175) (lf 647175)) (node (lf 128104447402121) (lf 128657222615126) (lf 128104447402121) (lf 128104447402121)) (lf 6644359235) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 1106053) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11745452199) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 6241394717) (lf 15704342535) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 14027448523) (lf 139104127639781))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 122060556427418)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 17046683744) (lf 102816082665643) (lf 102816082665643)) (lf 6778593349) (lf 53332622835744)) (node (node (lf 18143619768341) (lf 13422362629) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544912) (lf 8560262142083443753096) (lf 66527500509225)) (node (node (lf 4228128799) (lf 12482723857) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 53331750395977) (lf 7449927727))) (node (node (node (lf 40134926082057) (lf 17047716032) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 6510321693)) (node (node (lf 3025491222364862709779) (lf 3227973) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009387) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 6107586627) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 16644571256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953575585) (lf 53332690034719)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 127008023044291) (lf 495453140528414790)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930775) (lf 15906513101) (lf 1941613)) (node (node (lf 2885984291) (lf 10201333784) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 51682885648406) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 52233044189259)) (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 14630518874) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 10200743941) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 128107668906183) (lf 7047274537)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 13893198023) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 69826371108926) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 109963377180726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732696719070832541726) (lf 1810525)) (node (node (lf 1187977) (lf 3260721) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 6778806339)) (node (node (lf 252219172996694024) (lf 14630469637) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187619) (lf 12175328519692063703115) (lf 136904835915977)) (node (node (lf 6375596059) (lf 13422362641) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 101553310987325458780586000) (lf 61030076833839))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 8389369885)) (node (node (lf 84672462880915) (lf 3227975) (lf 84672462880915) (lf 84672462880915)) (lf 7315267629) (lf 56630687948871) (lf 468429893160960036)) (node (node (lf 7969822190145161576584) (lf 139271) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986916) (lf 5436448837) (lf 495455339819909162)) (node (node (lf 53328528793629) (lf 16912449553) (lf 53328528793629) (lf 53328528793629)) (lf 270248416591036442) (lf 5570600981) (lf 1144045712696787118))) (node (node (node (lf 1286277) (lf 3326221) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (lf 12953559201) (lf 69825498701903)) (node (node (lf 810733705035423876) (lf 3228003) (lf 810733705035423876) (lf 810733705035423876)) (lf 7449485359) (lf 8486466157489772093574) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 13422362631) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 7315742765)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 122610110881943) (lf 2039989)))) (node (node (node (node (lf 1597575) (lf 68726725247036) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 109963242962996) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 414381199000682522)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 118208171532435) (lf 12080021509) (lf 118208171532435) (lf 118208171532435)) (lf 3288719401) (lf 128106595131529) (lf 7047258185)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 16040714439) (lf 1135037413527748780))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 125356540198966) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 53332555816989)) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 138553901154406) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 6913024035)) (node (node (lf 119307280507029) (lf 15301640197) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 129206375243971) (lf 128108474212521)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 114912656949392) (lf 69826438291503))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 139650460008506) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 138553297944780)) (node (node (lf 1946329107) (lf 3244363) (lf 1946329107) (lf 1946329107)) (lf 11879686315) (lf 113812943986883) (lf 15638241477)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524872212) (lf 7315497029) (lf 131407546245291)) (node (node (lf 10625756950164884652048) (lf 92369177608216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911211163) (lf 5503483924) (lf 7315726417))) (node (node (node (lf 1679517) (lf 3260687) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325256) (lf 128656283091016) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 40136939708425) (lf 130857454854342)) (node (node (lf 981886983952629915) (lf 14630469639) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253416822489110) (lf 6376005711) (lf 8389501029)) (node (node (lf 11208532131) (lf 100066832859176) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227884572) (lf 122060287959190) (lf 138555109966004))))) (node (node (node (node (node (lf 286727) (lf 16712016089) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 119858042454056) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 119311441666201)) (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 14362083414) (lf 97318121824393) (lf 97318121824393)) (lf 6644342851) (lf 105784551419033653416149022)) (node (node (lf 47832447049751) (lf 57349) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 468418346611163144) (lf 1908841)) (node (node (lf 6241361947) (lf 15301927012) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 6375989319) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 16980353213) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 122610245001371)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 15704342624) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6778560579) (lf 53332622934096)) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751783081) (lf 8560226109437932765320) (lf 8121032777)) (node (node (lf 1302559) (lf 12080783412) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 53331750412361) (lf 7449960495))) (node (node (node (lf 1368199) (lf 16980582593) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 139650191573046) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 68725718605853)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 138555109113976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47833655337027) (lf 57731139264581)) (node (node (lf 88520954912905) (lf 15704563818) (lf 88520954912905) (lf 88520954912905)) (lf 31339638579221) (lf 129207314768067) (lf 1117020815994978472)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 6107619411) (lf 140203773485263))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 15302393956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953575613) (lf 53332690034775)) (node (node (lf 3557007381) (lf 3244369) (lf 3557007381) (lf 3557007381)) (lf 15906218149) (lf 127008023060679) (lf 1892455)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 864779649745617040) (lf 109961363914776) (lf 864779649745617040) (lf 864779649745617040)) (lf 104466155389082) (lf 47834326425623) (lf 59380607877168)))) (node (node (node (node (lf 548899) (lf 16712016057) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 136354006220952)) (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 136353804124246) (lf 97318121808009) (lf 97318121808009)) (lf 5570650179) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 1187845) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 110514274869385) (lf 57731273498665)) (node (node (lf 4093878293) (lf 15704580202) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 14027448519) (lf 130307900350669))) (node (node (node (lf 565253) (lf 8523726942) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 126459138850916) (lf 129204361732267) (lf 129204361732267)) (lf 6778626117) (lf 53332488618016)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912512144) (lf 1663051) (lf 136904835916005)) (node (node (lf 6375612447) (lf 12483436602) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 5436448841) (lf 8523735119))) (node (node (node (lf 79790579942186610048679940) (lf 17047683264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 119859250413626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 68725987057741)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (lf 7315234859) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 1679437) (lf 61030076801067)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 6107586579) (lf 1144045712696983758))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 16913006716) (lf 1384489) (lf 1384489)) (lf 12953559225) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 3288719403) (lf 127008023109831) (lf 495453140528414758)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680295) (lf 14832738501) (lf 7315742821)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 47834259308566) (lf 6577340466)))) (node (node (node (node (lf 1597573) (lf 8389492828) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 423388948615282762)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 125358956118106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 1144036915530088654)) (node (node (lf 118208171548823) (lf 10201636888) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 14966972619) (lf 1135037413930598604))) (node (node (node (lf 1613957) (lf 17114718431) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732696719070832476190) (lf 6510321755)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 252219172996677640) (lf 14630821978) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187603) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 4228112407) (lf 13422960712) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 114912858317001) (lf 69826438324303))) (node (node (node (lf 6198790635083801870468) (lf 3195139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 105181121531399715726917660)) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 98530627489893313900199942) (lf 486445941139210276)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986900) (lf 6241787981) (lf 486447590205374506)) (node (node (lf 53328528793625) (lf 16912621692) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 6241689621) (lf 1144045712428351662))) (node (node (node (lf 1417349) (lf 3162383) (lf 1417349) (lf 1417349)) (node (lf 2066251531580122365960) (lf 13422559304) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12953526449) (lf 69825498701855)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 13422878792) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 1695823) (lf 68726792478821)) (node (node (lf 6644097059) (lf 138548666662936) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 119311441649815) (lf 2072805)))) (node (node (node (node (lf 1335443) (lf 2072813) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 117659824472116) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 423388398255423514)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 1144036915261587614)) (node (node (lf 118209782145171) (lf 12080685108) (lf 118209782145171) (lf 118209782145171)) (lf 3288703017) (lf 128107668971721) (lf 7047258153)) (node (node (lf 12684861589) (lf 10201735192) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 16040845519) (lf 1957999))) (node (node (node (lf 319495) (lf 140203706269886) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 126456051843126) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 6241869901)) (node (node (lf 1543675923) (lf 3309885) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 139653412798566) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026930679425286276) (lf 7181459523)) (node (node (lf 88520954929289) (lf 15301910628) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 712787) (lf 110621361574202983892762670))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 13423345736) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 121510666272924)) (node (node (lf 3556941843) (lf 3293515) (lf 3556941843) (lf 3556941843)) (lf 11611234469) (lf 118210990497987) (lf 15638241445)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 7315628109) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 98966247473176) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 6174572564) (lf 60480388137040))) (node (node (node (lf 1679533) (lf 3293455) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750308872) (lf 136352864600136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1597507) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 44535120453641) (lf 130857454854310)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 7449747535) (lf 7315693645)) (node (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (lf 11658900734476825231388) (lf 118761685827734) (lf 2039929))))) (node (node (node (node (node (lf 548871) (lf 16712016057) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 11275075624) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 136903762043033)) (node (node (lf 253959) (lf 3227927) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 125358687682646) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 1105925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819243183) (lf 468418346611146760) (lf 7047274597)) (node (node (lf 2214830101) (lf 15435874311) (lf 2214830101) (lf 2214830101)) (lf 104465886920854) (lf 7449731143) (lf 68726792429613))) (node (node (node (lf 73733) (lf 16980484317) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 122060556427466)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 16643981408) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167980613) (lf 53332622934048)) (node (node (lf 7896026205551422750854) (lf 1572869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 8560262138234951729288) (lf 8121032745)) (node (node (lf 2214846491) (lf 12214255633) (lf 2214846491) (lf 2214846491)) (lf 106115288719513) (lf 5436465225) (lf 8523735143))) (node (node (node (lf 1630343) (lf 17047716088) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 12886425658) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 6510321741)) (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 119307817394325) (lf 16643981317) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 981897982156300482) (lf 1925227)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 5839151171) (lf 140203773485231))) (node (node (node (lf 630813) (lf 3293449) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 15436611686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953575609) (lf 53332690034767)) (node (node (lf 83417800140907063963435012) (lf 3342673) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906349229) (lf 118211393151171) (lf 61029808365639)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930803) (lf 14027432133) (lf 129758144315562)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 52232641372183) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711884985) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 136354006106264)) (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 138552827412566) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 140202699612319)) (node (node (lf 100615582834835) (lf 1089553) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 128107132035271) (lf 8121032807)) (node (node (lf 6241361941) (lf 16643981319) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 14966989007) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 8523726910) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 120960977551514)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 128658162139236) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 252219172996694036) (lf 14362001413) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691421747) (lf 12175256455500821782594) (lf 128108608659657)) (node (node (lf 2080595991) (lf 1572881) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 6510223437) (lf 8523735087))) (node (node (node (lf 79791760533807327459983364) (lf 16913465536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 12483035194) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 68725987057693)) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 56630151012419) (lf 486445941139456068)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638464533) (lf 5167996997) (lf 495455339820105802)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 6241804357) (lf 1144045712696983726))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 17047224446) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 69825498701911)) (node (node (lf 702645114753925252) (lf 3342687) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719399) (lf 7896134315035445444742) (lf 468430992672604198)) (node (node (lf 102815008776339) (lf 1572871) (lf 102815008776339) (lf 102815008776339)) (lf 34638307680279) (lf 15906480325) (lf 8389501035)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 51682885550102) (lf 2072825)))) (node (node (node (node (lf 1204359) (lf 8389492796) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 423388948615282714)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 126458467762266) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 118209782161559) (lf 11274616837) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 12684861595) (lf 17046683655) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 16040714443) (lf 1135037413930598572))) (node (node (node (lf 1105927) (lf 17114718399) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 119858981978166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719070564040734) (lf 53332555817037)) (node (node (lf 1450129) (lf 3326257) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 128658296356966) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 7181492323)) (node (node (lf 88520954929301) (lf 786437) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 6375596055) (lf 14362001425) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 114912791199888) (lf 69826438324271))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 136351925076026) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 98531217785703672605851654) (lf 15906709733)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 252230719546621972) (lf 7315529805) (lf 495454789460115498)) (node (node (lf 53328528777241) (lf 17046683665) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 6174687300) (lf 7449976913))) (node (node (node (lf 1679493) (lf 3211535) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325284) (lf 125357748158536) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12953526433) (lf 52232909938767)) (node (node (lf 30238247673875) (lf 3195245) (lf 30238247673875) (lf 30238247673875)) (lf 4228243499) (lf 1646665) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 14362001415) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 5436465227) (lf 59930565189709)) (node (node (lf 6644129827) (lf 139648178307096) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 122609976533143) (lf 2072757)))) (node (node (node (node (lf 1597587) (lf 2072797) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 122610379350219)) (node (node (lf 1695879) (lf 3195173) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 53332690051153)) (node (node (lf 118209782210711) (lf 12214255621) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 128107668906121) (lf 66527500738633)) (node (node (lf 14832345237) (lf 11274616849) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 8781650092566125297862) (lf 7449960551))) (node (node (node (lf 581639) (lf 17114833145) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 8389369947)) (node (node (lf 1812111379) (lf 3211583) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878448541828) (lf 7181459491)) (node (node (lf 119307817394327) (lf 15435874309) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 120410416439491) (lf 1117020816129425608)) (node (node (lf 12819112095) (lf 786449) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 745555) (lf 140203773485287))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 14362869846) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 138553297944732)) (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (lf 12684992683) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 12685058197) (lf 14027432139) (lf 131407411765419)) (node (node (lf 106113677893785) (lf 100065759117336) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 1761367) (lf 60480388137008))) (node (node (node (lf 918828892453732484) (lf 3326223) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 138551887888456) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 786439) (lf 2214830107) (lf 2214830107)) (lf 104465954168998) (lf 5302214727) (lf 7315693613)) (node (node (lf 11476983971) (lf 12886278184) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 999917878962077846) (lf 2040041))))))
set_option maxRecDepth 524288 in
private def p2469825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31e63b68c778d621b421b8c3710de131d61ba8b1f06e521e643c809298e713342f64c2998522762638c09310f623ec44d81d898df007c0ba8c2098db148c4da4c6b81ea0dd2634c77b0d9d319e26180f50bdd3196319881898c720d43b04c619392090c1bb4c5f8d5e302262ec7d50ec1316e1f3847a98b31dec40a4c57887226b262ac79f0d6e1baa629c2131665314624d8522989f1d843ce882c989b1e9c4164c4b8ed61b3a59fcb3f012531260718356988f090c3764c458b621a92621c0b50166310608b83a702a530fe08b815297bf16f45ef4c3d82a6267261dc21306b530e607f85ea986f054c61ac0f50bd530ce2de85d698631e844164c2f884220c2616c71f166930ae2de85d8985321044d84c2784c21c0a612c2610e01308e2a48626984315243184c1f908a26c260ec7b10dd5306e3d08c169833276460bc66f10592e762558b9c982b0cdc1ba4c138b621f92608c0b70166096c1494c0f8f621bb2254c4a90d9d30362e388509817198c3134c0984861bba603c5c10b862bea3bbc6b10eee12b43674c05866e1fb2601c6b10eda1c64367485592062152588c4e50a49215e42b84a516212c1e5838092980316c43ee4bff865e0dd23abc7570ea215442974bfd81be0d525b5c0e316d52fee4aa890d015203dc07d8adc97c32f844d84bf78e6e1bea434c86900d52f864e68bf70fea2714358881f108227044ec876d0f421d3c416852d0cc619a45f04bf9816e02d41c4838f08f610e44d44bf7939a27545fac9c117e719245f64bf187ce20625f7c3ed10312fb63b7881497d716f45f4c0e30bb12f9e4e08be58c9220525f1c71f17b12f8631389bc90a7126c292485190a621425efc4cd0bd12f76038806d0cc12f6e071835497b312ac36748d79202235a5ebc4950ac212fa5eac3a504b60a6a20ac41708292f4e1d2837e97a315b425c4bc58ada12fa394c72914021c7453b47298e521c6c5044bb38c62189c30080d10cb205da587c659161d2ebe27186fa96a3094414c492b97422db4497892b121a241c5d98ba116a2245c1c8891f124e03d41cb891b16b6110422180a7176a244c30284e10bf92d465d08b6d125e24ac5da891316a2246c3028bd096a32f145d08bb512262d44302892b92562ebc49b4b51974203d45ea85fd1256130c5e9892b0e3e2d425eacbb307122ed448980f500a6054c0a880eb0bfa2ed4489805317660e244868907004a138426e8023043a249c23c81dd052609440534bd3805a009c2814bd197662e841c7891f124e0e245da891301ea014c0a9846b07012f3e27085fe97672f3c5d9891b176e247c07a8b4712462e244934bcf9766246c5db891f176a244c1d38926979b08e43814bcb8cca1a9a5e4c4c30e052f1e2138b74978b2db44974bc384721bf25d0cba1128d2f061158298977f24fc5a6893a8863024c2188bbd90f623ec4604bbb84721bc25dcc6b70e1e13343754bb59742251c5da8399005a00ac0148ba706ad2ede0158029173d15f62bd857c976b246c5d9cbb30fee252a5d9cb67126d2ec6192847a975f00b40138725173923be408884690ff23bc42fc09310be21fa5d6c3ed07a12eae2d886aa975317143328616974f1fac2ed4ba5892613c25d1c7b910592e864938845126e252c5b3c02d00522d9a5cfc32f06ad2e762d88506973716c45ccc6630d552e5e0ba83e4972b19cc4194b93888a2d6a5c8c7a7171f1abc3754b8d8d5e1bba5c5c6af0f4e1c1c3764b8988720e025c3c25b0df92e1622783de9707139437d4b818622029a5bfc6730d5615f62be882c911b24044464b7d906216244174b7b8d1218aa43bc09302c621dc447c903111d2de620283de96ef1dec3838b3296eb19bc4184b738bd2161c4164b718f5a20b25b7c67910612db6016802916d716f42ed4b698d0e150c3184b678c9217725b2c66310592d8e12d8382967300b40148b3896c3198c4184b5f887e2baa5aec66910612d6e1ce838096b31a2c3004b57875a0e0a20ac41500fd2d561d8822b05292d4e3d3882e96a31fe449d4b4d8d5e2d325a7c73b0ef624ea5a6c02d00561b4a5a5c6890c012d2631c8818914b23fc4524b4786622d16015802906ad2d0e26985e90b121baa5a0c4e50e012cfe43c88d391fe234a59ec5c50cee134c2f44b3b89861baa59cc5bf0bb52cde197838b06ad2cd625586d296671abc3684b278b362c9a598c7cb0b36029a597c2bb0ed12cb6358876d0ea12cae12a87350e012ca635887750e9d2c9e18a80a6964b1e7c5514b238aca18ba590c2ab07c12c7e082810315b92c764f580e314412c6e229869310792c660ba862a962f03fc1ba4b158956175a589c24306e52c4642a800e95f3003c10a8af8961f195c03f4b0d881a2bc2585c7630ed20b9c2b2807e96130c441004b0790ee2c16035886b90ae21aa581c79f0dd92c0642980dd10a321440074aff8a8a1d9a57ec0e515f7003c57cc06b10a224044344af78e321b42579caf310e92bd646b8af392022382578c7930f2201fa577c54315db1a343134aeb87fe0f7a574c427105d2b9e27285f895cb12ac53a4ae389b62b8629f849895bf207c3134add848e092456dc00f01262154481887695b321dc0494ad7892a1d8256ac1170bf92b4e12d870095a31c3c5124acf94622b361c78a1895972b2c558870715712b2e38c870f1559) (ReplayFast.packedGroup 6 0x25b24bac545093125c63b082e10ed125b616e822e804724c40114969925225b24b2c92112d125864a6896492bb24e44b04959929225724abc95112b124d64a28956920f24b44834903923a240a480c915120123fe4a088fe91f724f447d48f7923223da47ac92511e923ce49a88f2922310e45bc40a79222029a478c91111e123b648788ec808300bc0204037921200da462c0251189242e0198d2080b300bc02c4055805e015202bc02f00ad013e055804e809b02ac026405181560142027c039009d013601c804c80a300e402840a79216029a00dc01b014d006600c80a6802f005c053402392f2008a4b6c971004525a64b4802292cb265401149619302008a4aec991004525664cc802292af2634011490792ea008a481c965004524064ae802291ff262401148fb930a008a47bc961004523d64b6802291e725f401148f192b2008a476c9570045027604e80228137026c0114047808e008a022c045004501060208022806f00dc01148c5920e008a04fc09f0045010e021802280d72314035400f918a003a45bc8c5116d222e462888a812723b404948dd91da2372433c8ed10cd21be47d886e90bb23ec42e485b91f6216a459c8fb116521ee47f887a90b323fc42c48a191fe2282443c8ff110d220647f888090cb23fc43246c192061b02474c90311ed236648188e89157240c46c48a9920622aa44fc903113d220e48088a890fb240444146c191e21b0243dc8f30d8121ce47a86c0812721f4049486f90f6024a035c87300d521b6436806a90bb21bc035400f90ba003a42dc85b001d216642c800e977b1e9c5de4b1f80762c7a56ec03d15b9326e3888c9a993b006c64e4ccb8d5e332a5dcc79f177134561de8d149ae30e9c6644c538e1a314a5dbc38f176d2cc60238b30821300ec08441d9815a07620edc0ad03b50c7e057831e842f00ac10b421980560862085c03b0215041e01d8106849b00f4126424b807a092a127c03d049d135601f84d489b300fc26c44d7807e135a257c02d095d16ce05885b2809f009c027404d804e0132028c02700a1039e01480e69a430b746904ba5808e2e925e8c03517a12f1601a8bc48b7302e42dc44f5808e13d2277c04709dd13ce02384f289e3011c27844bd806a12f202cc04100b116ee05c85ba8b6f02e42db40ef806203ba078c03101e10ca605b8328865b02dc19641e5816a079202ac04100a9015e020805683c302d40f04b27808e2c9a090c0430241048e0218122824b010c0924269808a09a2132c04504c9049e0218126897300d425c40f3806203ca195c0b7065508de019823683c702d40f1426b808a09aa133c04504cd12fe01a84be897700d425d44c1806a130211ac033046908c60198230846700cc119422f806608ba679c0b519e534960188d249977158465d4bd7806a2f5a6b7c1a10cc235b603e841e9ad7014c0a94d698b6a148a6b3c4ed0e0535962a187609ac708e41b94d618a86189a6afc5430f821d826aec5430b3d356e216882e9ab3014c0aa4d57838e0f7a6aac2b307b9354e0c7881890eb21d40494d5185c20afa6a7c5a10d5535363278d4b87ea20626a4c2ff05fa0dca6a3c42f1a8b19d441840df81be0fd41aa4d4387ea20640c783549a83164c3b0487180d623b44384d3f8cf217142f44d3d8fce1b3a69dc76f102d34e630785fa9a6f03d41bb4d358ef61f7242ac855001d34ce31c8bec90d70c7c035886b116134c635786eb0fda122426a48cb91fe232a697c2590e0134b617882ef06e534ae15c83dc9a53080c6824d2787ce03541aa48c992062322692c0cf032a03c2691c4c30dfd34860fe82349a3f014c0a54d1d83a211ea68dc405108d34660ff83dc9a2f130c37d4d1580a618240a94d138f7e20f2688c79d1079343e3ce86fa9a1b08e41bb4d0b8b1e17e2684c2470d761bb2683c8171a0b1dac3714bbd8f521eac0498bbd0869340e3d8882c95e72bcc0494d018cd220b267fc2bb07b933f626e85fc99f7070c1ef4cf98cc617e267bc689107933d631c8c5899e706ec0c981e099cb33943754cf1893616842914cef8fbe080c18c829299db0f9c40b4ceb8ef6205a674c6391029339e2a0849899cb1f9c2f64b0b87ca0f740cb8b0a8f2f1dac3b147958f2a01f43cb48cf9202233a671c25b06fd338612d8bd299bf0cdc21383d099bb2ba45184cdb84c20e1a66cc4cd0bdd32963278ca51031335e21786831061335618782be99a719b43558cd18af217a2667c46d08ca0dfa666c5b10f3e1c443b787dc99971c243774cc98886331e0898380998b12ac5394b81808a2e02661c5bf16293306198832f145d32fe4c880a6997b1abc3588ab690eb240443a4cbb892a152265cc83d087e213a65bc093020e21ec47d8888996b0cc41a94cb3889e0e1a658c707195f12ac2804cad8eea2052655c76b102931b605c80b3098613346364ca98e0e1b3a60cc7bf1831329e3f585d898d710846354ca583121a9a651c6b70f62311a610c01f01a23082650c7fd108d327e1d389b0993b007c27581210c01326e3578c998ef62f6264bc4ab0bb92f7640f8bdc992b1fe44e24c93877211ea648c7f51389323e210882e991b1fdc4d24c8b812a25640908c8981a20f7a643c21306ad2e463838b90990b18cc62c4c83829a2672640c49b0bad31fe2668c7d8b62140263dc6651889)) (q (ReplayFast.packedGroup 6 0x39963d08a269cbb21d456c8e171cee17642eb84ad094a21a406d8854982b12ac28143fd8e422dd450e88310cea198c41785890f3a268c4b1891b1ca62b641fe8e651436215c4ee8c15066e0dcc12182391d02289260ac7211ca619d42c48e5b1d0617643258e5c90af18142fd80f5022e305450a43fd8ba621d456c80931172215c453833f017a02fc06d837507fa0f42744c20704223a1e43a8ad91c2e3a1c73b85d89d0f038406c84a190d2128442a4e5d95b2024c7288857114e0cfc72e4d318852109c21589a312c6246c33186730cde20ac56c885f143a235474185d90bb6215c35084ab067e04bc50d8d3101ea2894742c4e50c013a0e43c888715b2223c3f387eb0b861b44085812f03ae39440b182cd07a53a06272870290af39fc3f686d3067a215a73fc6b50d6621521fece7f07f9396e39086730cde21d456c809310f222e445388871cfe0ff470b8189031a396c2ec4e7f85a20b6413b86d116661ad41274e7d8cde38ca73dc7a1154939e670b8be91cef17042e188549ceb07fc15e4dcb8856372a727cdf31c6208143db8e4f085610a44158db29ce72194738c23d009e09e2737c5bd152139b608b8e689cd7399c13086010d0e38ba734c60509ca17f2733c26109da38ba732c7230956395c36a877f1c2d398e42f887911aa221c08380dd09ae391625585da9b6739140ec8db284eb0cc41ab80e301ba37cc7188b45105e20c433a867304ea398643a8ad9112a21a470b82fd83b216bc356427585e60be417e827507aa09dc0b1872b112221940274e5f815602bc13e42a185420f4a72ec5db0fda1ad435786c5049e0c7413b4e5b8b86042c0974e5982ae18aa72bc4ab0e46175c3f38b349ca70bcc17e827690e71fb42ed848510e51ede41886730cea20bc718820500560cc4729820f040a084c01583310c8e385c707887115b21fb43db87bb05f221cc24283cf06a2176a729ce4b1ca617042eb8e55890a1fb2729c85b10b2224c43c816305f20f52723c20d1c620cc47258e5306a2391a729c5d90bba381425688689ca321d456c88691c2e12b42ee4e4f9c6220b441786750ce610a4726c87510f22b644348e170942370e725885899bb0cc410987211c26370a2d5cdf31c62249c4b789af066220bc66e842910ea21e456c889510d2385c2508e4b10b208141ab80e313c6076408b86ad0bf616ac3028a5c9c97170c06e85d88943170425085d69c930cc41aa80dd131e273c6e4c3751a9237240844e4787a221dc1e74e45912a225c43a8e171c8715f43524e418b6229da71fc4ab0da938f63d38a669c771e845574e398f4229a271bc7df0fba0c6c6cf4e3585621d8a719c5bd0bd538c619883eb01ca0d52717c01b002e0112716c04b04f538ae11c82769c53012c2834e278efa16bc3ee4e2584261b5243bc2f910ed388e2ca8cba9c430b8c1174e1f872e16fc4df893712fe0cc410987ed1c2a0d5c35986b501ca037442888691c3b18f46df4e1b8f422ba270cc7a71545385e3258647160938561cb8df3866237ca709c3570ba71f9c2e986d29c231e9c5744e0f840a083c6034e0d89862e42705c6351c1316fc5f44e0787920d52702c5c10b862142701c6471bed380608b814e9bff271c4c38b069bfb045c2fd45cb8b961fb26fdc1d90d5937e631b8df78b561a926fac117070137ce1f4820f06a537c646788c69bdf16c453d4ded8c6a17626f5c42706e937a635b87ec9bcf1cb437d4de586361f8a6f1c42b08522c1a6f0c6b10fd9377e07a83809bbb16c42824ddb807e10a44168587167e135a6ecc0b1015a1aaa6e8c6171ba218526ebca870cca2a524dec9bd0036005c00c88f29bab12bc00788cc9b9b122c2bc85d90bae037427c85531b99374e19887ec9b6f36dc0b04dd18bd217ac6e281af0fda058419988591121373e0d480c302fe05826e2c6af0d6a37126e6c4af118e233c42886bb09ad372e2148cb69b93221c43c4dc783b2217444d4dc5807e15fc26b800f11a9370e19887ed06ae32d435986b501ca03741f4885110d237063238dbf895a175a6dec6af0fd936ee50f8665143936e62df86350d4a1a9c2be886f113607640bf86169b6f223c56c4db58b8a17aa6d9c6a716fe191c5834db193fe0e5c50c4daf9b5e0e441cb8a149b5f27e41c789fa9b5736ac6d68a930cf22a126d6c6690cde2a0a6d5caab1522199454f4da9866e0dca6d3c6910d26006a6d2c58f0b3214a26d1c2bb161536864a38aa7131e273c4f986a70d4a075c0ea8d9f8b5e16a45834d9d9b3a27ec1cd89de9b3b0e4c1c889da9b37071c0bc4d998736012c13e4d97955618e454f4d95861e0c4c1004d9384be1c0a6c8ca4114ae35d45634d8f814a16543b489710579363602380430bf904960e581249b17163c2dc4c0f8d6e303a6c4c427146135fe6bf8d8795861dd455a4d859aea30c451f4d838f3e1d3a6c0c1c702ed35fe5618d79156935f665e87750d9d35ee49a88fb1af31ac43674d7781421a6a6bac4271061317e55a8a13157a317c5224d738b3a1f5434cc0a10d391a5634c80a30d29348604f809b0d392de60e58126964b2c9455249998e3a1c9c5584059816601624cac76f0ef62aba4c8c11d07012636479863912b926265f78815130b1dec511498180f605da4bec047008a1c0a2f2c7ed0dde17941bb49798ec225c43cd496d83fa) (q (ReplayFast.packedGroup 6 0x1fb2439c3e9066232d474b82c907a50a861508395106210a4215882d0c96191c2d58947131e273c3d68eca8b57038c1ca8831085210ac41683311c2a2d1c1ab8dd9042608142d5887101162e8c3da8e0f10e50a864168831085210ac6ba83310c960a844a3898f139e29044f987ad15b2385c72383e9041e2a342de835901ba372c2f54db38bd21aac24585b11bb50a864188429085610846ba83971c2a2d1c6ec8db312ce3aa415042fd8c660cc433186750ce60bf44cf891712be283c31581571c9e276c1cc80e306aa0fa470b8ec51dad393e4af8917133e19cc33a8e4f1daf20bc17cc3d507a20b2c17c8e1715b1393e2138ed713f50bf617e83950d42038c72780ab0269393e1ca86730cea18440448947131e393c41787af1d97392456c4e4f8112263c4a383950ce63b14724cdf31c2d1ede08b85fb0c0a016472742fd8d3e19bc331861106620bf43db80ab139e269c4cd89b7072e109c1ba8da901ea090c4e38e691d9618023dbc66f0ce619d43db8947131e2904213838b15d239241f48e171d3f1ebc56c47b78ce60cc41cb8e15168e385c3db842712ce3b1217ec69f0cde198c3198e9f05fa02ac4cd89b7022e17ec30086051d97130c4d9872b0a093a7e4f98a8d022e18ac2fd8d250c0a01645358e4f822e0e9c0a5846b1be9391e2108df5074e29aa17ec66f0ce6198c30883971c2a2d1c70b82fd04ea00fc4ad8977022e17ec3028e4e85fb108476282a192de256c750897682ff0f140bf82a11aea36444fd89a71b423b52150c3310cea19cc33782a1133e245c4af8a0f13f636bc2138ae91c9637246d48d4901c62fa456c835703d239da150c2fd0c223b340448ac51482109c1508ae8811319cc33a85ab0852022217ececd0cde19cc33a861105fa251c4c78a41084e0e2c5748e4907d60fa43d78eca85fb0cc476782fd0f6f09d401d803d06f6259a13ac397168e09d217ec397168e19cc33a84270852259c43a8e9f112a0bf20bfc33102fe1edc418842b085236844cf891712be283c1cc80e31c620d5435283e91b3d36861ca8831085210ac7238df302523682746c20506ad391e7668e430b551ede30883310cea19cc3db8a11133e245c4af8a0f0732038c2ee8e3106aa0d5c1f48e8d105e391c3fa8a089d1b19cc33a842910563b1443a8d9f160a22bc2ad831f0fc12ff619883eb17f91ede3088ecd1d1a20bc0448ac505431ebc33186111d9a02244a3894913a2263c33a867315b20a844c7839501c63b3456c894706620d5c1028e788113038c1ca86730cea0cc42d580890f6e0d5a746c3951c6219d433984290b56251c4c780e3072a3a32150c331058e0fa45878be90c5639dc0ab82a09d1b0cc47258df306ae081474645ab81c60e541988e15168e0d5c1028e87007600e4098417f8b5628444cf89a11232257c5078ed9106220b421584290f3a30c43d6817f14193b664ed895f133e198c33a86730cde280c08b85fb0c0218142618a011dae20bc2d887250f5e21d4430804d0a093b5e3378a0308423a844ff45ab8b563764416879d106210a42158ed5158a25244e8898f18621eb455f817f90ea225419886a703b205f41f5817f15e20f4c14f87629dab20c421583971c2a3b3c5a386a70d4a3b4e0ec88970b5e2c126fdc81f0c5516ae2d5882f1d9a37ea2d5c5ab1d9b02c405686ac9bf71e743378663066237ec1f58ecf079e0f4456289f3151a0a7c0ab81170c5618c430088230cae125c2c987630a9137ee3088dfb13e6244c4ad82749bf719bc3088dfb151a24bc4bb82749bf719cc33a86630c22045c2fd86010c0a130c727898f14fa1ebc2d888751bf5393e1cb8b4704ea00e44b9872b1bb909d61cb8e4f04e916ae766866f1d9e27cc2d58a8c9d9f0e5c71845ab884237d41c483a70b553b363378ecd00c201a47678a8d12ee3b461cb8e9e9d9f198c70a898f13e6045c2fd8605085219cc33a8875112a07643568ecf072e16c453e4ecf80d2018474f4ecd885219bc33986751d9a24bc4bb8eca9d9b3b3401680290bb93b3621486730cea3b341c485ab074e256c7654dfb912a37ea2d5c82b0ce619d433185aa9d9b10847668df512b53b3621486730cea3b2e43a88951d9307646cf86ac9d8f0fbc40b82cd079d37963d78de49d8b10ac2148ad88b4b169426485049bd70cdc6f54ec388823b064d28017003600644814ebf95b21e045824ebd9c8621d475688950aae37ea75dc12b0d4d3ae654989538c7e2fba007c53111be01ac4a9800e835f06bc06181629d6f06e43368ad89d6b006447b4eb3803225625dbcbb7123d37de3268df69d6317bc2f480c7020d3abe05e85c90bd53ab65828ad90ce6390c2be864d1b8e1aaa3a5c74b054d3aae08b81509d3f10a42158e9e9d5300fc01d85ee9d4f32d46f98ea5840a2bea751c5c9018617aa74fcdf3160a2b643398e9e9d430e9c6fa424f83ea093a74fc89715b215f40ec86aa9d3b07646694e9b8fe22a823a4c33107da205c1e7882f0ed61d2414f879d0ec62a923a6c74d054d3a663038dfc9d2f0cc4718835501ba058a5b9c68116e53a562c385e89d271a045d14e91872e0cc41f68bef102e385465a8e3106aa157410280dd0ba221a443688590fda223444186bd02c60a9c1e94e8f8c922fba746c4a11c8719cc72144a190ea128456c4e8b8d62289a741c7a71449) (ReplayFast.packedGroup 6 0x57e2d9806b11cd056e30e861502be056c31e8afa9ddb0cc46f98e3106ae2c044344eeb895a1df47124ee98eda1b3a768c4a70c7a175a44dc89b03b53b0e3788a66849f133437587e70bd104661278cdd145a268c4b1891b1442046433a86731da23b0c773c7af105d3b4633986751346258c48d84291d8721d4758c8ef1cb621a4744c64d0f02205272dc64f1bb70fc440c411999ba28b44188cdd145a20b466e8a2d1442093c1fe881110960464214842b12c6268c3d68875123623bc6528df710d123be1f788578f06205a08cca1b106210842138a15075220b44d2891d0f3a1e9c51287330dfa1bec130826309be138c08c804487fb23bc127ccdd1456093c4228a18849f33745158a2d049e28645148a2113f2268c4b1891b07fa198c33486750ce619bc50f8a1d10ae27746ed882f1d121e9c6d78a25022e396c27686009d131e84513879d13ba28744d1896312363a5c2a18e5b142a0be619b83751b92170c05e80c305f2176272dc3a71bea110c7614ddb8842109c7508a1490af28842d88a290e5613dc094804b0c1e141426185f887fb16c43958e03188a20c4416864b1da21eb46f1831d1b320b5c3f2424f99ba28a451089f9145a286c12783891b5e0e441cd89dd1cb627744d18963106220b4210842b08521e9c3d688791bea221c50e8e331d62041c0058dda849f337450d8a29144228ac4fc8a2d07fa277442b8427142a1c9c1278e5b8cc619bc50e8d318c0a37f2127ca1913ba109c50a83a7085210ac21089a312c6246c4fc882d0f4e1eb43fa8ec510f2288c6fa8887114a287412785bd1d62385c2eb847f1bb5215e4188b750cc6215c50e43fd99ba28a45108a2d145627e43938ee70fea288c1fe8ae91c4e20bc698831d0efe1f7a698c6731346258c76284290cd219d448d8e87160a081c0708e5b1a610ff633486730cea268c4b1891b10561ebc74483fc847b1aec11e86ec9dcf27e439389a312c6246c6ba8831105a10ac21487a70f5a2b6443c88a50fea288c1278e871c2e081c35a86a50fae1b42127c31d0efe084413b824f0da13b46418882d0d5610ac21487ad03163b4266ec08919ba3b967478aaa99bb02245648cdd108a29ba76fc86510d933760448a1313ae265c4a78aab158e0e5c76f8cdd15693b8e35281ad0d593b7e0448ede9dc316bc2ad87dc9dbf1fd45644edd8b7e175a262c4c51da93b6e05e81088e971abc55e474985e209ea0fbc1f70e9502263a480891db62aa41f688170ef63a6a76dc84514c53b666ee86fa8e933a3c3a44ed7872a2f6a76ac5c70bd13b4e18e87830fbd367e0588d9e9da3376463886aa9d9f0fb45f78d4d102e19343c388688e9302243a48a11108a27fa754c5c50fd91d2604487ef0e9229b274cc2391715398607a8e329bbb130c4a6c5bd0bd11d264a589d313261d2433a8673129a27d46ee8a4307162ba43d78df31c623982724c04b1d312536071839506621fc46438ab28e93252c4e98993106235d44168421085610a452187490f3a1eb43d3886f1576226c4a68a7f1c923aa24a6c9d5129a1ccc37d86fd09be138c130826312c20466717811907013b2e46884d49d9339dc3f64eb98916135a754c5b10d56245c0ec4e999c52141426cc49d09b13a5e3b08e919046189a724c395105a1eb47628e491889393e3018ae69c8f16342db4e1f817e0f526eec6630cde3a645474dcb8b261522439c8730c4d1d261d488451485022604487491d1e2a9a3a4c0891b9625fc49b89bf140e3ae43088749085610a47484dcb9d1e02226dcc64b01ca30aa43bc63b10ed36ce55f86b11561368635386a503523b4a48bc5b1188a062c35548eb8b5a1dc43ee487782b6185a439c1c70c5d1ede35585550d4d1b0613187028c33186429687608b5709741bf44a18fea2a5217ec03f007237744b9417f848636a2044c331011225fc55489bf140e2a9c1cb817f1aea20c44168421085610a45318c310f5a1e9c76282fd14720cc44f583a71bea26fc4bf8879110e2a142de85e90bd61fb424581071cc60024360417f940e0e5c198817f05fb038c1ab821305f905fe503817f1526387c17ec7f515410a863978b8282ff281c1cb89bf126e25fc1988ecf1c2a05fc39387f51542084c1ab80dd0ba217543f686d50d6a1acc2ae8afa84eb0cc41aa83d1079e03740d9887682ff18444f58663140e0e5c4df893712fe0cc47678e151c96298c0bf882f16fa1e743d087af154a09d40d98683036e0f545428375053e28e43b187b710463494315427589422b64437888f11d6058c34283d50b7a07dc3f6417f8c2227ac4df893712fe10842138a39074e05fc3408df5150905fe214842708563b146e584a110f221bc582800d11a623ac34285bd0bda1fb42eb86bb094e135a044c17f011220c4215842904ea267c4af8a050b7e18d45f48db884eb09d47058da11536192c32385aa84eb20c413a86350c96191c499897b13763b4454d4275906210a421582751536263c4e78db884eb376476a40898cd219d4339893312f626ec5028a9b01123854767827508523b144378e1711363b220bfc3310c2205fc17e8831105a10ac21482a1133e245c4af8a0f0c961eb456c888f1c2e36cc1cc88729b6720b46ba89fb133e20c4214842b12be1eb4437889b13fe10844ed81d9074e37d450185bd105a1e9c418842b1b66)))) (q (q (ReplayFast.packedGroup 6 0x254400a8013002225644b087f712060e3c49c8427121e24240128b751a8a20bc5be82f89d930054009801112b225844a88013002200543fb89030fea24f40718393084e0cdc4878909004a0d5c6ba882f16fa0dd41b981e9036e352407b8ad91cfe3b22763c011002600544608b79908a2582588c6511029230649280150026004449c88c112063a3c49c48c188c625444928921084e0cdc487890900620094019864917e20d8c1c488151cb63b1c6a3882f16fa352475f4463918220e40088013002a21044b088c10cc6248449c8b110d1e1a24346893116f2029c7a784629f3312042974f4f806200bc00a801300223e64239846d02963d3a7ccc64907ba0ae45f6894488c70044009801512c2249432484629f270fb46754463802a004c00884631b372fbc4814b1192720044009801512c201cc6cd898d162224942318e8f1205118e3fc846296232fc41ef446398b224f222fc031005e118c22f814a918323045884f83820a17aa588c013002200545888903107a10fc42089251b8724e47478960962300c4019883d08ca119c1b148c1918224e448e80150026004442089610ff224f44a0c64918b10fde42e88bb07ed23064908015002600447c98f831086256422480a30f3a243c484802500ee0cbc46080230d2624e442089610b6e250458887bf11fe34247cc898d0fda353440c88150d720fcc3c08dc310d93e6600a8013002219245f788f51f2305cc7cc86309623005403b8f90928300d4017801500260044382870f0e4a25045888906918324847c98f83118118b60b9862d1f331d7c1f24f9790822582786c0510261230600a80130022210c4ac8f97122a07741c7832f089220a4018802f002a004c0088841106a24e44b088c10bd617a407a81030296073c1dc815711ee3c3447a817311e6263430b4f0d921e242401283ed196a1fb475882051e1923060ee838f065e069400a80130022199433688f3118203d40e781731d1e2492460c90f1212009479188c106e93e5e00a80130022210c4ac838f065e0694414890f1212009407f8f2306ea210449c8961187219b4460c86f10ea230475884349f0724843ce8f93034a3e6405080a3002a004c008884112c23e6c47f826b1f2e3e0c49e4f9b802a01dc3df8f91928a15247c84f99802a004c008868f0d263e627cbc7070fd61f9c4848015002600940088841108624e44b089590ef6311c48c8f9712060e3c62c87dd0c9e3cd43ef8d2d1b3d3e5e018802f00660ec41b1847105253e0e0398015002601dc00887f90fea240c4b085bf1f0623cc49c86611d1e18ac0b988f49f2724840398015002601dc0088f9b014a0c3c3e387cb0a923e4c7cb87f50b7e3e0c47986610c4d3e4e7cd87c7002a01dc0528549127a20d47c94f83802a004c00885bf0b7a3e0a7cdc0a70b3a165c3e28f9a9f2f005400980111f2e23fa7cfc43f1f3b10141ee4f97928a20dc7cb8de89f37251400a8013002221044b08f919f222fb27ccc8f30b8a24c27cbc0150026004419b832f11ea24747cac3ff07b93e4e00a8013002221044b08c591f23005400980110c66189c4c64f8f86120ca26a2c42b1a892e563d68b949f1b34b43f14f8b832206346154f898c0a17ea7c3c7ad0ce620b27c2c4a515b53e0e011868911e51a063408b709f030c9418b4f7f87da205a7bec25708820e127bdc75d07c13de66a48ad89eef10b46a4882e9eeb0ae43b145e78bce18040114f738d8e20527b8c7ed1edf1b2c2ed4f6d9c4a084c2ea83568d8f1fb436385d69ed70d5c36685dc9ed31c8410986d09ecf18ac4794f5d8426243c48480251dd63d7459a4f658d661ad4428432b80ea00bc0198299053a0c141954f638b86170457c4f6190822542755c031005e3aaa7afc7e70bb53d7635986b515f53d6e39989409eb3133462a4e47806a00bc03b85271c8e14aa7abc73309dd3d564a8884312d13d4e7258215041a03947a8c4ad094a2bea7a7c9011e9b16f461c4f4b806200bc0ee811302953d260e284589e8f07040f14c77842a31da7a2c78f0f1a01fa7a1c2430d720ddc7a0c10310b1106e26884d315b5106620c841b00fd3cfe24984f49e7b0f7c16f83e49e77113c1ee4f399382006400b895c9e6f18ac31881a10ac601fa57cc20d15f13cd61f98f338f0e205a798c6b506661fb2470c6af0e0e1e9c47086ea9e5f00fc79948e18f4e20b42c28f31007e20bc79781b90e0e1abc3bd8ef90fba21d442f88e111aa1b3c2c2847f0aa6135433785b29e672c147934f318f4e1c1c357877b0fba13e43674f2f85f62e2a796c3ed06a93cae34887c910793ca60e181209e4f1614792c1b915b13c8e1ba82fb06ed3c8612d83ad05313c7e39d80530a4d2c0e35b8b029e3b006400d80429e3719f44164f198b7e185a78bc3ed06622fbc47788310ca2194c58283d11dee2df40d98ad8859307ac16482a69e2b1c6450441ef83de0862789c0e302613c463f88a649e1f1dec3f24f0d89162142785c6430c8a378a784c72704f538061d38e009e0f1ae43f64f058a16124c25d4eff9de62b6243fc71d1dfd1a1643f86849e07125c2c984ee9e031f9c3754eff842631e277ec82d18621e9c55b4efb807200f44c1821304f13be605880af0fc53bde2148ee69cbf397c10989c29deb129c2804ef39cfe1fb2778c03f007617b2777c861009d) (q (ReplayFast.packedGroup 6 0x2584316c3e71f5d01de2de85ec806b3c5c00a801300221fd44b087f9120601cc31680a3006a23cc0bc863f17de3a9440c4035802a004c00887f512c223040098011002a1fe448187f512c218b40528f671fa20fd42a1885700ee08e44878909006a0094019876b0f02204c371876110da392c382879d0dea23fc3768fd38d721aec42c4fd18a86206440b86330ed63f2e3138fc38b3a1d827b3cf17002a004c00887f512c201d44a282bf0ede3f0c40b462d8c5a004c00a801112d201dc78b87f512c21fe4481830117de206447a83e71f860f7c18580a71ae205cc7e54cab8f8a1a3441e462d8022004c00a87f51956258203bcf1700221fc43fa8301070e0dfc07a80770c5a24c471986631ece048c1d388488c5b004400980150fea258403b89511e2e0c041bf8389070e03d43fc8903121e009408b890101c6215c097862d0ca619243288b05112e076c7e7c1ab035a20c2316c015002600443fa89611e2e0c041bf83890ff2240c071890f121200942ec8819102a25a43f583f50f022f4c1ab8e0f11ed01de78b8301070e005400980110fea25843fc89031f9e045c48080e31f5223cc3448f17107a005400980110fea25843fc890300e601dc49c86611d1e192447a8bed0c5a24d27e7c0111e2e0c041bf838701ea24c471986631ece048c7e6c3a712513d9e00a801300221fd44b087f912060c0408981c31202038c5f58fa90c663d9a78bc421002a004c00887f512c21fe44818301121e24240128969088a10e44a88f1712493f2e48088f301c63ea27e4c3a71f8f045c5c44fc5889e20f27e1c011002600543fa89610ff2240c1f383ed07ba23d27e0c387074e048a7dfc0a102453ef618882669f770e744944fb984720e1a7dbc3350fd93ed622289509f670cec7d8c5c30fd93d7e2558f5f17c53ebe32488188c5b1f143e3862d014d3eb625285d69f5718fc40c4fa98b7e18fc2ec4301860224a27d3c5b10fc5203e407814a9f4b11441ee4fa381ba032a752c3e71d493e862fb85229ef33b7c0264f5b90da228410c4f2f8b0a1baa763c30b0ec53a961ef88f49ca722941264e47857211441f24d99857e0f8a6bdc10506e931961078ea4966f1e84417468590622df43424b0190aa3c9a579c66518710c0600a801300220c044a48b7911c624f418087f1129124863048e4711c23d6a471c77b118332ac40a446381c6084c59b43019242118c4a888c1078a0c040088013002a24743fb8961006600c41ff836307121fe449e83b111ee0ecc4808721121e242462c877b0c921944329881711c608441688ed31ca61b443f28d990f5a1fa42d98b9b15e5238e487802507ed1b1e3d08b2c8bcf099438145a7927a00540098011128a1dd46bd4301802a004c008830111ee1c9c490846312a2230400a801300220c0447b8b0112c20e3c197890f121200945cd88e30b4e23fc121837706e6303c21689350bce1e743dc876315b20a7c36386bb0d72215406e8e4b06ae1944329820f16091b1e48480250fda39dc10281f88bcf03d400a8013002220b437886630986179a2d3c0331242118c4a888c1002a004c008830111ee1b1c49e80351602258447186e3065e0e3c5cd890f12120094397892d10ae3194417882d084210b476386490ca2194c79785a7160a204c56c83550afa17542804ec790ae243c484801500260094008881517da20643c0893507ce0fd41ef83dd160a0ae456c85750cfa029c0b988f298cb118c4a888c1002a004c03b80110f3a1e8449a87610ec60ae413287030b26151c05384ef087a1a2c0b983df0c560f9c63248e3865e0e3c3b58815102e1924328865307e6169e4878025160a238c5cd8ec70fba169c2be85b29d8f243c4848f7896030054009801111ee3b1c363c3c50d8e2c0445c82130e420e3c197835706a606341fd82d105b209f471284ab10c2038c0274b0184260e3c1978909004a0d5c1a98fa11ed21ad43598b009f430634487802505b20fec45e877d10e12e6e2178375036e20c2363c2130e422e6c3634f6d817e0582363c38f065e20541ab85d30d8d2e6e1c78213065e1c841a988131ed90c061808cab17353de63d68f7890af0fcc42b4f07885e03ec1ba45a78e4a243c4848025105a20bc3ee81b9085a169c2d68b069957192449c4b9b8602118c4a88921065e243c4848035002a004c01280110066316449e8b9b125a1c9440c881507ea0fcc3b587810dc621a4436873111fe1e9c6848e4b1c0a3c1c42c4b9b98b224f401a80330e7632ac371430184da2484460846312a20054009801112c22e6c48083c5060224e27cdc6691062185c210815707bd0c061c7832f121e00940718bdb06ae0b547a783010c96191c76443019a8e0b54721830110c222e47cd81d707f53e6e35681350b620142180c90f12120094702887503d207ac2168d2d1a920c027a7c0e3121e00945f485db03221564764c3fb10ba22ea763c7f512792e6e1dc8921071e0cbc018802f1d8e052c0e881dd08f2004c008893911821014490807500e600bc03b803305260a7411c837308420f7c1ee817906160afc053826b0a861cdc3e086f7125a16ec5cd859e9d8f0ee4460840512420e3c197807500e600bc0098011006603d41ba8377084208e41ef83dd0526070c181812702f20afc05386870a862b7a460c92108c624944608ec71d92) (ReplayFast.packedGroup 6 0x11ea7dec41715e13eee3b6874e9f6b28bc52d8ca314a93dd61c18fbd07013d9e15d876691fb217c47e45878cde20b42f4858709ad2c263ac82e516122c2a7b1c4510f8e20f2773c2f11dcd3d8640a88190f020fc44344bd98eda2f627aec68b02e218aa6dbc19302f1187619e87ec830b187430a81b1030a36da7aac5bf0fd93d4e12c86fc89531e142544f4f89be1c027a5c9a90032005c00d89649e8b00b401586d49e4b1bf479286fa9e6f137c0234f2589be09840234f219f660ce442c4bcd884e2ba41b9879d17993c764ce80190036005c4804ed5865e36f2763c5af0c8e243a755c79f144d39ae23f8ed49ccf1efc37d401180223cda20cc011083138be0088f1c9b8700447a24da38022399a6c6c0111c5d353e0088e6a9a4300446d1409d80220272683c0111a41026e008809a80870044021409f8022027a022c0110089316e0088d8c808f0044023497d802225f2585c011161510560088414961f0044587407f802201fa578c01115e12c360088b0c95f3218c0284951834206641f0493d9ea630aa49cc679105924c63ce8702858b0b14174492d85ba0af248ec011123924a61c7832f06a524962bd8f24923b1e743d3897d11fd24661ea891583e20932487c66f0d4914ce25684a515f112465a184d10a661242484c5ed0b0a17aa47bc0fd0bd606b409748f38422081c57d48e38b7a176c109832b094a0d5c1ad87e9066a3e2c368885905b221b2460c0e307320d6c1018d068e470e9421c8ce28b4f00440228043065e0cc44b28cb311e90cae106833306ad0c062228035874a0e12012c0e306890046180802500223f3448a40158f863dd2008c301004a00447dd891c8027070c0914011806a24f4012832b06020054009801101c625a41d483a512b223dc390821306ae0d6c3f487eb06621b442ec82d910263d3a1a2c72312310d0e26680a78b8a19942f440758d1617ea039c4f10c0100ce6a785228063047c1c3402591c60092017c5a704cd00964948015002600444b087f7108225440128073124a046401a893d060200bc00a8013002200cc14c825b047200c2039c015002600444948035127a21044a880a7060201d421c8911080a0f741bf830b047233cc23d832904b600c65c588fe804b24a442089510026004400a87f7004a0cac18080a7127200c403984210872249408c873716a623fa039c07303c2210400a8011002624043fb890306020dfc1a2834312490d1603a840507ba11ec185828706510d0e198811917b60a1c62d4031925221044a8830108860e0407a811f0061029e4948841127224a43fb830112a20d0c1c080f5022e00c673e8930804b24a401a893d006200bc00a8013002224b44608705068a256425580a7126230cc49c860b004a192448a896102a203d473e8f60814f24b44608705002a004c008834512b20c040538eab120224e4012c035127a12ac4878909002a004c012801111e625843fb890301c63d7c2ee85db0aba192c3f38f63166923ce01a893d006200540098011006619243168c9706c6038c48140a791821c141a28301014e0e0408b860e8b4f0c4c76340a7806a24f449684ab002a004c0088929060201cc21c8441088611140bb80a70b4e25843fb83430c1d169e01a8015002600442d38b6911e616fc5bcc63f0bad25262e28b78868b230449689290656004c00880150fe6240c1a288f7006a24f425587051232389407280dd0efe3d7248cc213190e1fa459a48c1918225240088013002a24a4422896111c700d4471893c868b00540098011068923064968035127a0c04017801500260044019871f1b86246414c825704b608e447f8b8b19961abc4608951099a1bb41c080230f3a047c05386911079370e6e1892c9d4b1ec4417449f893e1acc3694dc3806a24f438f8031002a004c00880330956370c712891d0fee0d8c67689609b8700d449e84ab002a004c008877b0efe25843fb890304262cd43f385db01ba03947ae4cdd8b4214925bcc6790bd524863f58be888c3171433285ea868b0d1447f8035127a00540098011108a210c4b088e112a10d0e1808439124a24e40098011002a240c2308cdc8657004c0088015068625241958f5488bf1924619432b92520cac0098011002a0d0c4a487f312060c0421c8925108a370a195c013002200541a189490fe6240c01a893d065623dc1ca821312d224545bc8939006a24f449086491cae24b2195c301068625241c48035127a0054009801119c6117c47f832b11c22de2460c02f00660a6411c8035127a0c041958b8b1f69117e01a893d002a0044009834511fe1cf44968c9b0fde25821a2c301005e00cc39a8f20868724a449c88c1122a117c1c4801300220054019803106c6240c1cb8919006a24f4180890f121200942308ce31ece23fc3f487eb066a0ccc1a183450e122ccc36985d90aba12944a2c64b10b21dfc436446186023d2c0398015002600442108445087211044a88177014e20c45ba882f0cd2008c479811716d20e0c4a2825b0f6223fa22fc8c1122a0e2400a801300223a944818397123218b44b08405124a0cc47b38301005e00cc230845f06fa0a4a7b3c035127a0c0400a80130022338c1c088ff022e1abc4988f178b7a1fb2752c3e7002a004c00887f71f5e2582460c38900620054009801100660e6448e87f706c6))) (q (ReplayFast.packedGroup 6 0x19bc33489b9137a18ac3138177003a047411a85fb0c020a7428990049233307c4e88b7f0132025c04a90171d820cc424f86af0fda2704635848b133a0e645fe8d4512aa02a42138d7515d20dd46d486691a921ec45fd8ad90906223c45486d3035e0b241ea449f9382307c4e88b7f18d6122c4ce8099012e025480b8ec107322ff46a2833104da255405489c9093e26a42138d7515d20dd46d486691a922b6443c888f114a06bc48c449f9362270460f89d116fe31ac6a28099012e025480b8ec10662122c4ce83990d86255405b80b3015201bc48683a517aa304439b8203046a26d41ab849f03ce3bdc06b8ada98d73e1c4e04b7f935a2dfc63547bb8f7620bc17d901298d7307c414884696ff09b404c8097012a405c760848b133a26c420285d31352038c5bf4c438b521eb43ee4b7f8132025c04a90171d820cbc60f89d1091626741cc8357042a0cac78389c112aa02a44868e7911622dfc743831f0b521eb43f14b7f865e3f9c3d78d2d0fbe1f8c34f8f6a96e3119c4d845d3816e02d41d2843908f5122e4d88099012e025480b8ec1091626e45b88129183e27444e089550152243462189a9071e351c63583b91342084c1ab80e501ba174c3f68e7f110a225c08481d91e462dfc56c4c6b983e274404c8097012a405c760838f1362122c4dc8b71016e02d40598c6b0406084c4d0829304720dcc1bb842101ea11ec693814a9887122c4dc9017183e26c441486c3016e02d4059806f00da0e9c6218117029618145c480f1135a00741fe823518221cfc14e4b7196e20cbc75089a88917026404b8095202e3b044e0866f0b7a38cc5ba882d16e6122c1b781b505fe0cc4800448b8b7a27043378099012e025480b8ec109161fb2635c32f016e02d4059892906ae0f9c06a847b18d6052a799c3ef1e65405e4e087f7202d307e4e08c1f202f25044ea50079382025c04a80990cc619a44de90070c5540562ae85570d59401e2a29006a0271abc3765011846e0802807c6350d4d403631c8caca0171dfc4345009853a0a6c0fd8234a00f02540369007003a0aec0bb5007812e01bc47881750579401624b84f0a0071ebc3f146438c8a190c5824ce5899a3392800c955015210c27ffc01d02ed3ff64188ffb836a17aa7fccd5b10ae2c1a7fbc65310313fd632884a70bad31b605a80b300da05540a980cd01e117b605a80b318da30ac2f680d501ea05327f9c615102a14b43b587609fe307fc1f24d5b8f5e356a7f7c2d10fbd3a562c48e949fdb1eec4174feb8ef632327f2c57b0b121f72731c5450c4d122e2de85e90bd62554054890d0d5e122c41688310f5e1eb40da8ad91cfe3f9407c8e6295a71cc45694fe98e061bec14487449fc712ac6014fe1908227525d3c39917b6038c5d34fdb83220d527ecc38705120e027ebc17507c53f563ba86d09d1b1e1440a4d538c862052154c3f51aa60d6a0fcc2a903f1327e32485d6991b18fc40a4bd98e362f6262bc1750c5d2dc6197833118ae26a24d2cd1904c921ee093814c898b03542ec43398bbe02d40598097012a02642de86490bb203540a680f5024e17ac23080d10cc63f52025cc8d136a012c7eb84c480973f6c07a8339016a02cc04b80950132012c06a814d133a3f5c64f80e31d8103163fc89a480973f5c76c8fdb01ea3f644e48fe30e6226845b883390d86255404b8095121a0264618804b193e3b0461e885910f6172406287ec993f3f844d44c3d86663a32025cfdb01ea3f644e48ed91fc61cc44d0804b16e302d40598c3c809732344da8fd913923b647f18b7106721cc44d087051fb625540548c9f01fa012c43c87af063620cc17d827a993f26a407a80b50166267464f815286733f644e48ed91fc61cc44d08fdb01ea32344da8955016a02cc054890d01fe0414081899d02a6053406a83391fae13145b88fe715b50ce61c883389fcf10b43d788328673025c04a8099067226c41d98e8d1d813f8e7ed89c51fae32347f189b49fcb25544868ef382060dbc7794fe19062108407a8fe09fc703d405a80b30b7a12ac2ed8c8301aa26940a6899d01fe26a441884211fc32d6c4d84ed99fb227247eb882d0f3a3f5c76c4c83816a02cc2de85db01aa038c6414fdf82aa054c06681269fbb130c687882c9fb73f5c7194c87872e321a646cfd91392255405c80b3121a13dc7ed89c51fae3f743828737134232342f785eb105a130c3f385c90b8e1eb429184d709362344369820710a932367ec89c91fb63f7439b89a1016a02cc07a8c8d187b0e241cd8c3c991b03d44e4873713421c147eb89c5017202d40598c8d133a05347f089a9020a040c7ef849b1bba148a7efc0d51fbe176a7f0c0b3016a053406a81530e6e268438280b9012e025404c8fe10742148c760849b04263f42646c0f513923f5c4e280b9016603fc07e80f913523f8464685229fc31bdc6178386991b1cdc4d08705093620b44aa80a9121a1ebc3d68ad91cfe1b3c369877b042632344ea4fdf92aa02a448687e70b8e20b436987af0f5a081c56d4fdd9fb602e405980710a5214ac24984be9fb73f644e480b901661cbc29484c30b7a3f5c2f44fd9989a3f5e33789c09fab18ac4de4fd18da61fa41ab4f3f8a523cfc2954fcd8126229c12541938872064c0ca8aea83271fe403c8439073a0d8c1bf83dd07be07fc0c9823104fe) (q (ReplayFast.packedGroup 6 0x3b041cb872f139227044d882a900da26a4197824306ee0dcc0da88290e0a2554054890d17ce1e0c1fe8781177a08f462386f10d723534035886d160a23547a188bf09aa024421a406d8916271402589b5012e0254397826d00da11141d3884113aa2fd41fe89cd135a11b45c283dd0576099c1c38c89024623c40bc84dd096625d21fec099012e025464a8ec11d1e2702154c48b138a012c4da872f04da26c464a80b7016a025c037806d0552099c1fe841d203226a220ec9b107fa122c4e2804b136a026404b8095192a3b041cb872f13921c144aa80b7016a02cc054806f00da2434121832f06ee0dcc07a8421036a11ec1f3884106aa0d4c4ea841d01aa02f4107820517ce0f140a58781177a267462380df0d722bea1fec48b138a012c4da8c950e5e272413687fd13b20ff43d389ad191e02dc05a8d1b08f50aa64d8801d0042079c15489c1133a122c4e2804b136a026404b8095192a3b041cb872f13921c144aa80a9121a038c4e885df18a212e423f8c8300d23b8473c87a91d95320e04c8097012a325476080e30096122c4e089550152243425788c7119a38144288be9066a192c1ab820f00d512e604c8097012a3254760848b138a012c4da872f139227043828c9113aa192425c8c6d9e022fa2628c099012e025464a8ec113822554054890d0bb617743f586470c96383c1ab49d18132025c04a8c951d821ff402589b5017202cc4dc84f50c1a048c6288c828553007404a8c95009626d44e080b7016a02cc03680f118da052c30280f5024e26e473e82a913b1230619b837689732f9c3c189c10c922554054890d0f521eac3eb86a50d5a06b40eb8ebe85531114420847b0c5a2752138c39d088a0dfa062c4271b51012e24589c50fe2122c4e2804b018901c672d8de2809740844e882a917ce1dac02584f700e21dbc4e682710f3a2b5c25c4271938209c419cc649188909c65f3876f139a1c943c18781138216c43f18d4d0e4a27042d8804b093614042c284c30a0e25540548097012a243404c887110d22c1445188b510c60ce443a8f27063e19ac33881b7072e38a413889bd13720de44ce89a9022e2d2a19cc4c30e4a122c4e2831b05de26840268399067227243988e668673122c4aa890d098e1bb43f486bb0432214406bc0d706ad0aa64e089d117ce2554054890d13b235342d887810f061c947c38e9f10d219d443a8ee72005012e24589c50fe22744392848b138a1fd44ea87f113a2026404b80950ff23b044e0864900962f9c3b586e313622fbc4d6833917ba26e427b876f188a273433182a91a7210fc46083dd191625b2460c48b138a2f9c3b586e304060f9c23688c1125226744d481171a4d34e604b809913b21f545bdc763200e1d82154c9c1091627143fa89d50132025c04a87f91d82192462285b10d5a06b45f3876f139a1e0c3c0876b17ba012c27b8955015224341548b7b13b219cc4d88d4d203a21a44d48d5b10e90aa637289c1091627143f889d10fea275404c8097012a1fe47608649188a16c435681ad17ce1dbc4e687830f02012c3b586e304060ce44aa80a9121a26844b683970ec60aa43ce87bf00d61f8c4ec88d5063619cc7248ebc8673177c02584f7091627143fa87f113aa182c5f38ed90ed62764371848b138a1fd44ea89c10c9216f404c8097012a1fe4760807100da19840378be9133a31b45f78339074e26b41d5844f083e25b41ee4b718e223d62025c48b138a012c2f6c7f113a1012e69c85ed138226e43fe84f70916271404b809501321fd43fc89d50c163b045f3876f0c9216f402589cd188a2fa44ec87bf0cc6267441e8b7118d917b669c84f70916271404b8095013227243fc85ed1d814066420844520324096227837e8bdb1ff44dc848b138a27043fa89d50c1619242de8beb0bda267264ac48b1929408e08b83a1070534e669c89d109161fc44e24d399362408c64889d50ede27344e087fd09ee122c4e28097012a02643fc8ec10c9231145f78663135a211c4e086490ffa10fc41e87bf0e862fc4645c0b7016a174c23d83b9191634e274fc9c11f0e2554054890d194a1aac4168b051f9e3a7a811cbe720432754648c48b1921407e05c80b30c0a14aa80ec48b138a02dc059873117a9406e071838d06a9406620e847aa02f19cc5d1427785aa0b4413b50018c923b3e2de8b149a4f025c0378381070620dc2278d269a7b03d42304d279cea1d8a63cc1fd04612cee59d8522899f133c3754c6b85761d8a614c25306fd122e24589d51282270245bc8b7063d122e2458c28983f34f42eb4c11804212fa5fdc32f06ed2dee04b806f013201c43df87630ec21bf437d849704aa39d427788f10a8e05d45bd4b7f888a33824a2c8af063d23f635a81e90da11ef647e87bc92331db43ee47bb888a2f4a24fc71918f1122e2458c1f0e322742245c099012e025480b8ec1183e2744245899d0732127c4d082130f76307c4e88099012e025480b8ec1093e2684109848b133a0e646248c1f13a2026404b8095202e3b044e0849f1342084c245899d12aa02a448687e9066a0ccc7b486d30ab612944a28be88f771fac624449f8132025c04a90171d8227044d886c312aa02a44868b7f078a3514635849f123226a45fd89d51d9e1eec43a4bfb874a1b94626881f138202dc0598097012a01bc03680990cc6) (ReplayFast.packedGroup 6 0x139477a4f63862a0c447408ef5944a06cc516842116a5387e1c98a149a8307340e2862a836720e40d98841143106ce0d98445143106ce0d98a17087e2862566c243048e085a0d9c1b31dea289450a8a2b0842268c48d8963066e23bc6d4837514320924224844714423b047588e5b0aea21d40db80fb0c9226d20d9cef5144a285441b8985145228ac21089a312362b341c98449087e111c4ee8a211d82285c7588575066e23bc3248e1f17da205450e8a270ed635040d94e1f9236268c75889630c9216f46158bed102a1fb4513876b0d721aec3b18851053e387a0d9c883066e268c4b185f90c02181407a8a1b06f633343248249048e0a9c622887503660f5277aca15106e26145148a2b0842268c48d8a19089210fc2238a211d82285c7588e5b1ec623bc7b68daf07220e4c7bc84c309c6286c2d88ef49ef31bec39887fa9deb268c48d8ef51ef214127b6c3371ec615d44d1891b12c636a41ba82390e06130c27684e3143a286c58b81050b623bd443a850510da08fc432804c9deb16b477a4f63930a28a438287250df6138c50d4f5980a61832796c61b0c2a06cc7b64f298892111c7604f278b7a3012790c11b01353c060e480d29dd70ef46ac48099002202276cc427066e0dea75fcc691d7b1f9c58a4e29821a026a4c2c7f31c521fbc51587f1130938a63f987ef145638a440a4eab84ae2f4a74fc5bd0b7e28743448a1e9ceb095414c4e67823605c40694e4984c61bf2714c7f30fde28ac3248a209c1f1ffc37d4dff83f63e0411b4dd185c60f72584c04b0a8a14f40b6817500fe2c2404e4dcd8ec6289a6e2c25f0401368650b83371429363e2b185489a6f19943524d2794c625045324c8394a2084c4fe4c61839211624eac6310c4e06640bb48098fe21fbc3f985f90bf61ffc69b8bf918a231842c983fd092e14ac4ea883d039202544048c99061a0c1c641811100a6316c100823700fa0b9469385489907012c2fc84970b2617ec40187ff0fe21fbc3f98c8300aa02e400e82950c5608d42b18d7d80f219824eac7ef0bf217ec69b8c61092e164c42185df18ee1fcc41b8d7d0142047c08a81c30fa21d7c1f289d49b1b1dec52849d5943233044ea89e3148e0e340718f2c9afb32643e3830f0a9201ec03e8563083e18ac1ee8d3981a205da69bcc7719161fc44218d1a9a4f20f43b181c9061a326268dc81519531dec5324c9b94f231f638d84ab18f9326602580171c5d32563578ca899233aac5124c8b8c9218fc5494c83809638bc62d8c830241144608880f102a9143628685110ae5320e40485aa98c3012c2fd87ff10861fc43f787f317f231443188627038603440cc8d6f0cc205dc2b88c830a56138426e8c611c5d320e025884318ee1fc46418aad154229dc6668aaf0ec23d9c7b1859b003623ea641ca671936297263bc7ef18e3210c5364afd8b82083457e4c6180821144629c2b507b9314660c86310c4e066460ec5690cc130662c5855f0b6d2fe65eb86310c4e06642b6866097eb095c1bf41e583c607940cd805302a12c2e02582b916152fc618a87d097cf1a445f0c4e10bf12f7602580190036005c4b04bdb89ea2f6629385290ace12fa5e6c76b0ec226525d7c1c9164d2026025845708aa025400c801b002e316c717880907052e06029829c96f7014c14d49d9862601ba4eaca5f0bf6047c518406f809601ba4e8c04b0d26369c00c80171e9601140218386939b0cdc5e649c98fce37324e2c77b18a526b61a089ac934309b44d049c187322f6a044c34101111f3e3a38d7c8f9b1de463b465f8f9a02943e7465b8cb601ec32f49b98b8a37420adc5bf02b526d66ec8da093631fa479049ad84da04624d4c71b180126864148118933b1c6c64c48f3805623ca299c02b0a65255638b8c46883700fc20d492d8056383a044c829011124960568c70924324fc6ff490d8d623eea478c71d1dd5123e2478dc48dc316746c745ed8d6e30722e9c6b117b116360588924897300fc793448b8f7e1c0a166c3a51ef907de16681f6883b0c2c73a43fd8b264012154c1fd125902e60688f28816f149c2c6852a816b012c00c8017003623fa059c04b0032005c00d896881332ebc04b401381a2004a04bc04b002e006c00c897c812b012c5c0406f80323632036cac91cfa2a3a025c48b138a17b44d8848b138a01b44d082a91382122c4e2804b136a1cec04c8097012a325476080b7016a02cc5f386490ed601bc05c89a9065e0ff44ce83b9053a0a6c101823906ae035469b8d1e87fb026404b8095192a3b0424589c501c631242ee820309361b8a05cc099012e025464a8ec117de26b45f885d280df27043248099012e025464a8ec117de26b45f88bf880db026404b8095192a3b044d8839700da32444ea89c117ce1dac324826d0132025c04a8c951d82012c4da848b138a02e405a80b300de1b8c24d8c511866175c06a80e313721fac4ce86050a5231040a684e5135203d4630406f97ce1dac4e08649192a012c4da848b138a02e4059806f0132080c370822f12da14940108be10ec61e741fe899d203e26e460c84f487fb026404b8095192a3b04054c921189101b604c8097009626d424589c50e5e272403689d90faa1e9c05482a98fea2752054cbe717ea1dac4e68bdd16f620b2036c9b11fc2122c4e2804b136a026404b8095192a))))) (q (q (q (ReplayFast.packedGroup 6 0x436e5eb8626a1b3289c6018a22a1af1b6c25f440d881a01fa86acadd06e5434e47088faa1a315c43b050cf8392070c1f250cd8386034409350cb8e12404a864c423084a2b62863c22b07620d8a0dbc1d50d4e06dc09947b384821ecc37650878032421a862c77b0da12bf659a8e4b0bba2bf42eb50c39866175c2df8a82a18312c429290bf8abe126285ec21d1ce942ee19f87eca1731fe450a50b78df61c0c3988264a16b046c30050b38f7e2e0a858c22706c542be431804c886f024c4618436a15b061c49250ab8e621bf2854c31104c9429e5eb8524a0e71a4c839509981d6034a839c69100dd0b7e0e383e51aae0b7c15f49d1a0e61a4441c883513a242461318387211a17dc6c95073a0e60074842909108aa115c83a5091a10a20f437c8ef4a0e741cc41e909119b6424c300507388aa115c41b907320ea025c04f9099214b0df438150a3822e0e9c1c250a187da34ea84fc84114cd427612b8384a12b0eac84a509b864a0a4a84cc01b09ce369a81bc7c9206d425e12d8b40a12b115c0898384a12713ac0235091823e419a846c031070e3bd4833908d008500c622b8030a11f2764380508189da110c2209080a11b13ac381508b874a2d8a844c43907bd421e00b801b12ad421608e8600a107110c04a839d088232641c15081803241d283fc7c30f823262450c8a110d941f6349811f20f71be430050798a8a3e0283bc39f19c541d627584ed002e011a839c26100321f246b350718036005c00c8022a0df0e7c5b14da384c6368c3004e598c663962836c7c5107941ae1cf8bf4a0d3098c22a837ea0cf1f243e58c989b4f369c3005065860a0ca2831c3a71711418631f861a881f1044207807e9bdb16fc6f6505f8c56189c0b6905d8a7a01fa6aac40b1aa9416e4f18393146134de31a8d36a0b31c9c3ee49ad952220bc5748421146a0dfc5e9839d140626b450e4f0b87961d42321cef70c863c2c78dc7ad1e353c2e21588ef1e1621d47b046439dee23bc4188b7d0cfe21d456c86431ec1415e02a8522a0ab0adc00c50538e061bf439784ee8807100c200807ea0a31cbc04c504f881a102c03f504d9082297a825c43906fd41261ed8f78a08f411c50487171559411e384872114153ef655386351535012e0258fbc8023012c008441980961062717c04b1c5d370e0258dc29b47012c6d14d4f8096353a690c04b1a4100660258018802f012c00b401b8096006a6d3c04b1b4d10560258414961f012c5874b3180962cc202ac04b00a9015e0258056964f012c593407f809601fa578c04b15e12c360258b0ca08b0b641fb5043a0822acc3f78ab0a0831fd43f88ac4a07f261451487f9156140f62e085c315b940ee02583dd07be0acc0b6807ea0731c2410a8b3305b20d4a81bc4e30dfd40d654e8b6f159140ce025806f002e006c00c80470dfd40c635787090d9d30fe1d58c3e9fab1ac47ea502f85c608d2816c3ab1be93ace025801b1d6532fe025868d0d1e32fa092c5f7024940ae51c8243154540a617382e506c5409e73e866f0b7a192460b88150bae17643538ca5106220642ad812b05fe0b6475650218cde16f43248c171a9a1a9c5f48e4310623f3c17f8924a03f012c39985250a42182402a501d80962bc43b150198bf2180430281209d6b012c00d8eb4975f012c1c18701175e1bf2803c597200b18c45a58627200706644134fe1819a04826abc1cd1aad3eee00f801d097e01f411a4f818ece1d8418782bc9efb012c00c8017003623d27bcc30d0579151e2c984970a8d3d8e0108541057d056639a86fc81b72c1442a80db02b2032a5a0c73716813bd608e83869b9b087c6ca4d398f9620f2657c7a71a01209e0e18d388f6b10840d98a2d0f6a209c6578a270a863732413c827036628b4210882f0f3a1d847324827836628b421088271b9b287c6e68830904f3bd441381b3145a10845b086269deb1ed40d98a2d084228ac41886631dea1dac40a86331ec6289c7528a251ef213b42c98a1d0c4e2dbc50f4f79930a06cc5168421105e3d8c5138ea5144a3bd43ce86fb0dae1fea7b1ca2b036628b477a876b102a18cc21088310cc61ed47b18d61143d3d8e5158ef50ed6323277ac1b3145a1084418882f0f3a1ed46578a270ec2150c50f8dcd8cd22882657c1b3145a108459b47b5836628b42108caf0ed61ed4515882f0f3a3734760830d0ec61dbc5134dcd836628b4510898508421ed44188669143e198c417879d0ff632bc3b58f63143a3bd40e481c50c0218c431583fd092e158c330854917a2067c3b18e6712060aec0fe8a170dc61cc408c47b5809632bc3b58a211ec6287477a8a1b036628b421087f5144612ac3da85d70bba20bc41885bf01aa1e743318a1f1b9a3b040e481c51a82399c30086310ac62c3c24b85491c6a240a6e6c1b3145a10843fa8a231dea286c417879d195e1dac7bc47b58fea288c657876b144206cc51684211346246c4b186330c6a287c6a08ec105d60c541868dcd0ec6385c513882f0f6a20c433a8ad8995f28844c28a291dea286c0d98a2d08422f9451587f514461c7c2558be3183e1abc3198635105e20c45128a1f0f3a1a7c6a08caf012a2f227bcc30d0ec6174c5134caf8e3e32ba6e6c76b0ef2373277acef5143a3d8c5104f6d82da0f8a7b1c1b3145a10845ba4ef59ec63b040e681c90c02) (ReplayFast.packedGroup 6 0x109c5318b5b147144268df8c9fa272126c88491cb21ee43f43678d790fce327c55251df91c228ea8eecf7f1441476e89c849b0e0a12f439b8cbd232b465477486cf21f947662cb8cbaa3af17ac07f8a42a3ab0fb41e951d3a0aa1d8a6c0c62f1b0200747c04e3582ce05c471a807ea39f189c8e7862e9c6b38d404d4da1998236828e8c38106fe010c12e8c98a39f071c89451cd89a217a28dec263070d38be00b8e2f00de0e1a8d5ca59084e290a8cbc56d0c4d46464138fd8a313005c0bb5147950e43f461944bb8db612ea89dc7a70f422ada25dd13b237a46248a384bb0ada18cc24d870509821ccc3f79196a28f1b6c8a34307861a0c1c1744d99889636628a3d13b237a451c8c4c4950ece44c456b83db0c6207348c45147897615b42608519225e46f42498495227618cc24d91472356464432f91cb109a10ec00d86870b3d4646228801b0d1a46428d5d1cb235617e28e5cc3321e1472651d838f1445471e159876698d32ad46348ac8a28f07348a351c5817217fa8e1c01922bd470634687c51ab946fe34485f8a37b12ec8ddc6db178946e689882b30ec61d9c2a187d4a36f30cc52f513b8db644ea8dac61f0ec216743ea51b394ae46c65f78a28a35f0e44589483b803e151441d51ab839a1a1c04a801b062a1c0a8bad1ab22ea20528d6c5bd151d46ae5f791a997da289a8d3ca4b01fe27828d2cac114fe2a3c5b88abaa347103c86351a18232445c2eb519f840202728c8c8370b3d46262ce801aa27744ec25d91910c3e46240e68bc500421b8400d519d87da28628cdcdb114d505fe52c8a43157605fc50851998e0632f28a3c0a3038a32ec318513b8976207c25d8bc517ae108424d8705228e44ec8c85197997a46568c38ee8a32312ec5eb8bc5003e20ee41d8630a30f44e440a515198662a3a8a3c01f107620e4318483b833207140bb44bb8db645448a384bb08422f5c8968c570c4e46443b0883b0b3a006c8c351938e661f528c8c31515ae02728a8c6db22a135866b08016a2a3451c25d9150a31f296c516833106a946365588ac7158a238455c518b94760e4c4f6515197ae44b48c491510dc2189a8a8cbd722a1462618a8760a28f1b6c8a3518796c2255a8b3cb1922ce189a8c2c0170b2a315a8c1cac315922a0455e8ccd1555460630085f90c0e02e28bbcabf22ee2b127daca531f6a27f28bfc7d3012d39967328a2ca2fb295c5638089145145ee5518aa51472456450351799496022450e517794fa2a9c6668ab8976b2ed448951758ede29528b9c76f158545c688b8a4b187227828b7ca6914be29745b88a66a2db1adc78b516b8232296a8b4c0a508b1459e65d8495013d45966418a16a2c729141c78a2ca2c313345c7515f8d0e006c00b8c5aa2bb03440914d0798b6341a2f3c7350bcd456e49a8c0311f545661218b02a2af2b3c53551558232454e52a8a511806295a8a8c62f0036005c4c084bea29f2acc56086b11dd1453655a8ac315022b24358899ca28f451c3f78bd70c4e20e43318421093620c48a4514b84060a4a8a4d113158d44a60679128a28f2f5c31388390cc6108424d87051afd44265628a8d0b7a44228a2c0d1017244a40aa5143932a205a8a0c4bd0982007c4c0512f8a2e159c2604c0f8a16124c25e44bb981e350400c91310976303c6a0801908a232ec89786268977303c6a08019061a025425d86df0401444653f8ac115762ee454744bba2620c441868201040612ec8a0842109364442889cab518062b0a25dc3150976142c6c944bb981e32ec0109113097544e64ca9139156545068988c0f197620e4313513f856a080289ec45108a6006289dc6631afd44e63b68ac0a25f10ec3318421225d44de418882f226b1e9c877513394ae27044f05131862a0c343b1511380f6444a888ccbd0e0a1b4c888512f906229ba888d1111569444e889912d839a07143145113803a444a895c45708aa0062893d1270232296c52888e114a544a60ca8176a24f046452c512586622eb2607c6db181d448e52c8ac114562aec1988de8833705440a9819b01e1448635b86eca23f3a3c50e511d958a2b045088a4315761e7c88dc6b712a940ae8158a06a233111442751178b7a292a88ac5190a1617e2607cc0f01462f5c00e8021097e01ec889c1770c5d35fe4188d7f1591444665e882f0da6443e55787b1155944365648c9f1555442e5648a8f0cde2aa287ad0f5150d43be551866f151143765098ab5157a27145164c0fa1de1fc487790dd00421c1425f8bd7097a01f4399873d181d3ba65608ee9156532f665e8aaf0d6e2ab2607cf670c5e0f6c60787f3046d303e0528201047209a421c87ef21c62b245608c0f157543be36d90eea213327c5535107951a19bc55351058d623da2881c32705d143be86e8021093612fc5eb84bd00f6146428d90eea2032b1487fcac1093e2aca87ac66f154143be7b3801d0c4e1a1c87a87f701e21ed4426846b08ce05548778b6b21e143d687c870521e943f63248aa0a1f71ac436950f9958a43de5608c03156543d687986490bae1f9c2de8c69150d43ce5508aa518062a9a878ca8d150e300c54550ef93e227cc876cc0313d9437636d90dca1d70cbc1b950e9946628fc51e8ccd1471439e5108a2b17e6289a872c32f1625438e4ca90e1902a437e3248a62a1b3436451450dd8d1a)) (q (ReplayFast.packedGroup 6 0x8425d849b08fa01f4258873f22ba0f9c2029166a3db1db48cdc7a11351459e0b68f470cc61d1439f801f01e2459c343801b04b21c0c3ce882d14dd459e3a2873f0cc61a74305915b04b60a2c86c515d87ba442615f90f386160c3c381447d855e1254317816d193e1b6c3fb83d910e6198c249847d004212ec24d807f09820b1c20584f707ba0aac00d85750b3a1a1c8e5884d22923bf437287370e06099487891f516da38cc2de80f50bd2418c26b91ff1c2e234264fc2af092a0f6438288470d121b6c64f50df860a0ba286bc3e705d1388e15583dc98c730c45344c0f9e9a278a424c2ab24960ba21ecc8731f9647bc00d42af8ffe0abc60785170976435c36d8c6309360f642b0904f21da388c42491ec98c7303c15790d71f96437c631923aa1bf12ec28b90df21ad43b67b38625248d388e1ec8625248e198c1f282b3057201fc0ce90ed1c464612876c8ff189a255a86fc62507bd0f6631783d90ecd388e0e580d290931a3c0ba8e4723090abe60786db055e145c71184bb093621247cfc66322b921264249254855f145c903816d02e6388c00e86db181e437c25d849b0e0a1d0439f85190a36142c8df82af0cc61a3400c82b507ba0f9c64f8f9f03c603c488490d9a19a43640a690ed1482466c54650ed974e43b44f842afa4aa0abc1ee83e7081610048a18a6c9c47145c36d91671c46315c87952558c4e18ac2b0816d00fd4786021804507120e3c1c28964981f145c25d8c0f1abe00548f082bb0032494e0b983e4a3c3303c8f086db0a2e494c86bc6270ac2435a929c66324a62f5c62b525392ae48be48e882ca3c3357c25d91e10f7e142c67b84eea2b716642ce870290930abc1ee840b08022122879c49b22b5303e36d851721be12ec24d8705097e12f45eb8c0f00f601f428c851b0e6e315c439862701e208dc8ad924f0d0e16749178703184e34641f3840503c60efc0aa90d921e60cbc9298abf138227c2929ca6b24a3300c532524fa27e097c00c515ba2b62562926c87f13f5492e1418316a20b2acc5088a2b220a2b02917d22f228d492604e809f013645fa923c2bb07c9437e8dd90df0a321b6c25e50df8fe61fdc86f8846a45f4654358921ea1bf1b6c86f87f7181e12ec382922f23c2327a922cc171515490e5218a8f1e9a27d28a3d147156549062ee818d1031437e36d85170fee437c62b849b0e0a47b47b38cbd232947b64ac809d013e026c8f6523f81aa176a91ed1f10bad44fe89f8018a4771d848f787d4a1bf1b6c5eb45178a2e1fbc86f5239a422048a34cc0a50d3148de04e809f013631a291ac8e114a148ce131837ea1bf1b6c86f8517097a1cf439991270fe6145a918c7a70de131768f78fcb18b9437e86f883f0a2d437e28b849b0db612f46078519237e210c86f87f3245245428f9d1f3151d437e86f8a6ca3e347c455d45178db6145a917d1bf0de633da916cbed126948ae26185eca453467440c5203a37e33dc2cd84f0a40348041f6920298ff2aec5478aa918fe29fa913c113193148968b592190f42302c41652239c7a20b2910c1b515b1487e5608a8b08be2a9290ec06f19320e1290dc76f0fbd36166c28c3114a9486652a8089144d485e0688042a42b29643248a4ea21b39bc886521183964842909d107158d48460e18628a41f0f9c69d5189a31220b27e5c5431f950ab6156920d86460ba28cfd055233d482e021804500693f0e2a18fc2a413293c3378a4a9c6b028c71a868b0c55467e3b189d9233e1f52903c62b0c5e1a3465d5205879e06c40b144c7898e2b72901ca49149e31fc52952019436288463f8a2485a71f8c16987dca3ff2a145108b6b13d547f652591f317dd470600b816b238146768ce8a46968b2d1448d51fb850e11ea8fccaa516062a8a15ec07902d6027415e51f781c6176a8facdd9137d47ce3248a84a2f73ebc8bd5133a266285a8b8c8a1042d45562ed818f0bad436e04b8d9312f9145e5e2851717ae21ca6bfc10308352d1e8b88a2e8a2f2d1c28b40cd819a010a5a3cbc517ae35fc31345178a2e2f1486d86630976126c5a3874117ae18bc8ae849b0d1a1a2488487f722a9466e7a689f2a2ab368465e8f1721e143ce51d8a3f180629025a3cb470a2e126c25e87370fee45525a3c517178a436c331868d0d1232ec31791cf09361c1425f84bd00f6153428c851b0e6e210441381e3029a1fdc8cd90d922a62d1c5588abf10fe283a5a3d0f1168e43cc6ec91f316d627b28f9cc03131628344f880e311c547c63248aa2a3df1d841878766a3cf0e3c1cc89dea3b729445748a3aa383479c03f45178a2e211a8c4c7a721a7294c6ba8a3c98d3005c869474b956a1d2c63450d397ba02d400c90d3210d360615e87629aff2f1425f8bd700f601f46c0451797f235fc8ed873f0a2e142c8e0868f178a12fc5eb807b0c5e1d843e39188a3db005c5ee80b5003223ec3bd9030a3d72a3c5158b6b13e947a610d82009c6b02843ea8e34a3cf1f1c8f2c2ad0ec5478e0b8809aa3c3344c6af868f106a122c3b1830b012d476e6af8bc5097e2f5c03e876710e641547c05195a27246526bfcbc523b635fa884d1091c5d457677e9148a213095c1bf83870756457287cc7cb04b21c0a6bfc7450a16146425d87052212126c25f8bd70ff601ec313862f104e198c2fe914921f2454c8e58d7f0c92) (q (ReplayFast.packedGroup 6 0x312c59d52d38fee211a59fc7af167d4436886890ca58b20542ac8817102a0b5432983f7258a21a2934c0931b3e22d493452d18bf213741d292cf932230a491b509b84a2426a7e6c82f0fda0bec0f98fcc9f673ecc56e52cd92160a4a5ffc38f17fd4b2e4708a8ea59342ec43447cf8d5e1fb419e833f2512194c43488d7258a21443e78490a177381485d8850a58f0b5432983f6a58b12942e787ed067e4b0e19e88509edb3db40b692c1861a0f7a95fc01b1e71384e70987eca57b0ec41138292a54f218c95352bb94960cc450e52b9949e0cc451052b794e219bc53a52b590be235424452b38b921fb28afc0b1015626dc26685049e670b348af44a989521f9c7fa40719e6601c257ec4ab15f94ac62ee85d701ca301a957c2b31fae0ac44ac52ad813e1522955c8151efe485283cc02120f14aa65278bef14410ac610d82b105d14a9e02685069b37366c47a52a58c922572780d0e51e02005a951c17521ca2da41f2868b0572005a950cf6719fe14f4201529f8f72134c375529d887610f4424529b8a8a468294cc40320754a5e1b687eca52b005c75a52938af21baa206d03b1aaa10326edc6531bb54a4601f803d0ddd4a3e4d183971cbd4a36587905ea51714f42b94ff787ea3fda746c64d1d19312e382849b18960c8263cc2dd18f1397633a8e5ca51312b43c286cea50f16047cc44898b0a178424484d4a50b0cbc3f6514184263f52594ccad22822ca2941c0f502654a0608e927f89ba011a93ed083070149ee52987b114a949e693b874f0d6e29e46008aa2a4ef2a946f787dca4eb194c3288868a4e718c40cc8dc2a4e32ba4520526f821e010a936c6b90dd5446e52989fd14aa446c517526b8c02144c2fd5269863e1f8a1b8c4cd06e23392933ca1b071e28ca932c16b0c55498e1f68331079d498643c925f8d763d0a3a4c39707362772120c2410e9149764fe8391145d1b6636c8320a4b71e9c3ef52598806422292bd13b105d495620082e107b946168c28a7ea497152462b5239893202728c2c64914e93ace8c28b18858b3d2c05a8eb31d6a0b1476052258fea211a906c3e5062e05cc00c51ffa262073442451b78a8a12643b0859b247546d67b382bb0402150c3b183130fa9468626e8498a33718ac313816d0a7201fa8b3c4c318a9457662a8ac0a2a318cc72551418c6644362968626a1cb05d458c83df0c6206842b186609e0b0a7c1ee4dd182e6004679e801097a32b1455f876f17a135f611c8b0297a32f94553401180220f7a571cae3013d212600b8eb28dbf16f463946dba26234aa28bc601022a183a117cdd1045d142e1fe860080e7006c64c807289770fcc40c44938a7e006a20fc07d1af91066171841e858b0e4487242af855e15b4190850b05890cb687a8ab4858b0c8420c82af0ada18cc25d849b0926344c16284c1222a472a162c493083212ec190910d10820abc4128b0f1a2620f48ec87c91a721b7c397873117a20cb401082c5092b006c0b9863089270c84157910d0ada1b6c26087371092145c2498659083212543188827003e05dc5ac91a090930abc8868b0f083215b4319849b0db63c145eb84c1238e14642fc91ca86431ffc36d82af0ada443426085191e0a18cc24d8321237e21048db43218db62f5c157856d097e106488686310cb2007c26085191e0a18cc24d91410db62f5c157856d097e10648868631161e44bc78284bb0816471c0b987410cbe167c00d8321109145060bb85f9014648ec8e5510d8db610645fc50dfa1be099a6c4cd8914dd1ce689086f1099a29ea34cc047008617fa285c72d0e66130220cc419055e18842b684bb0d321a24343868b221a146428587390e7a1ccc2fe8c9922821fbc8b35141a2822c8458751418cc206841ef510d855e15b436d84c09f3f16c453f4f8188060f8234cc4190d3220fc34c868f0d1a1064157861f0ada126c38286db098212fc399801b108647bc5328cbd22721b3a34cc419055e18cc24d8699108a46da34cc419055e15b425d86db0d3212fc260866100421cf43998079236a0afc4a8914088333e048a8868909760abc310910d161e466c8ae8b210926198c2b68633093610647cf866322923614416879d0d81106624986df096647fc39890f3244a1064906884ca44b0464903ca49188a293a8ffcefd23772aac6228a80a2a30abc7c0863309361b6c8e550df8616437a590c40b164144367c082af0c66126c7e18689108d3f0e8a88bed243d3e068cd8021055e187c2b6849b15ae2bfc7e191ef0f3a457400d868f221a3e0403c866124761b6c2608737234318cc24d87f723414436347866305662c3c416910ca33746ec1575179875e48e28b3c7f3224d327e89c8c9ea2831fcc8a0515d8d0e1a2c00d5141a2d604648bc92191836293a86cc59d0fa5435e3248a38993f2b0453f8ab323362aa228dc64915490abe3ff82ae88fb0e948fd8bd2855f0abc24a8627055e125424d847d193e0f6436d87f70a3621045358a65180629a228dc8730c5e450428d87372449146e24d8f9e88fb0abc24a862f02da327c3fb801f01e21b6c1ec88730cc6124c01084bb093611f43468689003645743e5884121f21c0c7a3874504660c2c18282630a32146c25890d921ae01fa8aec73f0e8212c403f840b064220d4424447d855e12543178c9f0db61fdc1ec88730926) (ReplayFast.packedGroup 6 0xbe455b8b3f14cd0be689d826d05f20bd44d18963172224045c542f9a276413c17c82f5969a3be49488b91171617844f8876d18062cb46818ea51c9623f425282f5160117861cc80e317d20cac73b8efd11a2122217cca27093e080c426832705f10a2e157803325a6211c912873f09ee1d04136828b144a27bc30f89ad15121784551893f130e271c6c08a5306623c5c35a88f69b03413c81d91311a823f2c05a49ada44a1d04136873f09ee211c019828b25a628944f783990c3e24fc4c389c7055e4a6c071832b154623dc5298fcb247614f4685884c91ef0e641988d451dee2ff47c389c118920b54726461f93de0e6449f8987138e18cc58782c71546038c5f4832b0bba39dc70284ad10c621a402881d702690a2e15792250e7e187c14585e18a7a4b5c945428b8e0a489439f874104da211c9698033055e187c6c0884d0d5e13dc8db8fcb0b6e13d4306852305162d349488d0b0f4e2e445c58ef925ce240447b8dd3135a178441648f793c2292c88b910701c619bc73e88f7065620cc07c82fb08352406480882c9a173f2c20a903b087a342a6c0c61f0066211c912873f0e8221346c08e5d8a7a31726c0c2af253638d420a847d0cc6313223ecfcb0c5649ac67980b9193244c423e4d0b882a40ec36d8467012a46e400c8eb30082360230fc6af00664b4c42392250e7e13dc3a0826d0e0a18cc32b8b0f058e187c5a69291109a10543d38b8b17223be4054882d0b0a24046858a8513ce292c33a80e307323bdc7188e509a172fac33789ea81530acc57f80a8920730642db85910ec1187e4238b0f058e195c31982af00664b4c912873f0e821c142ef929b109a1054193861f0a3e1e9c054882d171608e43d38ef917221abc9488b4d09ee09b42c289011206080c1068293074a1e9c6858ef715d2397451c4d0b949e28bc1248e5c92072e442c287a71df22e2c3579291169a13dc369847f09aa234446a8e4b10aa091441781b910bd24062c28a21142e19d477b8ae9256a3f32054c32705620acc47f82e91202240c10183990151187e68586870c3e48ea685c8470cae489439f8d0b0a2a17e2883ca170732278247fc2b31fad00ce423803315721e9c47f8abf1dfa198c88388232219441e883803311fe2afc55c91378f4e340c331910ca20f00cc47f8abf157248943a0873f108e21341dc8657161e10541939137220e3bf289bc76d00a61c143028b331a06080c33182e9052637f47d0c30b03fe09aa62bcb330a66040c73e48ff80662ae447f9107189930de2028b0f064e46dc9574b3b98ae3d9c8db895891ff48943a0873f108e21341dc80530c0a23fc91287410e7e211c969884d00662ae41578b3b0c0a4b7a59dd29b0c0a1e9c1dc80530cae2c3c20a832705624abc4ac8a57022205440a98d2503ba2da400b82cd24e100ce91287410e7e211c42692d3167628940198ab722762cfc4118c0a967f2cfc605c90d186214b46054b3f8cae2c3c20a8327093e0c8610182f985d20a7c59640339546261c4e383b9025213dc019851d0a3218148778a890b7a17ac7d080f505f22bc40ef8d1f01aa176c2528f87226e20b42c381b5167d0be61dc928b082a3f2c17c90d3070635c404a8fd885f340ec36d843d016900ce55183b900a60be48778a8900660c846258af10fce077c61b40339c6616f407a85e902a6130c0e880329f4324fc3198b0f058e4b8a17cc3b900a60be447fc79115e219640ef815502a606545b48fa085f32a8c1dc80530e0a0abc94d88ff05f233be2028415082e14f431791cf104e054217cc5df127e261c4e3812918ba3f2c29e8e35016a44c436d8df514a628f48698d45071e2ba4213867305f123fe1dc86330cae2c3c20a8327056223fc088815102a6035406781dd0bb22da43f387eb016a0ab41668203147a0e3c7094b3ba5b61e9c35792250e821cfc42683b900a61c1459d8b4d1df22e2c5c8823919de1db45528a8b0cde39f494f84d1106603d458f8421006a28fa59dc0530c0a4b843d3826d0e0a4b543bf8b4d1df22e2c5c88b3b098616842fc87e30cc60bbc18f86a51c2e22c2970caa50eda4b5296dd2250e821cfc423884d0772014c969870525b6147428c8605171608e4677876b25c2105432b928aa5c31e9c3828b8b04722d3435792e125c933be3d38cef16654b9694591b71f961c145c5823917221abc94887a71df22d341dc826d25ce4b9403f817d03be3604974890b20aa0a4c0d28167063218ac3f187df0cc616a43bf883305f649a2974c2010ec60a3c3ea831508f5360611a8293064a11a43ea840d1b014b963d383b902520b1c19382b10526242c3b192e50faa134c971866f1cfa0bac70b922110654b9e5428a21226e16f42108dd3081a293a970c3b9025218cc58782c70f260c9c158829312162bfc97292e325c14b960118fd714962ba489b8a350842043c1c252e38cde39f461586a7030e26d2970c95d150a28847eb85bd1ba6293a96dd2250e821cfc02992db0ed64b527d0c5b70c5e18ac5eb8fa0a5b74b6c91287410e7e4b7e02982af18ba30647068522a5bb11ac7ec52dba44a1d0439f8847109a0ee402992d30cae2c3c3c9832717162cec11c8c190b6e0a4c2c8890b0ec93cce6fe81dd1e65342e5c88b3b0986342c2db52d98ae64b5e2da923aa5ab1e9c38287dd0b422cee38286af0f4e)))) (q (q (ReplayFast.packedGroup 6 0xf6225cc45108a602ca248c5bd1de243f48f88649242a26fc3e7448994ba12ac53243218222010a054c839209218c2019c033244a2af43a0826d0e0a2aac0548ac30f3e2ad43b68ac7132e253c4eb849f02be45243ef8b03094a0b3c18f81e9115e22c4428889f1c2e392c10b40a98066489455a8abd132e275c423870525a628b4054876b15e205f4033c6af00cd0a2e02983b90c0a066a0afc7ab20260bbc3ef40a9855e00cc9698a2d05162aac9128ab5158e2af44cb894f13ae211c39f84f70e8209b4382815f13ee038c1cc832b01520c8452d918f06622ff41f48c491cf2080c43191b71f963174028853d026211f415680bb01f2255c5488e35233d11f63be847d10d102a651689f70732038c1958997129e275c3198657161e2fa42ee8415058e02a470284ad14b62ff4434415f855e4b4c145922500662b1c423873f0e82057c190815f0912458c7e58d71210e44c47554489945a296c1988705156a2af43578997129e275c718903909121b44818820d095a129496444898e0a28b452d8331157a2ad481c8e3102be0abc4cb894f13ae1df4434847d01aa17847378a91157a28b406e8331156a40e44eb894f1c6221a446b87470d5e265c30884b909121754106849110a117861dc805325361814677815502a2077c23c8111104e255c31782b120b911f619583571c0a1b342ed415f957a195c5878415058e0c9c158847d14b62aac3828a2d0c66392c09482af156a1abc4cb894f13ae12e48b185e10bae176425280d501ca057c5488b430c3e37041568b0510d219c42f6885115b20914809461f936a38ca2f6c7ab0fae3b8c56c415fa536057c4ab45e180a639bc302811725ba30fa25cca2d1c962ad44cb894f13ae38c4156877d0912083436692b0891328b41988ab50d5e384a23ec2b311fe2bfc4ab441781ba14ca145c03314dd019e15683351f6100ce912873f09ee1d0413687050066270c4c18aad0f4e2a840338cbd155e17b45818d031d4a3e1c33a82fb10be235424487ed06da3f32033c033244a1d044238ab115422ab43d38983138624ec136870500ce27b43fb8a230732213414584170ed61e4457887930fbe310c0be847d14a23bdc6a2926907d20b3c65a447d82fa1dac3ef83991306270c49d816d20be49643318a3b065e3c1c7f3926905a20b3c49444178e0a48943a0884700662ac455687a71542019c3fb8a23109a0a2c4f683991306270c49d826d055e0c8452883311dee35145fe8f8724d20fa44e04321a36e12e462e428b93da288c1cc8983138624ec3198657161e1054163879301c602a42ee8a511dc23e1c4178e311bc5019e01992250e821cfc4238aad0f4e014c426806715e2077c3c9882d0cc643d43028c41251a476a033d2250e821cfc4238033155a1e9c55092d3109a019c4268aad0f4e20b455687a70cc643d473186051bfa189c25c91da80cf0ee40298129127618cc32b8b0f082a0b1c3c9832705620abc9718a870c0a4a6c47d811111fe054c79991da8067211c0338ab900662afc1458823226d0a4646e88b48517019c0198abf1572211c91287410e0a213489b8657161e10541938abf0eda2ae435786d1157e2ae43d383208067019c55c803313e64b4c51488470e0a0a2c57887930cb22134025817d0ed61abc4e7898f0522295c6e985c3055b1abc20b429182da417c844866314820a447a68a8c85232da4317929d1ef50a2e42682af00ce2ae435792d31452211c912874105160ab452b829105f1105e59985330d9d0ab659d85450bc10a46033828b109a0abc55c87a70066211c912873f0e824a6c148807b082e38d45b2847c8523211c1488e5d08290a46912873f055e4a6c3a08c5d1f9614f471a807f03c211f4424832723fe0ab4148847a8bc32cec25cc53d1a150a2e0198067055e2ae43d386af25a628a442392250e7e1d0432b8b0f0cb203cc4268415064e30dc1588a5715d2290414582f9951a0bd62de8dd285174a6c4ac815f823a49ac31080d280cf4894382861105161dac033898702be32f489d8ab70d9e1f743ef890d186220bc2a9857d1dce3e64455858c82bf1c149698067144a00cc4f792250e821cfc27b884705160be43b58aa318862a8c3c98af1073224fc4c389c701c60cac47b8a53161a05b482f884d0cc6422451e832f1fce3c1c4e08c4905aa3a1a033c705244a1d0439f84f7108e4b4c019828b05f21dac30884b92276178489d86af04da187c033864b05e9019e0af806500ce1f7c3ee8b9117160bbc2bc85b3116e239a25cc705244a1d0439f84f7108e4b4c145876b04da2bc40be84b90c3f1e9c357815f169a2ccc8188ef90fbe1f74770929117222e2c106821505de16a4035887108fe235445384d518ae092a0afc7a7169a2ccc8188ef90fba2e4410a855302bd12e635787051d06268c48d8a210da21f7c7138b8b059e23f48b8415f8af2057a17cc76b04da18443198b0f0f2632f417a861f14490bd689d82f52276268c5108a27183e1ddc48687df17223bf47528f871f323b9c45584b8851700cc96992250e7e1c141458cbd22760be44808c0b156d240689d84f70bc244ec6058b8b252244ec5a689f1154a0e6417a80e3065644ec77c8efd24ae3e1c34f867505f60b4c74345e19816289a17cc28b2276489465e803325a6211c39f84f70e821c143198657161e) (q (ReplayFast.packedGroup 6 0x1f44189884f17a636840de894b1326274c55d8a59155229fc5608a4311d616c435b838f1a120b4c3f68e31180d06f60de91748a2f166c80344f3a34a2dc48ba42699e6606f631991f1116e189c3b78d5c82ff034461086310ac618aa08dc2c50f3a019c36c80330e0a1f143e381bd0e761b743fc8c510236178427a87cf04d22a3c4a5899313a62aec52c8aa917ba284451581a5115e16f41cb8cc1148605fc121895508460ddc0818e8684d31f1c3e2879d18ea145c457826909e618cc313862b0ebe05c462144f39b5e2db46d092a91032205477c894505b21e042798bef1cb627e450a896310da08f47a18f1689e72db44b589fd145e08f478b8f8b09e522be6b8884e8f9f183482b411ba53649ac64c81c30236047c021863104d21d7c10045e19cc6147e20f851e8a2f3df405a8c990036006483880171e72366c4b488c5254a3ad447680371cb62e4c40a8ed3047a3d2c3c0833707222554279cf4310d906f616280330f8e1f143ce80670e0a1d0c1368517037a2a3c2f08abb17ba29fc5218ce508ae22ba0dec0670db20b1401987c50f8e1d0c28b84f312ea1fe436b87050b721e746cd884f18ea06f4319918523e2189c315928b099a1d7c0b381710de201fc04d823923d106f63828c7511ee206440a92a907ce0b643c082fd037a2514900802d0f9e2fbc1f88a1b142a21b4672849d1a123d0263ad1fd143925165298e8f14491f3e0168da11492481c50b8a2f093a19b41c7837118e906f622487bb050e06f228bc51700e6107c313862b03861f3a457c0f51fb1145e0198073115e147c27885172405147e2a28e6324e641e2162c0670066378c162851f128a1cec88e4945858a2aec28f8ac10f3e1adc52c80331bc6290c19b8aa91326252c382874314fe09b42d887ed0b820b4c3f18b031a1242ec17789449abb14b46c1451f858a00cc6f18a430a3e28441c88abb04861d0c52c83371552274c4c9894b1aba2c4c5478425084616f41bb81030fda3a1e35c86bb10aa106c75b85e88a3f0b140198de31486019c382826d0e763a1c28f85e194fe2aec54784cd155216c44e98993129601dc08280ff020631fc28285e1093a01343368add10c21bbc752c6bb10a10b160198de300ce1c14752873b058a3b8c3fc883d0f6a0fb48bd4ee3a236294c3cf8a54858b019c752873b0066378c77187f9107a213c22482c49dc7150c3b48761053e1dac771842110793b8e40a8633242a435c314833702ae0f526aec51f09c231446ae4b71a30a47cc8f88b71116d3a96752870500ce3b8c799c7f922e93b8e31991f1116e189c3b7879f0a5a49e2752c0670db200cc743851f09e625d436b87f9107a44c442784491b37006400b92a51b35147e019851f109d3a1e2a186d70ec1360e35b8d829cf326ac1fb451f99ee147c457844724d601ca713c54312e1378e88c883c9a173df405a801b003241c400b8f4b11f60cdc625c5bd1b79310e100809a969f150c4bc4b0189a22c7a47fc4c30aef2e3c5324491837e07240a940678e8209b4382861100ce32f489c849115762acc52c8ac10f3e057c87b87770e9e1d443ee87df0aee3e64151829185220c7a248c067092223fc3ce9139102a18cc87e910d116d019e42784910e7e1d04019870518861e743e388371602252c4c989d315762acc52c8aa917ba1abc8098e27034a1bac625823917a6290c03383371a12092473c8a8f0b7a134c2688ad9163e036c5a6c77f0da20b3c3ef40678472130c5e986af167618cc52c89d313264a6c8028601216a2f4c29e81150136290c33089f5066e05f40cf81a1072633bc515806701c63daa580c73f092200cc62187c70f3a213c3a087051b02342c7318de3160239e45a790fd1df21abc5a6877b16ee4a447bf92c520612d3e27b8705169e206273cc62b038649aa580d2151601378e00b80191cba4a9440a4d0b8c661e7427b87051032378c6858b4f87e20fbc40a8b4f0ef6270c8a3878110da232c257848508fe1baa72ec01700321dec47d4de38c6620641f387c724d6445494d8c990236070c04d86310a7a19840cf8d0b17de20543bd8a2319df0ec410e83629887213c248803319de310a6c0caad23e23162685ca511282293a681c53d21a133be24888ff8e8200cc38288ff1079317610d8201050e0ac262bc1c51079310e61b883c98832ff46cf4c37888e11245ee4c0b864e11ea0dec3a508f606f41c04b019b1a205247fc84f088e112423484670036005c05a806f003223ec02086af2296431228fc447115e3262248cb01227232f43a080330e0a184428f9195005a23fc6058b3b102a205c90a91f307de1242605c83d0b2e18c45768199232123fe65e9139223223fc59d881521fa47c459fc79f16512cee52c8a8f1e4e290a28fc84f160244e405280a30e7e1d04019926b09c240142fc85970c0a147c41e84692232119c80c80b9003a18ac13586330526205410190fe960300cc3e28543160225e4586c5710c4d2c062a180330f8a1d824d6ca8f17d628aa4abc45321ca026a25cc43f09710b162108445088e0b12480c5630c6123fe5458a551e4e28fa2f2c39104860cdc2f248f7938e457c4d948e78032006c47d42c5802e0b1245bc51b158122be34481c9038a1f3c31848a7a1c629b23e7d26b0a151e462288d2101390af615e81768bc32f7c55d43d98a8a) (ReplayFast.packedGroup 6 0x415e8ac866320ae210c8c88c4d1521464642182f5108a29643f88c4aa31f2fac4fb5057a0ae291a8c1d22314dd345630480530e7a369434e81cb038234528bdc79f1f61241e00b801b0032241a8b4d169107e29b2156ce4b055915ae2b585b6a2d3291c7478a62a2c30c9c1148b80a2bf12dc03f5159832a295c55c915921c71abc55887f522bd231e4288895118e438c2a985b1095d457e5538e8f158945660ca82f985f2295a8a5c0e50c9617628a3cdc1226e2c1470b914581ca176289bc77f042a2cca7b0c8ef1ec10dc638a83709bff37fc11a509188aa424216fc1cd05bd1c2e3859160a0c31c4c8ac4fa38b7e4182203c3351f45064e2038192a1ab0dd4082810321a911f63bf847c91c72db447142758b1209d206dce7701b538de77c8e36927b00b449e45e58e2e1792780c1751e01272601f89c89bff242c6ff4945873a25120afc70702bd39e64918e78a24f070c8a24c69803631a2848c7cb21210b7e05082de96131d7458449a186822682841c6bb2105397600d8e5ca247110c5e947b38d6e1eca862c7192189401634490049f47170c7d14d4f84c6353a3c8c7c70f21446e19392bca2330cc48ea483b9076398a61ec397187944562a792869ec702947b14f998a9e3e626dbc1bb1b6d4436582886915b2420c4284b8187722e02871c5bd17d21a94356867103b143464348e4d10a219c48e650899dc212ba267c70f20720ab4106877d1c9a21a43d484cf10a1420e3d582450dd941763d48ad8832b1fbc0ca505785ea297a803caa3156e3ec453c5003997a1fb266ec4c319b93f6630185fb250217e27e6ca6314d23ec452e4fcb956a2a4455e8aab19622a027d8c76d13513b8e7718aa2832b1fc40ca4c0d8b9230327bdc6490fda30ac75886b90d763d0e06c88509e7347c45f74eeb8c123baa75ec6ad0f562492621d1ef05521d9a1cac8f7107900961ca8024832b06544218a6d0fe6298c3249228832b06541da8a67076a29b41da8c42832b38d40ca884a9c6b2aa45508aa311c22aaa1dac3b50776449a0cac1951b03360455d499d9d7a26720cac7f3224e3ce452c8ab31592330451586af0e0e065457ecae91485065652c8f4115922acc4e989931296065464f8a7f13522fe4628876b0efe1df457e8e630c4e4a2c96785431c6a11045ee4afd8c662bf27a0c2f5151d3ce63f986491312312a0cac6030bf617e4968811f09c213742208c6881df18240298bf918a214aa067c0cf032a03ba771caa11556281c5528a3919471c346514ed39a4a052a658c4cd0b6232c275bca230eda289a75aca811cde2c52743c84514cd39665458e7d1549366e00b88fa99db33b48c18c9f11c243f26aec62b0c4e0ff48c04c4398862992676d1392306339640a8c9e99831e9c5644c858f4e2ad24d6c9ad13e931fe2b8879a98eb476c55a406780ce202c44e4c5d89562a02625d23514b5310e4708a6e984329fc2558c7e91cf005c4734c079086291a5d6caaf169f2a8460d8a86967f1fcc08c49598b7a280a4a2d08323a1227644e85fa915f1ffc033489d8bf20ff436b438b871628a236bc627200618c2068c22905d1019e03380330db2019c56280d10ff22a9c32491b281a3019c55c80d1113a1b5c420803281a31b5c01988410dae00cc03380d10f8a1f1c4248ab10e822b143bd88af1cc618ac313817102ce14f43ac895900fe0c9c67682b0915f019c5588c8515890346033803301a21b5c4208ab9113b2b145588b3f157d105e072841681a300cc06888410dad1b664208a6a8daf019c53540d180ce00cc41e80d115de18ac0e28849088e29aa068c83d1a062d3c535844708922122033c0670fea034215ecdd3143106ce2cb854881a3019c0198841057a03443ce81b30c4e14b453482c1921a29920d9c0d10f3a1d0413682bd00ce00cc3828633161e0b1c0d991cb0fee00b465e8a4714d222bc5118a2512c6404c252849f0eda07a436c90bb113906ce5878517104620943e8830f06122eb417440d18e7e0af403380330fee20f4420881f1a8218ac31381b311ee1b5c935882701a201ec80c84dd0a9106ce0198067103e189c296862b107a35043fb81b310820af465e873f11d6124c1608a4714d2374c2de8944858349ac08e837d104e010c03c82c104022eb61018a69093e29924a2ca87121a1e7c54446d79b421b5a457c02d115d23de0519168915f29944b789af115e29a2475c455107922be52f893d093d1f3e051801f0a7e05dc31847438a5a29a45338a650f3e243215ec067057a1fd43a042bd80ce00cc4208033057a1f1c3e280670e8618ac73186270a7a1d643af80b31042059c0b8807f18ba026a3a1c81f00cd0af60338033107a207c40e8e970c56398c5778d410ec614f48e091d305791b7651186af14491b665118a25042e2cca36bca6514ce312c52f45e18742048a29cc63322e913ce19891751cb22eb2162c59b0b2e126404f4269814602843e841bd8f022bea08dc7c51ac9019e0338033058a046c36b86dd0ff213cc3a185e117e21f44050830f06260c246ca884f04d249ac0bf804313aa13742968539237e4064302837f199e0e24174807f037a05f44c989d3157629645088ac1145627d46c183311bd231243b8892c8bc31fe428b826984d22a3c2de912289e7019c3fc811b058a1e7401987050e76439c279851717e2))) (q (ReplayFast.packedGroup 6 0x3c941308eea9f7f1c0c86d81ff24a53bae66d837f0fa60ebc7df4ee38cae413c587865915e20acc7e54e938e02276437d4e3d8b2e164c37d4b7b8dfa166c38043bd8e7a0ef45bd4d7f8d6e1d42607ca5f181e28c26aecae30966027a683ce2300fd0aae58c82b50556466c04e4cfd91c22962651c2b31b861d9a625c5bd14692d5e7498a8896130cbc80d490b948a35fc51e4809876a05cc872924701350ed605080a32371094671e80730d1220220cac0a31e2101ce71e916900e60654343868b04a21fc43f987ef0cc60ed4634890b1c6a462452d8ac90c922622485c603231e11041c0837f0bee095c02a87ff200d09463f889850fde38f403981950d161a1c8b483b518d22d5c128844113220dfc8e8830b062646ca2d5ca25145a28ac4708a2284a338d412886491b022fbc625425195762b248d58b5281df01ec03c879a80e71ff42d580ef04a201cc3f88ee322722f9455d8ac9208628445608ca314851e664a1898b13962c1a32fc93b1306270c583456f8ae21e62239c04700861802039ce3d00e6180c12880ef22d2197c343868b08e61fcc3f88c6908760ae4585929913b201f429e82370ece44fc2b7929b1a0d197e30185f90bf6138426e865f0576433c3f987f118d210ec8da8b0b24aa08dc6ca465f8d320334951843b1e0111ce3458687254610ec00b407384a21fc48b48e3d161201ca128c84522d103be3f98e3d22d221141dd85ab0fe203bc343868b08e62d5c301873d0cbe31a421d8325121633f415a8251241933f667e81751e7a0f9411a91fc9217014c5c0829b121607ec81783dc88e738f4077868b0d0e1fc48b48845077616ac6ae873d1c6a31a421d832505722c2c1ee929907ca27641f384730a7a349414a8eeb2476080c3b5920b21db192440d4fd996ee2ad26aece3d01de1fc48b4884516131a2c3438e3518d23f6421d8b0b1aba43b2077c7f122d22114077807316ad03be3f88e3d22d221142d586030e7a2f842fd80ef0172004421e843b18d101ce8b488450fe245a471e807316120aec7b392a10ec6150c21d87d4a41728ac521832f1456290c4fa91b7871a31227ecce3518d210ec15c92a3246e151457f87691abb1dac3ce8be50be72acc4d48a7e892b028c05081730136125415f85631f0101ce71e8bf90b5645a46ae9195236e48dc9518175087a10ec5b480728b5745a421c88451c7a0ea45c4811f13220dfc3f885ab0d0e17dc90e89d923a20c2c58583dd07ca100c312849909622d5a2d5c5f322d210e442287f1075238f45c4811f0b560dfc9058b568b57180c7ec8be10b560062905d29900fa14f482f85711ece00ba2f9ce3d22d20ea45c4811f087226441bf85f3089630a4037920b0a7e139c318862702da211433085690ada167c4ba865ea31f045c1d7918f1be949c612b829aa4db4b041f1526b9462278c4ff8a6508c62862012c9f514562acc508802514fd49a608f8c9899fb316c0908cfca44b206440b88b70eea43f25fad1810c6117ce1d6844b17ea0eb422585f2a447038c09a520180d6470e46684aea00f14a429385670b6d363e5508a750ba62a92676c6311b1e18aa5abd14d240233b489d90068be71a1c34585f300de2d5a5fac6870d16470a225c44b17e93f367e68a64a36b46d436d82e385c608da584d1950c56189c0b98543161201ca8f4c2e5046d0b9e1738b22a37f15bc260518f812a0e0a7e5d1e9238d38f671e88431f961fc45438a91151238f442292ca9f971fcc7e550dda3e230aa642cab5190a305a7e5ce3d108638f442287f10ffa01c471a92230c9226149128fcb21ba46fc8c75225908a38d491283a91712496607a8e7ca44b19242de9225144a2ab451e832f1ee548963d38c16a4472aec564910b2407330441651bf8e7a345668a80ee9ae735cc3b04957a37e255c8385201955a2a845598a77199a2aba8ffc0eb021a034a8dfc791003244f48df4b238f3631fc59151fd86160a528f4c62307c13e9e3888fa6a3bf1e4465591bf0169476e73584d6996701bc64c8cb31e9502a60548768a33f3cf415f4e3d8fe238f207ccbeb16d603e48cf51d589a249b2027c86110d2013c107827c82371dac3b78aa50f22046c8e092bea33f191c6ea4e3d94be298c8cf8a6f1c7a305a8e6c64b03ae1a9a8cfc83f233d470622991be9c8f366c8df88e70f231e440ba8e46a37f05cc92389569b37114489e84530036366a4abc0a10d1e255c8dcc54509291e463e382b90f2246ce2a28768a34b1a3465585430f8a2bb4318841f18fe0f6c3b2519f9a4e29b28cac41f18fd4566418882d08421e746905057882e0d4a6c3caab1592361c5f24f11814205cc31586310ac635bc20f866107c6067c7808f110a92008415f4f118a8a0aec04d4e93a5962a1a6bfd1df14850bd60828d7e80e33c4482b8ac714ae0bd451492130ff22ae455880710fee2b12038ca8d0b7a3a4c553898f139e251c4188dc100e1415e82b8f1105ea28a43fc9158a323040c4288eb0a2b32104871cab1158a250455350579e2229aa79cc29d05320c141354f1185ea261217cc90d0eee14ba17ac2f514ae2ae487182f505f13a1e1d5909c85eb456417a8f111d0e3c445298f3915753c4633190571e2221148c88c4d14b5464635787f1156643f45f751698fde212a788c6af1e21415e421916885eb415c54482f514a5) (q (ReplayFast.packedGroup 6 0x1ffc1288159175a21ec8bf884b12023a4c8b487f3165e0084927825f07ca0f743f886210c4a100c3ca82e307760a6c28684bd0b7215ca597c25102b22eb443d917f10962e5c5974c53a1c229b2612ca35189617a2611c84b172d2eb62cc859d0df50b9e00a87c305721da431282e724d92cbe34e90931d252b868cf83e492030c2418286fc90970c2c18786fc8bcf3b3c52e4563865e3c5a22dc021003a028421e87d31f7d106671d8ab4846705d41198b1887b701ec6b643d7883e198415f81a11fad06562a1845a82b305643f783d7032a094462884190fe244e42f38733100a45341ed852d0b2617e45d68563116e1ac43d0874e87b7094439a87f107b61bdc37a859e8bcf2fe4628825116f638f412a86270c66314c2b1d13919c9116e3e08b2e87b71fcc3138631083e0f6c80843d7832a02940ac825107ae10e422d85971c7a164c2f3445b832a09443f784190c4e18c420f816d02ea01fc04f8ae1096a13a424c441984a21fc411b43d784a205640ca87ef0fe60294051845b0fe208dc57081751632107c6b78d98846f357c2a191950c4d08ce4808c6e832b05640ca8233087a10ec00c42338fde09441eb872d0e6a065420c802104a21fcc119924f046e01f420f8c22883309441eb872d0e6a06543f782510fe608cc00c924f23d200521ebc1590fde094443d843d109508ce3f98f10832b05641288195087a10ec43d8c2522fd06563f78251032a1ccc3968c250f2a056418a87350fe608cc20c817302ea0f5c8bf809524920c1c381919b0986424c3198a631d6a3f3220cc2510fe605640ca8c25062a1fbc318862b0ac6107c6b785491b32125c20c901a984b0944399872d0fde05646ff817302ea0f6c6128e63232a2bfa6ffc2510e661cb43f781590c6218ac2b18545232a1984898819f1e02026c612c473200106563f7815904a221ec3f9819490f73a4c04a8b270df90c5618a87d288330c4438143bd808a011c38042c59ade0f820acc25102b2211487283bd0832028c27685f90c02181c09083a906fe1fc4402826117f20b1437d441984a2056442283bd0fe61fc420c887b002205cc8bf924f056a097c1ee83e7080208dc5a0914d244a327a5e2cfcb154921ee1288159108a0ef487287f110f6106687282511e6e46543138e630eb2348423943bd84a2056442290e508320ef43f8920d15c22f143ff8b7a978b00845e288451a3209542018569184a314e271901e984b314c8a64ae184a249245fc897d89d22b821dec41904a2056442290e5184a1fc44be8021077a1ccc8a684ef18a63efc1ee830f0fa50ef60108251108a107c3f891390c6646cc79284ef0df21f4c1848d95061e3bac1ee83ff046e0ef440a895092fb30941288159108a439420c87f1227218cc924897d0e663396672914c92fb44e48d984df229a25f464f8cad175937161dd8259064a0a52612c41904a2056442290e5101230948ca91d1002a1ccc8da4c25908a1cb48e8878d253110660ac8251163210646e291b9249230943134c53993e0f9c9124c2794e229d460d8a7a984b02942cb8e3d0a6a164c6138735080626943814951a216490a20cc159108a2c6412886270c5614b40b9841922fe254492485490fe6493c03e87f11bfe1e746128ac3121a2ad2612d13912fa24345d6497d954a2f9456049518556466c20083dc883318ac0b98159108a2c641288e6320be100467f8045008e25f404e870123261cb4800415984a21fc40ac84190fde43948ca8bf918a6028c2768d5f0bf218044a88607024220146124c5384a205643f790e50fe22fe420c91951e6e25443f98f111ade314c8bf4951883e492484984990ac6198488489509e6f43944048015100f006c00c847288332c64313862b083213b48dc85972302309c2394419963218ac3f987ef02da05cc403917f05560f7420c924f10f7424c2fc88052365201e315816d02e6189c58c8e630a7a11cc81d8419249d05660ac80a501461fc412888070e66138c04c859110f61fbc8728f3700422cac5e2901e9e6f2fe4571487b82b2094440387331c7a189a403c159014a028c3f882510fde1fcc008816d1a4a078c43d920d083e35bc1ee82bf03fe2dec39a8805100e01648bc487b82b2028c008816d03c61fcc69287ef21ca1fc412891b90c4e027c2c98e3d16563cdc402926b00b221ea906cd5f1dc646528dcc0a50146124c313517982aa0dfc935513f94460cbc51d4f3784c2309c66d837f0b2e45e26e2cb190f82398c690809e82b31fc412887ef0fe6439478881590e6637148ca8d6f23a20f748bf91b3056a3cda6e2c25102b21ccc008816d0fde1fcc78890e5227e45fc8d982ab09be011c1ee84191b8905663f787f31e2200440b681e30fe2094490e91951ade46e41ee917f06160c3c0ac920d0df948763f787f31e2200440b681e321ca1fc4128913f0c4e45fc15583dd0832493c9248497236634bc906c805100e016491991fd9fbe49aa8e8d0e510120054847c01b0032011c84751b9a1ca1fc41288809002a46d600d9000a3671c0437d83130fa534be39a8d2ea27f43943f882511012398c8008733211e011c69087c30031423e84790daa00313bc86d87c3120e4afc8388bdd2002239a80dc7d30bcd39ee73d8aaa9d6b3f2c3d08eb515693f2e53d8c7d155d3c9637e825f03fe494c8194eeb8e66) (ReplayFast.packedGroup 6 0x1adc6e98a468c4305dc31089598e1e299a310ca690d12297c0bb866323ea11445b6894d1c6612f607a8a671606134c2688239163e0e1c51842f981ea2a8c8fc84d309a208e458f83871471040624f820d0eda3d143bb87cd18060f142de8ef1129a38cc20b82c51b7214cc43481011106235c72882a50f46362a162c5bd180612943bb8aa3164a2d0c17c891915ea16ca0bbca6b058a05dc34484bd0cc61f2c3108a271446287474f86b11c661fb407a89011b41188653486210e6e096437f84c30e53253452f462194ca1ac424f887f190625646e942c5909e1fd41628a6a8be31c6453242c58cc61a248fa87cb109e05dc310893d058a29a2287c73716450b1633186890c9611443e5868f0d1a143c162880301762e5c18586ff098617c44a690f08be3173c2f487288a1f494424d8451104217c4711850f1e6d24f6542819b0b7a1cdc12c8d230bd1188622881770d1e1a3431082c51846200a394c977143a2a1c299849e8c4305dc228884f0d12472c24d86630e6e066c35285a10be3188440e8d0683372a945508a2110fe281a0bbc68922de1a2433181770c66066c25ec7f5109d066e0cd87051b321ca20cdd1cb1b1e47d43528def18de12f4358819a897b1db4637419b988a286c6378c4505fa1b4449e8a7082ef213c0cd883902ed066e3448d9900b21a3c3e5860b0cc61bf42f88263003e049c1df819b181d05de3fa868d0d121a3c25e87cb16421d1412c8703098613bc0bb8d6d178a1db45324d6d8e0a35b26c5c75321c235e2590c4510d12213c3108d8b22dd188658786211641362e6c58451109e212c41083dc9b17213c2288d8b103a0abc683cd070ae61894410926c9a0f413c68351b59b420dd45218a1517de28ba8cfc13313353e967d28630a337114c41e425d88aa09741c34e5f9346397c4cf519395662e3c55d517f8146150c4ea46f78dee20f270fd1e71c3e27728bcccf308f50a061408264a2d32b046c18aba9f4b164c24b8cec858744e440a82c298af09a462b4d6b877235aa711c4511c450aae1558fa4a21328ac4948a4283ab07546cf50f788aa0e1a870c57f1f3141a689c881521ed154e2ac85530d49417e52c8dd3145540ee56086b11565407e26f8498a0371c645114f6d8e8201542924d079eda341a566c79f16061f7c1678acca02347044245001949229443858a4a9f9733dc224884e9f7f398c31584f103862d2a096c993155229fc547824f099a336448b85b10f52141435581a9025a24927abc3a107013d4e5659139102a2aec5548a7f158216c43cf87dc9e8f2adc6568aac9e4b1c3c7924f3d999e3cea79bc68d0d1e3cdc228926d02ea0f7c1ee862524720afa79bc019056a44f41ee4f258e4a29e2788c17119d93c0622480969dd71c9453b4ecf907a0e5443d4eb58e362ac2724c719156538ee40a8aa9180229fa6ffcd390def111c42742c3958224345594177803e125c37b862f062e05dc03c82c29b331f2c7a94d6fa3ba293a4bec97d003535b618c8a6318262972649c1dd192533965528c4514f531be53b8c4515412cbe36b854919da01ec41345f18d1a1a3c2f84b2384b21bfa1cac7c90729240622a91bc901f1a34347801a901b005c00d80408f9f1f0c7a945f189de3a4a1d6c25b075a2ebc67144c18a8a27521edc7c30ed10f5e318862703321f3a012c159004a1a3c2298dd0874705cc173c45304bd00960ac8251098200941b2844f0be20f6c00f817507ae0f7c3468cb3107e41a43c883a305cd17c62278cdb04c2419c812880d0df90f6e0ac84c1004a0d9412883db0be21a34659880d20d10f6e260802506ca056412883db0d1a32cc3e58e488983210c0ac40258ffe009225ec021003213bc3e58d92804b056425e868d04a20b14012801708a2308a162c019227a1f2c79240258fe2056441f8159097a1a2448081270d1a094459187cb08a21e4404e86fb092e1bf442587f304b2016416284c100490b16162862e898305b469284c11e8e203a012d13921c20092591c01b077924060ac84bd0d1a094440188352065200e3e5809d09be1bea25ec15904a214341eb87ff097917c612887330e5a0f5c12881590a1a17c400d92bf012e239c483879d0f7e1d7e7d889348be30564128809f12fa20fc5fc43d784a20564286801d02ea2c6400b86310a8614d441f83d68a1b114469c44bd8fe21fcc1ed801904a205643e486fb09da049c5bd8255013220fc0ca8e3d097913060b68d2503c6053225ed13900b220044018627033618cc40a802487b7056412883bd07b621ec69c801a87b71f2427486fa85cf0f6c6b7924a85c70c2c5cb425f81422b820acc7ff0fe2056412f868b22d20b8c42280a30cc60b9c26084ef092e21cc319841f18fe1d843ce84bc8983056412f868b05ce07340b982e3248e09440e586630df61e74286809b172e034c3af80d510e618cc260450d8a8a126422d887285cf056412f868b22d207340b982e3248e21140e5866305ce026c06992991e7a035429e8b2310e61d84319879d098320b46158a90897b20b48dd445b8ada1302173c2e30a8a056412f825122d2073443984df093215b494c42e382b2097c0e681730d1602848b4825115c2028405187d30042116c7ab8f2484bf09440ac916904be21143ff8bad10f63a4c34e84eb0be24a8c62d87f105ce006212fd169108a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271c55b8aad144a1a3c2e981008bc30dfc2f083868813102415547298ce2217c56c88cd211230cc34f82d31c2d1a3e4e38ab7155a1ddc55b8aa3155a2894338866d0f9a36e4583468d9832429a155c2ab1c462c3a0bbc5df05d6028405280f91a7214343e5884108aa0c442de868920a6299453189af12de249c5238a31066e05dc26185e900ee19c433681031dfd1a2600f85e70e05189680e882324c9179e24b89d482ef122c8cc87ec81f31a3434780f9101e01bc00b8019008e05dc2f382508417210c05941778d1e1a3407c8019101e005c95f868920e2198c65f862502ee2f74952820b1e9632cc7be80b3128a13467478ec0841702d400c801711da231401b81878b7a1c3c62285d71cd6154c6158e33129a30e475786a7020a134c0c389250416420c6ea417781f205da105c10309a613440828add0e1e16f43578dc104161eac809462581f21a343478019101e005c023806f0bcf122c0bb8bdd254a082600b8019245905de347868d0257210405940f981f2210c3448a5f02ee198c346868f02561f1c07c82511086298c3248ddd1bce3a4c53287330bcd05de63b80f8825b1cd43e740f982561e443448177108218940bb812b0e521e44344820900e20bac3318af50f6e198c095868902ee2104104879100e21ca457a85bd05d6274c55d894b13262964387812d09ee253471984c301ea09745c982cd127a28ac50883311c2a1fb42de914b129a13442698e330d5e1aec07c90d10c8e26d257ac8410f222a8c49b897f137e2aa4527894d1c66130c26880f504ba2e4c166893d1ade4aa45108a070f02204c32983971d4d1ca609587910d1205dc42087c705d6198c3948a85149647cc5478a35066e25dc4978ca5102a23bc35286a70ed6367c3b18425034e0a7c1ea472982561e4410481771082198c394890185d61edc36048038ff22b423dbc6490b7a3294615894d1c663bc435286a70af2308a360c9d31576252c52c86c114851ca6095879104120bac3318aa3126e26fc51c8a4f0d830cdc17ac5bd0fda1aec4a682f51c650826095817710821e441048aa7158a192452b8bef102a1dec81f420982ee04ac42086890f220824312ca85149647cc5478c59150e0abe3fc911e841304ac3e386630412377436042098b7a04ac0bb88410f8e1e44175868f0d1a198c5b6894d1c663bc426180f509163a4c87c823906161c143b187690ed6151431290db04120abc5f28e3301ea16f45218a11187204144fa8729213228aa394c5bd1de2452c70a8d9f1c6e1aac74a8924855f2aa451c8d6f187242644f5420996da293c52c9215145e49744fe88170d4a04147c582771b3d05de34482eb0cc605dc1048a6714da298c324896f14be1ca465284d3100630aa104c17704121fd4565420982561e44344817700e20bac33191f5055e0d9422a87f71202298c52f896f124e299c50c85bd129a38cc2698331098603d412e8af5127a1edc56c8cb708362fa462482091c2d1ede71980f51b7225342698bdf0b7a249c4b782eb035203f43db89e31d0e27fc70a8b0521a2218c1028e7095eb0e2484e8db0927b16f405d8eaf013a176c24d8974899f1abc267490182561e4452342af8cc604ac3c8868923ea0bac52382af14be249c5188a670b7a38cc19b8103020a106c35d87ec8a1f183402a8bd8855f1a24331872882ef213c3448a5f02561f1c331894d0986122c185881d0ec504ae0bb884302ee04ac4208bd082571a240958a8b02ee2104590412b855e05dc22382eb0cc6143c09548039c66308c353412b9006262c5528ab7116e30ac719894d0d4e04ac26981a92159200e37f870f15462fcc55d46ff9c6625348fa82f981ea2db42de82f917e62aec35b8b031f722aec57a8a428a1f21040bb44c9a2222dc45f642af8d1205dc42082af05c72c8454542af82ee21045e882af05c616f40bb87cb0d1e1a3434486631c663bc44a691f501ea130c2878e930b7a210422387050e5e44e42649143102a3e2c45b9215120243f2264d03b220a2d6c59d42e382ee2104347868d0cc61322157c17710822f440bb88410f961a24223868f0d1a198c4a691f50986364c26482af10060b8c37f42af8cc62534261850f1c662db42de83c50e0a1cbc3ca9139055e2c8c8828c91144e24f43248aaf1b723cd45f489b499232f946484b239b262bac0ba8b2299232aa45508a0717da34ec24f887f0eee4b1a264c94d098631bc26487051d2531be45b8ce4899347d42de8ef11c6625343e58c6f17e6253426185bd1de238cc1758a7f122e16c426486ab03521b048eb892498df130c5b685bd0f960bac6c78a75155218845f68ff5099234ec3608703140e194c86b82390722041413b8b06984706a40958924981f3a3c56042bd857a291a5cbd1f11e8d2c8e04e870309320c2c31283e482ef05dc3f88a6902ee09443f98b23143227fc43f8a6496471cd46cc4b21a3e62fb45474b018b8617047028e7710b2234458084d50b521a94169864710d92c062d88e0305a621a257acb4316022c0a105c4d1020a040c886841b0efe082c36846218e6236620bbc62102ed2406358849f18061ddc3f684a5067e0cdc479890113f518863fb884e82ef29ac3448a5f02ee256431081770cc62db44a68e3323ea03d457a8a27192228948ea912109a608e458f90f714292bd653485bd14ce) (ReplayFast.packedGroup 6 0x1db40af42c594ce1c3c30887f50589134e16e82be88a3134c22846b78f3e3be42de86b7168647545818bb916da10241248b1f15b238cc44f87290eda127c8a38acc877f2a8c35b83be9213092480941439082050a15ec01700de17820a1c14314be29a43fa85bd14ca1ac43fb82bc8fff2b4c12d875f212a2cc23afc25b215518960898f568bcf1dcc18e87de891321d4428810312111146336894c877f2a145278f2714710aae01f803b00ee25da0f1c45114a9050e07c810102860d947e2844f0f92374465941438fea179c2298101055629ac3fb85e708a6050c0f1810114ca10841df8acf09c61c0c11c8a3121d628621dfc453227a005c00d8ec1252a21fc49a41e382021cdc04c41438bce114c08081e30f3a1f2400b814283c71fdc312810101f2179c22990330ebe078c305848900b20efc8fe475f82da196471e86288def09545bd4625820203e42f387450913189431586330912472a312c45302ea116c312884888b7116c04f82550e06164c56f445ba372116c4be462588a644f400d8d9b120e3f8c49a45f393323c5450745e781f220f40808dd105571f24059425d96463ad453e421794fa12ac558417f95ca2a820a1d2bf00360064483875f11cd0406080825101f2009405087cb1a72115422387ff1d9d040607c8101154e050c562817f088e20f43e381b397e62afa0bfc10114d505de00f817682871b64080c0f902021f1c10b86f6820303e405282ab0202085c17180a11bfe1bdc457884f17e227640a190a31dea275465d817f014a2cbc12e809c82ff31442f385f90c1e14943dd805482870aac10b80f91bfe130408082e30dee02943ce82eb101e1c3c77c8625028602ec0bf8b4b0986457437886eb16ce3ac401e86b91d49050e2f9821701f20294155810105c637fc05086f713b20c243ce880f0e1e2fc44ea8cbb028633b44c081b2828703e44ea852d109e22bc01085e702ee2d2c2fc860f24f204fc0a081430ed611ec14d86e30ff238822f9c2eb042e03e408082ab05c61bdc3ce8dff09820294050880f0e1e189465e85f30dd605fc2618b4a8c4b3be449b8aa914722a944778d3b17da486c83083f1172d13065278a5917e6295210bc0f90556085c592862509812c963e380a1014a20748e9495997ae30643468f590a4118963e3883d061a189489844c18142130404e479194c6297463e8a648d13286c63e8a228583293c5288c7d1491085e4208a690556085c344884112b21fd407c88410142299c3cf8c5509862ecc29682c08d13085c15580a1014a03e469c87cb10820c443448b2f1696130c27287f50f222f12591c7191dd51e4652e85d314c9114652485d314a10aae15584510f22040405080a505c633dc4ec830f109e3cf459282ab01f21144080879116460b8c4278cf70612029405089d90f3a4394286870f1df217cc59488b715821fe451f91a9037b1c3c6848ac1116e262c4a180f9071e0cbc7258bdf0d723fdc40a885703792f7e4a186eb0dda130c5a5901901ea31bc53d83750b0a131e0dc84c696531c3c8728bf318aa447426187f9169617e40908141077204fc149847b04060f9c88445f38e1e32f489c86eb0fba130c2d890190be646148c34b25964603e4155850d0f220bac49b89bf155212f451c8aa5164a1adc4aa8b290ff228845f68ff710ae486c5cbc65110d52ca65548b2915412c8e07c82ab0a1a1e4440742ab81f2208415542179082040452f417789ba4062080c5df020205dc10b80710f222f4256eca6d14c619243fc9228842f03e40808add042d25161c782f98ff228aa10bc0f9020205dc17c821716461b0c17580a50dee1e745f886ff0b7a177c3878b71154a487c52a8e5b0f6e3b84477894496e31adc5f9876f1bd234ec7858a4e8dff2b044e9894b13262aa45dc870f0dfe19b48ea872896772b0435b8b3a96472b7440749018c9229945238a31066e3dca10bc5bd02ee03e417c810105d62b2c5b68d811de2085c3e388eb07962c84324894114a2270c51d8f611202102433688749643293c5508a3915eb1abc60243cb8bbe360455986af1675085e6c085bd197a44e43f682172286205445b921521fa1e7c1e58b2c842f0bac560821715512b763e386f685f304043c8817705f21c3c40744bd8e1e2a8a17cc611020205dc3c88451097a1b0c175880f127a0be445b8ac1102a20643db87810f063e2c4a2c6710cda1e6217cc80f0b7a1adc5a1879f177231548ea82f8927b2aa408d8aa5164a24f46bf83e71e090be62de8ef116da3be439482f90bd524f6554811b102d203e5518abb17e62ada25ec2eb159612f4162821715822504557421796da1e7c5818bf3042e2aca25ecb97157510263388f8282ef040407c8dfe82031fd42ef81770b7a040403880f915963bc417584090f8e21044758a67148e298c53286af16861fdc5188337135e2db42de8a19159e451c56c90c91af5102649e85df00e22db41758409101e427a204c84114c5040607c81770b7a0bac308879108a210244208a6714c626bc4b7892714d629a4080870f0d6e1e7c5dc86c3168631548ea84bd0e5238ca080cacb02020b14458893d908229a2458cb6d101f1e7c58182170d1f210453242179df2127c3b6877703d21f7c13782cf063e21ac4588db9113e085a162ccbd15422a942e982c4820316f47788b6d197a)) (q (ReplayFast.packedGroup 6 0x2b2c6c082ab115e47545b685bd05c60cfc228814d0c92117c72d8ecd17de206440a83ef1cba156c582806b10d2069456c88cd048a288c2578b5b01ea1b7a122c6af2026091485d414d95962f7455991931842404c2618239029a448c6b8850e867f16f45b689bf15522a8495f86af034a23bc62c92890fda2d0c329833f22190b8e1718a4e881b02a442740978152025c1e5d1f3151e31645434097812e02a408080551596360415585bd16da2c8422882e30796342c324845f1032396c0d28ecd102a0fbc2ad8b0515b2316451d85ed21060cdc864824923aa46441bd43cb80aa02a41e543b58f562422171ca591282294204bc0a900aa004408080f91a261efc04b844914be16f4531890114d906fe0ff82648153004405487c501f2150c74b40a9a09a1fd40088055015206fc41b801101f2040405480db159601540df879d115e0b8c1da84f5081a1a3c3ce88410e16404c11c83870226183436b8c1917ae148452e440d820238ba1dac5bd108223fc0a642e381f2040406d909e837f03e408080db115e20f441d912b08ae13d400b80b513aa1fd495f8017101a23ec3468cb1120d036e68987bf08ae025a054c7f51082004405487bf15960154155879d01b628c20a6ce6312ea18cc64040db96da16f45318409148e0cdc4d78a6714ca114468491d52026092458f86af1b822b645a680da8153015400880f9015220ec0a684f50fea210451880f900aa22bc42081011e9218c42108a6314ce29945238cb1066e29748d7895913fd05363fa801101f202a4420810100aa11640df8c611076108451881a51082298c5328a4705c636a40a68bc285c71fdc567414d866e26bc493896f0b7a36a41ba8b170472040c4f18703098613bc2898515129a1cdc0a6866d13fe035411d823f1f0a176a054c0f910790156008810101f2015405482c5858a4042054c1411092114c7c8919a80ab004408080f90152065402a8957058b1f142a18aed0c62107c0b68d0300fd06561b2844f1956202465940558152004407c805502931f1465c4055897201520a1cd030cc1015605480f921ca0044404810100aa477c655883d17ba3d2c00d8019257e1e744628037254a1c3c8ea8d0902861b0c46387f91d81050e5ee89411c8d02a6008810101f2050c0a080a920e2114c0a441418f8a05020a4ccab107a3e44838414386ca113c6558d55081a32cc587853d02e618a2054c7f50022050c3e2879d01f2040402a8acb0152114c0ca80b4815303e40808055029202a40cad1d516da16f495f8f4b002e006c00c88e708a2102447686af1f66404a0a4c0a90169050e07c919b0022050c0a0c5430281050e420810101650506576928d10460acc3b240a9876a05cc923809b1dc62c6202acd130f7e114c04b8543032a389c05440118022050c5e84011858a050c08080f900220154222883d0f3a1f442cb859b0b220b8c31288af0282052407c85bd088a20f43ce84c916e222dc79944c98d8603e4222883d0f3a2b043cc86ff0e1e08e43d98bd31421052635b82390dae0e1a0a0c2e30b7a2adc91e849b09921484292860d029205041c04625858a015400880f9088a20f4134814321ca189411c879d0d6e203c07c90e5020220f43e882390f3a24f43cc870f0e7235743168d188f332b0438791208d6f32f456586ed101d18962228fc1204901560a182e3002201540a183be8b4b2e040fd826a877f032c2d283bf1549032e59d8aba80ab050c1718143058a004402a843f019616962d287f90c9216f45b38c2b17e6203c8d48ff710ae20541558ecd01ba28fc19787810fda3f4c43645a58c9216f489c91cb18562fcc7a3881b08a228fc557818d0812057c5bb84ad05aa1e62065c93d154501564c98aa915822aec38786b68023050c08082c5002203e46f187c90b4a032c4be8649041245d46f187c90f3a11141ce90770c4a0dfc30680550dea1be43fc9007227217cc71d497d820203e42d28445154a4afc4be8b5b038618ac3fc863318b22a824bec76f1add16961b2897d196500460a180cb002216944c087f90c92461a4c0ca85149e28e455285bd066e37843fc8aa08b4b0a8c3249174863728d41c78a1c8547293c55290a11441004606580f9058a050c65c87c901f210fc08082a30c9200440b9820980360822151c10101f2374495f40cb81f20b140a181010c222a3c5548ac1019611146f1879d0f922f740d2897d14b20a8c515839d20ee18941bf860d00aa1bd437c90070ff229fc7d88ab2854716f456089931296274c1988acd0d860a8c1cc839713ea1ffc50842a3866216f478b86bd0d7e231c6dc8647054603742ed835506ae0fa40358871119a228c25782190b621c943f1831b04e61694726497d888a05cc4be8ae104c2333a065c143058a2a3c2de80cb1302290c52c83370ff22b32572c86d10d2216424481031e452b3681d87ec930303e40808cb907fe1f244be8bdc8197290c2de8ac11552264c4a589d30c2228ac1c7832f1b7210244c08a5920be1ac435e86bf118e191c151810301ba032c7038bfe8547214442c886911220a8c1f483d382c60f4a4ccc35506ae0fa47ad48c79b72392c4638c32930303e4080843f19721f246e88bdc92fb05cc22983de91631fe451246b797e61adc52142c5909e050e4208a6b14be050c53382c514d21fd438788b114ca) (q (ReplayFast.packedGroup 6 0x101c3ce85751df2046c11990e917e606f2119c70f1296290c53f915d0f322ffc2638c4482372aa408d88148447025c42741a1812e01c407c859b1971050604b8071234a025c03880a3002203e40a081a1087e33dc872879d20320aba0d0c097114d050604b80710022166c67b843f114d025e3fa80968243145c47b8cf6812f01c400880f9012e150c0a08841200a130c2708790812f03e404b88410e862b7a04bc07100223cac27687c91696429400880f900e213b45a58841014604041ca80970242207c58c409789da17e45a587c901460444302845b0e8a1bea038c011020203e40a6809700e2470411988af0342115c08f884f17262d2c2fd87fb05020b0c2848381070e0e9423b8267039e07ec0b38dc30dc5068607c8011012e04040a68071238208cc0d08281058613dc122844919ee1e7436188af034a177c11190b5200a2d6429e85450eb203d40e180430c56079c3fc86330cc236840be837b1d9a0a8c01f840b067e11645f78b6713ba28547b083931c0a0ddc37487ec88b327d49058a2b0406038c371849b0bb9102e01f8ecd1b42248c5178a59220e27845299133142e3c8c38783f317d239342c28b008547102c1514223802203e4080814d012e01c48e08233034209142248cf70f3a0a0416184f70d8622bc26187f90546088c319840b867e0dec1d1c70f0dd61bc43f386b90d7600f42eb85d9005a3b846ea80d91c9627721bdd2a915510cfe55d8bef1449088e26e8f5d0c5621cc02381c302ce14f43ac85fb00fe142411186e2854748544f08a53142e1c3c6364281a382045415e8b4b1f7e147c27841a18022025c03880f917f204040a691c10466091422482a305864a6c67b879d159631440d28d81050200fc26190b5200a2d647b684730a7a03d40e1862b0c6619840be81a1033e33bc6d082e313123be44a58aa914862acc9058a2b071e3c8c72584ce8503360437591930de20a043f386af0d721aec01e893b138643f44f6840d1e861762161c60f11390a8e8e08115057a2d2c7df84f1083e31fc83c424580e2213a119c09701f20404008814d00e21efc7e54071802203e4080814d04661fd40088cf70f3a03e44208245020205345658071023e2d2c261838704723b0a139cc9b155901c6122809701f22b2c0088cf704e61e74420810100e205340d282c3216a40145ac85f90a8a30645eb80f5022a070c02187f70c1e416c3158da11eda2c3c41282c705622d145318a4706321f8c53382a3146200fc1bb824913c6310450c42c3848a2b2c0088cf70f3a210426182a2857b04547c442a38aee299a140ca51171e294a139c7591d21091607c81010022025c0a68d130467207c6a0409781f20044080814d048a33dc3e88011012e05c61b289d0812f004407c8101029a09141198c5119ee025c15e8171200a2d642fc91d9022a070c597860f0c560084397841f0ade1c0429282810dc505c615e809701f20044080814d048a08cc67b879d098613ac27287f919da368487381712126079c26082a3181e2fcc4e9894b1326290c53f838f0b621c943ee87710ee638c43f185010a0a34b424e886b04e63bb2151c2a315510af604b80f9002204040a68245046633dc3ce82af09ca40145ac852d038618ac31982c2855f44e412e8d8f24ee1f745f98f9e848b07240e28fa5169508ce080801119ee03e43e888410f3a025c1198b2f169613943fa8fcc846704040088cf701f21f440a684eb16b2070c6fd414d802e201a038d28d0f260acc2058fd715fe01c467f8472812f004408080f90466201c0b983a3004233b202ac01101f20404119807119ee213c02a817319da18ac010841f092901c6229913d003611ca02acc9916622d2a008c01100aa025c5538071029a357c3b586d917ca2b120a6c01100aa03e404b80710202091453540a9a0ae175a04bc0f90022015404b87c51956150c71387691ef200748bf409781520154008810101f2025c19f80db029a111441e879d055e22bc1bd84590972192424482bd0ff219242de8b6d0bb22fbc56889a312c63d846b889dd1ef603648ea92c2857b0af426844899efa13244f08beb091113261d38cc689734afc3fc92a91ade4ae45108813138235c44f54459955229645ee870f09721fe422c44b98d7608f43768a110472448a22cc5bd1456452c198870f034a264c4a589d30d8611643238d7113ea47ac1cc80e31382312424d899907d2080c6828e3688b335c44d643cb81aa347a19fc0970152015419f82af950a2a3c1578a4a867f040400880550152053404b83cb067e11247be92bf1d1e1fe4794433f802201540548097029a0f2c07c8101048a0dec22c864909720cfc5f790b8867f3a3c40186490b7a0aac619802d08123b3441e8eb10f3a0cfa25cca2f1a221924387896b12461b0c68491d5118e12263fc8a1688b316f449b897f137e293c51c92bf097a0cdc0d287ed0d721aec206833f0f561222206c8ef24ea3d821e5c0f90202091461b80f906f62aa4228870f14b2290c19b894b13a61b0c41e879d23aa0f2c4a290d487971c3c8ea8aa908a2290c52c89931296274c21183710e521b021bdcaa31576294c74788b0867f0cdc68491d5181a122442882490846040c1bd42459a261efc780414d812e02a402a8adc812f02a402a8011020203e404b80db081a111441e879d0796) (ReplayFast.packedGroup 6 0xe8c26e8523217e01b41dc822b1ab2077c161422b877203b409b822a8747010c10e909b19321384291858f17c103361bd8115022e044408681270e761c1403683b900a6033409b81df0746326416184b10086087484d43a3893602941d18021096209ac88d807e8747010c67783ff17ce2f843a58663231103361bd81270e7a045403683b900a63564076822b0962033410e909b19322f9c423437b8fee0dec06a810d024e1cf401983958e760dd21bdc10d024e1cf4019873b00da03d41dc80531ab207443fb82a308b20dec4a08a8e86f701dc23084c3153a322c22f8cf10d5900ce008803286eb0a8c162837b0bb10b162df85bd15050a8e5548aa10503322c62c4127821a01b40298127014604543fc828100422f6a140c06d0772049c0ee8d59021a044c02983611e71049e086806d0772014c0938d59058a0a0464c84e109b60a8c00e810f04d611e414d428180da0b1408683b900a60c945c0829b043a095c140811109ba17dc2394127821a01b41dc805301d603b409b8395019a0dd429384db09ba3264093832524e10e56010821d0ff22d4400c82a309c22f621bac0cd0962103c03f832706e9043603683b900a61cdc09f810d1932138c162852901d616445c38b83024d043639b83b900a642f4036810d0392077404d8d5909be03b429485270ace08ae2078c0b00fd04fe12c8325053504ee13f87008197138c2da852480db01b430492d280db01b439b813b0772032c1ca83628197182403687370772014c85e8203045604fc1f3841307460c9413f80ca8747004439b829b04b2101c22481cb1a260e8c8804459952a2a842308a86880f419c04c413f80da1cdc1dc8053217a04fc19f80cb04fe11ec41b84490131032e81b8c99021a3d3c04d406d827e181409d83b900da101c1b180cb087e0f7c23d8c89219a070c13f85e0819701b41dc86090276181409f80530ff2101c420836304060044065847b051e0c9420f8c8b08b611641558c990992430c6c08c59005a270c51d8a9515422a1c232c665030d116e55c8b7715611166008918720da163c2cc88532185107e5478aa9153a102e31a82338cca08ca065c0110ff2210432d8363044e33bc41c8837088e11242228469193243341ba81a30a3a144c03f859f0a6e032c6459186880f104c1f3806d0022181407a83a3151e2aa42308a9c8747322c40c439588e22e02036c3b902761fe430280f5072a0d8c1f384131c6a3ebc036439581ea1814101822b0fee0abc71a806d1cfa3f6455e437b991618d454e4375867e0a6c23d837d04d50cfe05280a1064a0a6c04a847a858b0ee40298d590a52149c0ef85670587103c858807e850309ac05280a105010abe5ab8a908547010c093821d04a60a62140c4f5003e049a122c10d03ba347a11bcce304b62eba06bc399066a035a119cc33014e1a9424d8cdc818303040c68afa844716fc54f41bd8222424c38141b3930a056452d87ef1dca2b220d0c5330bb506560088a4c82d717145794149906a20dc0e7411b8022046a0a1ce6f08122a420a0c1ab03520dd2090c7f71459046e34384e52365040662e8ab481f31f1c47540db8036005c00c8934812f3f9466887dc80e31e0458840598b7a0e3c81c8db91b8211442048b06802300443f8801101f2094403887bf1086344c02c80250202036c7a48c61012e18ac2fd811b10161bf204bc011004a040407c825100e2344c3df884300b2036c7a480970e661bf4315811b883e465420e876281b708dc06d4097802203e412880710f7e0094689883b012e13bc707407180221fc40384097804a0944421839480e3016400891391086314a033c49709dd016641f801180b22a9c0088a5700ce2b14324807100ce016487140718ff246c2008c059154e040407c80110db22b140ca81b280ab41f4018401180b2040407c8067058a019c02c801101f232e402a80a30f92165c2cd91770c6205d480c405581f232e408080550fa1019e36c8059802203e403880970236145c6f180f900e2004408d8517012e01645b48aef22fe05ac0a14059802203e402c8b4b01ea046c04b814100e2145c67b84210ff2130487384f317fe290a02cc11b012e050407c801100e2145c0908cf708d211ac23384210146040426184e10b2613b403384c10586275431886d7003a44a4135814b00b22d5487384f3101e1c3c8ae414181f20044038811b0a2e025c0a0854315de107c63f87608283004408d809722720504802852d029236048b491871b0622da0a4c0710022046c07c851702420504802853f0a6a17e45a580f519ee11942338421012e028c0a48605203202e47f0801d0c5618cc20f81a106c62fdc11841a1a36a479c8ba8a2a829317e45a5860f02221c0c95686fb04aa1d120a0c09700e2004407c84e10b2613b431386331ea5046e04b80710022040407c8141032a113c7e290e51e56165c2cd8591109e189c3188b4b0bf218cc0ab816d01ea045c330860f0a9a15b427b81490ff22b8c0f380f91f8a1e7408081950d86203c08d83a3007e06f48d48b6717e6101c4f88be901c606820dec94b13ea28ac5f480e3080e06862e08dd50bb905267e2879d1eda1adc11c87ba8283025c03880f9029205040d0801100e2028c07c8097044610fc872901919ee3cac2cb86270c661fe4407870f169603d4318815721ce)))) (q (q (ReplayFast.packedGroup 6 0x2d424580db044e25843fb8ec10b4e3d52113c6390411010614584ef120e00444de92bf0032006c00b80411e3a382c76087f70ff2089a020cc99002226f495f801b0032005c0208d6b0772052c30280d520e218d4615428b89de241c64c806f060207442328f1d09de0a2c48344659e9600444de92bf0032006c00b804702d641c480c8663201d0a2e64c806f06023d2c00889bd257e082c424801b0032005c47688c5006e008c14590710c6a1192277c011137a4afc1a190710036006400b814d0cc631144c68f9681b7006400d8017008e01bc245870101b61cc435888fa84174afc105908709de41c433780190036005c91744ef89de202c27792bf0c06241c27a8251137a16fc31a8b150fe2239a27ac017211d13ce222838489df006c00b801918b5136e03c82b3203913362668b9089a3192456444cf8bee072c74944cb81c21762264c84314c1131e2558c1e89831c6c2558a9d048a3afa25cc7eb07320d521decad309d6096c3988b7b0ebe3bd41de8cdb1b9a49a225bc9bb0022275a259c00b017e3e8c78c85810a6112563378665091329140088a3688ff28f46578a4488ef2b243348a9c88e7365c564445d950a2a3c31c8a82824f1654093445ba1ae290a22cc5bd1509107e737801105890efe6c48a46875b36a48d3837887472a5454e877515310e562ed837b94fe12ac55943758c7e29b21aece7d14950c469018ac8860f090c26587a90de1095e12b87ba855f29445c88a5285533d94151c77d201509be3ee86eb0b5216c423f84d484d72ccc3ef88fd059e09bc8b8424599162a7431a8aa884571cd41d64147883231d2093c1cb00d903c642f88d50b7a38cc2f48cb70016135a066d16122bd032e5c38ad308862c9a021c053077204fc011846908d62f5414d8b8100de12440e4843d089207340e286090c0a052c154884700861fd411a407389be12cc292404381aa080c03e8079045203c400f8fbb0a4a1be480e85491b4218c43da8357024e47241c782c51bc228fa011c22b019a01fc02980430e6e0ee409f802301d6091400b80cb0ada051c101807309c61fe434686090fee2eb437d86270f820a8c135913917ca43fa011c7f70456033403f80430772014c39b90bd027e01cc30283070ff2032c15784df00450c1e39b84b70962027c01142af8fee08ac066807f00860ee40298737217a04fc03986050ff2032c157802392ba026c0118227206600443ce8c17210d0abe02980430e6e1fe4346901e819b010c39b830680871fdc06680d50772010c03986090c0a014c3fc8d1f03a20d740a3820315960abc55d8ab31552107c35780110da6442c2ea86a6855f1fe40398605062200441578e350c9220546c0877b19090c461dc80cd01aa1fe403980430c0a347c0e8831105450d7601982a306222a3c54e863517950c4664586a718b2375a135c2a315362b1467a8ab0844f258447d898d18b1051e02183b91a3e0d8c2378b80824f2a347de8c2a819b01cc30280cd09861fe41ba8011055e38d42de85d9129a192488540cd8ff201cc1158227019a029430286090086014c0938147021a2e4c423422b80860ee407681df1a3d089e3fc804300a60ee40ee814b014201cc3028609024e051c5c0810d06ba110c6494147824e0c641ba8acb00220abc71a85bd21ba176c24d85d90a4a19242d08cc10fc504361dc80530b4a0a6a066c0730c0a182402183b900a6033407580170ff20b0c19282cd021a049e0198374821b005c036829b012a276418583750d1a004487282af077e2c343b240cd80a60ee40398609019a04340088033024e01bc5e08c68824f010c02983b902960c9419f835d170104360398605024d033602983b9021a01cc30281470ff20b0c1ba860500da1824029801100661a3491b84b10c4e15a4292407380860ee402981511ad6035407581dd0fee0334113810d04d608ac1bd8311002201cc019900686f708ac11380431ad6077402983b90e6e1fe409f801b17b10c461ca90068457010c6b580530772054407584590fee033411381dd021a09ac02384df092e08ac00880730066189c60e8f3e84d717fc26e8698844f03340218bcf06220334029845904d600440398033044e0c9c03f85b50a6a465c29542278622010c02983b902a20044039803301d6116414d8b8103f6011411384db218201fa188c45900a61cdc27185290b6a01fc183c227064e2e02135c7f70086014c1dc815104570354093c7f906e903363fb804300a60ee40a880d5019a36942cc858f0e761cdc39e80330a46126c093869106e9049e2ed85bf153e2a7454b88e1152903360218d6b03ba014c1dc815101d601b4086927f008635ac0ee80cc821b087484d8018819b17f4036c69700221a72021c7f7019a08ac1bd811502220434093873d006601b422c8179022e0ee4029826b060e0c9418882932236087403f8043096214ec8d043079932117427083ff07c60acc15d807f008612c46b4426b888e2f9c64c422b819a01b4093873d021a0dec39d8115022200cc38283b900a61e5411580430746087424d909b19322f9c65e918d20d2322c774422b80da11641bd8117021a049c39e80330e76014c01084dd0456148c258840f00fe089c88d830704d511661dc80ed080f077c6ac422ba25e12642af858b0a9503361bd8115022201b41dc8053019a) (q (ReplayFast.packedGroup 6 0x164c3e980a31939165e52689e11c16285a2c9d07321b1164666480168b1716fc54b45818b7e2812069c0d3013515de7458a228ae3296c1988a2c8adf180c39984e51c9e15b62ce828c8abf174c50d45278b020a9445688dd012619fc88a43d9a046045c6b88d4e821f281c4fc839913b636c46d783890a4e157c008811913fa37d4501810f14221014488816d02ea15b46aa8b0f07b115b60088a13183628321eccaf119fe0f648f0410f940e0e246d78db113f20e644ed855f0022284c293811913fa37d4501866f189a282c9198d7120c60dfc00b810f04c219246228c5914023574504455f93f2149c6fa8a07140a280c33289f90a4e157c5088841023227f4202891105b636dc08783808abf18e4353881917de07441f382db13f915266ef846085b711ec2a482db07b91526832837e8a4f111421c8a13011227f228fc34f0bb5075635381d50d49145e50e8dbb0cde0044516450f8cd230c2267c59d00d911f6386886d1ce63d421adc0e307321dfc1ad85db174e1fac23e435b81c60e6419586cd01ae0d6c0c88f5089831c1c3d492930fb9128e42a84a3160912ee3b185970ecd11ce3e08d6688930e945c4426b8e0e44dc3bf826a88232fa44f143db950a30e44f543958d26005a188c32f236d0b861888aba8587210c531429585760f8a149ca391aea293a147c6b90b950a362fe84cf0bf108763978201975a3a4a09dc7bf0976122a04fc719152901163fb84111b86008c04f80d501d6011404d8255043a0804170875d057631fc8e7813b050716fc54a84c114e5011604f8361008a13a424b84eb0fee10446e1802307620a0c3ce87bf0f861bcc37c8017052a0c9c63f88731b560b1428b882d0a3d0a0e1d8804509d2125c2758021013e03543fb84111b86008c14689790ed225c42b8830d05260c941418016851b01142748259002e125c275809f01aa1fdc2088dc3004625e42b8828390e60b1409dc3950bb63ea41414045813e03ac01187f70822370c8df813b0f821c0c12a8ce7008904ee3fb813b0df61c0c39a825908e6005c22488468507331454a413b813e008c3fb84111b8646fc3ac875b01d60d8424c809b04aa0802088c28f0275027e1d88363013e0774088828304ff1f040dec7c3002d044604f81dd07621fdc20882c30aca0d8c1018dc3205231fc67780230ed6044405284e90b32026c6b087f3048a20542a4411199de005c2b687c304b204b41ed82b9108e0044689817b00da424c0de80d2813f0ec43fb8411058615941b18dc3205231fc01191bf0ed60444192828f04fe0a3437e870116f6052c0aa879d0f7e005c90885f5013d04461d88363040633bc011847b0842149c3f9855f0ada02943e087691ef2412421f8eb301a603d408885490506130c28742838df60a0c381450f80ee143c31f8a828adb0c341ed80168abf07148ff4527876211ec2108363040633bc011809b0fe6126427490930a920c343b4879d164e44b416287bf0a4d0c367bc830d087b10f400b4549958a29fc5598e491c7d149e417851f953e04045bc4517905a2b2204fc09f0a2736ac416441180f601e420880ed218e1e6a149c47b028a0a4a239c259050e324c00b409d8c0217ec272860e8137026c04e409f9b562a0455584731889027604f809d002d143e40a9035151d11f60c8847c8a130e9c647838089eb19e454e44f38486332a0cccb690a861a1c31381990f82357c4b88af118fd023e2f585e9020e023c26b432985b60ca21d0c3a11be913be537801114c112ee20e876883cb014c6fe8117187e07040f243bd8ebe0ef412d8ad3164e07241c14465802211943b187611ef201f42a3446580221e343c785471ef21da222bc03b007a2fec4b34209905a0bfc418414d88ae005a05ac4ab13c902ce2e2861680df211441f8a6e808f369480340378c6a311200dca3f0ba628ea00cca770eda29ea00bc0b30032006c00b803712c205344209086806f00dc05a801b029a421c00b8019008e00444de806f091618fc10443c98e4245021b8c35706a6063416c8ec8829b0dc44168663029a4afa1b8c79d002e006c00c8037016a011c86d43078aa6175a01bc037210e4afc1b8830710590dc601b87a7210d0c1e3318037029a421a020cec100824a5400d8019002e268447a428b97461ee42c286f084171fac3f38717188e20ac8d7412b96b6046201bc011137a16fc0958bdd002226f400d8019002e00dc7f588fa8257006c00c8017006e23ec35787f71d82169c3f640378036005c00c80370256258201bc20b1092010494a80190036005c00889bd0b7e23b44628037193201bc31f8fa91f5620542eb818d05b2156c582830711ea25a41b8828b1e96090c6d483c921923e8c2c08616860f006400d8017002226f4105884900824a5438b8fab1f52063431f881505b2231447685bf0bae156c43488d7111a21b446586c3006e0f146598f2d090226c42578de9060e14c21b8c01b002e006447a8c9917de25a45c98ec086030e441218da90846109419b8b3d24c2179207fc24307221c5c37687e906ee0dcc0da86b90de208f41b880ff0206106c4288eef04810a2e1c4839109e62592113c5bf1ee501060598227257e0104843882d0cc60536337814d20e1089e02090870032005c00d891c81b718e425d404180de00444de92bf0032006c00b80470082) (ReplayFast.packedGroup 6 0x291c52c87ef0fee285c3fa8a51074a0aa407a811713c244cc07183fb031204ba1aeca4f011e27f45178a4706ba210452d435d8fde295c3fb8a47220e0e243fa8a51055203d408b835c8553422c1c18e9914a5068652c87f514a21fdc50b914b13fa0aa40d0833501ba3dc20d0c9ab14b21fd452887f7142e452c4918dc105520854434896b1eca06841a2c34b0fd90aa652c87f514a21fbc52b87190fee285c49189ab12d60aa457b86d30546129423e834510a111f619a80dd06ad0d1652c87f514a21fdc7988a1685531fd452887ef14ae1c643fb8a17124626ac4b587e90d5e0d5c6248a5301ba278412d8f6507560a8c1bf8e3f175e1cdc524408f8fea29443f78a570e321fdc50b8a2f124626ac4b58213072e23c43608a5b055e452c36c82a91496238c3378e7d01ba023c73f8f8716ea0824910408f91e20e5c10987191ed230b4369877f0546129423e887d119e023a157c7e70fd6384a154c39714a2084c38c8923135625ac8a586d913c20abc5248e3f068a0aa459a46d9872e084c6248be90fd20d6c7b442af822e181473685fd09860aba360ca17072e23c45178923135625ac0088a4d0b7e293c31a914b1c16395c2eb8e4b094a1b04525817114a60dd423e46c18cca26e235bca590fee285c19787ef14ae0e5c13687f50be645945288923135625ac35b88f106ae0c440c680dd0d822bdc7128e3f0d6a3d947a882d1009d1b0652c87f7142e09b43fa91650fde295c1cb832f14a223c449189ab06e11ade3fa87f722ca24a450b44a39cfe1b44367820d094513e627c85d68bff16c455445e5a522443213ace3104e909ae034826a8adf1c1c8a345538fd2497a260c6af0981030601480c0886f071c62b43b58e32246209dc7bf027502663df809884bf05bc12f43758e0e44da0bcc707076905a63df8760813705a404d416f82de026a08ec11d013503a6074809a81d703ac04d417582ea026a05dc0bb0135007e00f8178803b00740bc4123803a048a18ec37514c10be627086050bfd061e3c5818714d909be2df8ed0830f1e2c3f88ac5030e177c55d856f153a274c4c98dc302fa1e343b586c30b7e2aa412285d705c220a417c842104de1eac3d48d110cc63114353855303562ef421b8ad9066e232414784ae84df16fc38785d713a6264c4a586c30fba1f7c2d482f104de1a9c0d589251b3e1adc18e8a1084df1f7c17887dd0b523004335858d10f2232446990890d7209ba17cc78b0ade091454e85bf1b861b040ef85e505f11b063c5856f153a16fc5628aa91b861b045f482f88d8316fc2ec80d50e1e264c0be876b13ea1b0453f8c450b6230042c4866b1d791b063028e0114861fe45158bff065e03d48d78d6b14211ade5f485d9145603548d141878f161fc4427878b0ade1a5c5548a8f030e27d454e85c505c2118461c80f514862e4c34cce0b1455061e3c58a8f0fe22b1455d856f0d2e1a6455489d31326252c12281868d331e2c52187f10f16213c3c5856f0d311a7605280a100da03e234cc3a715522a3c54e82e108c211146ef41058cf604147194697953a2aa43328a8e85c311dc170468f943e0224526467f8c7e2faa268c4d1155519b65648cc1105d18b63248be88c1b1f3c29c4593930a28a22b7c7f100221e2c4234539802e1f0404c413b92e204ea24ac42d1a9220ca1dfc94d18661a9c3528e6b03b215e444a88cf09ad0df610487b6862b1abc7aa41b3875e181c6fe8ad5062a26440d943158c0e2b542768dfd039a463a0f0d08108861c04100837d1b4506ce84985f719b506660e6887a80eb1fc4128807502360664096801682b328e424a8a3480eb181c08a80748237046c1288735002205640f086070fe606cc11583091b0a198c2fc85fb0a7213ac59743098ade2e0a0f0c2510e6a046c3f780111a2a094400887ef02b208ac8a68c9f227218345f28e7b15d2293a08dc2510022056408d822b036638e41df411b8236094439a83bb06120c542c981e1053a371402b80170d16393a0f0c3bb003a1fcc1288735205e08d403c80f31cce21ec0f0847a862b1fcc128801102b21fbc11583148b27046c3f982510e6a1a1c2768e4f210a14e2184c32502361fcc1288735002205643f7822b06120c5229cc0110fde453464f825102b213b471e91810a7218a2184c01d0612005c83a8bad0b250c2634583088b2738f45fa4309803e028c788411b8022094408d830900421cd484986091a5e1c0412d859286131fbc008811b04a21fcc39a81590cda137c8a68c9f04560c24316466d8e02096c18ac62d061240ec52c8f4114550c2689c830907da2f94510430993c2285c90a911717d1046e12887ef22721cd4008815901361bdc12a8b2b0dfa1f4c18483150142046c33684e50246336c31683e718a60eec23d8cf319d919b600882510e6a1bdc12a86fd0fa60c243ce805705360eec7e643bf877e20ba08dc09b0cc6094439a86f70022095437e87d301420c243f7869d0236453402b829b0776318a316d1390c5a2aac56484d1102918b689c8d85102e442a312ca71150e2a148f68a8a8c1b28fc51d8a3923da28ca304c4eb0df50aa606e82a88beb1ebc16940b597d2175c05a89ec8bcb2fa44fa45a78b4e2a922f0c7c50f8e005a2e5caa10eda2a922afc55f144516d62ca87608b4f27c454c8e0b144d169612a8b408b27))) (q (ReplayFast.packedGroup 6 0x20541f9876b044e0bd47fa85d70fda21b4434849d110e216444686bf03ea1aec52a837306ee294c0da810902c20d4452d801102d229342968fa286a31a047fc42f594b207e450b84930ff648541a38a2f14ae0e3c40a876b044e20641f98da10b7e29340088a5b17363ddc3c0801114b6010449189ab12d63ab452742278082124c0478a49135625ac07183110bba3ea42ec82030936129c52686e3125a27f4398803283f329640fc849314ae023c52487f914a21c7c25482271b1a205a113c08f14921fe4528849314ae1c7c1a08041102638fc16a8e7883f3124c52b808f14921fe4528871f14b212a425583410082307c40c87871cf101060478a490082285c3fc87f714a229642558653248101060208a510fea3fdc52c40418926295c0478a4909560104072838f065e3f6c2ee4195871e0cbc5cd408f832a023c529873713fa1cbc24981f906821fec40886b7008107e60ca808f14a61cbc2848a16811f124c0ca86e500662934382808f142e1fe43fb8a5114b21abc31f8fab2512205416c8e7903cb06347d4408f832a089c4fe873b14a2124c3728033149a07e452d808f05ea292c52c85c51b1a07920fcc1950e76124c3728033149a48d40fc8a58844f089c1a3c3650081089e0ca87050926295c1cb83410dca00cc52684f7145e36841218b1317f606d435b89c50c5a089c525808f14b50bd624981950dca00cc0fc8a4c83cb1abc3f68b77068e205a0cac195149607945298a4f05ea296c0088a4d0cca07e41eb42f5949e01041b2866f04120df45288cfd0fee0bd20cac1e514a613dc2498a57124626ac4b585df011e296c527804106ca06541a88a510e1233f43fb8a171b421abc6a390170fda0ea42e0903d1cee3b2c377435180820d942498a57149e248c4d5896b0ff21fd450b8da114b248545f283511c963fdc40c8d471c860fcc1c1842d1d5a249480a43839b9220ba113cff706ca294c49189ab12d646243d38d5b10ae01c44178b051ff2163414587e3048621aa047c2270022293402081f9011e06561c18a46811f293c02085bf14b218e41b28923135625ac2ec808f00e233a45a48663032a19ac16c818d05c617ec58287f901ea2b646d08f2283f301041b28a4f0926295c49189ab12d61fdc3fa8a171b4229441c786af0e1216fc31a85d70bb2392c6f484ad01ca105c81c88711ea222b4123908303f1089e0088a4d0c0a293c02089e10c6a16fc49189ab12d6176407180e1142e1fe43fb85d714a229646e084a5102a089c4d8878710d907960f28a4f0ada18143608a5b002242cc5268a550c6a2fb42cb87f714b115b65c184e50ada2b9a360c1e51706139438082390f3a1814020849314ae27841c9882d0cc6027407a8bfb142e1fe4284c7f705c50e0e1b2849314ae0e3c1c9925d142e008c4f041e58a12296c0208a4b149e0df40f28a5086fb19bc3fa837d14b1079652d8a4b149e335c0f28a4b0cde3f9c66b89ab12d61fdc50b9117229638cc7a68383112e3a7456c45098082292c27b8a4f002229342e283650c5a33d42848a5914aa1fdc6d08de08c5b171449189ab14a21fe43fa8a1714b218fc2b185d9186603942428fab102a0fcc3c092008a1300443df8a4d0df6130c05344c78cde3d32249c98509261fc46c688112555124e52c8845148d0f5e0478a58875f29241a18a4a875308341578f3085eb248c4d58a2f1b420bd21c1c96b12463bcc5ba41e594b6248c4d5896b204e29620cac6730cce065452d41b38b6230043f28fe505e621d20d3cd8d1919023e49185bf0c6a176440c818d0bae20542ad89ab05b221a44468617017e05840d386a68083010452b8c07011e20440208a57242a1fcc5278a2f14b6079452581b3148e0ea41c1838106fe165c08f825104c609847be811d0d0e124c1eb4383884220c43318669149a09440f09081100a17e20d9c3af0366181c08b8df504a217f46fe8599039a1a6a0f2ca5b16ea10840f289e1075e49641c041e597d62612065c6751f9e1a9a020c08f149e28bc32481e50082032c1c18351825219243fe8811142e1fec88380e30bb21fac2cb85dd102a3124019849b1a51032e02086490ffa20441a88a170ff6038c39885d90196467425c435184b619243fc839f20ee29445d787050e6e36342638a4880830d443fe881106821fec523804106bb1cc4065404193c20d043248a4706ba296c6b888150ed625ac8108a4b205a045c21084410a122d74020879d24f6359452640cb819633821a8c9e1148e285c3fc8a510c92008c52488190e3e12ac2548be505b239e40c685dc83cb023c5278a2f13fa07941cd839713c20d4452341e5949e023c3248a2f03ca285c1c1c8150ff236321a8ca170ff22944324892313560d7452d881917ca1dac3c29045194a3e2c3348a4b06a229320f2ca4f102227f432489ab12d6291c0f287eb0b7e445c9558d4d149a1dac1a889e101c631242ee855b12590d460088a5b074e35c408b850907061e746a78f7524f607fc3b141e58c9218b42ec89e110320d44523835d14b61c9c0f2435d874e00442228a4d1bea0aa61c08d3d1495079652383a712d62f948108a4b022e14241c187d91c5506861d5860503c9023e52c8a4f0fde295c3fb8a170fea2944517892312d61c6404789fd06ba06843f585bf222e0abc5268215041a00447028a5b1172) (q (ReplayFast.packedGroup 6 0xd74209413586b2267c04280830102017c02d805d026a26bc01189b30ff20e7c32f475d873e26ca396c9b707a73764332866f096d0e7e05580b109561c7c28341358ba2266c21580ab015a4a0c4cd8359133e0e7c21580ab010a020c040805f015a016c02e906f12421abc09a80d507a60d8c3fb8203218a274a1e9c70907a510ae4d7872d13a621044eb835d134e0e3c2ae435d86ba10aa396c9bf0e5a268c1c789a706ba1d7421584b68e5b174438c872c88573be43ce8359133e02ac05887a7138e096c3818b8709861cdc28289b286bb0d644cf87190e1e0d721acc75f0102020c02e808500b6017c1ac89210856273c38b87a71df11dc607a919e8ebf1d6c4e984b7137e1d7631c8ecc8eb7275c42089ae8e8719a477e442b885626143a187f113851d0e040808300ba021402d805f06b2271449044139082275a1e8c99510290d6602e805f0102020c042805b06b21fe432f83d113a6104c396c0af01623c3a341c9bf0d063b32209c72d0826273a396c3590e4217463fc89c288271fcc1acc3d113a602bc04280830102017c02d80b100ba0d6432f877b0e3a1f921acc9a306b21fc44e787270ba208e420986fc8ba302bc05583971e110f461e887f513850f461e884298852273a1e8c3d1072e15763fb89a287a31c74361826d0fee397a1acc0850106020402f805b00ba1c141ac865f0aba273c1e887f7251d0f4602e805f0102020c042805b06b2197c38280af01620f422aec705130a1ccc3f789b313a61dec2558e248857274c214c845135d104e3ce8ef8881b047c83f43d3815e02c44d7841307a33c3c4e9435986b21cb44e78705015e02ac3fc89a3072e09ec11c89311df10d6639789b30e0a130c164c0ab016214120fbcee7063d07be4168ef91fca1f7c77382cf160a21ac1fb8efb15b1063e09881a902690326364873d031e251c16b840d110622347fb8ac712a60fb440c8f7f0662268406483590ba203741e987ed03ee0f420c7c953031d03260158f7f0ef60fb440c855d10ae34ec364833110ba21c40f78893114622b43f6821905920324214418f831e00ac7bf877b07da20642ae88571a761b241988ff7081a21c4446888311460b241e98355072e0864004842983d648121e9cff707da20647bf83310ba203743f6816303621d0a0c7c3ed05ae20647bf855d10ae1b241988341196a0d641c483970052063c087885d10e221b444988ad0ba203743f68743084207dc4cb916319c63f4c55e41f7885210ac0fb83d28e87498c892874303ed0b261f6833107a2446417b82c88eb31abc543474b931e251c56d42d7802220441f68245103107be16b88a103dd1d0e04681628e7b3e4c7478e9a8d932fbc32489be86bb270c1ae89c683df1b240f7457f802225ea281c72b0a05120e2418e548a9f121430a894d0a9e123c2bf8739895e37c426b45a98ff208c21a4c7f50fe2211a111c349194d074e2d486670d4904865638719108e21345558af70d9e1ce40e985a10b62192c0908a8109362b1c55589d7129e265c109820d142612946dc84170bb2392c42a8a910446218c028874313ee014c39e474383ae1d0a0e9cac70c961c643ee87e505e6019457b820313ae253c4cb86ad0d4a075c0e98fe513ee024c56c88b5063e3da41038a2d08260ecc1b18e7709891ce656387190d9e12b456387190d9e2bdc4eb894f132e1ce4106821510d214cc7028fb68e870e6409a473d8c0a148c29584e500651ce609088468e530fd4327881a8e371ad430e470d983e1df495846f78d6221c443688ad10b2120448687550f4a0a92374c85d10da224c42c84811e5919ee1098727072e3b242cb82d11eca013a268d233244e0e02264c189031a04d2161c7f114de2ad44228ac909a23162037c4c90dee01bc3869173058633a433d8a9e8993004403782c30dee1ba4264470d80de1ba438682c3858639ea374c6f722e61dbc374470d8dee1c3400880250fe645aa386c06f0dee132667484c9153d143605280a100da1432037c70d0dee01ba386c6f718e22b22385ca71162a2a1a0e4c6fb09da17ec41e81c910f51c1e14180b48dff224c0b0861a8def1e8437b8ac10fe244e45f28aa48def211471c46f38f422a62374c84314d11b7e55d879f15811b666608aba8d8328e45558e7b15d11ade0128b3f09251a0e645802509261fc44c28f9321f919ee3f8811a8c8b1e84486462d8fba1f9416782f310d513be332866f09dd168e3328ebb08c1165e3bf8af68aaf199c31b85a30d4908767348605022a08742fc45098f564172254c0e313d103f62e2867b01fa17aa251c33720050e563488394888719146a543ab833e19821c1c3ab06f90dfe2fe85f9022a08021bec11716c50d463418ffc868f110422180168327064c1ce843917122bac1a2c345038600721a2d2170386007a17ac8690546085436a41f597461ee4797408f975e0dfa020c49314ae248c4d5896b011e292402081f50fee1fd450b8a510e3e12ac0fc85d723ee176c06e822705ea023c524849314ae07d43fb8a170fea294438f84ab042a1dfc36a42f590d23d941a286d2844f01a42ae85550946389495341f989561c7c3f386d317c6084c10a820d1c0a2184434855d0aae177428380e3009907d652c80410926295c0478a49124626ac4b581f9142e1fec90a8347145e36841c78e4b1032) (ReplayFast.packedGroup 6 0x1d44c78039007e022a007c967001e1fe4115400f80ea263c1c7800e80bf017c03a8727131d017e1558005132e01d44c78003130e017c1c8839b072e259c4ad896312de0f641d0897b08422d744bf405f80be259c04389631df60c244ad896f1f9225ac06487f51325021e02d805f12ce00e401e8279040609ec1678003130e021c01d890512de0e743fb8993025a25ec1ec895b026204cc07080d506c60f9c20788190a9a192442e889a825b16fc31f8fab07ce13141b1405f807200f413c826d000a265c01d83651db22fec1bb837912c61fac210812d12e6000c4c3896b12de13943fc898307fe00144cb8087120a1fdc1ee899321e6017c4d287030f3a31643bd865303de205a096c075131e00e401f812d0a0500161868963000a01d44c782c912be09644b38391061a258c142801112f616fc01e80390e4209e42eb86cd0fee20544c9425984b225dc18689630006261c14e897312fe0d644c1801112f633d43fb899286b31394150872f0f921c0483e8e92853b0c344b18285002225ec2df829c861b0b244af825912ee01d44c78003130e0e5c0b88456859325fc008897b0c6a01d44c782c912c609644bb85bf0006261c5f4895b0706259c1c78456861300e401d8f12859325fc00189870ff2260c12c897705921cdc859898b002225ec4b78841201a264a17ec73709ca18141bf42c9850a00444bd85bf12e60a7609685d6850b00444bd863512fd09662ef82aa825b12ac002408b8e3e305203ac97f00ea25dc01d803f0bde1184337857f132d01d6142897f0fe2260c03a860312e6264c324899c80eb1fc400189870116257c39a807512f604b42b68972825b264c4bf86390fe226744c1407580ea046a045c7f11306000c4c3871d000e0bf44bf40078e6615b2001c007007a00fc0018b8d1305000e001800f8ff2258a003c00312c609644c78709000b1fe44c1400384b2263c387896f00b604b44cb801112f621044c9897f0c72022c0038005010e000c48282d719d2036c6998d4d25221e04007885d0fce1bfa096c259025a263a12cc259132e1fc44c188e113260a16422896e84b3210c4b7422b88ae258a0e4c34d103104b601e803f0e1e48c2092c05b1c66040c340883104120dbc77f40f394b23eac52640af8a2e2882055c2bb056605bc0b2853b00fd020e041812d0e6a1fc43f789850fe608ac055807504b214e440081c90f3a1bec37e84df04aa0a7416480f3024a0b146d5830900fa0a143b580ae8613151c4bc4125804a478c06981250dae18ac29e8660859302ac12c8735025a14e440080830fe21fbc115807503921e7437d84df0dfa095414e807b00f21e6c142429d83ba38a46b541c983920b0a057c951015e2f941ed42858e6a1bf412a825909be01d405587ef010604b429c80a304561d8c186841d004a05bc12283df07ce20644a8428389ea2a3a12cc075130a1fbc3f880830586096487a910b1b561dec0128f7f092509663f78083058608ac03a873503921e7437d84c3106226143f8825909261cf48d54259804a0b1412285e90e15072628980250926066657480b182b220b203ac0ab07761fbc04187f1058604b439a83090162181c1bf807509da005c08a81dd0bf6054c3318199105a09143ce86fd050a324c1f3828310320dec2eb40b18e6a0c2411587ef01060b0c09680b109d613b400b81c9004a1a2c12c829d0f3a1bf412a91e30c6218ac069853d07550a763f7849315fa124c146c73d130909663f980ab0e6a0c2402b80b109da04b400b822b03921a2c3f78985004a124c27583bb01723c8431582550c660a641018bef241507263f789850fe20914383413585360a7412a902e81631cd437d87c110020a32057ca3513be19fc51b40ad82b23092055c7ef130a1fc40558025092629b47c98a64815729b418e8d1a810704b439a87bf10861bec2618083107e1fc400882451a362a3c34b894c810b1dac0b440838f7e0e5440081c881031dec550405f8ca236fa02ec05b004e3b7c028405b80ba274c02d8683139d0176214805b80ba017c0408083010a016c055865f0e32017402f80810106021402d80ab0cbe02bc05884130fca1e743bd89d3015a271c12c89d7026a20ac8fa4135885604d44d383d304720dcc197855c84b30f4c1ac899f04b208e409a89a708560b242108da9135e10fc4d542c987a620f4839835c815b017402f80810106021402d80ab0cbe0f4c11c8b8b0eb502ae1e98135010a020c040805f00b601741cf80ab12421c3c05689cb1df21e747d08762815b0204041805d010a016c02f80ab12421c3c6be83d2815702ac4d9872506b2267c77c879d0e62345c16440ab8ff2268c21580ab015a12dc911899a896f08741ae439f815e02c43b5839f138e12dc39289b30fc21e74150835c843b139410e44b78ed602bc05887e4873f1dac05780b1073d0f4e4df83d3138602c405686ad0c921fd44e943d38eba26fc1e989c706b2267c5a0872c88271c6477c43d3935e02bc05680b107a626ac38787e30f3a1e9c4eb84b7087e20f4420866313a626fc31c86a887a70f4c4e980af01621c3c06489a30fca1dec2e843d39082275c05780b10f4e1c3c3f1409b813601fa1cfc70f0fc904d64d7813506bb26dc1e989be826b0d644cf83a5026a268c21580ab015a0d744e986c913562e247e3877086bb))))) (q (q (q (ReplayFast.packedGroup 6 0x16e02d874a8863016c6e3442b80b6000c386442980b6000c37b441b8006016c374441780b6000c33d41f98006016c0fc42278006016c113441380b618b217ac05b05e9103e001805b0d090fde001805b0a1106ce001805b03650fc6001805b08610f8e001805b0a4d09ae02d826a86b7000c02d835a8547016c15142ad8006016c15641d5800607521edc05b0006319207fc00300b603fa060c00300b603021ecc05b00061ef2078c00300b603c21ebc00300b63d421b8c05b06e10f4e02d9170879f016c2b743bf8006016c57240a980b6000c05440598006016c02c43bb80b617921d5c0031ba90e7e02d886a809f016c027437f800642ea1bcc05b0006105a1b7c00300b617b21b0c05b07ed0d7e02d800325610d7602d800321910ca60018f648647016c0018642862f016c822430d80b640f2184c00320410616001805b03090c0e001805b11e50c06001805b0a650b96001858c85bb000c2a942cb80b63ac20adc00300b6056a164c05b08350aae0018e76853b000c702428580b6385a13dc0031cfd09d602d800304e909e6001805b1c99096602d80031ca108c6001805b1d8908b6001805b1d5908ae0018924844b000c6cf42218006016c6e441fb8006216a0f7c00310a9079e0018858837b000c42841af8006016c56c41838006016c43c417b80b6000c43a41458006016c42f413d8006016c43740938006016c049413980b62172096c05b10e101ae02d806a8243016c436411180b62c12070c05b10d1034e001805b1779022e53184ef14bd017e8698abc808f2af455a86af024100fe2df8de0807b1cdc306403b88e606f2007c03d07fe017c3fb803f0c0a00ec00783b30ff20d7c0888041066e0f9c122808b09ca17f42fc80f5008e005c34d90f30f96111c2388d0d062d022e1228d8110322a7418a8ab2808f01045f38be10cc620646ba8ac8807b00fc3fb805f0c0a00ec01183b3007a011c1b1808b0986139426e84e101d61fe407081390bf6411c3fe88470d26034a070d0470986034c0ee811502a5034e03d801d002e49b46ca80411b020cdc096900320aa1da42b291d281170ecc0238363007a017c3fb860500461ff407085f90bfa04e404581830ff22f643a08847106a364c1ca408b896242fc2914047807a01f401185a9040608940fe81fb01a60d8401e807b007e1fdc02f86050bbe00ec0078023076604a4088801d01160f8c1ca844700820cdc0a285f7008e419c38140478ffa18148238741027a011c23d80490632360413e8a1116ee28220a2c4470c0a053c73485fd208e130c6c0812d20061f1c23c8316825b1f9c60485808223077408a814e81a707f4112803d00f600fc02f86050bbe00ec0078023025217e415e8be115ce130c00e801707c604b4261844701a620f43f385810b161e744aa40d3888e20f408887c70945022e0f3801d07c61a6c2ca859d22b61da40d7403d80be00fc045803d0c0a0ecc0f78691072a1a4c11581df00fe16dc09e84dd0bee388c0bd80d3028a14ac3fc84be81a70d8c11080d2827b18142fe813d008d08ae1ca84470d22181401183b308f60c8c2db807f01da053c1b185f70a421fe4608823083df181401183b30bf20af40bb85fb09c2005c3fc8447097e16dc295813d08f60c8c7c7883c811700fc02f803b001e008c3fe822b007a022c0ef807f00461ff43488395088e20d42db81ef06460ecc0ef86050ffa03842fe82dd05ca08b411080f5027a0d1418b83210a462bac11c849b15ae0ddc19b91528117022c0f7c4e503dd0386070836284571fdc02f860507661ff411584e10a2a054c0aa811501da005c03f832308f6111c423422b8fee017c30280230bf20ecc3fe8ca1072a111c23d88350646419438181ef8ff21d020d7d0471f6a031c6c3418381d60c840a7412d80b6000c8238c5f02220cdc5748d75084e031c5cd858900123722088ca5314a213cc4fe40c780b6000c19b8ae91aea109c6f58f77173616246e48093018e030c45687ed19be0f54165874c81c304dc2fe408b8c0a17e202fc03d108200ec01e8023076604a427b8011048a022c02f80e107fe2d7c21f815707ba03cc23d81d10d4e3c6454940f386060ca202fc05b0022091416283410d2e017c4978a83150a17647d58be5031a01c4822405f802209141a08819102a01c402f408b80b6091416283c5066e03cc04581110d2d022e02d83c501e60cdc12282c50116044640a88ef07e21e04096892f022104b65b6805b0f02044603588cd022103ce12280f310321a5c045c05b000609141628a9d14222a3c4a5808b155104462eb8f730906156c25740e1949a0f5c527408b90ee102418083be80bf016c5b6805e810f3fac55a4075879e0f540c181ae80bf3e2c822403b94721fdc521803b146e00fe008803d8ffa4b4a007c00f072200f43fb8a42807733d401d403d801e0e4486b8c5900771fe451d400f8046003c3fb8a10801f1fe4007403992920dac5b7400f8046282462c8649140d00163928c00800725bc001800f1305000e03a898f010e256c02f895f000a265c0018987007a00e401d82ab007e25cc272909712ce0e4c76c845706f204c4099896b12c6108406a81d107fe0ec41b1811108f5003e02f895f0006261c00782ab074a0ef2043c96f0006261c02f895f05560bf44b9803f13060ee41de800e807f) (q (ReplayFast.packedGroup 6 0x1d648a8074825f21046d58a93153e19cc33a812f153212842938a9b0502287c11e8a97152624cc35884ed0ba2281451b832f1eee1fb40d782ab041a0cac61684a905fa29ca2e8c52715360a0450f823d152e2a4c49986b109da28143919097149a29cc71881f91ba513b635882130e420abc369847d07521f348a583d6825f04bc4208daa825f08f454b8281143e210454f84ed025e28dc5268473011113b61408a1f047a2a5c3318a93153e00ec526808915d203144e6879d0472130c27290ab14e631f454a447384b611cc1a38ce0825f08f454b8a931b5a198c1408a1f0a4e2a6c01d8a370e463f2450289e9072e1fd404e84a9152a03d40978c8718761a84111403b880a08f454b852715360a0450f832f071e14bc01d84ed09d616a201dc38f0c0203d45fd82390e0633ec01d45a999fe0f7c1ee816f057226f2297c421087a358c239423d847a2a742978281143e210454f8c4d153e128433187a71526149c54d870f126610ac5c88a73098617e4300860501ea27a42548399025e1a843518ca71ed61f72297c23d153a14bc41485a88b9f1bb437886b909a910ae25586af0e1216c4616903104260854106842b0a0e0d6c14290ae80b305e402c45a9953e36ac626458d85a60c7a11ec281143e08f42c6459b8c9a154e11586ac82ef05dc190423d80e2149c54d8a930502287c38783f3102209142a989330b5228145f28ff701c204441b7859b047a0a721f9c3f30f0643b22d4c52715362a4c1408a1f102209142a98ff70e1e24cc5f2807110ae316408880e101560ee41b7859b058a0a747e38d09146d166e3f685d90d761ae4251436f8f520dba2a9c223103114de2168fec85031fdc1408a9c8a5f210454f44d19e763f1415c8394891b33fc92381c70827065c00e43a3952a2a643588a9312662a741d1881707ce32941ee8cad053e0afc3268755058e038446b852f091a121c2f442e7838e0b9a12ac527153a2a6c54a8a931266348454c83a30d623da450282550dfa027c39b8c5915ee29cc327864d0b62104a260ca95153226546bc411b89a2091408d42d79e6a084c07080d70652431208dc2d7149a113c5308537143e130408d84d1153a1484541866315261a9c5f68c4503a22a6453987bf0aa62fac4f4455399c20e9c6b882db01be41441f38595179a206a16bc4d1153a0b5c50f8a610a6f130408d8a830cc611147308b5a89831304268c84114c1130654e8a9314c21114689846597e62a62148c1b508c905862a983e482bf0dd4387887f0eda300c3a787df0982057c1488f9881bf0e9c26840ab93d224cc25485d90b82037c2ee8ff702c1026e15c82b30156005c29b8f63013510f621d843c869b0d34140c2810ff22a52179c5b10ef634d460982f3063d0d3650f852715360e644f4838f146e29841c4834d1f8e16360648a4c869b20441228a8310320d34615458b8ef62fb47ea8d790d621e942ac80e11106235c7cc875503d60a922c4c7df1dc20e7a27dc6bb03cd12e625286cb00061fb204bce95012d11960dc8e3281cf176c8aa80e682970ee4074814a88a71cbc3df803d21561bec229825508c90f6e42582be843f087c3988e748407032c72183f083d318e4622418f9082290a000c00b0002058206fc0e30a4e2a6c1cc87eb06ae080c25c83f301be170c2e087e71266162454a872500e2162c1ed81110242126c2e78a0503ce20540f4876b0dc61cc454b86ef0dda13ec0c783f68b17038c64585dc8b1312ac2ed8c970ca607e2013c027005609f213bc78304ee205a2c1c39b1c5915b61978f228a07024c45a448f944e038c4f842e183ce236a033ce3d00cd0a362af8a26850718fc68d41b18a623cb20a7c1d1029d06064a68e4b091e020a0b0c503095d046e8488394810725345b689c91a6d00963f88025108600940088527023633d4532402581060d9408d82c30c920a3424980250a4e16fc3348831105a082430a86170362160c1f840838fe2020a05fc0bf03020582041c11b0106149c3f982c30cd220b410486491032205416c87ad19ea01c451d8a231a8e353432f4251a50a28c208dc7f10236149c7f58aa08237004404140078ada31c408d86031552001c12882e08237046c6388ac90506162436c882c8b1315b46388a8f235a2b2414185e909861ccc6878c7115920a0c416458182de0f7a2bfc209035d15b6638811b0ad915be1228cc2823731c43f880838d6e0944041811a8adb04cc53f4373847e0dca23bcb651bf904ce554824508ee311202ec05d026506fe18581be8abb22a40d74553832e0d12251c0dd01ca128a2a3cfcf045513c6278859b0ec10cb690987190659101e1dc8406837704b445a41538376070c0a945398f5a06ba293ca61108a0914293453390ca060a293c7ef153a1fc462c8a9489cf125c273422f92da08ba273c4e72475148605280a100d914560c188a50495144e20a91028a13234c0c1450380d6233227ac12d11f21e220a6c455029913763d38fe5105901be03784dc89e702941d28347176111362268016841f083c1f9892889df253c49f87b1128511362268ae089bf2afc513838f147d13763d08abe898b2a9c54692130cca004454d438b9b5e283c1c58a4085bb1fa41c880ff05ba35240c144bf83f6224a25bc7591511128e0de80e088af05ec0704003800626c2092c0030249) (ReplayFast.packedGroup 6 0x48c0b083dc82470044227812303860c2c0e583df199e0f9c0ffc02100220c7440c41cb8022113c09181c3061e3f1405280210076485c1a2807b0a9614842fb84991916126c76e41c395c20afc03c83448247113c00881c3056a048a0e1d0cf045d048e14f8122832f29a4008803b0c7e2fb2091c007002200840918117109e064c0088c8b17da169a091c02102463f140088197151611745f641978f3a03d4008803b1b6a11845528bed0c261dbc3a941238022113c12a902501ea198c0e5839502460e9c0088265007500862278011007600840cb8fc5038608bc15a81ff072a0e1c5548d3d151d070e22781c3070e0e04129830b07ba11b45364245802200ec1228f1884a7065c7e28aa90042113c0e1866300220b0c82882a514fd070e07a81971f8a198c0e18e33151d070e008803b0ff2045c5548a2b1c1627d20cbc021089e070c129819715c20c3c1f2419780220d1403c819719aa3cea129c0070f3a2b142278387047227643e487991575070e010844f002208bc0ff81c3070d08be1ee841307c9070e0038011089e09548128021038608bc09183a7109d08be008844f04aa409401d811713ea08bc0c98699155108be00387f90785070e008844f04aa40941d28a6c8043113c00880a3014200840e1844d07be09546678a6c8043113c1c380211f8a0b7c0e38ff08043001c227838704722b14560879d0042097c1298cdb14222aec38b91208043001c2278381070e028401082690df21bd4569805505ae08bc6a883dd08da213a16bc01100762a3c2e2849b048a175a117c6e30ff208ba164c76301361d82161c007070e099c224884e854b091462242a1800e213a144c461151d0a1e0038a6a806f19a401b4281802200ea0fec1fd09a500962ae82a4800f1fbc012800684ef06fc85483e084cb36d452f425583fe058468c423d8c6a298a110c49314ad07c61618ac6839b084c7b48c8706a6063415141c185920cd495941bb849607c40068756818f2df419b80c70012088201dc03b14c105361d0814d022e1a4417c411b8fce3dba055c4e1002d027e19a81e680772a4c01d8a9d08ca08f454b809f0502287c01d8a9d01922934097803b153a2a4c744823d152e046c6d58a93153e19d401d8a9d0502287c2938a9b10ae3e1c6a680c9149a24cc08881af1ab628dc3918fc9140a27a43938de505ae1a7c055411b80762a4c54f811b048a032a08dc03b153a2a7c1048281143e215c5498d4d1266046c11281110c9a1a92097c43f1a25046e5498a9f1f0e15fa04fc03b153a2a4c232823d152e04bc0dd8281143e00ec54e809f153e1a4c0648a4d1506046c0e681c70142198c92387bf1bba42da0ddc8290d2a00ec097809f034a198c54e823d152e0a0450f8a931266353442b882d04123e1c3ce81af054204446fb8a72825f0a0450f803b153a03245268a95013e1dec40b83e71aad027e331812f013e2a7c34d857503762a5411e8a970a4e00ec54e8a9b0502287c5498933106220b417f80c91e6a3a346a68a4d022206bc6a38a370e463f2450282d713d106ee04f869b0b3a08f454b8575014a00ec54f8663153a0d34549893320a2456c5d68a7304721c143988bab188a20c44168a05031606ac32682ff04ee115a04fc23d152e04bc331803b153a2a4c1ca87cb013e0a8419c8a72813f00ec54e8281143e032454a823d152e04bc1ca87cb088e0bac293803b153a2a6c1408a1f152624cc526809f0ef61ca45858a9909820f243e685890f46162a097c6630a4e00ec54e823d152e2a6c1408a1f152624cc54186950a42133c036811b0aea16642ca80c9149a10fc0e08a9504aa027c0978f350ef609b439483a3007a25e4539854d03760bca0e0c59900762a7411e8a97216e456c2468d19241e2a62097c527153608f454b8a050e4e10fc08d803b153a0a0450f8a9504aa4504132848b153100ee01d8841025e02946bb412f8fea2a5401d88410502287c0978a0510fe2a640e0869b0b3a165440e876083830a04097803b10822a7c34784051aad04be11e8a97007612845418841153e04bc2938a9b0502287c254879d0de611cc51b832f071e35d452684050a5e33fc14380a303820a242d44287847a2a5c54985270d3641d401e820122b629cc7f482871a3a2eaa254c841153e04bc416428989d61c0c304828923f5128601d85df10821a52206cdb90c3d0b162108ce080770b141b2803b1506210454f812f0502287c549840d0fd60cc45ba820906a22dcc1f8440d858a00ec5418841153e04bc6188a99081a101421c891107ba33fc04d8c4f0a4e2a6c11e8a97058a04bc4208a9f00762a0c1408a1f081a1c8c5028c31153210e420283dd05722444499876b0f162bc454a8165190e3da400b8eaf0fce15d413d820906a206ba206c23d152e0a04549868f105a2dd412d879d08421c0c6338034858b28dc0978841153e00ec5418cd712660b1409284a0877b089421886aa8077210454f812f077a28dc6ba8a4d007630c454c43bd847a2a5c1408527108204bc54f83bd023229347e4891108723e742028c31153233fc04d881d013a10343b043bd847a2a5c1d29097077a29cc2548a94825f198c4208dab025e08f454b8281143e149c54d838f072e0e6451b8a0513d2096c08b90a321021802254c23d152e2a4c2938a9b08e62a6437985b10769))) (q (ReplayFast.packedGroup 6 0x1b0c13140a181f2079408f87f708aa41ac05080a50ed644e43e391d3054200bc138411f83ca1fdc89c839505420e8c5c9811f0bc1098e187876d04bd03e60f287f701f107f64f5846113cd03e60f280f90ff244e2093c76f061d03e63b581e50f7e1d8c093826301f2115415b908d0a41049e3b587bf02d21fdc15083a317260e5409341078af2171426b88d5111607f4083424985fa014c2058a1c847f135446888d503de420c0a2422f8c6a2c520f2c15d1431062631f85bf1fe505764208a2b14420a046748781045e206416c82cb0bbe0bb450a891b03a6057433581e513ba0624088823f086223440d7838b0d5a1f5c2d887db14360bf451282490b9d06260f289dd02ba198c4208a2b14420a04117881923520b2c72d8189142e1ab421f85b1107a286c15e85e083cb21045158593050208bc40c82ed142a0e4c0f2823f94420a040ae866b108208bc0e98a2b19d21e0440c82d923520bbc51182ed142a246c18b811106ba06bc6d48239049208fc51289f90f7e42aa0aec281108208bc510859303a628ac674878110320b643b591a905de288c16582ed142a246c0f48ca50d4e286c18b811101c20d740ae817b08620bac1c983951b52092411f8a2513f2114c689415d850206940ae85e10c310bb651082cb05da288c177c281108233d451542cb9442246c1408a1d015e17144208a2b045e18540538ca519d234cc40c81d3090e154418b853111ae0b2a176c2ed14360d640898a2505022104515822f103207944208a2b14420a0411791a9103233a416c891b05de045c08f89dd0bc20e8c331839505d60752177c91b108228ac510828119d21e04117881905b2038446781110bbe0bb422281d306de3ee42e742ed8b262884222891b050216c44208a2b045e1ab467481e9103246a40e981d105b21e04331866b0a2e062407c8d13107a41b40708317002e28943ce817b023e3e9c17782f1039e0bb422381570fd20f52275c239088d05861a08399070a03244fa408f8b7a19bc6158b7306a2082414281ae8107098404740658fce0582031c665010501860318060809f019402744e789d6139a16dc43905b5113e227914e859331ac164454b80f2328a2a2c6110cb90076308801c803f184400f45438c22196a29fc6110d2900ee317803a8a7b18ac01d417582ea00ea29ac53f007514be32c803a8a4f188c01d416782ce00ea0b6c16d007505ce0b9803a8a27195c01d45018d1600ea276c5430075137e343803a89a714d401d441b8a8a00ea135c53d007505863f48160810718d404142278052106a030c559044d013e030826a804f009c02740a981520d521b9c42d06e504ce308813285b70e9c16d44b38c7e12ca021c73700851316308856e89830f148c444bd874e1642254d0ff05ad128e3958582894301f428944938052128a066c73b01990f5e01683d687a700ac1e943ab805a0eaa220c4411d55037e1a380de891b0e7493e446d8e764582039c72f00e50aee31a8cc281370aec04d4465976e2e8222ed01b0b25115e25e833886370c6c15a444f9c920b5a1c2d10704410df693382c28467472412f41d9a2c607c2089cad10b25043e08783448067198c07a8db4802336c41f2838914320e6453189e30066299c12d837d14be022c0898a6f002200ec3ff90250b8a029c5328a4709860cc42458de114d1044e1be8a5f04b6306c53481d901ea044c83f8bc90bdd076612d8c2f070906866228bab0c9e193442b82091f9e08b2019ca1914c600cc52e87150dca0e644f18db104da0f942d881a1022e08cc331860109860ff463e8c550a021414253804d10c2218c43288e91132113c35681ad03b206cc0328ff70f11113e319823d081b189c01d424f8c5200ea119c03314ba298c62286e5047a00ec00891828343298c38a8a5f01163364127891717561eac3d481a9045500ce3728a190732278c6d883e50342297c045823300661cec01d8a6506ea298c493823d081908ce50c8db107ca0e644f181a10116297c0298a63189a29bc008803b047a08ca226c6310075111e38786ec886f2074898441383e209a45c8825e800f001c26f43e5800e455a1c5c00707150cb6003832c87c3001c2f943c9800e131204ec0070139016e003805a8787001c6c84047800e011a1e0c0071b650976003825c842f001c10b43a3800e378a019c00700650e860039148870f001c8be434d800e182a1a2c007141d0ce60038aa6863b001c426430f800e2afa17cc00707810bce0038a4085cf001c42342df800e1fea16bc00715890b0e0038a7c856b001c54642a5800e183a144c00713e509a60038ab884cb001c39f425f800e2ac212ac0070e89094e0038aca82570b34220812a845f28ac31c8a2083ff14c430d41fd9d46185a033c0670df507ee0fd888883970e5441c8d2a838714b430a419783ca0d820c9cabb14862bd455941618d661ad41df412385122aa202ac00700421fec0088193054100860b08f3b089e048c1c38d1906160afc0fe8d510042015486f8449032d01560b08b8502ae113c09183871e760c2c0108011007620a402a80171e561f2420f8fc50cc6322c30b4055889e048c1c381611e76346418582bf00fa00445c280210146160417380550a963f1437c84990936322c7e14161889e0f9c091838108da07fa02ac43700aa2c6a091c44f0022) (q (ReplayFast.packedGroup 6 0x12c09a85b108ba351c41881b310c201342558506845b20bc2108c0a843f0df43b5838b00020e3c0f28a2d1456063c136823308ba246c51085b1000a1f943d78c590c9e19341cf82d1102d07de15b8016835b032411041a1822a06763028d6a831f1dac1f283491082062e00081e5071e052e16b828119d20ce205bc4ed08190036269840c8003003450a82f3073200041be818b1472063c0ec814b172a16c448f80b71a9a215c41786750f5e166c116418f85e600041be8a15147216c41cc891f05021024521863903d2353442b8ce90d5a19ac3c08430831700343fa800106fa0bcc3928a150732247c1c5826d148628e42d880c91a9a215c05b81b9019a29142198281117e33a43c08110816f247c0f481a10911003617980b703b20034000837d046628541cc891f071609b41f283891472062c09ac4210269062e179800106fa285451c85b1016e0764119871f07320e2c1368b95106219d42558507105e01343d78532826b16c438f80cd188a2eac0e8818b035611ec18c87e50fc61dfc3be87af0779033633a867310561f8c1698ee70a0607da05bc3e5031e0a041198cf514710256135840c801b08cc1f3882119d6290a000c2f31c3e0e2c1f2838900a6003405b8a3d0e6e000404a846f026900061798e1f071602dc51e82fd02b20c6c51c800103b228541cc87f508b620b43538db90f5e1eb42a340b7801a0bcc51c800103b228541f287a7019a08cc68080b7063606641848a2f080a290a05bce1f0716014c1f283890c0a054c05b819d080d054e08a81dd0922054c28081ce819b1b9451c84f705e6247c36186af121610146d080b18f4e1c3c37587ed189a17042de85c30b0a19d411f400d85e6387c51c800103b20e2c02983e5001a07440ee81df01620bf43028a3d0e1e1e9c05b82330d5e06b424d86eb0986033429141ad85e6387c1c580b105fa28f451c83e5001a07740ef800103b21e9c05b82330d5e1c3c2ef891f142a06b436990310c960d3c10682a302ab0a742ed40cd9c3e18142d08b990bf102de3878e1f0c0a0e2c02983e507121cec0668f1f016e130c00b832517760a6a058c2f31c3e056418d83e5001a077451c800103b20e2c60d8007189a0c2a006c00103b2025451e87a7016200341798e1f0716014c1f283890c0a04362888d6a815b18146b5811500a60cfc0868017064e02dc270807f0ace14a204ac2f31c3e0e2c17e8095098602b204ac00105e6387c1c582fd1472076418d873700a60e246258095043e39f2006c2f31c3e28e400081d90716014c1c4800d02aa1cdc17e831b189602b404a8e7d0986087e29280f5093648fc68f415580020bcc70f8a39071607641198053071228f4485847f0f4e2e4429784c3016201ce30281551a4a00ec5eb8c190a4500361798e1f07ca0e2c00081d900a60e2439d833f001a01cc51e810d0e1e1e9c18c87e30b42087c18d86051ad614a408a80aa843f28e450a800103b20c240a5c7f5148501ce1798e1f07ca0e2c51c800103b2014c1c482fd043e0c6c04a807301d2052c1898e291836005c003907f044f13b43b0400d85e6387c51c838b0002076402983890ed6003418c8397147a087c11343978e1e496a113c2f31c3e28e41f2838b00a60bf418d8159189602540398c35029500361c4838b07ca387c029873b067e076408682e705fa1e2c18d8c1b000d00061798e1f14720a042048a430c720f941cb81df071613dc48f8a1518b208cc236807f0a9a16fc31c8c5907e63fdc2eb806b0002233406484af0bb200341134397872e102642083e4872f0a041898a390502290c31c80d50b7e1762189ca3907160e246ac8d1f0c0a03d4230831a835b1abc70f831b0c0a0e2c02984f7123e28541c483751c960c4c0d686ad0b4215ec2d7839701ca0d3c156806b0da61f5c46a84a509aa2e3a1cbc5d90bba16fc24d82810a4638340ec41ad9c3e0e240e881ad02aa03542ec85c10b7e0a040ec8e43069b08fc5c843138d4e07440aa80d50bb216fc626848881cf387c1c58129029e0df461880070b7a1e9c74a87af01ce0694204830b807a28f2127c16d0075039e4a68e330b7a03c40c1838f0206220446991db01cd053e763866f0e4a16c448b8bab16da1a0471981a9086217d411540958716387c2d08c19012a028c2db85b90ad2014c0a781c7072d053e70f85df061603d48668461049d025660c85a11c3e0e242ef8453012a163c189834d06fa16ec2b48d370502093c0ec8d250cde053c5d54313812a163c2d08c1908a60e2c70f805306170e2469b828103b219bc48786ab0c660744769824e812b168460c84530716387c00883890bbe16dc2dc801700da01f42b48053064a0254804851d02a2349469b824e812b00441c58017064a387c2dc80530b6e15a42ef806d0ad630641c4873b05360c4c04a830b0eca001c41e840d03b2199461844538bbe03d4229838f02b238ca229c5df01ea145c71943979a6e00ea1c6c5c5127208241a885871d2a14221c0c7130e1e0d121bfc341072e043a1b7c2b50732279a1acd23324d20e0217bc61d06fd00d612d803485db1af417642f1871a0a22177c4971b950bb635f8492823f047c09390428297077c0a542cba2da0ad2012c2f7004905de6fe85fb057a05da075c52d0819007600f801d01d50ade0b983de84c7140426f8016823f) (ReplayFast.packedGroup 6 0x3e746ba822082973e849664137826e17f42618412821b1814029810c815b0034408904102960f94420800d04d201f403d838b01d2019c02980010b260cbc1c4900908d211c423c80ad056a16f42f482cb0786130c18783df19fe43040ba414b801a09a41f2807d00f60e2c074806700a600042c9832f07121fd411990091b7a11c423c85c5015a0ad2068cc430ece107414c4067801a0ce406881d9001a019c1618037103e052a0b3c2b3238e10f42938f80829700340a580d103b2019c02580e900020e2c1f2838902ce019c06881d9001a2044161800700de3ec4821416782fa088421388210176059c19287c3086e47948f7847b04d6077c03f4167802e07740b38b610a79059e0e38167038a1034605821e82fb101400ac17d002a1f0421e81f6829703440ec806710220034161804b07ca0e241348339029608842028229208645ec266830f056a1b6c116863504c6103429e84ed0faa0b22116c5b10f4e3e9c18c8c450d5a198c33481d1081a11ec276843c845316c43d38711071609b43198c45019a20ba0b7c64b0c8e0fec09c88ba829700341348e11000105263238ee10bb90346204806785ce003416b806704661dec0a5406785ce08a41f2800d05ae0b0c02580e90716019c13480d1000e333419c40d182d2034421f828105ae0b0c19c863918f60ad41ca883d20da17842dc81dd022a05240b2807f02de142c0c5c2810a8615ca0b7c561096a3d9c0b7416985721f1c3b1406787ca0b9c114843f001a012c1c586210e62062c08f87bf02d2344c1ca80668317062c1734229801a06b616b81ad0b25089e6ad882d05ca20ba061c0c30c3503461938401056603420bec01518d61d84276841b04d610f400b84030b01044e3d7853881cf356c6a38539105902ee3e08226801b00041c781e5001a0b9a027c21f0ec100361c58001071e079451680e91442013c00682fd01ce2872006c001071e0e2c074800d144207945168811009e1b94094826d06fa1c942d8814f01761e7415b822c81772ba416987e307f222e445e88bb119e219c459804d063e141c282809109b1013e0068001071e07945168a251d0602ec11988e1071e2e2c5c881791c220da402783f9106622e42c2817b0cea288205dc001071e1fd45158229017601fc0be81e5145a3a0c0898a25001a246c0388e11062e3fbc1b040bb80020e3c0f28a2d1d06044c51280bb052a001a05dc001071e07945168e830226289400683e7123634247088537105e285c2108369085e33fc22386f10516060c35c84c303ce02ec25a853b093108a61c58001071e07945168e83001a0f9c02583e5064e08a4174829b000e0acc5748a16853700041c781e5145a3a0c0898a25052b44841b4882e843f09ac03f400d80020e3c10f8a2b0716079451680e905c22884006879d1d060a5417e822d8df6130c3fa8688801b0a6c000838f043e28ac1f2838b03ca28b45748a17080a28840748389052a3404006822d02da14bc29e803b0cc60bc66188006845b08b403f400d880a144c3da83df08f605cc192801704c60032116c3e500020e3c1c581e5145a2ba450b8405071208b214dc001071e087c515829b00020e3c3fa845c85370f941c4838b01d200041c7821f145628840f28a2d15d2285c23c82e1052a0bc43fa8233053640241be804917390bc63fa83e507120e2c0748001071e11e4235829b0abe3554003429b80a60bf414d8a250dba13aa170c001071e0a542ef8a21056f00041c5838f03ca28b46ad870501d204a41368f871a8e060c049886511a622d402682e1144a3a0c41782b706d2173a170c70507161cc439b8233173a0df215bc5b10b1a3e9a14ac001071e07945168a1d1442039e0578e7d01ce0dac419421f80020e3c7d78a2083671a0466b81ae8097012c074418f8d9e1b5435a82d507a503a60008e1f05e2164a025c18f0096097407482330ed606cc3f382170d9d06ce074818f00960974161859304661dac10b851f1c7d068e2e286351c66176407a83ca80970f94025884101d2063c0258339050208cc67a82d6809707640748593031e08cc000838b0672068c025800707824a14287876b033b2e842de85c30b820ad417e826909ba32543688645041a0b847cc404b83460f941c58001031e08cc07481d90366164c1c48af10096087c297819c843f0ce427b832f17421dac2df86690c6a36f413482fd056a392c60f854f0fd906760ef80530076087c302819d00e6449c124c5f70a79087e1108339178e0ad20d1c38b031e03a40d9825305fa087c0d1423f83be14bc01d41a38716063c12982fd056a00042c9832f04660f941c487ed07821b14578804b03be30cc2ed863301aa347c86681a2843f16f415a41b386720b5c3b58be481d304a40c782330ed600041c5838f03ca28b448d81b301d228ac2d582fd143a28840578c591062193c326836b085a10bc1de85eb102e0b543f38af681d306cc0c78001071e03a40038577144213dc1c58001071e0794516891b166e30c41b380af05fa02c451240e983660e2c000838f07ca2bc402581df144203a410f852f0076285a10fc38b03ca28b40008ae9178e3a0c17e831a81d307945168caf144a1cdc124403b82da0a540d180e9083600ea0d9c38907ca0e2c1368001071e246c0c7812903ca28b41198a2106fa087c3b580051cca)))) (q (q (ReplayFast.packedGroup 6 0xe3435987ec82eb35d40ba42ff8d82293a087c749021d0bde4f789ed13ba3b544ef42f193da0bf453b42e9944e285470d8a16855b0ab42ed42b7944a285436e8e83088e2d4c62681b9056d0b2e2558e45055b0bd406e8328838b204406e847d06aa0b541fd41b38fda06bc0bd818304f60bd425c847c80ef1abc3408a3d1ab601dc0d98e4501ba09ea0d8c6b11ba621fc52d8723142502261b2867906a22dbc104842107e2338404440eb9862191433180ea80cb041411581c9065e1fb41d486b300ca08543bf835306ae11f436a83e90baa079c174889111b619dc0d841039dee2e6c2138d7515d237ac20781130206178c0e24077865e335c38c8f171ab60ea4359818311a6079c75c810300ed0a1e081894884a335d44e686631e0610320ffc6bb03cb07bc03e4141865e02fe0318f16811719ac0a086a680fb22140d781090ad900463fa82870fee004418e81e50502204404585bf167208ac531823d14ca299c6e08e4b0bae1abc38482ad060212946e9859700fa0dc2054c22b167208b2045ca65063a022c3fb80a90dca0d940f2828114c608f420882bb14ba39b405f40a9905205c420f408b8fee0c74408801103ca0a0414c808b015229920c0c28f09f61fb2054c22b0b7e094c0e48a63047a28c45338ded0bae0cbc35782ad06f2374c1b8408b850216fc0f2808b0501029e31a81d30bae19940538c7b1cd60b2c39c408b802208ac14c808b14c608f45188a651c1637b415d84111c96175c19781c91e621c6452e84a50152124c0de82fd05a2009c4ff41079a920f62045c251020e298c11e808b14be0aec0c08614820f2a840318a8680e7199c039406d9aae01b205fc08b14be36d435381a90c6a175c2ec8665014e118469b85a31cd613e408340038b7e175c25285d9167207243f683370006224446d80bf03fd0ba672585bf0bae129479884bf05910b8604a853d0a5e01fa169c6af0e12405c1d487ed055606ba001c7eb1f5a000a165c647060d0b262df82c8845b08b43e686b107520a743f6833507ae176c1a590fa84231ac43bc82108593176405f8f188423084436842b7861a4a5a116c77704590ac66f580c701ea04a404e40958a26025214dc42b17161abc33a8673105e02c41b682fb06620fc2015d26d04c500a6016802900563f4448d429988ca246a030c0dd00c10a5e6018f990c890a56513850f14410a2e0d7826b84f20aac8a5424b84362a92124ce65015e20b2114c4a7093a08a211bc29d01c101f603e8120846708ac0e4822d8f9a0382115c5bf0c824512114c2f701c1087e39b823683e707cc125421b875200920fbc6b115ed076600b81730a7907262df8e1c838f12ac58a850722aa16b432a404f95e2013a0e2c27b0fd9070632084ca834709743688215041a00945f18a7a804b30c459b87a11fca06e401241a19466174c51f41858202444a04fc3af14a501f6199809e80170bfc41585c51a7e01f45b9818311a6002c2c386e50dce443c2778f310381002e00584870309067e0c68352833b288c5138eb708ba35e2012c025165905de11584311a920b4a0bac9e102d6292a0a9c939105a19a454240b3952202cc09bc6650cd22a42086ca77150e0d0c55640e996ba2dbc54240d1954240c455140a584ca3e8414b407d83723fea03dc33106aa0fac1518d451dee3e1c0bd40738cd606ba033c84103e1012e59b8a8a80870a247058592807737b4554401587fe0052006c3c91059001e0ee81a080030004006800703e20a0416b863f0b2607247d4403997ca0ce2003c00110520b9a000c0e90716019c029800d0002164c197804b07ca0e2403d841500fa08cc021884103b2001c0528073056a00e40688175078600ec03f8c0b056612ec21e40d1867205f4056cbc7044101ce17e8269062a181402980ad03be101c6b580731a4a0922056c60505fa014c03f810d064e052c15881370ece054420d8320814b0ce402986630cd20f24206853d0c0a054c2768d2502ee005c20386db1ffd001e1f2884103b201f4119838b01d2019c0068593000e047c1e080ad0b7e16f40ce82b505fa094a021c3e51082076403e823307ca01ec006838b01d2012c03380530002164c197838901a214bc03f832700860bf4302814b0942086c052866302ed02961c5807b0a5e01fc1f2838901d2019c029832700fa010c17e814b0c0a054c02583e51052003417883c3014a12ec00b404387ca0e2c03d852f00fe0c9c414807d082a03a4025806700a600341c483c905e20ac402183c30296059e25d8166814b14bc03f80a502cd010e0298737027e02ec48180170086324a068c3390b7e15146de81df033e09a468f82fd01ea118415a407d801a2044820407b8fea03a40068067071601ec17e82b507ca012c1e487371082076403e833900a60e24804847905e2068c03e817d04d60342056c00d0b2600041e0928480f7207c1f2884103b200341c580e900ce0ce4029826900f6198c33483c90c0a103460c856104d614ac29180070e0a459a03dc00d04d2207c1f2884103b203a41c5806700a600042c9832f00960e24056873b04660c540e2807b0962158428c8c3102ea0c3c7ef8d6b07863d9c71441c584d221042c9832f00f60ad42de8de9061e09ac96c417587ca2104006838b071211ac23c814b1f3a0f0a03dc07b00a6043423584790296) (q (ReplayFast.packedGroup 6 0x356c49b801900222884197819500562a1434081af00da20740be845900ee158a036c937050e09ec754402b94421c6400883a9032a356c49b8405102200ac416866300da059c40e86db016901b60ca832f1ab61c6433e81c9045616fc0d9402b926e09b438c81290f5a3864089817b05fa2364155886114ea05fc0268b1522aa0bd431e81c6803300ac00c87f700d9031631a8d4701ce223c164406d9b3a368408c8a4f14a2248c50b8a2f13fa27846418f0701ae3e1c6ad817b00da06ba015c7f7005501e62df86351f3500ae00c802b00f228ec052ca3f249a285203cc01907c200ac0cd83c51b3a0a6403c86750ce6029420c8aaf13da288c504882f01c6179c2168c3d051502961f080a51cca3adc513819d13f215dc6ad874f15ee1d44108820707c502960578a0d08c627c2015c7f700322ed40158a3b142a277c4fd80e3190e024e65387e900eb0d6c7b4402b8056006404986691b3a2ed41e2881100ea44fc4f68a2314120c0476b8c49155a0b5410580c480eb00ac00c83e1012619a46ce807513ba276c1098301055e0bda03ac02b0032024c3348673176a356c03a846306020ada03ac02b0032024c33a86691b3a2ed44fc832f05a60c04505402b8fee00641f08bb5012601d401580a513ce27b42de8d47024902967a68a03143a118c54340759b3a28ec50a89df13f6038c10991cd190e0cac06b8fd10fd2165c1eb402b8032024c03a8011080a029401540c582de2fa2052c2f9176a45644168831189a3e1c3ce8421014a3a0415b8a0b155a084c18889ee814b2694182917904ed00ae04982a5005618cc6228a77143627942318a0081272a8451c89eb1442118c5034075878a1fdc052406d84f60732024c1f30161006e70880c51bd60cdc213807480331fdc00c8299003601b46c282ff028e0ba4331866f0cd2024c02482b11516386c0ac40939b0a19a489d8cbd01a22ba4049815f147901b600d8001078a01b403c866f01d6092454590f5065a02ba075c00100360f1403680790ce602940758e651446289c50a83b5052e22ac11340eb8002006c1e2806d00f2198c00c84f7014a0a640248253227632f404980af227e03a60588aac815f1db43e6821a81272abc14d8ab68093000439b84e5013a03d405c844d0a5a1a3402480930c8a3c4c4f6409393e2123c0984079853200044088c31147e27c4513832f092a270462491cd05aa05bc0ea406d95422a942e58a210e321f34125401b80020a6400c84f704da01b46d080790206006c1588ef7033235147c387a7030622944698093015e43d4196815910560eb41d4824c8127093c50a89df146a312c5b58e6b0b0d006e000829900da368400c807902061d1c00d86630cea19cc06580d11dee0adc049813d1c62055c449853d22a2058a049c0010532368408180d104a619cc33a8ef7056e024c45680e918ea0a6c5748a3c81d320ac3d3827507aa2ab41f483a9054d03465288a1714a61e9c14d40cb8b4a3a1401e80b91e42106c226401b80da006c00c40799b4213dc03c8669003603a203cc5bf00f1006e8c4882d0f3a006a036c011078a1014052804f82ce207436d80b504c6355c267806d09b6013a05ac0b703b102962df80790c6a19a406582c9105a223c089407980022a8451c89eb14422c7419780579ee2312200dc737170500663fb80571b1e0a9400080191b0a051c33186750cde0684312801b22762ba40f1401b8bf208d426182c08033054c02b828d0532363c15283c50036034400c8633016a09940754019851a029403c86630031006e6c78c270c4a006c3378f4d029d034614682991b1e0a9406886330a2602d40758663013a17e405c82ef089903ae3f38019105a068c20c40d1851a0a646c780790032198c29e80b90139006600c8c31188a2abc1ad89f080f301e407587a1000a29da03ccaaf14f6123c7af405f82fe034202bc7f700ae097413680010532054c03c8da100be052c12886330562066477b81031f0e032c3eb817b121e1ab454389e703ae0a8a158d209168d094602b815300f2017c1288041033244d4260414b82960ac43d38e112001094602f805702a601e414c800104ba09b437282b10082094451d8a1513be28d41ad8bea85633684000814b049e43d49048fe51dee03145cd818311fa394a127cd75168d017e02b815300f2368414c800104ba017c319852f0a2601fc163824f0082040c0658e43046a28ec50a8ef7075238c413c424f82a6017c319805700f20a9412782658cc60992081caa11472040c52742658bf217ec1fe80b90899093e260920680bf054c02b80790532000402f804102ea351411a8a3b142a277c51980e31c8a38c40fc42358bbe35d457484270cc60ac20a5ca3b142a277c51980e31ebd017e14c82a5014a198c14984c100be294450b842b14910296206853d07fa471203cc011103a05f403c846708d210f40a584ba80f30994008840519fe35547ce82351e7211d4052406d8022101403c816d049e0b84276806c80570044202830100562bc436d82630bf20ff4206402b8022101403c816d00560b820b3c0110a5e144c578807f0566059a180c011103a05f20bacaa113d629d40bf8a21163a17741ad8f5e82a705d40a989eb006e27920baca21006e286a0a9c5bf1c1605fc8fb40e982a603a43d3882b052605d451d8a350b8a) (ReplayFast.packedGroup 6 0x4a41b28bbf1dee35147c3805700d219bc87784b70a2e0cc421580b080d33134544814f01e1015e030866300ad018608b8dfd0c02181426180a480af20c4210902c809b09b438c83a702520e0c10f8ef71a8a3e1c0bd8861009a015c5ce92b680af096c418882d08421e7401a870301ea130c7198c7d14e100a600580090032009400883a71246285c014805714a6034462640579f0e04a41b286e500ae482452588310412053c14880f080af045c02b879d0f8209fc68083470a0241ec85140579cda095468b82c08053248c014812514a501263028ad4805304a41c1821f1496053c524402586ca00441e2843912223f2400d8f9d1a0219a429f82b901361e743d787ad0f4e20c41f881a51f9e06d400b8bab0d56118453885a11512138c2cf40198012002c0088a210032293c08c83a7004a2a8c70c86af171620bc6e982390842428c22c40258e3224dc0948383043e116453a817f1ba6391458a915500c20ab200cc0111f92006c54286790b8a31345b98089154500260058365003224ec55089ed1446038c6f6800914a2006c20c8aaf18622cdc7c3867507e23b9c17d802507c228240a487e30bce30f4251869f1c962fa41af85c10755009600d807680130e64071893b13423bdc6a28bfd06623e1c0d7817b03062704624889f10c2221c1f482190cbe0a1404780090bba042c2538f0c8037004421c89111aaa3e7415c809b00d9006600580110e32006400d8025021e0464014806908723e7414f80491cca2cb451340498e32043c0148811015e123c5068c871876084c3f48ca70b2e05ba012c0190036002c00880250e8601dc7c3925700ae0e1411888ab00920a5c1cc89f080af1c6400c80110016006c01280771dfa495c7c38bbf01a208c402b88ab009101de00883a5080a10e44888cf31f3a13cc6058c29057d009638c87231f0e009477b8d45035e05ec455804900ae0e6448989f104660a5a02bc7191a8a3e1c77b80291c62015c11689f08093289c14a8296804b0e1452a80af142d006e38c8937154a27ac51080250732006a00cc7190016004400c810f023200a4024806900eb101421c89111aaa3e7415c809b00f201b60b9816d002e2bc403f87610b3a0252034c10f22ca27f44f08a171892038c04940498e32043c01489eb1442281c0718213190e0abc3f4807517d10066008800b0e320e94034807700f613dc0368bbf04da0d947c38019070a3bdc6a28183114a01241cc833113de1abc0584019801600441d280690e323e1c03b807b09ee01b45df826d06ca006433a80d11dee060c452804906620b4c02b89ee80933a0c51286dd0092432a02bc3311c62038c4e083e904b1006638c8f8700da20b44188c4d1d06006411889ef0662038c1d482ab00ad01ee38c83a500d201b45df80a509860a94036807b0cde19d467c92090a2e43bc4f392bb1dee0e64169407b80da20b4626807b1d060e644f740a5972209ca03dc06d105a20c46268e83003227bc53c80e300f63d7a03bc011080a01e4027406d874a087c239872300da19bc28b9209256e279c0718f5f125e0e6403d406d858a20c2034c26d0e320d9449b89eb14420e641d48175043e2a8c70c86af16a6432c62681f505f606e428a4027878e2cda00ccf8706ca0b145298b8b189a0bec33a83f080171fdc00c8a3b001629442138aa100022d4c55680271aea19d411a4027a1ea35d200cc7f70031006e718822c80330064094800b0002368438c8029004e006c5178a151c623bdc6a28f87075209e41f482151969006e00c8129001600046d087190052009c408801b023245944fe8a1712520abc23e8dc1229600ae3f682cb082d006e0058001003204a46d087190052009c015826d0e3200a47c38d5b173605ec0d781831172223c452801b016a285a015c6691aea01b2013ca39149e009c5cd842715d2177c063402785262a1433c810280171fdc013800b155e28ec5508419127600640948001227e288c01583e1141220b41b9866f0cea19cc0d781830bce221c1428e4b02122fec11d826a80572abc5508419025209b44178c3121ea00ac39285b1019900ae49d82f1197a03a2005c02700161fdc1e28001033601a401580a480d3000438c829500da02a451f400b8fee1c6401383c5003200040058a3f015e2852005c3c5004a0044202800b00571c640148f871ab6351c0bd8145035e22e446f80b5052e289a005c0250e3200a41dc826d02520a543a186691a022d74618813514f60bf40058a8a804b1c645528e7b0b9628843e68b2d03ee07ac0124027809e009c51d80691541009e03b802b0e320f1400c80270fee00a40758a15022603140738a3d024b1e9c14d8c4c822719a45ae82090c6a080a075c0190056009c1e28069018a039c38c80291f0e356c6a3817b035e0adc45c80b481cf2bc40be8010818b0044202823e816b0cbc1d482ab22961fb40e2827a80d30f1403640278e320f140948811147224dc50387f714420cbc10980270f5a15f43ee877d06e1009e6ad871910220cbc0ca8213190e05ec494818d11720fec16882a300d209f43f28e2509fe009a015c02b00ef1fdc000402b809e004400c83b904da10141e281291e3600ac48f8a3908fe19a45ae8209026a0fc451981b505fa118451a402b809e0f14036802a809f0044202804e80db19a4062402b8fee))) (q (ReplayFast.packedGroup 6 0x21fc187400d800a001c1c3801b03e2004420280790671002e3378fdd1299001e3fa80050022019c0038005001609a43d3800c8017001c0058011074a087c12e80050e46088419c825f056a2e8410b85bd0fee164c198804680170014005830f000a001c15a801100ce306c19c400b801600140f882f3000e0f2419c82b50b7a007c014c005002218d46ba8221080a3e6a00fc04f0159001e3fb801110821fd4002825f03e20094037830f06723ec416185df0b262e84008801f212e001c134825300ee0884198804a803f001412f81f1004a01bc18783391f620b0c1e0811f0b260004179801f04d2094c29b84dd250a170c2e08c31075219d402d401f800a097c0f8833905fa1cdc27282891c16007c04e80b9089a14b432240258fea00940028339005200140f8801100ea0e1a014c005004a0d1412f81f105e600a401bc26904862e2a014c00503e200941c38339060219a401b85bf0c6a010c161860509ca00a413f81150bf900a674081bf03861da2012c7f5000a07c40128339002211cc134825f195e006c1108049022e04ac0144049800a164c012833903e20044239826904be32bc00d82210662094c2ef8ba1009213dc025cdbd0b86170480b8d4506990126002833903e20094008847304d2097c65787a705860a944d4876b0882098c2fc83fd09ce13c2012c0050b260bcc01287f5000a07c4134832f04be0c540278e110441009600080050b261fd400282f3065e07c419c8ba104be009417e82c3042e097401b804f04420ea40238e310fce0a7415186ce808f1fb46e0914b05590096002825f06722e8414480e31c16009402782c3042e097411083a91fa2325c2ed8e31042a191c11b402b821a2a82002c0111082001200cc0a7150d002e4208010800b1fdc3fa8005145a004455a800b003200ac56183a10eda21fc08080471426001c20f81b080570014555801900160044015916b003624447e4863502ae02ca015c005156a2aac008800b00320e9c0948a2d129e00ac00d857100922a04003821f1522107c55e80470ed6012c3198d710882005c2768d73016d012e38c845106ea1abc6e08db91c96175c30f84a50ce20eea024c94f002210ac0268abd1b7211cc548402b874e04a44a782bb045618d45408007043e2a4409b8abd06ea187a00cc00b000a2ad4516801100322b0c0c2876d10fe011c50981b1212e107a00cc005155628b44fb8e0b0732002c55a894f0022006c52d916b0ae22ff41d280490032087c023400b800a2ad438c8a2d1556253c000800b15861db443f8a130056061411680471b720bf4548402b800a28b455a800b15861c643b681f7041a21fc0008a451556253c4fb85d3161208b48a584c905562be2005c005156a1c645168a45065e00044a78811001604a40258a130232084c64388f106a611f415780e50055012e0028ab50016012c09487470e3228b4522832f00022aac4a780110772013c52d8e31009a2a0402980571522107c0a180591b822af439b813f00c201943b5877f054602ec218805f002e334c06a81dd02f6347c07a8f2280cb025c08387de80c309b418c8d2d20120b1c1cf405780a6296c71883b9065e2ad4555894f0c0a0bf455e8047207205e43be82a30222017c06a8d5902a2015c0e880f50c662ffc35382e50d59017e5cf832b0d9a055202bc053077204a40a8840701ea209c5ff853d084a198c1de404d8e3207e43f68dc10595012e0948005145a291419780011556253c408804b142604641098c8706a6063415d81c908fa105a025c747000a1c645168a45065e0004555894f057616fc6f686351502037404581d300960194548404b8252253c2ef82fd00fa0f3c55e400b800a2ad45168a4513ee002c2318a128017002c0028aab13ee2ad438c8a2d148a0cbc000894f009e296c5fe8b0901c631241f4832b0236006402480470d9e009425284ad1522107c0a183be8093038c1ad8f6a804b032c39b84e5003f14041004019956a253c0808a8103f247da005c00513ee28b47058aaa800b1fd4002400993d6382451040058fee002c0088009003200940028419155e01245288119003e094c556804b21ea3132025c117059a3404131922b0c0101267e48b4e800b009400c800900160d940088005023209b400f913b197a01246808ef71a8a3e1c77e8183028a19bc87788a511be2a2c0dd8b8a8093045c1668d010053098c030401f87060b145ba804a800b009400c800900160044002802908723f2400f8f9d22760122014d21922ca127a00fc011074e10144888fc905b6037c831904b1ae2077c07a826124de007c27485350932126c6018e58800b009400c801100160024014913b009a29543b68005149220b43318d312411013600c913b004a0024005801108723f247ce8049853e2cb492240298e460e0c52a92091861009600c800900162a845528e7b0b9628843588f69140e009452792b900520e0c23b860500bd00a649b8a85093e378410685c70b9207bc3408231105d009600884390e463e74551829f1afd0066008800b00120e9c00c8aa1144600945288119134200a41298aad0f4e313433190f5022e20bc2fd80cd0c0a3902014caa102520e0c10f8a87029e29da012c01915420024012800a803300240058011003200a40268118800f045c0248007059a02aa026c04d0e32) (q (ReplayFast.packedGroup 6 0x9bc11581d30d5a022c0bb400b8012016c032800b00620182005c0130012016c032806f0252002c02b8011050211140b8804f0cca11845d58df9122e03d40d4843120c6012401a80c48017004c004805b0dca00343618e6d0e5e013c04b800b00b2029c1404009803e00440ae8281019200a4004401f802205741408037004200cc14c80c90886010442b8a39150a29d419785c51d52007c03580e111be22340828fa90c7e175c1648f2d05da127433b85308067004c0108037025200440ae8281053203242218857006628e4197801f01c23ea42df8f550c7e223479682ed102a14b40428aa48067057442b82810886032414c80130c7233a46998781022200cc175808d072a10c435685b11bde04bc52440338c72074c0d780730d4e07a44da81ab17fe28ca010c013002205c40ae8281001a03240208a4f150a00848318033025d010614080c9005100de008815d050220a400984f7006e0034361821d083e0a64064844310ae00a451c8a8500e2158c31f85d700d612148e14037802205741408013001a1cbc73680c90052293c286802101be028c04c4029888618e406d8ce9103234cc0e9878116ce01f2009c01300ca00a4030805b00630044017ce0b0501004e01480131c3e00c40178a21126e2a8c22b8a39140e40ac4f5832f0192083c8d78d4306ee03ec07b80d3188e342435c81e702421e0440a855520b100c601480131c3e0034361826d00220a040ae802f126e2a8c22b8a3913d6007c197828f1a86215c09681210222228c018821901ae079a018c2471a120ddc07d83f6805f027c009c02900220a040ae8445002600bc004c63f001100be1408639005e032406d8d4d19d22ed43c080e1111a00dc063402f850218e440a88190ed60f9c020805519fe134401780310bc1004e008815d050200a4009839913d6244c31c805d06de19946528ce90f0626d40fe405d82ba00a402980b6802709b4008815d050200a40098937154627ac00f80c910ae110c52781110892225c07a8053150a171407e8c7303b60172029c3a50896015422280b9072a41b2009c01102ba0a04014863900a6032440c83e700ee11240098b8480a7004422282810c7220641f3805300aa02e40e5906c80a70574020c2810c7220641f680408053014c031806f00ca017c025837f012201a41978243235e0ddc0da8011050200a402785c5167a0b743f6402980c601940488069065e014c1bf805f00220a04147800d00964184036818704860ddc8d781b50702016c03781290bbe00a41e2800501a60f9c6848355017a07ec76d40298bbe0a040da806500d20cbc00686c300de04a40248df3017618ec01483eb03a608141aa80bd03c902ee211806f044a02ec31b85570aa502ee211806f09ea04441de8fe506b90246031805b074e004414084451d421524027406380a6018c1c5801110520a040ae80bb126e2a8c22b8a39140e40ac00f820f065e46bc0648d43051e04b40358377118623540da80d3086a03fc37880911a5a090426a84fd0fc500160b4843f19fe0e5441e906d0bc2077408a82bd0b02073c6d383fd0b722e9400281650a9601fa05dc063013f00440ae82810c7220641f683f5102a1e0c3b7801f0532074c03e406380a600440ae809f00c602ea04fc445074e01547e490250d3a35c413385e11a41018e008815d088a0a041d3806301920aa2031c4451d41014e094806300020034361801105020574029806f00b6017c034832f051e16fc31a8e4b0fda074c045814103fd014e008815d0502018c0008053126e2a8c51c801f065e350c42b81210c7e392c00d405380a60f14008815d0502018c31c8299088633a406d88191a66074c3c0807d80d604e446f88930b7e37b411185d71e5a120c29840538022057414080630252014c05d85df1b42057414080010c720a6406580c90886036c6998a2f14a6022c0e98781051e01ac08888df035e01f42988f230b9a030a031c3b900220a040ae84451852033402980550896418c6b8926f0bc2005c2a087610ed60034646818680a7014c02d805f0092013c19885c50fda1abc031405381a2027c05d873b00a603242058a4a81a303240d340cd888a0ee46fa407780ee38244f0409f8192027c52740cb9efe33a452740c78b7e013c50e89e70c7e2fa2062ce15009502ee0648a4e817311242209268800b00140c5403b800a00ea05bc00502c102d6002819280ab001402a4021800a0082059c005048902c60028122815f001426240ad800a04ca055c00501dd02a600286de814b0014336409d800a17fa04dc00506f5025e00291ac812b001481d4093800a0b8a047c005095102260028d8080f700141d14079800a113a03bc005242901d6002913880df00144a5406d800a2b02034c0051485019e00282d680cb00145154061800a27d202fc0051575016e0028aa880b300145644057800a29fa027c005151d01360028ab2809700145084049800a2962023c005035900de2308bcb1b9e2ea2014c32f033e2e7a012c0050541007e3c08d52803716fc0c04011800a0b9a006c00505bd001e53680058fee1fd40088841000a097c19c8007068a003417981f10036009415a83c9070e131c144801f018a039c01b401f8b7a00a200dc0050b26001c187834510fe097a006c7f5002221043fb80050b26097c0038345001a) (ReplayFast.packedGroup 6 0xb0006000412f877b0071000e0338001801600041f080068003002c008800704ba00340048003000a001c382800f0036005c010843f019e33cc000801d18160f6a006c003000a009401e801b1aae04ba004c5f1000d000e0058002800f002c008800f001200140068019003e001c0298030801b00441408009009a003c03081c90b7e01bc00283c5001a004c036805500ea023c03c85d31bc201a40f684a509720cec21481bd06062394167886100a21f7c3f287a30f4a16cc0c18635036d004e0048011000600140038021025e055c33180b280070024008805f0006001a006c5bf0381000e02686af000a006c21f83dd053e000c3cf8b2c800700140108157087e0134036801300da0a0402d80b30c6a198c33386650cd641b4001804f001a01a2004c011050218fc0048814802710ec15c8000801316fc31f8005078a20642eb82d9005a156c004400f802a008c009800b001d004e0098814801f003c65440238502003c18e40019f2a0002010cb5f00010076677800080370ffc00040178762000200ac00f000d004e11e800f80021fe4002800f002200041d983ff05022d7c21f8f9518f203cc1b1847b01da077400e400f8002008c009804d00ae003c0198280801f000401180130136013403c800100b20014011805700de09b41d983ff0252016c0568135001e00aa009c011050218fc00283c5191a31643c0878312760022007c00107fe011400a400580021fe40028d27000d001600087f9000a004c00d8017002200641408cf5001d006e00580010026004414080050036009c5c980f5022e02c200dc01102520084014401380160014017801b002500be00087f90002008c0088281005e013402b80338b7e08bc02d402f8002008c094802980220a04049863f191a31643c08783010224ec53b85b103d2376c0144013a316004400f828119ea004a00dc0010ff20044017801b006300045c980f501620a0200dc01116fe006a017c00100222dfc12982710472111412b8395001a41b4017804d00be02a4809402f8022095c222800d072a41b401882808057029402f402780960e44034401f80d20e4c030401980960e6c030401794120e6c4f6401394720e4c4f5400f940e0e6c4f5400d800249a4246400580021fe40028011001a015c02680af05010036002801700220034009804f000e00040348281001e01840b5805a802700140268049002e00440068069066e004c00380010502001400b800f00c216fc272804900d20cdc026828100de1fb438d80950d661efc740813b00b608e40df852d118236a43b180f7084602ac2b2827b00fe01cc163815a80270a0439b90b3007e01b2006c171009e001c0008281172603d4230805a800b002c0068281000a00c2006c005004e007c0c240059a4e0014013801700561b942df802f0c7e323458a80190101001601380170056001412a8013001a1efc01a86fc801b005c013800504aa004c015800d034d004e000839d010607845ad8359023a1f043044005802e009c12e802b04da11cc002800d0f7e00bc31f8c8d0066206404083371bb6062413782d903a619ac15d85b10026197a006c02b001a021a002cd8d000a205440b819104ba292452880710956063a019cc59147500ae1408010804f002c0158281004e0a0a015c31d004f002c00080170022009c0078281006600ac646403385021394019803105021efc2458035991a06fc3cb403385021cdc8598031932a3232015c0810ef627b4543816b1475009e002828101f2323200fc3d12286024c87e851b004e1b1a006c00d064624ac6f540178022007c024801700c2009402d82810b7e18d401d85d703a6168c06c800b00020a042df805f00de013405a80af0e36129413881ef0472234426a8cca803f00043fc801100370a040d38253177e022464689950e8e020431c8e5b16920b642df8fa90bae156c070812111ae12cc00d833d01820f342408fa2802f009400b805b0092004414085bf0c6a175c0058001050216fc04d80b51726007c07a8461009d005e00087f9002d00a6356866b0861005e002801700220a0482381a7050600840178c8d0052028401840298ef600aa010c0010502003c6b8801f191a1dac4ca869d0bc212f42da807a802f00040088281004200043fc80291e4a00441408017034e3234017803181022efc00882810c722d2472d83ef0b7e3fd415d85d7045231142d8811114761fa40098072805f29dc67a8a74802f00041db8281088a35c412b8c29002e32344ca86e120d900a600080110502008c010c7f90505007e0a68000801b247c191400b8ff20002004c005032e3eaa002c3410003009400882810002019c19c8005024e33a2002c011000a1efc140800100ce002c09786630311001600686c300020044140859300ce0ce431c8009000a0ad463d83c9056a16fc03383391742117c8a58ce90f021e0c03588cd1cd612ba004c01f00cd0016008828100020ce4021800100ce002c0088281067200340108009000900863b58ce8803f049c40a400b8002011a004c3e71f550006004806500b6002c034800d065e1b0c0088281000202fc027400180220024032805b000200bc03040139a923e32000c01105020024032800b00d20cbc0098001001a016c0378129043a015c04e87250c6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469825 : (runProg 6 (evenMask 217) (s2469825,get4 s2469825 0) p2469825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h32 h42 h44 h56 h58 h59 h61 h112 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469825 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u122 Z3090 122) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4036,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z4112,Z980,Z980⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨Z487,Z3866,Z487,Z487⟩,(R Z1132 u151 151),(R (R Z1820 u44 44) u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),(R Z3964 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1973 7),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u122 Z3197 122) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,(R Z4055 u112 112),Z876,Z876⟩,Z1534,Z2306⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1009,(R Z4140 u112 112),Z1009,Z1009⟩,(R u42 Z1698 42),Z2439⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,Z1190,Z1846,Z2662⟩,⟨⟨(R u70 Z679 70),Z3982,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,Z2011,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3294 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4074,Z905,Z905⟩,Z1565,(R u42 Z2336 42)⟩,⟨⟨(R u1 Z376 1),Z3610,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1745 u106 106),Z2511⟩,⟨⟨Z562,Z3928,Z562,Z562⟩,Z1269,Z1890,(R Z2695 u120 120)⟩,⟨⟨(R u71 Z721 71),(R Z4000 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1425,(R u57 (R u42 Z2072 42) 57),Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3351,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,(R Z4093 u32 32),Z939,Z939⟩,Z1615,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u42 Z434 42),Z3689,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1093 70),Z1777,(R u122 Z2587 122)⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1315 122),(R u70 Z1938 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z787 u112 112),Z4018,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),Z2181,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u122 Z3094 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z4041,Z850,Z850⟩,Z1514,Z2269⟩,⟨⟨(R u7 Z293 7),Z3427,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4126,Z986,Z986⟩,(R u1 Z1655 1),Z2420⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R u71 Z1146 71),Z1827,Z2649⟩,⟨⟨(R u6 Z647 6),Z3968,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u7 Z1978 7),Z2778⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4060,Z884,Z884⟩,Z1549,(R Z2324 u105 105)⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R Z1028 u5 5),(R Z4145 u112 112),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z527,(R Z3914 u32 32),Z527,Z527⟩,(R Z1212 u120 120),Z1850,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z691 7),Z3986,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u56 Z2019 56),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z141,(R u128 (R Z3312 u120 120) 128),Z141,Z141⟩,⟨Z916,Z4078,Z916,Z916⟩,Z1570,(R u42 Z2341 42)⟩,⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2548⟩,⟨⟨Z573,Z3934,Z573,Z573⟩,Z1275,(R Z1901 u69 69),Z2704⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,(R u57 Z2080 57),Z2849⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3372,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,(R Z4097 u32 32),Z949,Z949⟩,(R u128 Z1622 128),Z2385⟩,⟨⟨Z448,Z3743,Z448,Z448⟩,Z1105,Z1784,Z2610⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,Z1327,(R u70 Z1946 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4046,Z858,Z858⟩,Z1519,Z2276⟩,⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4131,Z992,Z992⟩,(R Z1661 u161 161),Z2425⟩,⟨⟨Z504,Z3902,Z504,Z504⟩,(R u71 Z1153 71),Z1832,(R u56 Z2653 56)⟩,⟨⟨(R u6 Z653 6),Z3974,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u71 Z1994 71),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,(R Z4064 u32 32),Z894,Z894⟩,(R Z1555 u32 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4150,Z1037,Z1037⟩,Z1720,(R u57 Z2493 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3920,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1223 57),(R Z1875 u5 5),Z2677⟩,⟨⟨(R u7 Z700 7),(R Z3990 u32 32),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,(R u56 Z2028 56),Z2817⟩⟩,⟨⟨⟨Z164,Z3317,Z164,Z164⟩,⟨Z925,Z4083,Z925,Z925⟩,Z1575,(R u42 Z2346 42)⟩,⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1071 6),Z1760,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,Z1286,(R u6 Z1915 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2124 42),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4103,Z957,Z957⟩,(R u128 Z1628 128),Z2389⟩,⟨⟨(R Z472 u106 106),Z3767,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u7 Z1118 7),Z1795,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z619,(R Z3954 u32 32),Z619,Z619⟩,Z1339,(R u70 Z1951 70),(R u56 Z2756 56)⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2201,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z4050 u32 32),Z868,Z868⟩,Z1525,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3471,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4135,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),(R Z2431 u112 112)⟩,⟨⟨Z512,Z3906,Z512,Z512⟩,Z1163,Z1839,(R u56 Z2658 56)⟩,⟨⟨(R u70 Z668 70),Z3978,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u71 Z2002 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3247 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,(R Z4069 u112 112),Z898,Z898⟩,Z1561,Z2332⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3598,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4155,Z1045,Z1045⟩,(R Z1741 u106 106),(R u57 Z2502 57)⟩,⟨⟨Z555,(R Z3924 u112 112),Z555,Z555⟩,(R u57 Z1231 57),Z1883,Z2687⟩,⟨⟨(R u7 Z706 7),Z3996,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R (R Z2062 u112 112) u120 120),Z2823⟩⟩,⟨⟨⟨Z190,Z3321,Z190,Z190⟩,⟨Z931,Z4088,Z931,Z931⟩,Z1581,Z2365⟩,⟨⟨(R u42 Z425 42),Z3663,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u6 Z1077 6),Z1772,Z2579⟩,⟨⟨Z586,Z3942,Z586,Z586⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1923 6),Z2729⟩,⟨⟨(R Z760 u32 32),Z4014,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3385,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u148 148),Z4107,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u128 Z1633 128),Z2394⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R u7 Z1126 7),Z1800,Z2639⟩,⟨⟨(R Z628 u69 69),Z3960,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),Z2760⟩,⟨⟨(R Z814 u145 145),Z4032,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1503 u32 32),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2981 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u122 Z3091 122) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z4038,Z845,Z845⟩,Z1510,Z2257⟩,⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4123,Z981,Z981⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R u71 Z1139 71),(R (R Z1823 u44 44) u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3965,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1974 7),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3198 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4056,Z878,Z878⟩,Z1545,Z2311⟩,⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,(R Z4141 u112 112),Z1013,Z1013⟩,Z1699,Z2444⟩,⟨⟨Z522,Z3911,Z522,Z522⟩,Z1191,Z1847,Z2663⟩,⟨⟨Z682,Z3983,Z682,Z682⟩,Z1405,Z2013,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3297 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4075,Z907,Z907⟩,Z1566,Z2337⟩,⟨⟨(R u1 Z379 1),Z3611,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4161,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,Z2541⟩,⟨⟨Z563,Z3929,Z563,Z563⟩,Z1271,Z1892,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1427,(R u57 (R u42 Z2074 42) 57),Z2845⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3352,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z942,(R (R Z4094 u32 32) u112 112),Z942,Z942⟩,Z1616,Z2382⟩,⟨⟨(R u42 Z437 42),Z3690,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u70 Z1100 70),Z1778,(R Z2590 u113 113)⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1316 u89 89),(R u70 Z1940 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z789 u112 112),(R Z4019 u32 32),(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1479 u89 89) u125 125),Z2183,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3095 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z852,Z4042,Z852,Z852⟩,Z1516,(R (R Z2270 u106 106) u112 112)⟩,⟨⟨(R u7 Z294 7),Z3430,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z987,Z4127,Z987,Z987⟩,(R u1 Z1656 1),Z2421⟩,⟨⟨Z500,Z3898,Z500,Z500⟩,(R u71 Z1148 71),Z1828,Z2650⟩,⟨⟨(R u6 Z648 6),Z3969,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,(R u71 Z1988 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4061,Z886,Z886⟩,Z1550,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,(R Z4146 u112 112),Z1032,Z1032⟩,(R u42 Z1707 42),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z528,Z3915,Z528,Z528⟩,(R Z1213 u120 120),Z1851,Z2667⟩,⟨⟨(R u7 Z694 7),Z3987,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z2022,(R u56 Z2813 56)⟩⟩,⟨⟨⟨Z161,(R u128 (R (R Z3314 u112 112) u120 120) 128),Z161,Z161⟩,⟨Z919,Z4080,Z919,Z919⟩,Z1571,(R u42 Z2342 42)⟩,⟨⟨(R Z391 u137 137),Z3635,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1065 6),Z1752,Z2551⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,Z1277,(R Z1902 u69 69),Z2707⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,(R u57 Z2081 57),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,(R Z4099 u32 32),Z950,Z950⟩,(R u128 Z1623 128),Z2386⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,Z1110,Z1786,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,Z1328,(R u70 Z1947 70),Z2753⟩,⟨⟨(R u1 Z798 1),(R Z4024 u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4047,Z860,Z860⟩,Z1520,Z2278⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,(R Z4132 u112 112),Z998,Z998⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨Z506,Z3903,Z506,Z506⟩,(R u71 Z1155 71),Z1833,(R u56 Z2654 56)⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u71 Z1997 71),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4065,Z895,Z895⟩,(R Z1557 u32 32),Z2329⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3548,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4151,Z1039,Z1039⟩,Z1722,(R u57 Z2496 57)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3921,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1225 57),(R Z1876 u5 5),Z2681⟩,⟨⟨(R u7 Z701 7),Z3991,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,Z2033,Z2819⟩⟩,⟨⟨⟨Z187,Z3318,Z187,Z187⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1576,(R u42 Z2348 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3645,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1073 6),Z1763,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z578,Z3939,Z578,Z578⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1918 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z743,Z4011,Z743,Z743⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2126 42),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3380,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z4104,Z963,Z963⟩,(R u128 Z1629 128),Z2390⟩,⟨⟨(R Z473 u106 106),Z3769,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u7 Z1120 7),Z1797,Z2626⟩,⟨⟨Z622,Z3955,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R u56 Z2757 56)⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2203,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4051,Z872,Z872⟩,Z1526,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4137,Z1002,Z1002⟩,Z1693,(R Z2432 u112 112)⟩,⟨⟨Z513,Z3907,Z513,Z513⟩,(R u56 Z1170 56),Z1841,(R u56 Z2659 56)⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R u71 Z2003 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3257,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z4070,Z900,Z900⟩,Z1562,Z2333⟩,⟨⟨Z368,Z3602,Z368,Z368⟩,⟨Z1048,Z4156,Z1048,Z1048⟩,Z1742,(R u57 Z2503 57)⟩,⟨⟨Z557,Z3925,Z557,Z557⟩,(R u57 Z1232 57),Z1884,Z2689⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R (R Z2063 u112 112) u120 120),Z2824⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z4089,Z933,Z933⟩,Z1585,(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u42 Z428 42),Z3665,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1086 70),Z1773,(R u122 Z2581 122)⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1924 6),Z2730⟩,⟨⟨(R Z763 u32 32),Z4015,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1468,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3386,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u148 148),Z4108,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1634,Z2395⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,(R u7 Z1127 7),Z1803,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z630 u69 69),Z3961,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z821 65),Z4033,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1505 u32 32),(R (R Z2219 u105 105) u123 123),(R u122 (R Z2998 u106 106) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 Z3092 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4039,Z847,Z847⟩,Z1511,Z2258⟩,⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,(R Z4124 u112 112),Z983,Z983⟩,(R u1 Z1650 1),Z2404⟩,⟨⟨Z493,Z3895,Z493,Z493⟩,(R u71 Z1142 71),(R (R Z1824 u44 44) u164 164),Z2647⟩,⟨⟨(R u6 Z642 6),Z3966,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2770⟩⟩,⟨⟨⟨Z35,(R u128 Z3200 128),Z35,Z35⟩,⟨Z880,Z4057,Z880,Z880⟩,Z1546,Z2317⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),(R Z4142 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u42 Z1701 42),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,Z1194,Z1848,(R u56 Z2664 56)⟩,⟨⟨Z686,Z3984,Z686,Z686⟩,Z1406,Z2016,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3303 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4076,Z911,Z911⟩,Z1567,Z2339⟩,⟨⟨(R u1 Z382 1),Z3613,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4165,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1748,Z2544⟩,⟨⟨Z564,Z3930,Z564,Z564⟩,Z1272,Z1895,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,(R u57 Z2076 57),Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,(R Z4095 u32 32),Z945,Z945⟩,(R u128 Z1617 128),Z2383⟩,⟨⟨(R u42 Z440 42),Z3691,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u70 Z1102 70),Z1780,Z2594⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1322,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R Z790 u112 112),Z4020,(R Z790 u112 112),(R Z790 u112 112)⟩,(R (R Z1480 u89 89) u125 125),Z2185,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3096 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z4043,Z854,Z854⟩,Z1517,(R (R Z2272 u106 106) u112 112)⟩,⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z4129,Z989,Z989⟩,(R u1 Z1658 1),Z2422⟩,⟨⟨Z501,Z3900,Z501,Z501⟩,(R u71 Z1150 71),Z1829,Z2651⟩,⟨⟨(R u6 Z650 6),Z3970,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u71 Z1991 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4062,Z889,Z889⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4147,Z1034,Z1034⟩,(R u42 Z1710 42),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,(R Z1214 u120 120),Z1852,Z2675⟩,⟨⟨(R u7 Z695 7),Z3988,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R u56 Z2023 56),(R u56 Z2814 56)⟩⟩,⟨⟨⟨Z162,(R u128 (R (R Z3315 u112 112) u120 120) 128),Z162,Z162⟩,⟨Z921,Z4081,Z921,Z921⟩,Z1572,Z2343⟩,⟨⟨(R u65 Z396 65),Z3641,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1067 6),Z1754,Z2560⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,Z1281,Z1905,Z2713⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,(R u57 Z2083 57),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,(R Z4100 u32 32),Z951,Z951⟩,(R u128 Z1626 128),Z2387⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R u7 Z1113 7),Z1789,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,Z1333,(R u70 Z1949 70),(R u56 Z2754 56)⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4048,Z863,Z863⟩,Z1522,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4133,Z999,Z999⟩,(R u65 Z1673 65),(R Z2429 u112 112)⟩,⟨⟨Z507,Z3904,Z507,Z507⟩,(R u71 Z1156 71),Z1835,Z2655⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u71 Z1999 71),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z4067,Z896,Z896⟩,(R Z1558 u32 32),(R u42 Z2330 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4152,Z1041,Z1041⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3922,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1226 57),Z1880,Z2682⟩,⟨⟨(R u7 Z703 7),Z3992,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,Z2038,Z2820⟩⟩,⟨⟨⟨Z188,Z3319,Z188,Z188⟩,⟨Z928,Z4085,Z928,Z928⟩,Z1578,Z2353⟩,⟨⟨Z421,Z3651,Z421,Z421⟩,(R u6 Z1074 6),Z1768,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1920 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z746,Z4012,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2135 42),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3382,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z972 u148 148),(R Z4105 u112 112),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u128 Z1631 128),Z2392⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R u7 Z1122 7),Z1798,Z2627⟩,⟨⟨Z625,Z3956,Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),Z1958,Z2758⟩,⟨⟨(R u1 Z808 1),Z4030,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2205,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u122 Z3195 122) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4053,Z873,Z873⟩,Z1532,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,(R u42 Z1695 42),(R Z2433 u112 112)⟩,⟨⟨Z516,Z3908,Z516,Z516⟩,(R u56 Z1176 56),Z1842,(R u56 Z2660 56)⟩,⟨⟨(R u70 Z676 70),Z3980,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4071,Z902,Z902⟩,Z1563,(R u42 Z2334 42)⟩,⟨⟨(R u1 Z370 1),Z3603,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4157,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1743 u106 106),(R u57 Z2505 57)⟩,⟨⟨Z558,Z3926,Z558,Z558⟩,(R u57 Z1234 57),Z1886,Z2693⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R u57 (R u42 Z2067 42) 57),Z2832⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,(R Z4090 u32 32),Z935,Z935⟩,Z1586,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u42 Z431 42),Z3668,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u70 Z1089 70),Z1774,(R u122 Z2582 122)⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1312,(R u6 Z1925 6),Z2736⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3388,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u148 148),Z4110,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1640,Z2396⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,(R u7 Z1129 7),Z1806,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,Z1365,(R u7 Z1968 7),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z824 65),Z4034,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1507 u32 32),(R (R Z2220 u105 105) u123 123),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u122 Z3093 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,(R Z4040 u112 112),Z849,Z849⟩,Z1513,Z2259⟩,⟨⟨(R u7 Z292 7),Z3425,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z4125,Z984,Z984⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z495,Z3896,Z495,Z495⟩,(R u71 Z1144 71),(R (R Z1825 u44 44) u164 164),(R u56 Z2648 56)⟩,⟨⟨(R u6 Z644 6),Z3967,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1977 7),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3201 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z4058,Z882,Z882⟩,Z1547,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),(R Z4144 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u42 Z1704 42),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z526,(R Z3913 u32 32),Z526,Z526⟩,Z1200,Z1849,(R u56 Z2665 56)⟩,⟨⟨(R u7 Z688 7),Z3985,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1407,(R u56 Z2017 56),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,(R Z4077 u32 32),Z913,Z913⟩,Z1569,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4166,Z1057,Z1057⟩,Z1749,Z2547⟩,⟨⟨Z566,Z3933,Z566,Z566⟩,Z1274,(R Z1900 u69 69),Z2700⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,(R u57 Z2078 57),Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3357,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,(R Z4096 u32 32),Z947,Z947⟩,(R u128 Z1620 128),Z2384⟩,⟨⟨Z442,Z3696,Z442,Z442⟩,(R u70 Z1103 70),Z1783,Z2606⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1323,(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,Z1481,Z2188,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3097 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z4045,Z856,Z856⟩,Z1518,(R (R Z2275 u106 106) u112 112)⟩,⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z4130,Z990,Z990⟩,(R u1 Z1659 1),Z2424⟩,⟨⟨Z503,Z3901,Z503,Z503⟩,(R u71 Z1152 71),Z1831,(R u56 Z2652 56)⟩,⟨⟨(R u6 Z651 6),Z3973,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u71 Z1993 71),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4063,Z892,Z892⟩,Z1553,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4148,Z1035,Z1035⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3919,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1220 57),(R Z1874 u5 5),Z2676⟩,⟨⟨(R u7 Z697 7),(R Z3989 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,(R u56 Z2025 56),(R u56 Z2815 56)⟩⟩,⟨⟨⟨Z163,(R u128 (R (R Z3316 u112 112) u120 120) 128),Z163,Z163⟩,⟨Z924,(R Z4082 u112 112),Z924,Z924⟩,Z1573,Z2345⟩,⟨⟨(R u65 Z399 65),Z3642,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),Z1758,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,Z1283,(R u6 Z1912 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2122 42),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,(R Z4101 u32 32),Z952,Z952⟩,Z1627,Z2388⟩,⟨⟨(R Z469 u106 106),Z3757,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u7 Z1116 7),Z1794,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z618,(R Z3953 u32 32),Z618,Z618⟩,Z1334,(R u70 Z1950 70),(R u56 Z2755 56)⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4049,Z866,Z866⟩,Z1523,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4134,Z1000,Z1000⟩,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨Z510,Z3905,Z510,Z510⟩,Z1158,Z1837,Z2656⟩,⟨⟨(R u70 Z667 70),Z3977,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u71 Z2000 71),(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z88,(R u128 Z3246 128),Z88,Z88⟩,⟨Z897,Z4068,Z897,Z897⟩,(R Z1559 u32 32),Z2331⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3551,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4153,Z1043,Z1043⟩,Z1731,(R u57 Z2499 57)⟩,⟨⟨Z554,(R Z3923 u112 112),Z554,Z554⟩,(R u57 Z1229 57),Z1881,Z2683⟩,⟨⟨(R u7 Z704 7),Z3995,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,(R (R Z2061 u112 112) u120 120),Z2821⟩⟩,⟨⟨⟨Z189,Z3320,Z189,Z189⟩,⟨Z929,Z4087,Z929,Z929⟩,Z1579,Z2363⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,(R u6 Z1076 6),Z1769,(R u122 Z2578 122)⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1921 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z752,Z4013,Z752,Z752⟩,Z1457,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3384,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u148 148),Z4106,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u128 Z1632 128),Z2393⟩,⟨⟨Z477,Z3811,Z477,Z477⟩,(R u7 Z1124 7),Z1799,Z2630⟩,⟨⟨(R Z627 u69 69),Z3959,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2759⟩,⟨⟨(R u1 Z811 1),Z4031,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),Z2214,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u122 Z3196 122) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4054,Z875,Z875⟩,Z1533,Z2304⟩,⟨⟨(R u71 Z310 71),Z3489,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,Z1696,Z2437⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,(R Z1184 u32 32),Z1845,Z2661⟩,⟨⟨(R u70 Z677 70),Z3981,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,Z2005,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z4072,Z903,Z903⟩,Z1564,(R u42 Z2335 42)⟩,⟨⟨(R u1 Z373 1),Z3608,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1744 u106 106),(R u57 Z2506 57)⟩,⟨⟨Z560,Z3927,Z560,Z560⟩,(R u57 Z1235 57),Z1889,(R Z2694 u120 120)⟩,⟨⟨(R u71 Z720 71),(R Z3999 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,(R u57 (R u42 Z2070 42) 57),Z2843⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,(R Z4092 u32 32),Z937,Z937⟩,Z1614,(R (R Z2378 u106 106) u112 112)⟩,⟨⟨Z433,Z3670,Z433,Z433⟩,(R u70 Z1091 70),Z1775,Z2583⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,(R u122 Z1314 122),(R u70 Z1935 70),Z2742⟩,⟨⟨Z777,Z4017,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),Z2170,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3390,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4111,Z978,Z978⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,(R u7 Z1130 7),Z1812,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z635 6),(R Z3963 u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1971 7),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z830 65),(R Z4035 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R Z2221 u123 123),(R u128 (R u122 Z3089 122) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469825 ok2469825)
