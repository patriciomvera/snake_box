import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (lf 3288719403) (lf 113813212455107) (lf 1612349146315407398)) (node (node (lf 17044108140563) (lf 119856968712216) (lf 17044108140563) (lf 17044108140563)) (lf 846776247694688404) (lf 15101206735) (lf 8523735087)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 121510733373595) (lf 16980476092)) (node (lf 1026915284316102818) (lf 13624713411) (lf 1843297) (lf 3293473))) (node (node (node (lf 1679517) (lf 3539301) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 5436448837) (lf 61030076801099)) (node (node (lf 7969822190145161576596) (lf 136350717116456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 14698569875) (lf 15906513073)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 68725718605901) (lf 70927023841401)) (node (lf 10920724715757726105608) (lf 112713432342723) (lf 1013431976714764496) (lf 3178801))) (node (node (node (lf 5570256915) (lf 3391859) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 15906611405) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 125356808634426) (lf 102815008776339) (lf 102815008776339)) (lf 12416622745) (lf 121510330671253) (lf 1859763)) (node (lf 6644129827) (lf 17114325179) (lf 139103053766869) (lf 3547567)) (node (lf 10994736874783114616866) (lf 4899528771) (lf 15772459235) (lf 3440955))) (node (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 16040730831) (lf 139104127639725)) (node (node (lf 6241624093) (lf 125358553464916) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 1117015867454554312) (lf 136905708339384)) (node (lf 55528357437477) (lf 12819243169) (lf 69825498701855) (lf 3178773)) (node (lf 4094009387) (lf 128107132035269) (lf 128108474425541) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3342685) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 10671546515) (lf 136349643374616) (lf 10671546515) (lf 10671546515)) (lf 16577405079) (lf 15101206729) (lf 17114718415)) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 999920078253867210) (lf 2089087)) (node (lf 1368103) (lf 1613893) (lf 12987084341976450695200) (lf 3227941))) (node (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (lf 11879702701) (lf 7315497029) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 1405189058262794264) (lf 51132995624981) (lf 1071986469257216176)) (node (lf 10805829785) (lf 16980091053) (lf 53332555767837) (lf 3162371)) (node (lf 92919941079177) (lf 125907840311491) (lf 1013431976446263456) (lf 3375413))) (node (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 6376005711) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 139650460008506) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416524441) (lf 990909030104334484) (lf 2040055)) (node (lf 15235063971) (lf 17114325167) (lf 123709890928845) (lf 3195149)) (node (lf 129204227498147) (lf 13423403202) (lf 15772442787) (lf 3309887))) (node (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (lf 31339638464533) (lf 14966972615) (lf 16980484301)) (node (node (lf 14832345243) (lf 139652204838996) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 1117015867454455960) (lf 2072701)) (node (lf 10773348923201055662114) (lf 12416589985) (lf 123710025195727) (lf 3211543)) (node (lf 7315234853) (lf 8560226109437932765320) (lf 130307766132933) (lf 3359055)))) (node (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 129207314768067) (lf 15638012073)) (node (node (lf 10330428900450345598984) (lf 102265856147496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855785096216887446) (lf 5704933443) (lf 1144045712696787118)) (node (node (lf 10671579287) (lf 136354743648356) (lf 10671579287) (lf 10671579287)) (lf 11658900734477227884572) (lf 999919527894007962) (lf 1720445434923302974)) (node (lf 96218610196643) (lf 55531042021443) (lf 123710025212065) (lf 3424553))) (node (node (node (lf 1695919) (lf 3178861) (lf 1695919) (lf 1695919)) (lf 11879686313) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 1531270608053633044) (lf 811091)) (node (lf 15100813469) (lf 9298010295745849426076) (lf 68725718556701) (lf 3227907)) (node (lf 8560118009301034123428) (lf 125908377215173) (lf 7181475939) (lf 3506485))) (node (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (lf 1466515) (lf 7449731147) (lf 15906726117)) (node (node (lf 1946378261) (lf 125357748158536) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 123709622493337) (lf 206716776947768)) (node (lf 12013887651) (lf 17114325179) (lf 139103322218653) (lf 3326221)) (node (lf 129205167055019) (lf 1477224663142154308) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 1917034) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 51133398278171) (lf 68726792364093)) (node (lf 99517413499043) (lf 104466222547104) (lf 140202833862815) (lf 3490073)) (node (lf 12684992683) (lf 1663051) (lf 1044961022799544484) (lf 3342673)))) (node (node (node (node (lf 13423018121) (lf 3375461) (lf 13423018121) (lf 13423018121)) (lf 12819226795) (lf 5436448843) (lf 61030211084331)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974287171734) (lf 14698586323) (lf 16040927409)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 16980091067) (lf 53332555816989) (lf 140204243271870)) (node (lf 95668787273890) (lf 55531042086981) (lf 123709890961617) (lf 3195179))) (node (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 121510330785989) (lf 2023651)) (node (lf 2617548835) (lf 1432179320012783646) (lf 123709890977997) (lf 3416479)) (node (lf 8560118009301034107016) (lf 1026937276696404162) (lf 811075) (lf 3227961))) (node (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 33538930286643) (lf 100949364644900102929465414) (lf 139104127639781)) (node (node (lf 4093911069) (lf 139651399532616) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 136904298930377) (lf 136905775456473)) (node (lf 29139809902627) (lf 17114325151) (lf 9298167940976408625308) (lf 3260687)) (node (lf 1053944579064430763) (lf 1477224663142137864) (lf 1603340847750594596) (lf 3227975))) (node (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 1513262256791076940) (lf 7449960495)) (node (node (lf 2214846491) (lf 123159932829786) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 1711436585126035516)) (node (lf 125905692598437) (lf 5033730115) (lf 1008928926708908190) (lf 3277083)) (node (lf 12684992677) (lf 58829979607107) (lf 196819964149830) (lf 3473749))))) (node (node (node (node (node (lf 548883) (lf 3178845) (lf 548883) (lf 548883)) (lf 3288719399) (lf 120410416455883) (lf 16712016101)) (node (node (lf 152834129715218) (lf 123155503644696) (lf 152834129715218) (lf 152834129715218)) (lf 846777897163456660) (lf 123709085556937) (lf 17114718443)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 122610245066907) (lf 16980345020)) (node (lf 1026919682362613922) (lf 15235326147) (lf 53332690051105) (lf 3359011))) (node (node (node (lf 1679533) (lf 3359079) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 7969822186296669536392) (lf 138549740404776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 981901281160872082) (lf 15638077617)) (node (lf 1297054836638056472) (lf 12685058221) (lf 68725718605853) (lf 70927023841377)) (node (lf 10920724719606218145800) (lf 117111478853827) (lf 8302034753247350751392) (lf 3211569))) (node (node (node (lf 82814444134824463330082835) (lf 3424627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (lf 16711622837) (lf 990910679573217476) (lf 1728691)) (node (lf 87650737709102135901454371) (lf 1564847) (lf 121510733455517) (lf 3383707)) (node (lf 102816082665643) (lf 5302198343) (lf 15369789635) (lf 3522875))) (node (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 13893198023) (lf 16980484325)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 1008925627771322520) (lf 136905708208312)) (node (lf 55528894308389) (lf 12685090993) (lf 69825364451407) (lf 3195157)) (node (lf 7315234859) (lf 128107668906181) (lf 128108474425509) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 86871620378770) (lf 138548666662936) (lf 86871620378770) (lf 86871620378770)) (lf 12819161239) (lf 1008921229322191048) (lf 17114718383)) (node (node (lf 10805829783) (lf 138553498501216) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 999920078253867162) (lf 69826438225983)) (node (lf 2751782947) (lf 46734143692867) (lf 12987084341976450596896) (lf 3309861))) (node (node (node (lf 148439304618014) (lf 3391851) (lf 148439304618014) (lf 148439304618014)) (lf 11879702697) (lf 7315628109) (lf 130307900137643)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (lf 1515701) (lf 46734814781461) (lf 130857723101360)) (node (lf 15100813471) (lf 16980091037) (lf 68725987057741) (lf 3187075)) (node (lf 128105521160359) (lf 125908377182403) (lf 1013430876934635680) (lf 3391797))) (node (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 7449747535) (lf 13429788191944845590572)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 990910679573102740) (lf 2089207)) (node (lf 11476983971) (lf 17114325151) (lf 139103322218709) (lf 3244301)) (node (lf 129205167038635) (lf 13826064583) (lf 1053967672365564066) (lf 3350935))) (node (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608782372) (lf 16040714439) (lf 16980484269)) (node (node (lf 10805813397) (lf 1785946) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 1794139) (lf 70926889492573)) (node (lf 95119098552483) (lf 855787295642878112) (lf 140202833862875) (lf 3277079)) (node (lf 7315365933) (lf 8560262138234951729288) (lf 128108474179749) (lf 3457359)))) (node (node (node (node (lf 145138219417609) (lf 3440993) (lf 145138219417609) (lf 145138219417609)) (lf 12819243183) (lf 981897982156300482) (lf 1117020815994978472)) (node (node (lf 10330428900450345582600) (lf 109962437656616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1107989974287270054) (lf 5704933395) (lf 16040960233)) (node (node (lf 12819095707) (lf 138553766936676) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 1810525) (lf 1720444884026638398)) (node (lf 11342766243) (lf 46734412161093) (lf 123710025179345) (lf 3457321))) (node (node (node (lf 13825851550) (lf 3195245) (lf 13825851550) (lf 13825851550)) (lf 11879686313) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 128654940913716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515689) (lf 1531274456545656852) (lf 811059)) (node (lf 15100813465) (lf 1564735) (lf 105180088500219139439820828) (lf 3260675)) (node (lf 8560081976655523119240) (lf 125908377247941) (lf 6778806339) (lf 3522869))) (node (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 6375989319) (lf 16980484331)) (node (node (lf 4093878299) (lf 128656283091016) (lf 4093878299) (lf 4093878299)) (lf 34638710399027) (lf 136903762026697) (lf 206716776947768)) (node (lf 15235113123) (lf 140200551866543) (lf 139103053717709) (lf 3162383)) (node (lf 129205167022243) (lf 12101424440460528091144) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 53331750412361) (lf 1957999)) (node (node (lf 14832345237) (lf 2031736) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 52232909905947) (lf 1711438235534458972)) (node (lf 125905692565667) (lf 104465954111648) (lf 140202699612367) (lf 3162395)) (node (lf 15906218155) (lf 58829040083011) (lf 1062975421309026468) (lf 3375445)))) (node (node (node (node (lf 13423149193) (lf 3391845) (lf 13423149193) (lf 13423149193)) (lf 16040452267) (lf 5167996997) (lf 59930565173323)) (node (node (lf 119307817394325) (lf 123156577386536) (lf 119307817394325) (lf 119307817394325)) (lf 1107989973884518550) (lf 14295916739) (lf 16040730801)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 51133398294605) (lf 140204243140798)) (node (lf 1384489) (lf 11953868503918762827842) (lf 123709890961569) (lf 3244331))) (node (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 15906513101) (lf 1941613)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 121510330785941) (lf 2023635)) (node (lf 2885984291) (lf 1564859) (lf 139103322218715) (lf 3449251)) (node (lf 1400875) (lf 1026937276964839618) (lf 811043) (lf 3309881))) (node (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 31339638579237) (lf 14027448523) (lf 130307900350669)) (node (node (lf 6241394717) (lf 1736788) (lf 6241394717) (lf 6241394717)) (lf 34638576115755) (lf 123709622395033) (lf 136905775456441)) (node (lf 55528088969251) (lf 12819341489) (lf 1826911) (lf 3293455)) (node (lf 1053944579064422562) (lf 128106595147973) (lf 1603336999258325028) (lf 3375433))) (node (node (node (lf 810733705035423890) (lf 98966247473176) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571364) (lf 1513262256791076936) (lf 69826438324303)) (node (node (lf 4228128799) (lf 125358956118106) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 12765570287405265141786) (lf 14020102025498287898684)) (node (lf 125906229469349) (lf 5033746499) (lf 1144037465621479582) (lf 3178785)) (node (lf 15906218149) (lf 12175256455500821782594) (lf 196819964149798) (lf 3490133))))) (node (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (lf 3154468903) (lf 129206509478091) (lf 15638241481)) (node (node (lf 10268893331) (lf 125354526933016) (lf 10268893331) (lf 10268893331)) (lf 16577454265) (lf 14027432137) (lf 16040943823)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 122610245001371) (lf 139104060407996)) (node (lf 1026919682631049378) (lf 14161633475) (lf 53332555735073) (lf 3457315))) (node (node (node (lf 13691617436) (lf 3408231) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279021593) (lf 1744981) (lf 130857723298000)) (node (lf 1297089471455674396) (lf 12685058205) (lf 53332555767885) (lf 70927023808609)) (node (lf 10920724719606218129416) (lf 125907571876035) (lf 1013431976714764448) (lf 3244337))) (node (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (lf 1482931) (lf 1695823) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 990910679573217428) (lf 135255098540210)) (node (lf 11208532131) (lf 1564831) (lf 139103053766861) (lf 3178761)) (node (lf 129204361732267) (lf 1468216364308684866) (lf 15369789603) (lf 3277117))) (node (node (node (lf 10182836931263069331474) (lf 3473789) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 33538930286629) (lf 14966972619) (lf 15906676941)) (node (node (lf 10537361557) (lf 136353669906516) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 1117015867454554264) (lf 1121531562716496056)) (node (lf 55528894341157) (lf 12685090977) (lf 69825364451359) (lf 3227925)) (node (lf 7315267629) (lf 128107668971721) (lf 130307497681093) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 129206509461699) (lf 16712016073)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 16577454247) (lf 1728595) (lf 140203773485263)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 999920078253801626) (lf 1720445434923434078)) (node (lf 3154452519) (lf 55530236715075) (lf 12987084341976316379168) (lf 3227943))) (node (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (lf 11879702697) (lf 100344827939109294114947140) (lf 131407411765419)) (node (node (lf 50031738740763) (lf 1474612) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 1531274456545771588) (lf 130857454665904)) (node (lf 10805813401) (lf 139100905971885) (lf 68725987057693) (lf 3195139)) (node (lf 128105521160357) (lf 117111747322053) (lf 1859683) (lf 3424565))) (node (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (lf 1532083) (lf 5302214727) (lf 13429720636300764741676)) (node (node (lf 1286173) (lf 1638472) (lf 1286173) (lf 1286173)) (lf 16711622809) (lf 123709622493385) (lf 2039929)) (node (lf 12013854883) (lf 12819325103) (lf 123709890928797) (lf 3260685)) (node (lf 102816082649251) (lf 13826056386) (lf 1876069) (lf 3547567))) (node (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 16040845519) (lf 139104127590605)) (node (node (lf 12684894365) (lf 1835104) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 52233044189259) (lf 70926889492541)) (node (lf 99517145063587) (lf 104466222612656) (lf 123710025195679) (lf 3408153)) (node (lf 11879686315) (lf 8560262142083443769480) (lf 1062977070778040516) (lf 3178833)))) (node (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 88520954929301) (lf 116559507521576) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974287270038) (lf 6107586627) (lf 16040960209)) (node (node (lf 14966579355) (lf 139653278580836) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 53332555817045) (lf 140203773386943)) (node (lf 11745435815) (lf 55530505183301) (lf 123710025179297) (lf 3506473))) (node (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (lf 1450157) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 1515673) (lf 119311307530437) (lf 679987)) (node (lf 1008894837821505688) (lf 69823216705583) (lf 105181121531399715726983196) (lf 3293443)) (node (lf 8560118005452542083208) (lf 954875284611965122) (lf 6778806307) (lf 3178809))) (node (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 7449731143) (lf 15906726093)) (node (node (lf 6241361947) (lf 136352864600136) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 119311307448473) (lf 25233924152)) (node (lf 8338730055520019054755) (lf 140200551866527) (lf 139103053717661) (lf 3211535)) (node (lf 837765199746654370) (lf 1477220814650114056) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 117108525703317) (lf 3506559) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447589) (lf 53331750395977) (lf 8523735147)) (node (node (lf 14832607389) (lf 2064508) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 12765570287955625001034) (lf 1711438235534458940)) (node (lf 125906229436579) (lf 103366442483872) (lf 140202699612319) (lf 3195163)) (node (lf 12685025453) (lf 58829979623499) (lf 1062977070777794724) (lf 3391829)))) (node (node (node (node (lf 147339658756124) (lf 3424613) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 6241755211) (lf 59930565173291)) (node (node (lf 119309428007061) (lf 125355600674856) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 14295916691) (lf 15906709713)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 68725718605909) (lf 140203706269886)) (node (lf 22542605918217) (lf 11953940561512800755778) (lf 123709890896033) (lf 3260715))) (node (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 14832738501) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 1523770) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 121510599237829) (lf 2023603)) (node (lf 6644080675) (lf 12819325103) (lf 123709890977949) (lf 3482023)) (node (lf 58827831861283) (lf 1026937276964864197) (lf 7181459523) (lf 3359035))) (node (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 31339638579221) (lf 14027448519) (lf 130307900350637)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 136904298930329) (lf 136904835801273)) (node (lf 55528894275619) (lf 12819341473) (lf 69825498701915) (lf 3326223)) (node (lf 1417261) (lf 128107668906183) (lf 1603340847750348836) (lf 3457353))) (node (node (node (lf 954848893111279762) (lf 116558433779736) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571348) (lf 114912858317001) (lf 69826438324271)) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 122610379350219) (lf 139104127525053)) (node (lf 125906229502117) (lf 5570617411) (lf 1144037465621381278) (lf 3211553)) (node (lf 15906349229) (lf 12175328513094859710530) (lf 1612349146315407398) (lf 3359067))))) (node (node (node (node (node (lf 141841429446674) (lf 3277149) (lf 141841429446674) (lf 141841429446674)) (lf 4228243499) (lf 120410282221763) (lf 15638241449)) (node (node (lf 10671562903) (lf 128653061865496) (lf 10671562903) (lf 10671562903)) (lf 12416508055) (lf 15101206733) (lf 16040943791)) (node (node (lf 6375858207) (lf 128657893703776) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 120410684874907) (lf 139104060407996)) (node (lf 1026919682631073957) (lf 8338874188302428700867) (lf 12987084341976450695248) (lf 3178789))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 167129056133164) (lf 6241755205) (lf 13355929156955920744490)) (node (node (lf 7969822190145161560200) (lf 102266661453876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1405154423310975000) (lf 51132995625029) (lf 130857723297968)) (node (lf 123705863954589) (lf 16980091061) (lf 68725987057749) (lf 70926889590881)) (node (lf 97318121824421) (lf 117111747289283) (lf 1013431976714698912) (lf 3309873))) (node (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 5436465223) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 972894631594852500) (lf 17114800375)) (node (lf 11476967587) (lf 2089151) (lf 139103053766813) (lf 3178765)) (node (lf 102815948431523) (lf 113812943986883) (lf 15772442819) (lf 3277119))) (node (node (node (lf 10182981046451145187346) (lf 3506557) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 33538930286613) (lf 16040714443) (lf 15906676909)) (node (node (lf 12684861595) (lf 138552693194836) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 1117012018828214424) (lf 136904768684216)) (node (lf 10773132750418941878306) (lf 12685025441) (lf 12913153249393756454942) (lf 3277077)) (node (lf 4094009381) (lf 7969930299079227113608) (lf 125909316706469) (lf 3457357)))) (node (node (node (node (lf 13020446866) (lf 3375457) (lf 13020446866) (lf 13020446866)) (lf 11879702699) (lf 129207314800843) (lf 16712016041)) (node (node (lf 10330428900450345598996) (lf 98967321215016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16577257623) (lf 6107603027) (lf 140203773485231)) (node (node (lf 14966595743) (lf 128658162139236) (lf 14966595743) (lf 14966595743)) (lf 11658617006051033448476) (lf 990912328639266970) (lf 1720445434923434046)) (node (lf 1324083581899038754) (lf 46734412128323) (lf 123710025212113) (lf 3408169))) (node (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (lf 1450159) (lf 14027432139) (lf 129207851638955)) (node (node (lf 50031738707987) (lf 123157382692916) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 1531274456545771540) (lf 129757943038128)) (node (lf 123705863938201) (lf 139100905971869) (lf 68725718556749) (lf 3219847)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 827491) (lf 3473717))) (node (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (lf 1466531) (lf 6375989323) (lf 13429788191944845393964)) (node (node (lf 2214830107) (lf 123158724870216) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 136904298930389) (lf 25233981561)) (node (lf 15235080355) (lf 12819325087) (lf 139103322218701) (lf 3293453)) (node (lf 129204361715875) (lf 1646665) (lf 59930162520133) (lf 3195205))) (node (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 14832378013) (lf 1867876) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 52233044189211) (lf 70926889361469)) (node (lf 125905424130211) (lf 104466222612640) (lf 140202833862863) (lf 3424537)) (node (lf 11611234469) (lf 8560262142083443753096) (lf 1062977070778040484) (lf 3211601)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (lf 11745452199) (lf 1679437) (lf 61030211084387)) (node (node (lf 119307280507029) (lf 1376296) (lf 119307280507029) (lf 119307280507029)) (lf 1107986675349635222) (lf 6107586579) (lf 16040927441)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 68725987057755) (lf 140204243271902)) (node (lf 11745419427) (lf 55531042054213) (lf 123710025113761) (lf 3162411))) (node (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 1450153) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 2039993) (lf 119311307530389) (lf 203416228479026)) (node (lf 1335331) (lf 69823216705567) (lf 123709890978005) (lf 3350935)) (node (lf 8560118009301034123400) (lf 1026932878649893058) (lf 876643) (lf 3211577))) (node (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 7449862223) (lf 15906726061)) (node (node (lf 2214830101) (lf 138551887888456) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 136903762026649) (lf 206716776947768)) (node (lf 1351717) (lf 17114325167) (lf 8265136760400524181660) (lf 3244303)) (node (lf 1053937981860438178) (lf 1477224663142154248) (lf 1603340847750594628) (lf 3211591))) (node (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 1513254010252525640) (lf 7449960527)) (node (node (lf 1302559) (lf 2080894) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 1711438235534327868)) (node (lf 99517413531813) (lf 4765294659) (lf 1144037465621479630) (lf 3244315)) (node (lf 15906250925) (lf 58829979639883) (lf 7449894951) (lf 3424597)))) (node (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 7315497035) (lf 59930564976683)) (node (node (lf 6789122479188201341064) (lf 128654135607336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 14698569923) (lf 15906709681)) (node (node (lf 53328528793625) (lf 139654620758136) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 51133398294557) (lf 1148553160883421374)) (node (lf 10920724719606218145828) (lf 11953940565910847266882) (lf 123709622460577) (lf 3309867))) (node (node (node (lf 5570224147) (lf 3359091) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 15906480325) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 119311307415701) (lf 1859795)) (node (lf 2886000675) (lf 12819325087) (lf 121510733455565) (lf 3514795)) (node (lf 10994520702001000833058) (lf 1630279) (lf 7181459491) (lf 3391803))) (node (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834789) (lf 14966989007) (lf 139104127639757)) (node (node (lf 6241361941) (lf 123159530176596) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 136903761928345) (lf 136905708339416)) (node (lf 29140078370853) (lf 12819308721) (lf 69825498701903) (lf 3490067)) (node (lf 3020251173) (lf 119311039013061) (lf 130307766132963) (lf 3490121))) (node (node (node (lf 954862087519248530) (lf 1245208) (lf 954862087519248530) (lf 954862087519248530)) (lf 828761849185206420) (lf 14027448521) (lf 8523735119)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 122610379350171) (lf 16980476124)) (node (lf 810742502202319010) (lf 13356277955) (lf 1144036915530023070) (lf 3277089)) (node (lf 8707709976289488486564) (lf 12175328519692063694914) (lf 196819158614054) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bca56fc0d90b1118be31782fc95bb0acc1ba4adb84a2032256cc2450d892b5e339863295ab0b241b54ad3953a1c32568c33305252b3e3678a2d09592b363028a08959715743928ac98e861c32563c3890959128e004800d09452b1630286ae8eaf1d5c0154ac393aa1b3a560c673157f26743864829907a20a42fc4abd80561d6441d877f024528de3658a3695771b2c38d4815902e205237dc9d50df50bce361841112760bcc2884ab985fe1bda55bc3050ded2ad64eb86d29567091c17b4ab180ee029a557ca270ded2ab6513870c9557217c4084aa9849a0bd2427c84f0d892a9e0b18978954b19d43864aa38ce61c32550c63b0bad2a7e030826e953b21c4413c851104d2a6e0b1826b135e25ea54cc06114ae1b52427c0090016172a3fdc7fb109d2a5e0b18272952b058c4d04a93854a1b52548c6c913a12a3e33986a8903f0bfc135473d8e7a207c4bd4a8d8ce61aaa163c2c70dc12a2e2d88a8994661762543c9590bb12a1636586c4924f1adc49386d4950714ec3814a818b62176253fc5cb0d8929f633a85f894f71b24370492992522072536c2b114d929e633a85fa94ef0aac1ba4a75872a175a539c63d0df129c6122827e94df18f437a4a6d848a09ea535c5b10c7e0e642eb4a6985fe09ea396c85b0e5924fe49f802a94cf18a4312841f07f5299602e826c94c71b2c530c3470e311d1e3a3801c94bf156c2d34a5d85461b4a52dc3970bad296642686ce8e5726cc2eb47298e561ca252bc855136e12ba52ac8630e771cec42786d294a70d1c1b94a5180c209b23fcc3970bae1fe425643f987f20fd449b47e190b21f82527c38108620eea143c145050e09fa526c4990a15276e52589bf0cd2276a525c7030e0215545004a05890e28124dfc32b137d292621d84370bd92916159829293bf277c2a7866d0dfd277e4ef8a44948f04c42a885a4948b1bfc3808551137d19c622080250aa219c2521c43d076928fe21e83ba947728ec336866f147d290651d866b0cd228fe4a28025147b0cac3814a3b8dfe1c04194894494730a7c0088092928b151c4a24a37868e1c6a3d5c4db0b511e3e3c787aa926703bc2208932946b08dc1b64a3392b21b3a10ac6af042a1a92518c177046206e2517c9f10d9d1f7641e87dc8e731ce43d54a2d8fea2132515c1f9004928a63798a27935621724b1c68312c5274e4e9870c8f1f21843c74a25904620623e3c02b06721d6441d87c6944705ec30385ee865b19ac196870093ef17043624449889227da510c2bf138d270e15f89c2943f091c189827a93b30afc4ec475d901a1cde01587370eb9287618282de9437283438649938d92264a50cc6c10c65285e35a84b0942b0cec1b74a138cfe1c32508c6650049283e19387028f2321443c84a0d93562062505c9b312f528261d885ec940f19a43574a058cca1aba501c33b05ed2806334893293ff1b2c1a389ca93fb24a43d649eb8b5e17fa435c33b13d51d0e435874310961b3a3b6c9f50ed927ee10e80328ff71cec409473f8ff61bdc39f886693f31c942af858b13ef112c38649f590c21eaa40dc86110351dc640b877093e7183436f46018cea18024f8c73b109d1dce42c877293df1c4422b870e8eeb216c3ba49ed909a1b524f5c24d052927a61d9802493cf1b2412282b105291e4e39e879293cb1adc3d4886d107d278e18c824d05ed27861d384c293bf19bc01249dd85961b824edc5530dfd276611b836a93af1bdc4eac84d10bf218442f49d393561ea24e8c2b10dc5273e1a08930939b1c942ae871093970914155829493930d1c4e3c23706e526264c481a0938b05ec13d49c3846e0dd23d9c4990f651ce639c89c1909a1b4a3d9c5370a151d063a087b2937f0ca401249bd8c1e266a4ddc84d10c21eac13749b9896226de39f87fa936b176c4d9c4b10ff3207c41e87f893631fec40b87b08feb21843fa49af929a1eba4d6c84b135721b443549a99046212a4d3c5170ded269611b81b693470f0c2fc49a18b5e176a4cfc4810b4d266e364899a933b21ac3a1884b0da51e36424878c93370adc37049998c061b824cbc2dd0f7b1d0c3de49958cc61c024c9c2b70dc526264c48792932318141d883ee8fbf1cfc3ef498f8cb21c024c6c2c30dc11f6642487d8931716dc35b49898e7a214c36a498790961b524c2c6d512af255c3d54983848a1b24158829693030c9c380479d90761e724bfc23b060a09aa4bec7210da1208e436882292f70e5c2ed49798b5e17624bbc071098925d61d984bf12e70a044b8c32512df0c8c012495d886625724b6c5f10bde10fc333802492d7074c31c49698e421c3a4b3c5b10c7a188a4b2c2210065258e363871692c316c4314495f839a0bf24aec4350dfd256e344871692b3206c4abc8611099255641e8828925b24b4003495380aa12ba4a8c05504dd253e063850a929b1cf440f494b82c6226a4a4c3970959251e3298630926b001c0b28934928b151401249438c6618e40fe84350049250632f8700927f1d5449ec01d0e5f1cbc3a447298e52001a49dc5c7082218da49cc063126f001c49ac01d0e5221643a346618cc21d4a499c66b0049198642c87ec8cbf198432f80249263091c18982f6925f0e5c467492d80561cb442d875492571d5401549298e76218a493c83f10da212a492c383070218c2491c0e50049) (q (ReplayFast.packedGroup 6 0x212c42a87f50f9a26ac40a84af09ee1c4403080ad019d2e7607a855697370b343734b998c06266a5cbc2b70dcd2e562db86750fce21bc3864b9393b623d25c8c67511e12e3e3f38a588aab15544774b678b6e243a397c675121d15562bb82d116ce1cbc47a8b6511e623dc44b88ad05421e440b1823b109a212c40d89f51356155413587110e1a23c41818301066e0cd42d8867b0bb224ac31f893c971b0cdc19a893e8f230a84369472f96ca23dc47a8897115a15544788aa510e220743c887ad0b62058c36482b7170a1b8c43f84d3053e233400885d915d606840d2863f0c820c0c101872f044d2dde3648b7697171b245c24b89815e24da5c3c2b706dd2e1626b8b768cbf1d943a5455596fa15542a9865f16d326fc3804b6796ce0ccc1a38b6911792e0e11d87e696d3236c5b288ef11ee23ac4568711091e2da25bbc2cd0dc52da65bb886e96cf2da45b38b818d8e1c6a5b3c8bd16ce22b25bfc6410ff92d9e5b388da96fb1bfc381832b0cbd2d9e5b388ee819f0cd40674b6791d62d9c44b4b7b849e06625b3cb6516cd2de609187350efd2d9e0b1848f11ee23d4476851516ee20444378711066e0cd415b80cf053e2d9a5bbc23b16dd2dd628986fe96e714945b8c39909592dbe2d787e696d32aec47988bd11ee2d945b4829d056a1b4c426884b10aa26ac40a8711066e0cd4456823b112e27d446d8b6f00c209bc0b188ee96df220c067888096d32da44794b6d8ef6048a067c48f0a2a161c2c484490e9a1dfc09180cf01ae13dc25787f710012d9e3888b6d102620443d687cd16ce2baa5b6c711066a0cdc11d85870b12112408e892b06de1f8c17f89bf15d6105c3d487c30ebe13d42d985b107f92da645e8b6916d7225c15088ac96d322b444b88ef0da621344fa823b109626ac3888335066e215440a816304d60bfc181830106de047446d88ed0b1227e4292893e96cf0b5c27b4b6591ee23b42ae88ea96c7071431a4b619212145c47f494383a6250a5afc07916bb0c9413e4b5b822a032a5acc2a5002206925abc10f02692d564278025076617ca5a9c21b043e0552582c1d3167e18ca54ccb3f0c6129e601884650c7220140ea446988d20f324f1c5b714f12186430891b0c7a2452436c1150191218648d88591229216e2d7863d0bad21662d885d68af7172412486c48aef15ec017857690a3126c2e386c49093046404543e7875a0f9a423c27d050609240c048458a2e23b2421c4c701e6130a419c009049620ca41fc021019120f62f987ff828e1ffa41dc16312fd20ce038881784fe09f40fc81809017093c128800e900b18c40f986388fff07bc0bf47fd82c225e23e5c33b13c500763e5801c8057202c01540079016001a3f2c80b0fc91e0640587808e9b20ec3a6473590761cd2399c83b0e651cc642487308f7321243dc478990921e223b2c8490ec91fae42d88328fd3216c40247e390b61f8a3ccc85b0f311d8e42d87628f2f21643cb478390a21e0a3f3c86116091f3643087fe8f7f21843df475f90da1d7a3acc86d0eb11d4643687508f8721b43fe47858f9a1f0a021c8170085116641e8458885b20f42164143907a050a35bc8470d6d1e0e42186b68ebf20fc35b475b908a1ada22cc7eb08b11d663f48458885b1f9c21641438f0a050a3a8c7830285010e3af804280571d6c015474d8eb200aa00ec75100391d2e3a5801c8e6b1d3400e40078e6a001a399c733000d1cc6398800692d717244b54a258b5e28923eac04f0fa927761518a98850f093c14346018b6e1802304c60913b92c1e15a8b0695df10c45774b51802a02925a7c40f0a112d3620786369317169c2d0813309cd2106430884113152d2e3298700969311b422f86ac968f1a9c23086ae905f20f44174b45802a029a59bc7e107f51eb642887ac90572184415475581c60dba3a4cb3b0cf600ac3aa885b0e922cdc322864300392d0e08a82f69683015c04749338e0224cc3814b3f8caa195c01247538ea600aa59ec1f303ad2cee2968b39861a1bda59bc6f50de60c34185852b00392cd62b0871096670174186826c9663037c136474f803a202c3a74b2f8d62175a596c51711b92cae2cf86ae88771a9c21d86ac95e3183c5784b29821e0dca593c13106e12c962d788e08e5b1cb4003472f803a1cbc3d14a1994320bd23e8c8490fa12c8e17f82f48f9f216c3e74b2186321c0258fc015013d05360a6814b05e92c7628b86f2963707bc17a4b198ce61c7a330c4770cc200aa58bc1d305e92c562ad870c962704240718134962308dc30386a6961f122435649c58566093418989c494230ebc2f6494385fa0bd40738942909f199c50847d580a2213a14cc8590fa90a4614c86bd05212b7e43188130a5a2b7c37b4b0d8aaa154c0124b0b8a9e15440124b0984fe09ec078807c960f0d1404382948ff316bc3fc42c78c1e0b1a582c8410d6d2c0e0b785ee96031a2c57fc3530e312bf6116868b0d592bee34583570e312526247894895f3180c2fa4af78c1e277257ac4390d552bce18c8702935f058c4d78aa6870b142c286838508291d4e42c875295e31b1c4ee49af935e09aa577c381082928962fc8a250bad2bb60788a0095d708ec1354ae98d8e1b7a573c63d0de51fde42887f695cb0934362481d90a220723b7c8510edd20a6414887295c7180c3724ae194aa) (ReplayFast.packedGroup 6 0x20ec22c476d871e237447285170e93295455b4029805223da2fbc10117fd00a65f084eb019e00a444d88df0bee0a8414f89090bfb2e2c44145f791be17dc48486c9056e266c3718b8509a6220c467801101b6218c3d6883b0c06241206dc23b060a2adc37a842b0bfa197c06d80df16661db4049465f8a661cd440345fd82be2e7c0f2878f034917de52a830504762adc37a80ff01be1ce413640ff885614cc404801d173e00f63a0885712f900a65f080cf007a225c46d802905420a7c07cc7b111e500a6275823b060a03e4014886310ba1eb43de89ab15d62e7c13682df05ba1c3c3888159006e08242b080b30ef21e7433a81c0805303e411d8305156e1bd429585f701fe1c44438886f10ea1dbc3d687bf102a09b416f8037127a00a43a540ff8bfa03e611d83050cbd00a65ff87ef0eca00a407f80f900ce162c048801108ed197e59d886310ba1eb43de8bcc8c3f2cec4fe8b328bfb157c2b0823b060a2adc37a852b0bee24f43a7892b106e17f4387887110de1eb43df8bff05bd17f611d83050cfa082416e864d0f821eb441d45f78476265a23ac65f00cd00f601e889687e714ac23a403d97c2033c01e83f311b60a7c3d84585927a17dc4954459973223821f9c0cf17c22f6c01ecc0b09d600f45a0819d860a08ec3d6826d00ae2ccc5758159173e0cd419b819d10ca2174433882f0f7a26ac40a83f30e1a11645ff874705c21e5c608875288b31c3419a833704760c142958bb7125619d43ba43f3866a0cdc11d83050abe1c2c3ab892b0e6224f43ba83f30c8616f4311419d860a08ec3d6826d00ae2ccc41d8b9f15d60cd419b8ab70dea14ac5ff87470e9e300c3a988370abe0674170878510ee1c343a4864c833b1eb4599852b0e8e1d4c2af87970e6a1dac0ac88270ede160c0e087830e92187c1be870d010621cc22c8585012206742fe4b4191b61ec64c9877b89ae21fa2fbc55f176e11242958b790b15160e30e81c0807b13ac3e0886310e230343d787a90f621e4c3b8877b156e14ac18286f5167613ac01e870d09d6284c19a83370e9a24ac3bc85f6807b0cd419b823b0abe160c3a6892b0ef21dac49e81e305c202cc01e8b408ef713ac60687af0f261ea44318ab70a56144c18286f5167621c43e08335066e1dec6048bf90e1a17de55b852b060a1bd459d8337047624f40af81e303ca0b8405980410ebe17dc0cf4c09866a0cdc11d83050ab6157c4958c0911b530364318c0698173034605886298270ec42fa4c118cf60702606cc0d181727c46054c0f91ca12642624c0d89d6301c3a0885718171b4c4794c09927a078c17080a91499301e43887c1156e14ac59d8335066e08ec1828aeb173e2ffc0ac893d0e9e0b84495879f0abe07043a4870c980b0ec42614c0395d62e7c600c159126d2ffe11d8b9f04da1cd401b8bfd8ef202ca5fcc87110261df45fc892a97f71ce45da477b90e2204c3bc87730e9a1dec2af8bf98892048c2c54be191ee033c5f08bf911d92fde11d83050e9a1d4c3bc8bf7156e1bd429785310e8e265e5cf81e3132e1ea25fbc23b10c621743d687bd17ee0b7a5fcc527156e21744d587110abe1584387830504761ef416e820905be218c3d687f709d62fc43a6892b0ef202cc0318271095e04ec5f34bf784762f44136805b01652fc6249805b095d2f860678bf111da225c1c7829f0a4e2adc433881510ba26ac43187ad103a0cd419b823b060a2edc5f0892b173222140b1827100b62fb4255878297c3218c3fb881d17ea058c5f0899309be23325fac99b0c0623ba5f8cbf1113622842938ac3156d2fc619a833709d62fc448482a10da62fce150823b060a2134425885f13ea1efc55b86f5176a2bac5e8826d0856056402d84a90e8e1d2c398875f0ee61e5c2de80b303820b825f8c38f17b70a84479444b8b121c342c3811d08960dbc1b9875303ea1dec19880cd02450e3e2938ab710ce205442e89ab10c61eb43fb8335066e08ec1828aeb17a22e7c136815900b60e3c5dbc55f17b50e3e3a9838f125519be38187010cde251202cc75312562edc5f38bbf095a0e641c8874700b21cb21c7c747071e1cb25f7c7e312552fb62da85b30e592fae33a890697d3109c2584be78922124c396403d807a020a5f2c14b03a9279613785b113c92f8e134897a97c30e5c25686b112f52f7e249805b177d0e3e248838f09592f761c485f297b711242c34bd989be264a2eec3970bb92f5e0c489e297ab0cac5004bd38b9207243194bd184760c0c031826c979f043c1b84bcd84da034416f4bcb8c4a107c31447758eea1e640e082e1006e02ca5e4c01107b12f1e2d8863f0c492eae0b185af154e1a045d54bc582c61ce45754bc382c61772067c0cf148223d25e0c46515dd2efe52b86d2977b16fc396892b066a19f43874bbb8a362dc25dccb9912092ede294852512792ed61508b9f84762e7a5d9c26f09571ac425585da976312442498728975f149423a4bad892e1cc25d5c5db125610a449e4ba98c9e007441c4ba7846a1aaa0a1c6d3109a050c4294ba58b7a06f624a87e68287255411d85b70fce125c24a8ba30bf619e43ab8731037a05640a14ba3831a062c4964ba18cde1c0223ac4750b0d2e7e180815f04d515563f08746819f15545c988f717322d9446d88f3112e23ac45688ed091e145415086d3109a))) (q (ReplayFast.packedGroup 6 0xffe47a83330e060b5e2cd8371046a2c2a01fc333047600a401f82d7123a0ffc17f89bf0a9e121c33485a10b56156c1b381330d56222433989d314a10ffe601888900c20a7c520894111fe245c24789951222058c4f242d7866608ec16882a105ae0bfc60b83ff1116107609982b506e607d419880f501e216ac053848900350ffe11d82a105fe305c5e28be1110a0ca44df813316160fd624385aa873f04cc15a80a68607198c37f42d785420ccc11d82d7178a305c1ff89950603300c44242d785420cdc199823b0b020c0c180839f05ae244c1ff80610f22213442588550fea27d44d5877104de056420e851307e910760308bdf177e2f9c3b443f586660ffc030823b04de056404183f50e1a156c2d085a50912047451c88d687eb08ec33a867f12322e3422485c117ce2fa459640838106213a16bc39f05ad020e0988082873f0a8411d81630da2213440d89f504de12ac5b742d785ae0c04181839f0ab626546068a41148e280447d8707091e158c2898b8d07ea13e443b8800873f0a843c882d7066621343e687030a2614ec1eb88fb0cc60e7a1ebc48f09ed00fe01f891d13b62392050c04500f500fe01482a1007e156c5c988e7148e02845e289df11c1050e24385a08143239c150830306020b5405088e10da22134415870b1482250446e88e30ac62f1c5c640a185420cdc5f68a3b11c623742b18142807f0a841998029007e2f1405088e711c2198c5f0839f8e0e2c2c11a83710b3a2b0435540a1866600a4168839f13b60f5c4458133056a0dcc0fa83310a9a01d42d585a51506028424080870afd0f5e1508bc512260cd419b8581011a005c04788d700221b444268853109621544fa87dd13561dc43b6870d07ae1d343b5877f024a20221ffcc0311150e7e5fd88f4811f12244c8403f90ee00fa041c3710d4216aa01fc791007e21c4386880105ae0c0418182a1047621344fa80830cfe11245c68763083a125c24a80670ede1cb2041c8710e1a19d417f88fd11e900fe3c8887110020b5416b830106060cdc11d884b007e020c2248b8d083a1ac424b84950e5a05645d18750810721c4509403f8e1a0c0418182ff066a0cdc2c088db0cfe11245c687370e9a1f3c3f187e90fd61fc43b5877f0a6a04942a5870d06020a8419b823b0b0221344fa826f02c621543b888531472023c23d8083000600fc1cf87e707fe185c310842c87ff192c1ff842c8a9701542a547698ed21df40418125011d152e2a58a830e0624022a5c54b0a6e240260bc06114ba255c13641df8276077c0e0413d827a05a260ac65f0ac62e3230cc7c110e20b7430c870e81ff213442f8ab7060a1bd421589f505421dd419b8335171a158c5f980fe982314842918b8c936f26dc35b4a83893214dc262475d8eba159a47ec941150623f2606c941121d302e4d884b092832df42a889409813018451c4c0790fa300e09982b506dd25065be8941015f0ca45854043891e08ec02d80af00852fee2a5870297f306940d08203044d2fde00e87f097db263c5f0c32b13bd2f7609f81c097b714b45e8c3090ded1e3e127878e933b26744b441e5844e079418386f4979b191437a4bb98b76062c2fd4b7987022db621883b6965b09bc259815717b9160e3e8839a828305042c145f78e9e1e7c182823b0bed294614f8a508bef25fc2fb8b2c968312645b248298cfe0f0c4148a1296630ec42634aab956e2aac2c34b2d85c205640e04a958f86203a532c29f0eda2e7c49e4a5590da143a3f7c7ef0a11289e32885ec8e93149c3a449fd8be61ffc31b48078a32201a4cbc4c3180a0e2454a891090ef27c43c84873849e20be2e486c49013004451c809100ae020a403c0ab09ed107627b841d09f51fbe08a850e8f63162c21185888f3b00441eb478f832e0a4a3c2c0e5008e01ea3bac23b06062cc23b7c15904dd1db611d830314c91ce615086d312ae2f4230fc2a117f513be18386f503c60b72224c337066a24aa1ebc44908aa0f5a014c0291159112e3888335066e1bdc3798587176e0c1c212893e81f310bc24540d78c1a266a067c1610c9225e2014c8f7112e035c01480cf05420a7c07c844b11f224244418b8b16ca237c388851d09dd112e3b788ff08962d9420c876c89df289c55b40f981ae0a7c15080290476033c19b833501f223e4484888317162d9446f851d091e2adc431885d0f061f0c4d584f509ee1c3422880af12562fb45dc444b9716220207cc0d7053a0a8414f80cf005203e419a833706660b443748419156e217443389ab102a2d9422544198a4e2cb206bc89701ae23b21c7c84d10961efc4d582df09de1c42104c86313e225f206bc029019e035c3b788ea81af035c3a08869156e067628b88ea81af08241c78335066e08ec1828aeb173e09b40ac819d0a2e157455b885d10ce1f0c4d5881508322adc433881510ba26ac5db85890ea6035c5b6419d981a2e2c0ce8880871f0cd419b833304760c1437482d1071e145c55b886310ba219c3d689f10f8626ac40a8aeb173e09b40ac86d30e72106630f80570aba2edc2c3892b127a1cb420c849509e91ce62ae8889056a112a1c7c8ff14aa1ce439d8c06841308ec182838f0ede23742938ab710ba1ef44d582dd0e1e1c444f782090ac22fda3b7c5170aba1db655b8a270e210e3e3b6838f11ba145c55b88630f5a) (q (ReplayFast.packedGroup 6 0x309e155827c984b08dc3534b6d924a2db2515ca2b052d308e0e98636983709fc13d80f118353086123827b183f0c6c18e8024983b09242e2827f04f617bc2f880f1087e306e0fe802498331af417b82fd01ea07c40124c158b8a17ca5d6c44101ea009224ac4951759304607180ca87af1574367884d109621545658acf0f9a26ac40a8399072e0f5c3888bb70b0e040410686608aa32bcc2a88b0b1402303618f87009817123c4934a75891213342d044738c8e29d21f9c3f30b0e162423980d9127d301e11b86ae980712242d54c01803a20e4326461f8932187c526404d809a21225ffc5290b112cb636186bb16592fee078807a809309fc0248b0897e703d407482f897db10fc1db4be98862104a5efc0e701912f760f781d4978f03ac1b84bc581de04d25dec0e9019524ce499837488f70e641c8847a82b705840ad8936973f057411e826e945728ac14a4a2d945a12c232ec0610cb92e5626c897e8dcf183c3734b878222022a4d9c11101951a5634a85a68cbb0e5c4d9865c96df15943884a81868e1b2c540405d861a01741394b3584220dca596c293052e0d14045465d82c61974359897a958319d43874a87871a16cc2ed43cd88d60f32540c55b0e35291e2848a3988da18c207ec0fb01fa1c42515c21d033127a615a813306d5279611f87e693bf041c3e34447888e11e24e9c56f0e2d26c628e86f6932f123c28e84ae9323074417e498788a617e24c2c15f180125fe30686e68cf719ec3a9496f8c8e2f0c49ac4270de502c601b80b091fb126426447c58aba1c4427b833301520bda188c3110e6a1f1243bc37907f521a6117837083cb123c0f248578d761c5a187c7350f8a0c3a404c5750a1120062b8871a83cb01840f247e98e4e1b4a3dec31905e91ebe18982f48f5b0cdc59a47a9832a0d0c14847a183a218ca3c3c85f0f0e1bca3cec5b1124d1e463298b208f0f1fd43f385cf09591dfe23b81210b191dbe3af82a3130d1dae4c2826a8ed3058c54386d08ea3046c08a82f88e732ec43c381668e0716cc2da87288cbb058c1cb897b04de1ac4605464b87320e4449b46218ebe217230fc4650a1d185e0b28a808bef197432d80248b3701dc13e454f8e021bfc2f780f51455152e05f850e8a6b0bdc0f882fc840b081409f81be89e705ec2f744ab86a20bd224bc41b073511ee0ae893488d30c2c20ec6490de90f9e2da823d0fcd0c061588292841324f40d041e5860a147413689b1095d06961608a1e8343114c083892a811f015c11f826c8107131426380f513d100fe5af896e807b00fc014803d11e60cd419b879101060f9c43f84d111b5020e182823b0542160460b81a0807b00a4168803f0dd2020c19981e5007a1074444403d807e06941508029007e0824150803d156e0c1437a842b054216045cf877512fa212c4d5808e83cb00fc182823b053e079418088f2885b158c5094301805200fc2c081a0810700fc182823b0052020c1808333034a11ea1f3c84d10be2adc28e8bf286030a7c0f2cc1711e506961508305066a0cdc11d897d109a187c39c885f13ea1efc55b86f504da147429784a90fce2ffc2fb861d05c1020e01f802901060ccc0d28c0709a221fa0d2c58111e6068614f83050f22187c426884b10be27d44d58ab70dea1db4215808f971a30545094083805200fc18283330106023c180842d178a11ea047c029007e0c1419a808d053e005c234808f07ce0a7c182823b0f5e1ea43a087930f7a21a442b8ab70dea10ac4be88d5122200440b18a6f0c9206840d281e50f421e8c3cb893d01aa2f7417043e7853e20ec477408f811e0f9c2898863156d11a64728bc511c10f9e14f87ad13e220ec3698910811f122414f83050b4216ac2ad81310256023c3d787a90e8225344d5886910ae1c3437a86730c761aac11a897d004a265c1f3849b08d1023e2ad829f060a08ec41d826d00aa2a0c26286bf091a15fc236846515322e544874083805200fc199808f180e10b423d897d109a217c4fa8ab70a26020a23dcc03111110b614e82a106de04cc444408384760c14199808312fe09b40ab8055098a1afc2f7887f02660dc435185aa85af15342a48024811f023c3a088570f2223ca07fc12b01b708bc019408f8052023400b829f007e0c14199823b0b0225fc5cf826d02ae056402a8057011e036c16b829f01fe212c4be88f281ff0a7c11d89ab0ebe23cc4be85b901fe1cb450984488107213c2a6808281b70a7c47288cb00221b4c4268853109603fc42f87dd13561c3455b80db0f3a304216bc48d060a08ec54184c50a2615342a48ab7109e0094431885d046a27c43de89ab06e207fc2ce81bb0d560b84339897d0e1a13cc47f408f866e0ccc2448605011e0fb4216863b0ca2213c04182d70dea238c29e81310a26218c42e88dd0b521e0c3e189ab0ab616f427a870d08a22ef2216c6af0d4a17bc117846b0b821a4216bc3330c76194442780830dea238c29e813110ba23742d489ab092a156c396870d0cf6112201fc029007e0b5c47a432b899e264a16bc2d706560ca45858a010dfd0b5e4c98333085a0b5c383442d940204c45c343ff9326133c46d403f805200fc1ff88f505fe08ec216832b13b623944ef891102c629044a088ff122e123c2d8875f10321ea4528888909b625ec46a442d85fe0a845e28be111dd) (ReplayFast.packedGroup 6 0x38c17f849911d6217c24e849b001e1b0c35d835305fa276c0658b5b11ea044408486f70a26145c47684b5028a0a6a25ac84f0d7e17cc25a85a486a71afc3e240e391ee127424d800f09321b0c35f80e306a60bd43e2c147038e2d521a9c3330f8a0bec08980ca81c723dc24e849b001e1b0c00f835306661c442ad8b4105ae1f1417d811301c6267c422c33d00651f160e98627958223c21a9c49911d6127424d800f0d860bd417b81cd03a6051c07480b701c623c4019835311ea189c47687c5133d0d4e33183528f8b156c55246278d86123428b87c489db07844778cf3109a1f3424e849b001e126447586c30d7612344b584ed0c4e00941a082f505ee073405480e9016e2bcc01988f50d121c7c2ad856f108a13da276c34105fe0784477896b19e6214c4aa884d10be127424d800f093223ac36186bb0d7e13b419080f501ce03b447a82fd0dea1bdc0a3863b0a2e17cc2f788ed096a1c6434b85aa89db003c427802509da05cc0f888f102aa0bf40c48b5b0b6e2c642fd496b893a126c00784990d861aec35f802100462d540a2814706a20a6c4d982fc8c4f007c0e382f505f60d5406544ed83a618cc5f6868d082512e618b831500490d4e35f85f3076612e43828321063e00920f0c35311ee12644758cf719e6212c4d5885312aa2134415885f093a1b0c35f89db11ea318c17f8bbd05f60bd408983330196304438789ef0e22008406686730ab62d042b2896b11e216c431e8ae70cfa148427687530c4e07843a3496b893a126c007849912d6267c2094c6394de1bd437b88f10c76192432385230c661d1c339870f0e1a041c2b18c6286a70d4c4e9c8f515e6292c18f8b0c86a733dc679884d10be127424d800f09321b0c1a986890d16325401986f506aa2c8a1a9c8eb0d861aec35f835311e218cc32a896b0826119442b435394de18f417f8b1d05f60bd4476811306a6274c0194cf799e62134415885f093a126c007849911d61aec0dd81cd03a623c42d88cf711ee33e447a863d163a189447686730e321c5c1aa8cfb8ade00ca67cc49d0936003c0e38cfa99ef33cc42589ab109a20ac67c8cf699f72c345794cf9893a126c00781d3172133de384849d0936003c0e988f10b6206ec312870d0c7a2d042a888f499e71b4c14e849d0936003c36186bb19e622b41508897032633d2679c29d093a126c00786c30d7633cc67ac33b052533ce14e8145143d2e4e3908b9299e31a14677c687006533b667685c70b92003a676c6310c6e086c342803299d707ac1874bbd85f60bd40898bbc99d305944bc81eb04d5339e2d785d699cb194c31a4ce38a8614fc0124c378b6230da670c1f90309337e2e185c5001d306e2b98575006513ce0bd84f30be210fc60d4cdd80e60b044234cdb8a4e2b9a66cc72318b9335e0748ca69687046c5a14cd5898a132426683b684a3094400489830562011440b4cd38a7e143a668c6370c62086c0ea4ccf8c6218d42e4821903a91b9e16586e6881b003420681d6999b102c012853d0172142a665c00b01150f5e28a848f07ad329e0888ca6999314743794cc7817e0bea662c675116532663088c98998704cc2d440b189f213d408180b0998318443574cbf846a0dd265ec11700a503e622d80f89977165c0988cb9967e1aaa65bc195148928961cb8a24996b1f9c4378712955b2ab45734cb387e2259a658c2b7052532be40d87f50bae1bac2564cad88661052655c8c102c62242654c01f0ab1329e02580c88833106446f851d11f1329652785110a1203a421e8558994706541494ca18576327e17e814b033132761ab868f0e31326e00a81b8993300540db4c97843e00ca64ac63d0d0623c22c2c7230b0900f612b803c982f0a8c60b4c2384ae308a32dc5c70cb5185e3208616807b066c01e4c238e1200a232dc4010cb5079611d81e48ed30a843b447498e4e1d2253cc46d14f129f62db8a7c97db172461147a985661ea224bc379092d12ae12684aa8283078c0a04be5842e2f922f2c5e517d92f760a38bdc88bb0fac22e83ee970f012c5c34c9382fe17ca648c2ab068e0a4a647c2ff00aa09f2646c00902ea2c22645c2530d8932262ae85170b0d321e3ff82f4990b1b2c12683510525320e004807a990309145848c3f001228aa63fc603131931f639186f298f701dc63cc2c504fd31de18286f48dcb0afc13d42cf859e1b243724c758d8e2e12432c5af10c931ce0a3818098e301541414c6f83a618ca636cac30de92cbe3fa881b165d31ae0c9829298d31c9c3674c67868e2912632c3190e0d318e62f875298c3157c5094c5f8d0225a41058c5a883b0c1c20e4b2f965e12b262ec5270de5316e2d785fa98b309141804c578c7a16c453785d905fe055c13d4c55818e2932629c00901913146339833312d1313e29886f696f70a545bd8290989b0d1c38e4c4b8b5e296a3c3c7870739312624f86c4929f12844a74c4782ea0a02622c07d0501310e2088508935b26b43874c41872e30ea61fc27f008a2c2250bc2a3182e018450b4c3d823e16220d5c29b03560a5261dc6cf12b2176a61cc0c705f530de31e85d8986b26a43694c338d821ae4159829498630e0c1dd4c2f818e143a432c527072e175c4a688650de530b61c183b697db0e0c5f64c2b80ee131232dc65b075218c4235838698530cec61380e51261)))) (q (q (ReplayFast.packedGroup 6 0x34ee52780330ae634dc2844d1f8052347c4634cdb8ab615a46858d090e2221c443789f110be1b3c4728911122e247466d890897bf2f7c3824d39808e0a3269bc49f141b1284007486190c2248241fc3b9077a002c41f421d87c210dc1de41d9941a076410e8d29108934d60b881fe9a6718343558437076d28360ec821d1a5200cc50685eb13f600cc10c85c5049e055250ec6cf109a212c3df89ab0e22232450e88b69a53046c0898a4c941b28346944d3182620092697c4cf0af934a6016821d0932002469483e3098a0a3467b4d29805a08740068009076e00840648cf6941b1724695421d83b200345068d290b8a17ac10e8033018a046c2868aef0816345210ec253043a34b60e681549a5328340ec8a4f1a52046c4224d298a1a03144224a0d83b228343028d289a57088410c86329a53076450683e1149e3494693c0330427084c11086aa941b00341dc83b50b8a17ac0108431141a349608d81130a192836004803313f6032410c850f0d8605520ecc33b141a07641f1802f0932002430f828d0989343661188c71122230468688c29a1f093c68c807902e20092146c0e501910766017833b0062093c50684990012343c2e285eb051a1194236863103b10a3624c8b4f093200bc01885c5049e00240ecc61f0192007c0ec828c9a2f342448f8d171241343e017833b141a003400483b70042032430f494b8e46343c4a588ee9a4721846828723120934864578723116d347e01488a7119232ac6874d1d87c6131268dc23b1439341e2e2824f150928360068a0d1a0e100c68a4a2d945a1b3a2fdc5b70bf5341e50686031a0d0c8e19188e29a3325c4689c2ab04f5341e017833b0062344c1278a0d0bd6171400680090712181452083b50042008c064850d0a1e156c2b4846d091a33f468381d91a1205540c4832311e1345e393890c9a27283419d802f001a002468980c90042345630283b4941b00341dc860d1419340668088e0941b0cec0178009001a0eec01080c91419344e2b9850c941b0eec0118021149e0ccc1c483db0a1a143c2ad856908da1afc2468cfd148228346834d119a1628366848a0c9a1f343c5b3881d0bb623ba687c8710e221c4c3918bea9a0b2d9c2ed885b1166058c44f4a0d9a0a28321afc35f0d5534266878d091239343e39087251215166e160859a9a1b18f43b44a0d922e244448e8ac1141a216a685c91f1242243439386cf12b22182683c91f124223a448687271a0d0f6e2b9868907b534263918908851b1b14146815496cf16bc5b34d078a4e2b3a682c7430e21340e0c981549a03149c48243db8a1212641dd83b9086e0f6c2374cff8a6e29d267ec02508162a62663cc1f198d310e0108023066130d661a8c5a823f127c621410585461b52048c11f0b1204140484679831a19e42fd4cf986860dca67bc4990c3e2bbc2874cf3891e23aa42bc02512e2215a3d5c4890f553336121875e99871b0413f4b8982ee0a0a055c0ab17113256345871898c708ac0d74c11810e0a425f9c2130d552ef6236811b12c92e4e1a2834300652d6e3c4874a968310446684447864a04d21eac3d5088e0f6258ccb0900fa007c0c04ad382ea09fa522c3510e3d274e2b68ccc9367092c124800e933f11044cf837106da03bc166802503e60be417a8b130212095429d80ca933f11040fb802501d22fcc17b820f04a6194c0eb467d8c6a18c40a981d48cf719f433d496b8e4a308a190cb0106421c6242bc07304f913e628e84f88f8b1f142854801893229343e2c509017e15c6205802489772cb40c9800e896f134c3068ae8896b05bc2f843238cea2b4c4f142e782da09ea0a1c1750be5038e25a884b1356214c4aa884d10be0b9c47b8b9313b623d407188bd0d9a127424d800f093223ac36186bf0ae2052c0a281430326225c01e88ad055609ec5af82ff0646318c5aa88ee8287127424d800f093223ac07188bd13b623d417388f7172612d442589ab0ae2051436189cd0e221f14476855b115a0aac13d827f007e12dc25d81428ae312d442589ab05ce23dc5c989db11ea126447580e3117a1b3424e86c30d7615c41998343068a2734388803311da156c24087c5115a0aac59684d119851f16426885f060a08ec1c78ab68ae3213442f88f7052629141558897115a0c1411d8ab7007a0e3a25ac2e711ee2e4c36742e793b623d417384b510c627c4368849d0936003c36186bb053a0d1c51b8293052a1c640cb84ed82320c82173c72705ce23b225ac9db11ea126447580e3117a127424d800f0d761afc17388ed0a2e269c58e8ab705fe22b41a3863b0e361c64236868b192a00cc477810f02ea0dc434c85ee85cf1aec173868b0d1200cc1a9c34b10010c863448032839f073c01942e78d76215c38c811b0ade0d2401940e381c62e4c47b86bb13a62c0439388ed06821c6438d868903c315c401940e3893223ac35f8cf3109a212c42f87cd1356078447784ed11ee038c17f832106660b9c38789ef0e22276c339856511ea1bd437b863b0856148c31988f10c8a19f449f432199e621343e6884b1356078447784ed11ee038c17f885312aa217c24e849b001e1b0c35f8353019a0c8407388f505fa1bd437b81d3028e18ec21588f10bde1914303893d112e19d44f18a7d15821c340c681a086a733cc42687cd109626ac0f088ef09da) (q (ReplayFast.packedGroup 6 0x2134425881b13561c343978d451ab3216c4784d2599b635543088d251a4e355a692cd55194a0eb440583a712e20aac69284c104f9355e1f183e10b4135565bc83b7087a14226a7c163116934ae11786aa9a4f14dc51f4d258a1234fc0178aee99b7013c5dec6cb14c31c6c2ba857314c21a2c0194b6d893e0e0c57241d985de076254ec60d07790bbe12382ee8a77180c29d499d839618da2c7c6070c220eda027c33b009d0bbe129818285cb091c692428596c628fa0ecc2ef05ca07fa027c04f03b217842c78d2b133a180c142499d801a353c4ce428583b2013c142849916c50a160278bbd0a6e0d1c0ec85e10bd6013c5b184c10a820a143038d1716990a1656c828514e128ee29b8b62933b127c00584111539163e0ec860319b607645b6804f0bd610f451d811b0666181c53c899d0ad2163c6934d438a7a009266dcb6d0236350a5b6ccdb093e0e045b6804e9aa723d46a6c72111ed34a607980f5050134661568a7099b7336c0278bbd03b217ac3038603066614dc2a0899d087a00fa4cecd170052230c46388c51122232445386750542267266dc1d90bc22ef424c87158d961c525dec1d9009e2d8e3028a42969b00a445e4a79848a3462423c2af14e11c5640586c483b3013c0ec8bbd023613f45b187151aaa249238ac1d9009e2ef427e8b630236336c6718541098214dc21e8389076e0f8408d8b4d0c1a184438a857d108e29e440585ad0e8200a446088c5104230ea38ac715174d336e21e8a3f186200346a64bbd83b2013c17483e119b62ef25a6c1c9006617245a64cdb99c62e9c3438685068a00ca545c2450e810ba621e8a8b0779076602781d90a6e338c1748d29023615f422f8cda9a9725c413e4d299a9618346944d4b83b234a41d182e9009e150429b84c10c220e9c21e89711016309a694c04f087a0764545c49916f22db41db43a79a2e00a446188c1118e2314410863d15150ba602781d90a6e0e9c2b98d4105d114ee30683b6874f076424c804f074e002c1c08a9c874f076424c804f19c610f41db83e1074e14ec3448ba68a7700cc017811315de14421d3c3e1042507660278a4f043a28fc005849f03b20e9c28882e90236251429d803319b711b45d3453b823614ec018857c97e725344298d22874f013c21e83bd147e0874527833307120e9c5f9811b0686336c0194bf3809e2ef651f849f149e2db60058a9d83b214421d3c00b03b2127c28882e982361c542b98bf283b303a408980c8809f07640278b6d177a17842f58d2b153a0eac69482e9074e003a174c801149a072c17486331a231a640ff4a9d977a181454e811b16da013c5de85e11a56347c6ab4a9d96da013c5de8a9d1a21349660f8280977b34946948b6d1ab2356c1d3804f03b2352c5bc8bbd1aa5356e1a68b6c9ab32db402781d91aa3047c4a7800e9a4b2db402781d9149e34941af8d111aa2355e6a98d5588da00ca6a9c6310c6a1afc178850e9aa30884492800e9a23142428686bf05e218da5b6cb6d1a220eac0ec8d29009e17846958d4d1a562d3c0074d11809e2db42f08d2b03b234446a7c11b1a9b29e40194d11809e2db42f081d9023e18146174b4f89422d3c0194ccf8226003c250850a985f347c61783b496db0d0c0ec804f1a2234a424c8d3f199e002c019861f08da34e468e8b6c999f07640278d111a5212646678d4b8746003a667cb790a1e0324010801f185a33425b6cb6d199e0eda69fc4990a12142c5bc8d391a3934465278d2516c600cc69b850914f211b46188ccf8046333a617c02319a12d8e1108b63199d013e19d804e88b7253c4a58508874f00cc232835f894230ba027c6ff06be180c1a3835f0c0e013c1d983a70bd60ccc1a1845b0ab6211c01f8d110e2234f643889f11a471b3c4794d11919200cc2b48028807f0914155803f04f5116e0ec835f009e0ecc24c850919ee2bbc233845b129602f4655462791e61b3c42589ab0c4e23da50ec72111e9013e1a383a706be17ac1998343009e1aec36482851a2218144238d1f0a1e02a469c8a711439211e4238d16943b156c47986cf109a212c3df89ab0e2223244908d1b116d013e1af860306be17ac1a3804f03b2348c2f086050c0e34dc68f855b06860e9c19986c50472143c05480330ad2345c01488f3143a231a691c24517260aac13d846d08be0d6c355404f83b234dc1af85e103b2013a68fc43107020ed2688c509153b10c41c08d14907f2a7453e43a7805e2bbc692404f8d8a142c284804f12950d7e0ec883f093234a41af8cf7018e02fc4a58509067a0d04423857d001e11b422f83a719572e9c012494b8702003a1afc6ff06bd208665588a686bf0d7c41f8d2906862084423c5690065208641f835f093229d46a547418556205a1afcd3f107e34a419983891a7a156c6a684bf0afa11b422f835f1a22183c26b86ab046a0d6c4238d1f11ea348c69088210e82252c48a88c9111a229414f883a9a9b156c4c98d109a972de42844d4999ee34e454145938b261aaa6a3c04b0115351633a89189a7f20fc67b81131a7e350e2b987150ad635045f9cbf3006535061f08437091534fe41f8d3d99ee044c69c84990a1210c41c08d1d076d34ee0c181fe95cb1b24572483f867607641a186ff149e349419983891a7634f441f80331a6e142466dc60d19b534f65278d370a1d) (ReplayFast.packedGroup 6 0x31161d982e493b305441428499009e30ac262807900e234b46228d270862334c58983ad0c260c4c4ec4d27848e349a622c2470bc217ac1d98b55183e3112696c28502a2013c24c84c51a5a01c46158d6516f2184c00c8d550fde15a4007824702da00cc0e68191045a0bd413b81ae9acb1264262807100f2091c1d68d269a5b01c403c82470766349e60f8025188b0bd43eac1c7001d0a1614287d4947715a4530494b8a4e238a3eaca3b02a20ee402787d50c22252a5a9c85b125229ba4a5c35f0776008c0108c45129529860198a6116a608443554d0b91de2fcc2ed4c45848e06040a387ae927f317c49f4c2f818a15b42864a619a5a00ca51dc5eb02a2013c3ea835f0c0a0ed4010894b848e0c4c0d28c448fab091c2188a4f183e17ac17a8ab305ca031c49181c71295164e2c9808a82a330bc0a88a3b09320d94530860d0a762de40108023087a2a3436c85090a1e1fbc436857d00121f54018868503aa18d2546c499151a1312617c1511476133c54183651a4e12643068b7915192d8e5848a2a95b713744e84a61809e05443638a60948709141588a710d8a052440b4a3b82a20d9438ac60d07710d9630181508647355c47a4151864605441b2854116c50d960a8832306ca1c5451d8d168e2b0d940a8843d064617ac3028607148614dc617462791da1c9c47a436582a20c8c38a8b6282a3290456d83230c0e05442f583650766342c3138d539aa623ca313c8f309d623dc2c086cf10a6212c4aa89ab11e2189c6adc67514fa278c386820b08a6041c3ae4aef8ad216821b2cadb0646181457781511a3e0ed401083651a2e23dc691855b0a1a356c0644d239a46253642589ab17221c321b2c3230c0a0ed421b8d1f15b62bbc2f585e1009e0d9462188f71316156c2b4894d11ee23cc019822f0d560db4339829d157d356e250850899df21044f6436586ca34e42868569048a0aac019822f0d56325c5a98b0905210d96122884709ce0d92025c04b001d2bbe0a88adb0646013c0178aef0c0a181c67784990fdd33be0178aef076a10dc6ad85931ad2345c6774d5b8d761fba677c9cb16992a4e46388bf0a4e22ea2c9c119022214320a8c3230bc2054424c8a4707662b6c2f5804f1aca164c67786331a92356c2be8a4c8b2712645238cef0c6635246ad8a4d0b262e9c0f882350b2e0dc22c9c1d5152608bc2c984c49ab7356c5aa81c500653596191815107662b6c30385eb039e342e68b8c2f94f22d320e7c56d149a343408486970b4d054619186050bc2013c68f8c2f0c6218dc0a58685039e05443f786bb1a16359414d4d698ada143408485a6948f103c5234d67838a08a611481fe9acb04642864a39881e28e26b1c2450dc9358620785690a113576285850f0ae62bba56dc80915b5081e17082df040e070264ac8bd1aae2ada404c575005e013c38d86bb1012142c2188aef0d0634323aac0e70ea92b6e1918adb0e2b12642f0871495b7013c56d86bb1aba15cc64a80329abb1aec38d4bc781e22f1a6adc0bd001d355e476852711b534d61b6837105922c4a56dc3230bc2181468f83b50a1e008456d8a849a4b28b406f8ace961301140074a3f857e09fa39dc631043618da0aac16b02a91c7e38f873b0a1121860bb827a904309f40d682808e77119c577436584fe0a041b285aa86472904191804f07121cec35f86c30932128451f83bb0772293c01186110c6218dc66886830d321a140a381cf104215b46ab482190420aac1b9812916111cee02783890e76218421e8a3f19c6349c2c78235104225c4155836c90c31cec19183891a4a1fbc2058a4f16f2163c1f188610d3218b469a882119b6131269ac12b1805336e03c807112e2009469a800e90c30c8c69287ef16f20f8c205858f149e1cec1c48d0d149a13142b6882100f201c443048219042231668b80289043231446088911042231c45388c90542336a692c323009e34942c786110042008c2188d550a1e21b4025800918663342698c30505c134961918cf10646184c1f083e30e7634941d68d3f098a2a34207857d18062e9c6984d498b92073c3194d258776293c01186310c6a172469581d499b7336c4be4d0d8172030c430c8610049342e08880c30536052c0074cdb92b22682549c02500df01bc0074a8d8a12286c287486197a6003a39dc3230b471a0c5314323809e0e2466d873b091a1aec3618499094228fc1dd83b9043a293c1f18611148200842d18861064615b42b483a7001e00cc15a819701160a6a395c0db15190e9e149800f032e00ca191c55b16ce345c00783a71a1a0a541498189050e0c8c02a8d5d1222245c48e863d0e5521864308d0a8b4714340648ca70212168c4e583a68e77290439d4a1b822a34e239dccdb009e34946ad8d6107c60f843088d270712218439d894d943a23ca39dc3891a4e21842ad873b1222245c48e885b0cea286a39dcd270ada35241c48d270ada15a44308aef0776143c010855b194e00cc11786ab0ce6325c386829110e20a7439d4861923e2184452894d10a616ac0998a93111935866928d5b1a4e0edc010856915de15b4309850f194e357e3d480329ab7349466d8d5a9a1b345c68688c5055600a2686cb671a2e343414e86d1109626ac38682ab1989356e68b855b0712356c6854d5d8d9e213440d88ef1ab223d26adc8f30d9e))) (q (q (ReplayFast.packedGroup 6 0x8a40cc41c39482043c0e1804f1575070e0e183650702127c0878511001601ec07480c9021210f4012800d0bd6013c0ed892512761a640f8837083b7144407480c9021200b421e80250a26076c11a837303fe0a7447b88f30daa213442f88f50e422ae2142c59d06e1070e087804f0c062aec0a8810f00f610f43028d1f076a127c28880e9004a0c7c6a981510bc2181468f807b087a043c1da849f0a2203a4012899d018a013c275843d0ab216040128605076a0dfc68f82350972070c1b8836d0066167414e846f11ee19cc47986d710a6212c4aa89ab11e2356c3874151821e013c0a88b8102a2043c03d843d0c0614ec005860d185a2de429b8ce30a861264288828515ca0324017802d1a8219be3488ba6850b0544301860d16f21264087851100f610f4616853b19c6013c492893b0e761a1434c81f1006604241b841878d121c720a8c04f02a2043c55d415180f615040c385371a2e338c24c810f0a26013c0a8838107461444309828511ea23cc2b5c6cf109a217c281c3db0de50a1611a893b03e234d20a8c07b19c610f402781510972093417b82f5018e1f520c1c4b903961c7c0c18284830f01ec671843d009e17ac1d58151030e0a1611a8284830f0eac6718499087a071c0c38c1907e7031c007410f80f610f408783f309fb180c54e43f3821e01ec25e8992877312e417c4229842e08a2087ca41021d03ee07d83f2821f13f4087855b0772345c51f44fd821e15ac6a98502877315cc1dc8c1a870709142cd42eb93ae1b3a087c2eb0706003403d84fd087a249449d8a390e7619cc3828033021e19bc668801f03e21c042ac466f8aea156c0e589451a2e23dc69e870c821f0bac03d84fd07061cec51c80331276338c0f681f1021e013c1b842eb80f6013c1758150863f0c7c33742eb887a0bac68a83ba85d713fc67182eb0b2614d2175c253038e0bf20c3c24d030d01ee03d82eb0702127c2844859899e169236ccb670db120263648c588e0b15a42b680328dbb252c48346d9903a175c477458f8b1e2164459458f90b22f0c44f443185ea083c1b641c38bd60ea425c81c300490bae03d838108620bac24f800b009e163a2e5c029118d163e30686030b1e0ef40108a548b1f2a3436e850f0eaa21b2218c07b16da0bae03d8381093e142403d8381093e002c21882eb0a1e1fbc5ef45038b02156c27588f311ee1b3c429884b12aa26ac3888d5b11e112fe4558163112910c617583190e0a0bae03d8381093e1fbc1758d530ae615ac21842eb80f6127c1c082eb0ad61fbc2b9843180660ee66a0895e845308440ff4223832a088a0e1c1c304510bbe22f846d0d550bae03d8381070607345424285897207fa0e6c49f0fde291c39d803280f70734281843102a2140c1778bc10fde073403d857302a600ca0c3c5e10d89054e3638b0080f70bbc0278151050a140c0e68153097e2f0428782eb017e1fbc1af86030c1a183c29d83b9004610dc0c3807b08da34cc1b18ae50d72053c149407b94c21ae45c2807b1a5e13120a9c2ef039a140c0a8804f097e094c17a815315c912fe30185cb15c90bbe0e6850305de10c628484310a750bbe02781511012073430181510c1a2de436c41cd8b1e013c0a881cd05de202428184be90132fb428283e0897f12fc36c862f8d821414317458f839a0544027858f0e3f094c58b458f85de07342818151009e163c28282f70b270954007458f86be1fbc67644bf897e10c412684bf0a0a0bf40e58317004912fe28782ed0c6d0f8612984be85df140c28484310b1e0f840e681510a061f140e5804f062a0bd450c82ef1a210f860a881cd0a061f140e585e10c6617ac68881cd02a2140c18a87c4839b1bfc1f081cd1aa50f862c983e08db719d444f43e190120e2447a88f30d9e213440d8d5911dd0f6e477863d11e1073636d88090a0605440278d5d018a0f843088b7907b600cc34581cd032208b411143e18db6202430983e10e3e306c4afc68b1a551c7e281804f0e3e1ae44af48098dfe17842f586db12be05442818253009e20245e0850f0fde276405f8253004a10dc5428a3b1a2d2a162ad8a3f9a4623da404c253101227660e3831505e9257e0a8850304a62a12404c5090a1610c438ac0bf00491b6e281815108b62f0436cc35f001d140e24c85030e2a180c281c15118ca126436c8a4f09420544696804f02a21b6428184990776008c14283b90c22061c1f18a4f043a12341c48a0d0db6345c40446db985e1b6a404cb6711de342c4048d0510321d7c47888ad04be2d4a404cd4f11451b6e36186bf15de2982281c4a10d861aec38d800f0a06257c60d46d98bd6128430286d9001e054424c8d1f185e0ed421b86c30d7e28ec4c546d98942003c24c8593091a0e2436c8d1711e6236c1918ace8db3126430283b5086e17ac36186bb0d7e054402788090e3615cc530459398ca0542260c1c7004912fe0e982fc850b05440278247050a12fc21e84c119c6307c58d82e4897f0a1424c8151048e276436d859307c612fc36e86d9076e09fc36280230292183c0c0459393b2054414284990db630ac02784c50c1a2de4038859313cd1b6e12385e10bd60ecc36286db184127660a8828513b20f8c25f8d2716f20d7c51f4d65848e0c4c2cd4a3f848e184c51f816d001d28fe51f86129a5b2fb40074d278bd6) (ReplayFast.packedGroup 6 0x102c29c844286ef217c40d8647126a339a0cfc8f5033e212c4d584eb0b0208944f783cf115a0da62d7884d103621dc067885312aa217c0b189d90bb624f43a3874b07221f5c2ff8bb113ca1cc2112c5af109626ac429895518be1c2c08389ad0bf1067e42589ab10a6255462f884d10361e4c4fa885f091216bc2ad83cf115612fc1508769107625bc2ed863b11760ddc33986ab174e089418f8173033e1f144a7813306d2062459649d9861a313a4ebc7d90bfd26b6229875c8b17007449e87f1125611dc07e858a83e3126426681f0929b0e24550804e929707bc639415199b2149c56f844b02a10b6e16d88f080b3158402c45ff800a062c1e285fe90ef0e6432385d68aab113c43b42db821e184c33a87cf05b6252c564444d8e1a21bc415885f10e220745568c3710b629bc4b3842703ce0384226855510ed252e52088a310da1b3a492c37d0d8609d2436c84d10a6212c40d885f12aa26ac61b885b15ce29bc53e8c5f1582079c21380e104110b6e16d867515910b6e52c8b67079e1b3c429884b12aa26ac4f182db14f90df640d885f18ad0b6e5608675020e114c415818d00561d5c3e487d906720dec16d87e686f7114c1be83c485b7090c16d8ba306f625823e7c10f11dd1eae09987aa87370814314437792fa212c4d5885312aa2afc2fc896903420ddc3e7839a90d300743e9483d8cfe2eaa3ffc163186d09d6415885f15ce09d44b3476b97260a5239bc6751185043e520810e8c5701c447e45e9810a003a169c2450be609fc35c85c30b8a2d8a144c84d10be27c41828c770c761cda087c10f0bd20b4c2e08651051218ac4908607123e19442f488a5116e2324182823b0b8217cc15081570ed518ae2f9817d02ea33442058411004a003c25087fe851317a431582d30ca217042f9810f05112036007806d04f90a260be8175048a17043288cd108160094208800f017a01b4250805315b20a246a547ff80da02f41228ad900a60a245ae4385893201e41c247d5817a142a315c62b11e51cde3e0887105ba1c3c0dd8ad68c57043c16986510c0e17a450e88bd112e1b3c2e0862b0e6d1e86182823b05b91cde4d6803d11591c5615082a510f518ae339883d0c650b4e6a988f711ea043c16988f28acf0c1c18482d517962e32169c6cf0c0e225c45e884b1356214c4aa884d11e2217c27586750b6e29f456086790e1a114c16986f70dea10ac32283370e6e2e34406852d0acd0b4e22985b70cea20ac16982d5108218a45e5837d07f61f8c22445e98bd2013a1afc2fb0c560d7c28786c3093e0bec0e9800e8e0b1f1428686c30c560bea0f9c31503e60bd2087c10f0cca213c36bc0bf0cdf12e429dc24d140514166718a4c89fb235c4658527119d0f962b9895a821f290408743e384aa30e21daca290e1d0e1667184c884eb144c1f88508818f031c4a7853505ee1444671831f01ea10cc2ac4173863e169c1f285a4821f05cc08785c106ca181c02783b5048e17cc0ba8199070a046c08c8b4304ea0a421ddc2c110ad0ed62e08365045220f431b85050066046c12682fc82e7043c2e083650452181c027803302e6091c2f9817d02ea0ed20b9c5c104520d9401985f3018a1ffc49d817302fe0d3c1f0417383f205cc2c982fa876b34dc06289f70f8a1444205834f18310e162e08365045200ca1bfc3330ce626b21b2c6870f410c7e29c8d428453103c3428630821f043c47b40fb8a26338c37b858903ba03ea0edc33d10d1043e08788f3143a156c0ed41f18a6e130a0edc94d0d9d070e1858bcc82a333ac37b410f91ee070c08784990c0a013c0ed815103e2087626184c900ee13a20f8cce302fa337c2f941db91e6345c47a849903e214241f888f10d9e213441585b70cea188c32281da83e31b3c426885f0a26338c37981dd11e2076e367884b1356214c4aa884d10be19d453e89e31582190c476870d041622b459d820882a3091c24c8009018e253c03881510a7e05f417241c78a6a338a0e1c10f0932013c29b87b3129e142426184c909a21e1466f85f302fa05d44918407001d043e3028607021e070c189824706760aac614893105ea287c13e836f018e05f40ba807d012a075c10b8290838723dc68b88f311e21b3c42589ab10a6255442687f50cea29f44f188ed0e1a114c191889711b62334456856117e20f045d14187804632a20a8c5110866307c55982fb0432075a087c6050c0e013c0c3898b090e12040878385017e0544012410f89721aec08787150a15061e29c853d004a181c02784b9021e054619d823509720dc412689e9025614d417a8d47038e07bc0ed829a821f1ae435e85f3067605f4643407b893e00cc0628510809f043c0278abb02a2070c527807b087a0eec24f810f030e1444005854704520324016802f128a087449d81f10e01087610e866e845301ec0c38c0d1289061e0a8807b087a13f40a881c300f610f41dd849f00160ef41f1821d149e043c65285110a7a0c7c027807b087a05440e183bb093e043c1148a4f0a2203140c380330d161c72114c07b087a05440e183bb093e043c652853d149e144400583bd07c60874114831f819204242d4422980f610f40a881c31862293c1dd849f021e329429e8025133a0ef402783890c2212e411a836d0556354c47a8bf31a0a23ba0e1c1c300f610f40a884fc83b7)) (q (ReplayFast.packedGroup 6 0xca315c55b06ca18ac2ac840b17da18dc35f86d787e61442315c0bf01ea093417d43658b8e1044114836500f517fe1238cc7004916360c38233023e072c011858c86ff013c25f855b007e17fc18f8025023e253c3e280bf0d7e1b3c00781d307c20dfc31945ff897e072c119893b0b1917e62e4816b04a6340a2c6c4b90b19172e009842507b116360ff83e302d6003a25fc487097d0c6e18d8233039605dc0ff435f848e307c1af43398b92094c4a142db84aa031a0f8c199052100fe01f88f283b30d3c42241838c8e21dc4948c5c80b3338c400403f8f9e01644ed810f0c260b6c02c803f0cae1a7459f8ce30306043c30981d9005218ec2d781f1114e1da444841f1817e0c5c29d41d999c612641c280791a39060e26685ab01d62a0a01fc10f0c260b6c02c833903b2013c0f8803f1146226c0c180291122067e25c833b08ed060e1e78c69109a214c425885513e22b7c1bb89551356205462f8a130b1607741c28024807f043c30982db00b20ce40ec804f03e200fc367802906720f3c426884b13ea26ac38687110ce60ccc0c1819f143e172a0cfc3390972161438f86c104aa18c4208800e830722bc45f8163054212e42c281830472254447e403f879e1b3c4b88615109a214c4258855103625544d5881513d2284c38883330efe163448588c708920914155803f0fd60dbc5af8157023a00944bc87b1033d163642589ab0e22284c426881b06ee033c2c6884d1036033c1bb884b1356284c42a881513e22b7c2c5458d86661dfc45f8b8d019a0aac01f8025106607bc0b885fe83e3013c08781f10c250766087861305b601640ec83398caa102c24283ad0a7e110a0ecc2db00b2156c0ec865719c614144918a330b5e253447e41d9912e1d0c367804f0b5e043c30982db00b2156c67f84eb109a214c40d885f12aa27a40ec858d0e1617e447a80cf06ee114c083802b0f920ce4330875c8b1b213440d885f0e1e163401485cb114e22fc0678b3b0ac220f22c6c70f0ce6214c4aa89e9109a215440a855b051a144c67181dd11ea27bc42f83cf06ee1bdc476856112561d4c2c6893c83b312e40ec86730e1e0ccc23bc24d0b09076625c855b0dae060c400823503962f4c69d41838972338c23b8183046a0762146ca4d023e18ac47e8d0d05191f5e60f82470666161236bc55b183e091c23b8c550fae200223bcce3039611dc31a40599482016223bc50105f50da62c4858701fa1d4c3f68477073210942eb4059821e23bc44b86d700b2043c30983cf06d2239c46f86cf143f2134429884b10aa27c440d837712aa26ac40a8adf019e27a4509858a8e83284c5c687108cc32f6c5c643698d9e0da415282a1053a1b5c2d78059021e0b6c309884d109621544f8881b10be26ac40a894d0e1a1c4433983330cc2008401184170caa102c2428cfd08861ae436085c90b8e144c0c08741116a222c007808513951d060a886f714d222ba330c059021e1b5c16d861311ea212c4d58a13079e287a1b4c6d70b5e016408782db0c260f3c3688abf109a212c42a86730cfe1a0440d89ab102a25343a08a290042008c20b86550816121467e84430d82144c27f8369121616242c380fd0cc10da642589ab0e220ccc426881b10aa205442f89f1019e0da437b815105fe0bdc51dc8bf14730c245c64a29879e28a23a0c10f0c260f3c02c86d70da2212c4d58711066616bc426881b129a2afc33982db1472008401184170caa102c2428cfd08861afc36085c90b8e144c28881811476003c06380470e82172a51dc6d11096213455f867f1356215440a885f13e20da437b815105fe22bc0078281808e0a0251cc10f0c260f3c02c86d70da22afc33f82db145323d450fc84b13561c44199884d1036215440a885f13e20ddc067836902a222bc3bf89d7917e26b65c689358a622f4236bc059021e0b6c309848902e61b5c14e89350ada15a43a184890e1a1c443398333140604c406d8372926b12240b986cf109626ac4d6870c8daf0b6c0878613091205cc02c83cf0da22134425881b135624d42b68569157e284c38889d70ce6239c1bb80cf140603345c686d71175280e59f8caa93af1b4442589ab157e284c3888673066600cc1178cbb06e223d41b48971115924d608782db0c2612240b98059135a2afa3bfcc1f048e161617b82f5017e24d202cca4100b1067e0ee864e82e7195402784be80b31f3c08782db0c260f3c02c8895114605cc44d855f0ac21b3c293884d10a6212c42a885f06ee25544d5881519b2317c324892b0ea6161449e87ed0efd05ce36784890b0216bc2ad84eb109a212c40d89ab129a12fc0b98673044a25a202cc6cf033e1f3c087861300b20a9446d88f510a625544f4884d1036033c426837710aa205442589ab10be0f3c47685858abe158429387530b0a1bdc2c6c7ed01b211dc2c6405991ea213440d80cf06ee214c4aa89e910aa205442f83cf00b2237c2af856112561d4c49e87ed0a5a11dc37b80d90b190166426881b019e0f3c476885312aa27a42d7884d0fea157c2b0805913ae1d5a0cfc6cf021e184c24487cf0b5e156c16d884d103625340cf84bf12e205cc34c86850d0e00cc0958a7693d306343408c5a93cb10ac2eb49ad8ce605ce24481730cae2e9a0b9c025026205ca49ac1cb00491f5e0e58bd30bff24ec00744bf8caa) (ReplayFast.packedGroup 6 0x16bc42688531096215440d8955135620544a68c5f14261c44199877f097e034e27e8369119d032662d820b0e1d02f605e88f28187195c18d40bd821e00fc308819b09d602f45b380c30e5e2344064890e818702f40878b67007e18440cd84eb0186246446b8d4501931b3c4268853109620ac4aa89ab13c629f4560820b08a606841e081070eae1f8c3c68a67027e063a061c0c3017a1b3c42688f10932156c33a8274818702f40878b67007e184427580c30e5e2344487891311c21b3c42688531096217c41589551356278c53e8ac10416114c1e0810703421d743cc87e30a4e336437b86450c86159c1fd839a818f28cc1f140c3817a043c5b3803f0c221b3c42688531096031c40d89551356246446b88e707c6278c53e8ac118820e5c53586410185031e43688f08187082c09c820903422f9c69240bd8ab600fc308810f017a18ec34e8657167e031c069891311c2030c3678905109a217c66c40c7817a195459f86570d3a18ec063855b021e00fc308819b0192034e24c8ce30a0a14240728b7911f90326066855b077a030c367884d1036217c06483e30de631dc54940c98d9e213440d884b1356214c4aa885f01a605ac37a86f3060e13f40648c4b11bd03262af85610a5624fa061c31f025d02f63e780c3009e031c30a855b007e18440cd80c9017a235c47388c70b5e3104367884d1096206c1f181e901a6095c11d815d0b961d7c5d8842b1062193a069c8e711ae16bc62086cf109a206c1f181e910a625543df87f5072e231c30a84eb023e242c2af856101a62dcc6928ba881a71ad42498739027204ec62d870b0d020b8c16e874d01a62ff208fc8e711ae16bc62081e90c2a13ac2c084bf08ae009421580cd1751032624c8ce30a0a1424205892311f902f636780c70186073c2ad803f0c22066c42688531096217c4aa89ab023e049c0aa8513152602f442589ab10a62554426885f001e172406480f7026e157c5ed85270a5622ac62f875302cf11a43a34137909a13ac09b823b044a0a220aac6f70de607ac0e24127839e013c2ad84bf063e00940aa855b001e032409380b90b4a142c35d86c3160e139a08fc0c3018e156c01f811f030e059c05ec4a10a16142405e857082cf184412b816b109a073c0cd81370abe1584191884d10be066c30881cf04ae04dc5ed86f70de607ac32381c88193172411480c9006504de40d88cf11be003c2d78377072e04dc52d897b0c92059c39c878b035b34943a7416b909a217c45c88bb117e2a4c432816b0ded061e01f80c70186213442f81cf0ab6144c0c386f704960bfc146840b004a03cc0d68d28851b092c2508511008e20820d6c1ad04f908ce0ab8c70839f00342e38b40830f031c426885f0a261bdc01f861104ae030c08f86f302d60c2432381eb030e157c2b081c9909626ac4298955127d061e46788df001e0e5c3a3813717622b3a0b5c647109a1fd445c88bb072e12cc06e8cea823f013c2ad84bf063e009408f815589421f5208fc55b063e047c02784bf004a184400781550d2e04be2d085a7025e139a0aac5c9045209240b686111a92049c2d284e700e631e2064c6871a91030e06386150ab6043c01f81dd0186244c46080c9120a1b3c426885f17b6061c4588ab718ee14ac60040c99182077430a815511c21b3c426885f019222c455b8c7713b214bc60040c982aa08cc011850712e216744e140c391ea156c06380c3009e00fc0e48a4d039e032402388fc8193293408f8233003e013c064800f022604240b5837305922fec47e41cf8932142408f823300460a343168cdb11f90726087855b018e030c0aa81dd007e144c0c386cf109a214c425885f12aa26ac0e2c6f70de6191c0e4855f0ac20714184893e839322fc55b88ae838b0dfc453418782ee008c4b88d6282ab126401185370f66047c0e78d3919a9030e063855b038a00fc0c3811f003e055400784a10a16329c06187a9169d05562e481c9101605520ffcbb1106107160e280c7007e007c2ad81ff0942142c6b08ca70186357a0ffc55b023e003c2e48bd304521a5c34387050b4d05ae0b581c903fd141e0bb8233003e008c15f89710a0e17e46b38283169e01f20e2c1dd0c2a00fc308819b0a2607142e58ac30dad172e46b88e7116a16bc1cb8c410d9e2b3c0ae884d10a6124c248873117621fd459787dd106a1d14259864f00c2172a382c12b00651b5e119859d0466144c37b82ff15b91676095859d0c5733c435545f98592163609983748503171c2088804838b00fc0bb8233004625c414081ff0b8e0714114858c88af235c47388c70b5e0e5c62086cf159e213442986b50f7e255439c81390276316c38584570d020b8c081875c850305dc11980230ab625c40ff81c9038a003c25082810a22103c2c6c0330a0f04ac4e1428184960a02063c55b021e00fc30880c70c76195c59f8059017e1b3c426881b10be141c1f189128a0f18ec37986f50a260bfc38243e391ae312c473436588162fb2063c03f018e156c02c81cb0bf20d920aac19302a90d962ad805903960d94007831507c50dfe59d893e818f00fc2ad837f0d9e163442589ab06ca031c3e288f50a0e074c50645078d861afc31986370ce6141c4b4833305f9031e2ad83650c56074c0e88a0d018e156420586d6818f03cc05f8511081e003c12a80c7197a))))) (q (q (q (ReplayFast.packedGroup 6 0x5140074229860200fc08189630c1e22f4014803f02060b0c30786030c1a1b244c9824505d2138c35f84a1093e2c1c1e48385081e1a14114869d08dd0e161228b93074d0ba6161857b048a290c3628a2b0b8e2c22081c8f5146e23dc478803f0c06183c51b810311de22f417483018e4623b2174c02905861b2433a8245124a209443789e315820624199830084a3236c46688ef072e23dc478863d0db2218c1918c7d11d9040e51b803f0c061834081810911ee233447a88f111b623bc22b863d072e216c36c8819105a208c4b389e307e21b2415b818905220a4c361844c8213126429b87b3099e216408484c482272b6c6404103946e00fc30685810c1e180c275833302262e4c017844508ee1b2433988f7117a225c46688f511e2236c477863d072e216c36c88190f8221c4411871313d2278c3ae81890206346c4568adb1306094404541138c06183429b87b3070a044c1744477946e00fc301860d09020cac46688f511e2236c477863d072e1b6441688f10c7a115c51283bf196611ba22bcb9111ed1156397891488a7238c33a88e8889b142466b851087f705ec68c43e3884e27921e2c2bf1a950ef636583570e350b6e25082da873717041144109821234e201fca37007d0e1652688fd022634e21bfc03f177a0d1c01f42e985d234fa1b4cb3f04510d7e51b85730aea00cc1a4c68b14c50c86150883a84970d04125431b86a21b2c19041c789fe071a178c6cb14890b8e09885a6851b0d24125428985920dca0e6c5c70822073213ac1771ac5098e35e827c84971b2c38c42258b5e25e423d85d68433135426141ff8d6a12ba0c8c19118c5073e24f84a1097503ae07580ed04f907263838375025a28020e2c02502ee29e20d6c18b177227ac22a83c483432ec46668728807f00fc47b418f82362f3a0c3c21905ed060e11d875e82e708bc3438cba807f00fc479416b8a82292c5be86ff14022bb40738cf711f904e63c288fc826f19ac1948706824f12e419e8370807f290401f411f903627d45d987e6807f287401f410f801201f207dc263145900fe520803e81a722f411d88ac818f22fc11d88ae817b0acc51a403f89d6043c05e803f11ea23bc47886750e1a113441f40c3849e31aa01fc8f3021e23bc3a1811f0186031c30a80bd007e184406986cf109a215440a80fb109a206c24c85af129a087447a8a13109a217c3888377024e055445e40fb8e1a1c441068a1301f623d2093c8bf02d622ba07dcce303ba144c42f837701f628ec37b40d3817a1c443868673007e0ccc069411f8e86047c06380bd007e1c44199870d0ce6126411b81270caa102c669863505da34d208fc0c7017a043c01f87430c22126429b8137025e1c343888673066604e408f4137809e2de42a58b3e818702f401f861111ae030c09b8743115222e430a8a1302e504de30888b9145e204c4318871083a284c3888333026e233c5ed86610a56112a061c03f0c22235c06380bd018622a40c188cf0d9e2134425885f06ee26ac2348b3b119e284c38686810d9e1fec2c54183825e067a0a8c4b90b0904e611b84b906e2167c0988a02823f126426140c3893218440618ce3023e1954097804f0439047e671877f0bfe0094178838506be013a063c0c711e5034e15982370c2204bc1b9836d026204ac0998025140600640fc8481035e065401940c7817a043c01f86110336047c06988ef0c2a16bc09c88d711ce031c46388b5188207a411d86cf02ba172c426842b0fce07fc32741398b5e185409c882902a222ec45581738d9e05ae11d8305109a212c42f89f50f7e0ddc4d58ab7083a1c442248b8d0f32037c06a827102ba081a0a8c5af10520e5c62086cf109a212c40d87f510be0ddc4d58a5b0e2219240b589ad114d04e645c88cb11521b3c426884b10be0ddc4d5841d13b21d02069c8ef0c2a18440cd85af01a6235c47380c7116a0e5c620816502ba172c215864f106220dc5d881ac81a716bc30881390d9e2134429884b10aa27c440d89551356205462f8a1301a6236c4d5837710be1fd440d85af072e310452d81e902d6054445740d381a6232a09cc12f0d9e212c4d581390e2105ae4ec815d0e8e2ec43af813f84c612c209cc333024f12e423b411f8c2a02f4087803f0c22047c093891311ae239c06388c70b5e20a462086cf03d2212c42a89ab102a1c441998449026e1fac4858baf0c9d049e05e810f007e049c12b861111a22384367884d109621544f8885f135620543888333026e24145d78150826f04bc09b4127823e095c05e85af024e20a409c86cf109a212c42a89f110be0ddc4d588150e2204fc46f88bb02ab1074330413f8e220ddc42f881b0b5e296c324815113ad04e605e8139007d049e2d78257017a00fc3088127027304bc3a18711066604de11b82bf12e20db2097c48702e5049e46586cf119e2134425885513e2060c42f89ab102a054208fc10f007e184408f88d711ce1b3c42a8815109626ac48980c70b5e31040f48615017a20a4386812f0d02242c5d7864f106220dc3a9874f01fa2ffa08fc0bd021e047c12b88e10d9e2134425885513e2217c4d588150e220ccc3bf84170caa013c25f81511209047e01f811f024e236a097c6cf109a212c40d89ab129a1c4425f87d6824f16bc1238c4102ae0c4c372411f807e02f430886cf1196) (q (ReplayFast.packedGroup 6 0x94118828a906711f41f4428f87d210fc354409781320b2400a82370c2215ec145897102da025c042800f074200543088485051e0fa2418c4190a2a2402145c1b705160daa417c031005a08ac0db89fb06d510de1648015168a0fb41f5812d086e10ee4b88b8900490a3e14782c9002a08dc0db8245160e02140ca8033078e06d6007816d032606d2147c2c9002a269421d801505920a3c04f443b85921af413f81a7078a00540948195006611f441683e908d610ea416c43f0d5d0c3640d8c3702ba185c42f85b115ce29bc1f1825f061a1f9c3a584950cbd16a60ab85070b5a176a230c46108da16a2410c17d0bdd201632186450e951dfe365877e851304a41444801846e15ea3fdc62711e50f9606283e48fd702cc09d82e08fc702cc17041ef83de075a162c17b058a09ea3ebc8df125e24123eac96d02f20092198c36d06e612e44b881fd01da0cc23e7c9050e4e244a0cbc6cb06ae065c127829a845b0ae400a874c844708b411144b58c1612d210cc2c916a104e624c821902711f260ba8c148843109c2108586841f083c5ee4139893204e428547c596f20edc31a8437041e1aa2238c471151d1f060948ad48c7b245c488863d12391ece5bc86350bcb2de42f286388f531b1c1a382b716f51e6658c881684ab00b4007825505b51776557870c8aeb07b40eb42db8aea0bf2167c39702c6224a10ac1cb0cae18ca0c2cc37030908461cb88cc830b177446941518576085203ec1510e7201f203fc10d0b5101f60a886cd00fe061403e88ac80ff054403f824706260b0c13e833b062624c41b78133008d01fe19d81510aa20b3c018802d00fe1b2415b821110d60b6c04542cf82a22e6407286c9049a0adc1c2886b05262e1c64f40e58c1e039416780188423264c19d82b70b2a0dcc2b9821100651e362e081cb0bee18da3c5c019037101ee016802f00f51dfe1a0871a8ebb0184138465d845e0d0c32e474d845a06540db47438b8a322a0c3c18705f51d06129882e8e77260c4fd89e687cb1444656850a842b09341a68ca282a31b3410a83e502a119761b9836d01da04d20a8c8ed11ee290447a8723173223bc46d815111e218f4432836581ae23320a8c6cd042a093419d81510caa0d9436482b7052a266c4c982d30c1a003c04284e28acf197457943e58d8e054c1f2856700651cbe3328a108dfb007c0be896c8daf091c60f8c2104fa05f403980248aeb14d40eb45738d92093414945678aea0d561aa871a824304842c4407b882201ea27ec6c9049a0a54650829a86731c4438683330ce60ce2169c5c7189101f603e856d0ad20b0c3648993048a2e4c1498595166a00ca128c60309f9085610a88f2845317045134215842a159c2b982d300fa1b5c2be8b991336264c4de860d09c6177c114825111e91b5e36b807c86d31fdc257422984521afc1b446d7823604644f345738ae601f22b3c07d0ace229a11cc2391961159e52088b50ae63484014860f0df912ee2b38228889b1fd442f87e7157212ea191c18910110b3611786510d0e1a9a10ac8f3030b06142d78bf4830b22f452086d7064623d42b6856904ae236c03f818517e901fe27f8133059a13745ec860f0036029c0528085006601fc1178343178d0616182823b030a183c306887f112e113446641858b9a0c1411d8257006621fc10a88cd003203940c2421589b20854373897f0c761cbc44b40e58596039437347398c1a13645cb472f853a26ba10ac60d09120852385c8f70e0b23b439188f48dfb0b2c11b8b490afa046c59443238dae22f412b8a410ab615cc47b88ed11ea0c8c3918c95155600a442e8471046e183c4d58aa30d591b964de80288ae715cc2ba80330dc71b1c57d41f583ea1aaa112cbf104491b6611881790af51b5e03e88f28bc31214503406380c612ba225c72308950f5e39283d6825f178409743778e420dda330c58112d519763308b208bbf0c9432e44f9891e13e218ec31d0bbd1a761968b0b141d19e65f0899482ab1c8c0aa403d8e1200f2218c33d0861198637e899e8cbb007c66e464f8236333a320c5b70cf118b63918c888c4308ec69845ff8d96319a2f1c49919a5177e1228c288b9717245824555883615522cfc24915a51036018840c87030e045f4458b83fa2eb22c2c23b0a4e188455b457b8592326a1cdc651073515c601b82068a8317b42a085ee89171abc5a3848a8acf170456c454b82ea3072167c4dd059d150668f85078e762f7431b44ff89ba2e6a27ec6c9131912fe14f865c830b113444b40e5846e06dc0dc814519c206141ba81fb165501f615b86c905d21b82023c04701ca01f225dc2390d6a254c13e44a18b5e0e5c180449f888210e43574477864a03cc13143a78dc6027c2714301936e12b2174ca41007d0b4e1968945141d04be2f185df05a504261248c8c8207055c02a8a70807f00fc081896311ee23d401f812f02120c0445e803f020604bc084849912c6183c301802904531b24174412f807e180c4778103025e08a21c2c4dd16ed04be45e803f0c1a04bc3078603070a23342d7860f074e225c46d887f115a08ec182844d853e2a6a1d3c2b70c1a183c00d813309ba029405385a5010a14f403f4233872e0e9c11c875f10321fcc4bd823309610e9e1cb827d04f601540ab8a0a870b0b0c36482e914f22b6c250849f165a) (ReplayFast.packedGroup 6 0x30412a445b9a6e116a179c2f304a5032e126878680e3126c065400f80e2003a05dc0bb001d02d605a800e81830304007406b80d6003a034c069001d0146028800e819712740074035806a003a005c00b0195002600480ca8117002404543c990fa22044d8888a80eb01d42a683b109950e9e12989f686eb01544cb43698d8e2e0438c868f03c10d7620c890c863f0c7c3e9435b8a962032129c2530b2507de35886f3094e175a077c44106de0db407781f70049053e35c86c1052e053c515430180ee211a11cc4f709ea03441bc893684230d041b741bf97d62432086c37506da04345e2418785f6061c0eb40af93b602bc46d416b84761ada09bc295052620c442440af856e266c0b587010dfe02bc09b416b8cd21a7c4df8932826f05ac2528137056e264c2a7899b0c1a15dc271835d06d20264043882d006606fc1ad86690d3e26fc1ba41bf856e20b44cd86c909f2183430781bf0ace0dbc1b989bf0d461a7c4ae86ff0cfa11bc2898b67079200340cc823911de0844180436986ba0adc36484a502d6266c30783690dfe15bc1ad84391a562dea1b4c9931336183425284e3140204b44cd869f056e1b24252860d0c1e006c1d38aed06e90d6e252816b0e021bfc2b7835b15e90d764c9899b0c1a1294271816b0a9e2d9415b86c909f2183c00d81bf0ce61a4c34c898116421c0437f85130b2215543428b6711ee16545bd833306ba1c4c1d3887100aa0da22cac09906e60ccc0698cb48b23088410f882d01320a422aac033010e0d145bd454f9336183c3718a3714c60d4c3d48689014513e60b589db074104de011801f0aae04da0b5c16b00f912fe25f88ac893f00bc0168690889f224411d888e80a7014c00743df86960dc21b1c8c9047622da044c089001d06fe3018663037e0f7c35c86e106c61c021efc6630c0613e20dfc6630c061abc0df86630c061abc35c86df0dfe1c042cc849f01ea122c01283df03f22be20dfca490a9d00ae22781bf0f3e1f9401585650aa90ef6016865c83f71814397404d848a0d1c3658293009a078438e8689192e0664095814506e629e4640869b0a92169a026c6cb068e27fc122822f077a20b43c7836d0b2e1654076859112be013442781fb187d0d4e1a4835290670eac2f941f38882162c0f9447f88fe1c62417c82f161520c60048198905f0ca465f482d845e33e2400c133068e0dcc11783538d9628dc1a98cfa8adf1bfc5ce870080db01b400741e18ade07823fcc04704f911fe23680968703257421e847e85730ae4608420f8d4a1a9c2408381041e18d23e9c9d30fdd1f0647c872312051e66159886a8f0f0d344c8428f902620443fb885f051e323c4d846098d921822112c81b0fea089237dc7f911dd19662a1807c83e70bdc0f980e9004902563fb88ed012a236a326c6c9048a0ac4515802d022e0664404413581d604d2311c681066a1c3a0dec5b90379186e24e849b001e1afc25ac3b1096907ee0fd818080931b0c02445ff8de624822dec6bd04f508c615f8b5f12e208c205cc0b90a1d169625c833f06e115f62d385a50912139a25fc87f112e233446d84bf11dd11d60ae8001173e09ac06e84748af3145c358885f0f9a31f430d84f4841b1c3410687108a330b244e344f98dfe17b421e854e89e71c64236871a887f10fc261431184de09ac06e81eb0621108621084ac88ff19642e089fc88fb2edc55e8588887708dc3088b0e886f134c4f9404d8232022c0268976883323a4293892087ef0914279432386660c8a1f6c01707dd0fae39386fb0d9d0e2e1fb86770c45072624d83ab0992162c2f941b58daa256461b403990be1fd424789b10de612b40f580dd08521d1c39a801d0ece1f4c41c838b0072019413081b503921f9a01cc00300721e1a1c5c7f5091e12b421487cd072e0e2c32681b500ca00e401b87e70c3613e20dac7f5095a10a45f881b50e510676476819d11e9011640b80450f310efe47b835f074333cc46d428f932e12c4145c8d7072e244a0cac1950bfd08c64308024845705f401241218a32048210cc4191202242c28a88e683931c0c2de864c836b0f9c11e864d0b7e1f9a081c1030961028e08c8096810b028c04241a7868a0a42051c3270462028c26a84db059208dc3088a411402072460384390aad06462d78a88813f0e8401983c71065026e11b8c98810b028c26d84df010a0b2404f83bf01360fec11b8c99031227fc68b88f311de1b3c4d489ea8137028c04f83dd05920054034809b043220040b68279001e0f1c01989a5034e08aa04fc09f00d208c416480150c2208dc0db857b028a06d204fc231013e064416480150876184411b847d105a0fa2118c085059201cc0968b1e813f021400a82c90252027c30882370af609e4115c3450f8106461648015032201a4019843b045618440db8c97090a0a3a10cc085002a0b2404f822b105e09e42bd41918c2200541648191036b0b2400a8a31004a005424283e90742003a051c0850432028c0948d5e8147021400a82c9014601a430882c9002a08dc23f81b70af60fb40a283c7001d06460b681910065025e2bc835f0af902163088084812b33cc41884ae810b021c04b82c9002a025421b822d00660f1c04281b4812b025c164801500d201cc04a828b161208c41f583c70e9a00ca145c00d036908c658483a112e2))) (q (q (ReplayFast.packedGroup 6 0x2cc47f858101ee142c30f809680af217c18286f718ee10ac16587bf04761d843b387730e6a11a40f184ef122a0b8419b84f10165001e4fa823b060a09c442f86f701be31dc2158aeb009e1f9c00382a300ae24443818166800f08ec3f3885f18ee0f6c30a89f5060a09c437b80df08560b2c3df8357122a30040f184ef05c200dc2dd85b90e66001c3bc87670f3e05044d8806686af217c18286f701be31dc21587bf047611a41f387350e9e1de43b3879f06ae081c28e83a081cb1afc35d86c300e205bc0728d028743217c4ec83050dee31dc3df823b0952016c3f380b302020e820a0c335066e05043f143a18f42346c1d081408427217c18286f70a4631dc21587bf0476084c22c41df83be1e8222cc13d0fcd070642f830518ee1bdc291880508561efc182823b0382084c3f341c18b7e19140e0442f86da310c19844138b5e23ba165c35305950ede35c871a8597013c16586e90ff50cae3038237056606e2165c35f10be0c1437b86e9033907063df8ba50c3a0702109c4f1092a04ec31041c181560b8207ac5a307b5013e027885f01ea2e6418286f907b618ec0e0404f9732084c191804e8427144c07a86c700fe013c5cc87bf042612dc4b18683167e1c64199811b0f4206ec2f2809708ca18e435f85c70b9201bc264421381ea07063df81c0827b07a45ad813c83831b1c03f82ca809f013c47b81c117321efc42f83050dd201fc36382190df218ec1ed89630d061c64199811b0f4206ec31986350b8e11940198413085e084a165c9630d061c64199811b0f42025c0dd84650c690706027864e81eb013c47b40a38e321ea434680a281cb06ec0a58ad105b9013e027832b01c9013e07289f5060a013c5cc890501ea2bac0e089bd1135070614f85fc81eb055c0b182cb1135013e5cc885f060a1c8c37b851318ee10ac31d8b3b134e03944fa823b07b6185407a88fb180207a4138805511fa013c4cd40f590be1c8c63b83db0c2a0c1437b842b1676269c072846901ea1d3c39a879f0ece07040ab8163059622620e0c4a50f7e27d4182823b15d609c41ab829f137a226207ac85f0e4631dc1ed83050dee144c31d80e513ea08ec1688499039a070413880550992131402784d3076e2de424e8d550042008c07a85e30fde11b462981d50f65070642f872318ee18ec18286f70a260734072849908d218542158b3b134e1efc11d815d0e9e1cd43cf8779040e1b2443980350166009c19b81c10f410e8601380b286eb149c3918ab681cb01f438489f510be0c1411d83a101ca237447d837508b2220452886091131116630184fe86eb1ba410c84d681cb0e8422c885f060a123c4d88723170616b4182848f0a3a08ec307890513ea1fd412b82b7172a039444e801b14a2221426e8375073d183e42f83050df218ec3fa8603158e17b21d0c23b0b5e0e843f344d78f822ada165c6e70c1e0b2c11b84d709a61e2a34bc60314f51746252807c827b174409e44278852109c37c442380222f241ea842508461be2345c523156919b61228c268c9f0d7c47b42fb87e60bea317c1270065116e69b845b1782143a130c26103fd17c61228d128b27217c4ec40f58fde025c28440f18b6a0376120875e81b31cd43a587790e620de405840b99a6e03d407880b90822014a049c0d901ba024a2b8c06b098d0826321820889b30ebc1f74369825616921acc1d905e9040e40d87f50206176a169c4cf13a10726364824d05a612643648ae510e635441f980cb0a1e187c019864f0c5d05f615280111311020e0e4817d0106131c13e83ab1365072613f81c905050d5e03380010ae1072636081c913650d562e28592851b008c3368c9283cb07841aa8032830f17c42fa85c50b86213c33383170176061a0a9c5230e9501fe0f2815315d20a345c082210d121a5c03f8032851b079434581e080a3014453f41e58d8e1c5c14681e082d716bc1cb89b902d5054e0a9835706b200cc0f086c712b5054e1b48709099e0efc26c84dd0d8e0d7c46688eb11b621fc366851d0d46180c370829d02a622f40f28c7f1159054e0a986b68d9b02bc47a46b783c22e02351c3db0df50c8e3648af711de225c5c5832b0d922bdc2b9832311e115ce15b83bd0f5228dc531846d01450c8e19586c915ee23dc15b88ed0e460c8c45680290ffe22f440c833b10462f5c2b94323848a0df4412886f13c60c8c56040398a3a00e234fc52d156911ae235869089fb045427e469b846e1a6a104c645154a2b041048a7c8d37122466046998a462ce2349cb0103c21c5a347c12b0d36121c2d2468797de0ff2338c6a7168e1a4226dc4db180519a6122876a8cbb0f6c47a459992e20dbc1b68131022308d4012404b80960444004404b8096044400543df82560f7a1ecca130cfe261a009c3970d6230ec52d816302ca05745d887450e8e10ac21284b307b2018400945978d9e27544ec45958266146208bc11701150fde1fb83fb0a96164e2e1800e823f057408f83e68b2304cc15a8372888f08dc1a389ff0aee288408584468aef0d1c159836c831f08dc244861108761abc32986630cd6280433882e3026211b40c7896506e115be1bb893e8acf158427cc0fd0b11129e2b08c3c80731fd401c8996823f1ac435a811e816b022405a8052893b1a1c3e2449b8d9a00f21f5c52707d50e2e2db838a84ab) (ReplayFast.packedGroup 6 0xf626483890b5100ee2e08820806b000415089c0804f0b042c640018596000447b4007899a300a000c04f11e600d43df885f060a08ec39086f7000214b406a803d05be225c19982370b2223b2000c85f0e4231dc18286f70856001c0f487bf04761cd43bc803b1846066c09e87e701be009c000813b05ba0b8419b80b2804f001c42f8c7703d20c1437b842b0e9e1e7c3a587890e6a1de43df823b02d229bc10380410166009c08081de8077001c42f872118ee0c1437b842b03d21d1c01a87bf04761604099803d027a1f9c44b851906661e8468d813b09e22ec432f4035809e1ba401d8d0900ce308c0cd803501be217c182804f0dd2342437b8219094a308c0cd8c770856001c0f487bf13ea08ec44088f905462ccc0478a5d0e6a1d2c054884b0ef21e2453780e4806b00ec02786e91a12019c611885f060a1bdc63b863b000e055c3fa84eb06fe00d42e685f5071202b40558c1300320caa055c04f0dd23424611819b10be31dc18286f70856001c0f487bf13ea08ec46f887d01562cec151808f14ba201439a884b0f121de4072c9ab02d21eb43f5403589d6019c42f8305009e1ba401d8d090dee31dc00387f507b6185401a8d010baa02ac056c527142e220a055c9f5060a21f4151808f015100d6252885f009e1ba401d8d0918ee18ec18286f70a260f6c0e6861500ce308c1bf84eb046e001c0ab82b30362064c01a887f0153217c63b83050dee10ac00381e90f7e27d411d82a316661cd43a7865f18021de43cf8a5d02ba081c42580b313561eb2033c85f009e1ba401d8d0918ee0c1437b842b0a26001c0f4863b02ae0b2c3df823b16c224241bf8375167623943a7879f00ce228409e82370fce0acc0dc81b10032064c60989110c7a057453781cd040e00d40a0406784ae066c462403b809e23cc05580a90b0227d442f83050dd20b4439086f7007a00ec3ba80668077095c14e803b112d019e11d800710be0c1437b8c77085604f43f381e90b0227d413684a901be197a01ec00710be1c8463b81e9060a1bdc21587bf13ea08ec190849b0542346c1368775180200f425480668157160400389f510be0c1411d80ab0e4231dc37b842b03d202b4190849b05421dd44be8c0113e21862056c721009e02b406f837f1101037e003885f18ee07a418286f70856084c0a940ad800e217c3908c7703d20c1437b842b13ea08ec1518c171666197c109874a8157001c02787bf10be206c182823b11120dfc47f80ad1142181c308891111aa05940ae81bd0b5e1f9c239849501561e6c3a582070a4629ca056c04f000e0dfc47f89f510be0c1411d8163053e2444599808f0c0a037c46a84270a42004437c8425083e02b41e185630cfe1d643ed83d2815b013c003837f13ea08ec18281631222217c47f829f1666023c06f85210df2190c0af8159037a1cc43cd87bf040e02b439487ed0e5a181446a8011084e16042248ba3125a1e8410081a30f2a1f7c21140df837a2612054c0a90b02037c2228007009e217c182872118ee1bdc21581e906fe059c25280e5110207042918c010e96058c10940e5800e217c3908c7703d20c1437b842b13ea08ec1518b3312fa039432f4167800e217c3908c7703d20c1437b842b13ea1ba411d83c90546305c599897d11ba03965c6838e815312040038157009e217c18280df0e4231dc37b863b0a262d1c35282350d0a11b41ed82e3015217d401283af1315037e02788f2815312040548b470bea08d41d982d705c60092054c667109e0b5c17140078596013c0038d4d11e5019e278865e807708dc5c98373085e04ac34d803300321d3201bc481168e1ab45a4858b0d29001e11d803b10be0c1437b8c77085627d413880070b9a037c01b8841180100f642f8c77009e1efc11d87e7007a18743d0403793ea08ec182827110be1bdc06f8c7715d60b2c02787bf03c613bc1708101006e019c28e875d01661ddc3dc80a90552247a054c9f504760c1442f86f70f7e31dc27780670eba149c252864503ba001c575829d0dd20a8444b86070152220c44383c90736073c166831f006502a61998595094a355a033c9f504760c1413887bf10be31dc0f182e1006e02a427781010666191401d80070dee037c31d805515d60a74374816705420a8c3f3889700ce16b43b08773016613ac4d380e510fa165410c40e58c0e0b4407285ef0bda05bc1d5880b00a617a40448883110e33c4107416793ea08ec18282710f7e217c63b81e305c200dc27786f701be2bac165804f123e23940b380670ec61edc154c03d0551059e42f8c770c76001c0278645122e1704566823b0f7e13bc165891f066a27d4182827103c60b8401b80a9020200ec02a8aeb053a023414f801911420cac30380e502de17b43a683ab0fce16ec2dc880b125a014c2228057811200ca01dc00713ea08ec182827110be1bdc06f851318ee10ac31d805515d60b2c02787bf095200ec02b864503c613bc170810109e202cc3bb87730eca200c0338533011a0a8c2c0891711ca23fc2e0837f181e28242744057807612a424685cd01be144c215863b00aa0a7439a8c010ece1854033808d05460a7c47288a1046e181c26483b100321d34338400793ea08ec182827110be1bdc06f8aeb009e001c254803b00ae019c15188f282831cd43bc88e5091a144c05484f10cbe)) (q (ReplayFast.packedGroup 6 0x46c2f482af04a90b6635885d3145901963a5864b0eca0192081c10301e20e440d042cd8b8620ca165c23f0e61077e0ef83028417082c3e342bf8c6203e435442bd841a0722158c32716950a4e15582450525073e20e856e8013039c00440a980e202a40e742ad849a0d640fac1f505f9039611b80e48553122430286a4828319042db872107b22b044ef8aa4816f07440e580b7006610142068140853f08dc15f836c826b08ac0988b3e808f011c29d40938da621543b880930d3d042e155824517260dac09a810b005a0924148429794e20a5c26281450d76045a14bc07113c2073a020c13309a205bc55889711386010400d428f867628d2140cbdb083a09b63d682658b5e0f642b742518bb2099437a41e9846e1632032c4b11a4a019209cc55b16ca338c09c41dd8b8a12d20e7c07103d1072642a881501e62edc3e3419f93e203cc0e740918122067a0dec81310c621c456f85870de61bdc225842519d5059626a81bc812b1b2c23f8a368007000c04a411d967e33c43528ba707ba0094202846e81ab04cc15780d4822718141d884cd091203d41f78179002d03d630283b1099a122416b816507d903ce42a8815109626ac2b340d78556121c2408b930b31032e11b85f880fb2e2c03e407f8a56190c63e402f849a00bc24c86c90e8233c40e488510cb209b467140458196094406b86c900fe032c56d82c7094a044c12282b10492260c0ee804481af00b401886c900fe032c56d82c7094a0914158873b01160112068c0f30b55032e2e888eb091e26f40688b990196129425f40d1870a01fa065c73900fd013e36482b70676013c14a8293062e012c1f080cb0331028e2ef8a98812b21a41ce407f932601fc25280d709c501fe4c984df119a01fc06888ee80ff00fc04a835f11d6123c47685270b9a25243f987f70f86218c27b80a3117a03d416c875f15e22d9c03f896281eb03d437c40d18d920af44cc40ab8b8219442a040a381461dfa04ac8ed11ee1c8c25285270d922bdc03e88eb0aba02540148280812b23b447b84a5133601f4475855d091e18343648af717320adc39186e90a4e09140558589023a20b404a824910120ccc388887110de03443fb885f0f9a11342568c7d0dee13d42bc841b0b9e07ac600409591da23dc252807d11d60adc39186e914da29c417f80551362025443142898aba26ac3e18711041a318427b81010f8d0a0625288bd00fa23ac247804f05fe26c42ee885d13561f0c388820d09ea13dc08084510f8d09de030803884e3145425040c181820bda068c86f0f9a21c43fb851f095e034427b426d967e072c1f986350196103c019425587f628aa124c145033101661248c46807f00fc02c870900fa2d9202cc26d11ed00fe5cc83230ab6258c47b8059117a1c245b286c9007e156c174898d15ee00a202cc70916ca1b242ad807d086e01620fac0e70095016e02d89388077195c01d41a580fa126436484ba833f1d4c0d24059805e126402c874119e2195c0e5828105e618d417d80f903e900fe12a899b04aa09c43748b650ab600fc301807d0646067c011805884e30954136c55b068e2e0212ac6e91502345a127c34b051106f61d88acd0d7e06f2100c2a102c626ec368411385621b24100811284571aac240848706d200ca027c6c9056e21ac19d804f0a7507e62e281f881470d44371831b023213f203fc6c9193a01fc1a380a28433091c3d74213806200b404b421181e60cbc13e420f8bf623c2103c807152a0482100c4cf1521045e127811683fb003c3268cca83f3170c2f4814e83e705b468c41e9801e131206fc6c301bd04365008707161a08d408640b9876602e20f2c22b14f104ee156813a82871afc0a1807083c7181460941e1936625d20e3c3f308b5046e2e185c500d102e633285f4813b117c354407b81c2197a017c09d005e126403d84110b8e1fbc67181cb133a07f43a8409d805e0034062802d049a0d3c16d402f818a00bc2828253067e14d2017c02f04a6126408d8119038e02e43f7402f8932094c01783e50236071c3f784150042031417e825502962d0c24c80c519ee132408c811b013a09dc148409d8932031467b84c30992046408d8c83013a0a4205cc0c505ee14d420583e1017200920bbc743074e09520b8c80b03f205c40bb82af00d217a41318a2a834b1914321874682eb05d40d241cf8e46204c0e741df8aa62c344df8ba0822f0a5c08b829283bb260c4048385022d05260a480690b8606020e9c35f05820c4c12389cf0682074c3aa812900160024034827c83a70c4c10841cf841a2b7c23e404189aa166c4d986c300ee01020e6c13309b507064d9835a837305ec6b182bf0c0e05ec11b81b90a9625c4192866512da17d42e18cc3075e01a400c41bd8b8a170c2b840b783a6072c06080b7081200920d1c6111849063e2978b7082df15241fa41698c22122457e81e108761a6c11b8689006604ac1ef858b0b4d059e3498b010d1207920b2c61b1809057e00089c082b31a6c5ea818e82a70c6435e8af303e61c0204dc2c90135050605d8024827b18ec31583da8277181c1fb40e58c0e281206fcc7b02da01c206ac313142902ce1268cf4809b0aac400804c815b1b2c1228c908157123c14740a98746130a047c6cf0a2a123c52b40678d9e2754537404f8eaa012a020c3a3098d) (ReplayFast.packedGroup 6 0xa645d8897b00090fce5528906865b283c19682d2827f08fc325813f0bb5033631d8a010bae033432543e582c6123c2d886d50f3a213411e823f10361fd430b85db00c6192a102c675091e1b54426885310361fd441587e7023e255430b806307ca08fc4f183f90f2e08144b043e580c60f9430b874680c7123c28f806280bf017c5fb420b818a0b1c1794107820e082a1f6c2c700650f962478bba859708f416543df8b8e102431843dd845a0bec1d1c3a3018a33c21e9c70d0aba23b21e6c55d11ed0f2611682fa81bf1aec03880df022f064c08b439f85ba003a0b7c13309a205ba1b0c33b02661644268839f02de08d4491866e836b058c0da41198aba2afa073c295032d003600680310cb6075a047c119011e242a068c025077609f407380d0836304c41b08cb8835f06bc0d8861100310b9e4d982e7001d0f1628381f305050f0e1168636874f02bc49843a3817e0e842e582f0874309042e3863085bf072c4ce81d905be0ee21cec29503b10dd614a832117da0dd21cdc55b032d0e3e3188215045a00921c2c70d08e2161a128c81b10be09421bfc84f025a0c5c1b7437586b2088c1b4c29506cb0b0c0cb42a18542225a1afc00b054621fa0d0c1d905ed037606e81a086b709242f94359856e0aec01242858902119c1718caa82230adc15d8111168e1abc0ec828486af0b1c095802e86a3120416185a6869f1224562421f8c0e08dc0958a050b4906ce0658607046e2c4400c8671043e06ca1a4c1fb0dfa215a110c6cb0d82170c2e2809506920664044829a8437181c35786710d4e088410d82f905ea02fc3608a49040d0d362e28b028697170c1d585ec84ab181c12a42e186aa2b3212ac17b144609542fa42d385c20b4a1a0c009117904ee2ae81bc8107050c09d80170556170c1aa812f01061a9408a83cd07d10cd624284d8829b06b43c284c9098a0ec408a40b386760bd4059843106da05342ba42d385a60092197c7010dfe0b4c4df41f3832e286c17d41e385b6084c1794165892a1d2a089c10f03e503d62db8677134501d607a8075109e059207ac11301ea199c0f14323868e13ca157c23d08e902be15780ae8237170c08d4321803e1e3218fc4eb0afd0c6e275855685fb13ac25142fb8a1e23aa179c50b11d50bc61f988ea85db14fc47542e98a8623aa170c54711d50b7e28088ea817f02fc47540c5818a23aa16ec40711d50b4e2a288ea858f15b447542c38ad223aa15dc53d11d50ade29c88ea855b14dc4754295881e23aa125c40311d5090620888ea845b102c47542239a6e23aa0d6c49911d5001600281ac81271c9c04941878452061a0b3c9b302cd08761838a38812b0d1c04a4217856a1552103c6070fa902d640580b483fb0d4c22341f5868632da08dc9b302350106160804083df0aac33440ef8b1603ba03ac4d500e907b630586d88357184411640c18f9e03020d2c627001506762d18008832f142447541818a1a23aa0bbc51111d5059e012806d12e60f140c0402f805e15f20aac02f04390546017898a824300bc270411d805e139208cc02f1239045601784e881cf00bc27340c1805e2442028c02f0c25012e24085a105c60472005c02f11e500260258351049a1b2c1af8009005a030414d8197042e0bd417e805101ce002a060c00906be00c41a882ad0436298a004c009049613b43bf408b96ce1b44426882b0c4a227c48787691165002604586cb049a0d4414d835f0332052c00482fd022a1dfa04ec48307d1012e025824d06a21b2c14d80c1029a12ac10b8b3d03ae008c00f81ed049a0d44365829b033206ac3ea86bf0b8605dc0198689013a0bc2060c24d06a21b2c025829b0182052c10b82ed05b50306025808b0d96059c1268351053603040cc821f04260bc2060c6cb049a0d4417e835f0012045438d408b8d961e62025c351049a0d7c02581f505e9012e0458351049a1b2c1af804b04362bfa025c2db03ae007c025408b8efe09341af835105be321408c82b50115002617a800905f902de12980c0815f18cc05b8630808b07441a68222807f12b4257805f0c9500be01780af11ea07bc36482c718fe01140d28322805f1b240f789d1008a0b4c05788f5007e0b1c63f825706ca00bc45e88eb0a9e23dc0a886b111de23b40ce877b112e1c8c0904151808a07bc161854f11ee23ac36489d105a602bc47a803f06ca2e2c1638c7f04ae00bc45e88ef11da06743bd889708261c8c0de8207103a209c3c18151019e11cc1208243022e1d1c0c48729078227aa090c829037a20744138473019e27a40aa885d10ce26ac40a871102422e320aac02f117a2f6c0aa893d0e2224ac43a8815094d07be16e88db03fa23dc63a81ef0b022bc42b941fd815e1c240f78581005e22f447a87230dc907be47682dd07fd071e1af88ea82a30914364881703fa28aa0a7c55f1051051e2e38cd080fb051c0f7404f888210fa017c045009e00bc15b8045009e093436484990d8a01f40a885c50b86053c5718b09052a12f40e34295809e093402286c909321b142e285c307e6132429f866e82a302bc47a8323008901f619d86c902a20aec027824d01860a5416d807d170d0b7e0a581f50299013e36682b70d2e011412686c915ee013c1914045815e23d402288da85bb011436642af8b9231ba12ac3550bce311208dc5c50d72)))) (q (q (ReplayFast.packedGroup 6 0x23bc030805b00c622b415082370166004c0e385a300120f6c2bb80c705fe0faa059c00300b6018403188ad11ae0a2c48585af002603e413881c680c7236c477800300c2018c14e88ad05420a8c30882370166071c2d1819d068e1b2c2478b670aee030c17f8ce10af6222c190888700cf1c9c03340b3800601843858063115a029c059890d010216bc1df8b8e8167018445688ed0a4e1b3c2cb884d10a6212c079822512aa26ac3248c610add0206293825d04b21cfc0ff406391b6016e0018061115a016c48980c11a0224143a487e91182213442a885f0b26205437b85030de60bfc18586150b4618ec6008425122a18b4031405b80c222b402d81c70b46123c5b380d3124d016e001870b0da621343fa885f13ea0324234808100b61b4c426811f01650206369884d0d661ad404040c980061c2c3698855102a212c4d5885312aa21344fa881b1242242c2d7811f019203ec1fb87e719d2158407e80f317621ec4294874680b71ac42da85b3031e016a07dc0030e161b4c42686b50d66020447a40d38b46034a07cc6b504b609744da40d384760d02030c0610015032634080c88103206c3fa885f023e1f9c23489d9027d007600e87470fe21ca423c838d07820f42030c06111b5018e1d1853a80c3000c03081c7115a168c2478b6700c6244c28e83db01a61e0c43186f9060a0202069c8ad0476020600488c080c7018403181c7115a029c28e848f13ba21fc0998081053a27241504081838e168c45680a7091e14744ee887f0266020411b82c914a5018e03085a3014e0f6c45681c7091e14744ee80f901a61b5442687f500c6089207cc5a3115a071c443816907f20f9443c40cd817e2cfc1d1406191de22b40308013814e16bc6a686cf0b2e2134429881b0fea1f7405983e700262332030c8ad00c2034c05380cd11ed034e14e82a103d207342c5869a80c3018445640cd8e420332030c00301a6248444683bf0b5e0a8c03089dd124e1b540668531047e21343778caf13ea11ec13940d3814e1c841af80cd8d9e213408f85af01671b3c426885f08d2206c2cb88770e8e2ec45c7823f0c9603ec61d40a7800623d204ac6cf00722132040c3db0daa213440d8185059e163a02fc317014d010e0018921122a22940da891a800702cc33c80b30d3a276c0598941000500fe2ce83708007002c0968095112e23bc0598551012a000c47188b311860a8411d8b671815000e001809516d602cc2d881330daa213440d89f5115a058c1f285db0bb222ec15a823b105e0fd2001c0b3012a0fe4001889d113e22542d8848f124e15442274003812a0fe405985510006243c47188b31186221c0b1823b0daa255c54f4003812a0fe408680b30aa202541fc8581007e22c447088c10476018424789dd0daa147c28d884d10aa1fd44fa8ba50ee212c45da826f14ca26143be8043000602040928c08807f02541fc80b30b02017c1e785b10daa2134425881b0fea2dfc06988ab114e123c3ce80f1048603345ba803e81a71b54426881b16fe27d42d8816307ca176c2ec88bb0c7e08ec3b68ba50b061d2a02fc09507f21b54426885310361fd43ee8b7f01a622ac454848f14d60e5c00883d500be12c2069c6d5109a206c5bf88530f2627d42d8816307ca03e42ed88cb0eda0e54069410d90fa21ec1f2888481f31b54426881b16fe214c3c989f50b621ba41f281630bb6232c2ec817d16b20e541c68203044e0c4416587a4816702cc12282ab01f20cb450789810422110418d40f9864e166c5af810c8167002c45680b303be02cc476814b0cc62c84096809501f20d1c1818995044226fc21e828d05fa341a0a5c095131e2df41c089be81f30a840a5891b06c603e4474414b8cc21cdc56540f9891e33ba069c74f00221e9c5fc40b381f2034c18c833b0f9609341fd815301660ad45c38b130536076c1b8814b0ae9034e09680f9001602544ed88ad05b20a845b386d5109a034c3f340f98016168c3c888f7012a056445f80f90051056604a8725169903e639288ec812b025433c80950cc6181c603823706f217845b44095812a03e41a988f6812b03e411b82b311ee28dc1a38b29012903e64ed800b01f2068c0ac812d11b60b645b3828f056623bc47888bd119a05ac4568327046505ae0c1820502d620645f141a38016276c07c812d0e12068c0df845507ae114a0d1c00b025a2b2c47640f9851e194c07c867304d20cba07cc9410ca60a3c11b86ab034603e44a38ce50d721b042e48b4b03ea0ca40ea428f85660c6414742698016250415889db07fe0f3c565826911bd0ffe00589410ca60ac44ed82b3046e0ffc5a38c0717260db44df848504d2232a1ffc6111596233a1bcc663091610e41814271891e09c2134cacb120a031e24788af119e031c45f85af02d6302c3ad82690e790d163928378864322bc063876f110502ce18c80b2840b1b54425848f03060812169c12b068a0dca096c32f0cd628041698a3c814f07641b84073858204b403980a685bf170416f829506410fee19d87bc87f31c5444b43f58c76175440f870685b3123c46d405b80b60b6413743798a2a1574247884d1096215407987f50f9a26ac40a83f5095a13d4106842d06f21a1a1fbc5af0da6212c4d5884d18c2047c5c78be712550fd6292842082b7124c248885312aa213440d874702b6) (q (ReplayFast.packedGroup 6 0x214c425830912aa26ac311820880bf017c00540b1875e0e9425c866f011e02fc26082f080bf23dc0538005000e04fc058805f05a21c8405d40a181ee225447180a112f902c62e08651019a0dd40ec80b107c233c4111820b056e0b7c1ac405f81ca181c02f84b90576213c088413f91ee002c05388ad0e4204fa0a2c607015504fe09c86d280bf08dc07284b90436213c098835100bd04e64268125800222f2083c35117260dca01ac6510069016e28e848f0da6016c5df40c398c2041c247855d05121c44106880f09f21f1a037c14110f1001e0058007020200142e6806f11d2038c486811f116e1d243f488c9109a21543fa885f0b26205409286f703d60bfc13080c312360efc42040c38c2a300421284290b0e12b42ad848d091e030a037c06f11d9041e2e08651067604e2037c00700de236c08086d310aa205442589ab10a625541688005027e029c2938bb7020e23c209fc33b109626ac30a85c10ca20d1409cc0b1019a19cc33783e10e1a08b4111801c816303341f086330c620e3c1d081d1052a0c5c05840c3819a05dc120829504a60682037c8bd115a04040af80a680572e345604007800e002a014c6510b821c34037871080332cec03f8018800f23dc0538101000e00a447680050da622f442589ab005602ee369884b10a625544d5807d912e0504478402b8ca201f40d680c300560b7c17480248123145c0488b1c8143214c425895513560502035c84b135601aa03ec55d0ca217044e6870d00df0ce41998673042a02bc0bf82cd16aa094c18b82f680d727342ae85170579001e4568007014d00660e18746800f08dc00286070202057c037833b049a02d402980190762186c0ee86d3030e05e409c800711ed006602980b506760acc11b8607003204540db874d0656051403e807100d6179c1d983ab0972081c05d82f880d7181c2638843109e028461985ec80a7093419d82b30c0e0dfc1a6834b00e217a40358c3300a617b405d83b3040d02d630385c10ca208a41a6834b0766081c05d866e800f212c4d5824d0e2208341f981c9000e144c0a681e280df08dc30381010da22134429884b000225544d588bf1192318408388c30b821944114834d06960ecc5048071040e01bc05a8cf1057d041e5608aa5020e278a047c33b155100fe16b8235062a00fa002c0050015010e0d680428007000c047413580061972096c00306b9049600185fe823f000c20c410d80060cc2060c003018104160018d448203000c38540fd8006310a07dc0030e0903e6001888a81ef000c47340f38006242a071c0031241036e001855881b3000c45140d38006244c48280c11639033e0d682ad032d030e0d680cd01860e7417d4005800a23ba061c02b019a12e41dc82f70396094c012824105d20bea003c55d018500160038005008b000c0d240078006004c2528005000e071c45685a30da2213447a885f07b62c741868906800f000c002870b014e22b400388f680870334015866e800f1b4442680010b5e206c42f80c7109626ac4298955000a004c62f88ed167609942b0800680570bb432a83dc800f212c4d58aa50e22072428b81ad11e2001c45e401d8ab605da003c0cd109626ac0e48513079219ba002c005002622b405389ed000e05a42d183db0b5e071c2c0800111e2233445e801d005621fa003c5a307b627b440d8001154e0674448400591ee001c0028237014e004c4be884d008a06b415688ad0002010c45e40458b5e1c844be884d1036217c063884b1356214c4aa83d9011622b434c856f01ee1594678871106660112064c6ab0456121c0e884b91431011611b88bd0566011409a8372818f192437a81e70bb1022e4be884b1356214c4aa884d0e420174184868a80bb217c390841d0b5e0f641bb856f171a2dba021c20b019a33c417982fb19760b0c116862e803b206c4bc815d10560e2c30b885f08e604140218853047e097c3ee801d0a461be2021c9f510822ccc0b24007814e3534003402b819605bc25c4007814e160400984a50da22134456830d11e1001600980a7005622b400289ed0e4222940b1881b13ea1f340008aa7019e2684464863b0dd61bb4323800704d62a5c35a823d047e036411c805d0ab622343d5801b06c1001600288f6800f06b415680070416014401a4005814e22b40158005002500d667886a50d4e120406d4005912e1b4442688530f26212c4d5881b06ee16bc4aa83d90002217c30a84a502c62a9c31d80e3117a001402888cd150e00d4156808a806b058c23486990e8e24f43f087a307fa00d45fc40059036058c4d0838906ee217c23487cd094a0f3c021869904ca1d1c3a5856505321f443888005092e040424a84fa8117082c1d18cf105e61a9c16180da80870ab40d684cd0985001e0d682ad041629d400382c302e600ca015c0a70b02004c252802b01161c84021408b87b62d9c3688769109a0c3444f402b87b622dc459888f198a1c844be8c35157e022c426884b031a062c40d885f105626ac67387fd0dea259c38782d50055030e42a8815109626ac426885f163a145c31d8384816302dc01940358da2213440d885f12de11a434c87350ef21d2c3e689f5006a058c543801105960abc100826b092a1bc405840b386662c9a031c13100bd018607085d907c6079c32f405b84ee2132009c00b11b6) (ReplayFast.packedGroup 6 0x25f4390808b002e035c0dc85cd0f9200b447880890a2602fa044c84b135621343e682d902a2110c2ad83f10e1a13d428e8452805b105c30a802d0a262ad40a58ae0805b000406b82ab02a2110c204846517260c7c016808903e1005e00080d7055606e43028081002e02940108325038216641d28b93078e0fa2052c0010372020400b860501ae213c0f282a9069e0ebc11783e9045211aa04fc035013b000412282ab01ae2d7c42781e5076615240a187c90992110c1aa800f080217cc5c9827906de03fc1b6408b8e421b4c4f8804311d9020e000824505562d7c0f283b3109e02045668485010500ee000897d109626ac39080350116035c048809b109e079401d82b702a2156c16182c70e561c3204dc0010556008409882bb0b320d445c9403b800206e404080170076181406b884f03ca0d3c15482b7075e08bc04e844308c61a42048c00101ae0aac12281ad16be0ab442781e507661f24221839f0991022e00082ab006a06e445e807d00ce006c0908091025e022c3288097021201ac00f832519a219b4120806c80d7000403581e4812f0004039800103ca213c155824500d608b431887c90b3e33c421e81f30d762c1a048c001006a01f40dc8067117a02ac045c8db11da149c05f88f080cf1814040811d002e0cd40008081002e1814155897103ca29e40e085c3074a0fbc22e80670bd900ee00082ab0c0a152c11185c1007608a40fd8ad9004a0e944b8806d04c5020600082ab0c0a091408d834880fb00041558245035a2d7c42781e507660bb426482e102a901d618387471802087433d896880d7008c2e085f7045a3342033c6a10215010e01b8042806b029c6a6803480a7000426680a8806b23bc01a88f6807b00040d682ad06d22e4c155824516be2cfc2cc8001035a0bb411681f3007a09fa01ac8bd00ce0004368884d10be206c2d780c710a6255442589ab006a23b41bb808b00a60aac02f823711b624d444b8001109616bc42683771036217c063874702b6040a033c6d1109a206c0458377109626ac2d7885f018e214c4aa803500a60f6c0d688ed055a018c00083db035a0ab41b482ab00be1664117822d00660b1c067406386662e4c388855b01cd017e00080d705560b4c09e40538da2213440d85af10be031c4258ae10dea339c184807b07221d1c0fb80dc8087145c09d402b80be000442f824502020aac02983db16ce140c02186f5122a24144878309060e0f64295802a80a70004122805280bf000412288c911220504461805390e621440078a8a8087000442f881b02020df448d8907018e00d201bc2570001006619983b4802b0cdc5b74005963a1bcc28e88de800300141a98000800b00540028001115a0064150800a8033001414e83470b46002411b857706e603f4076810d040e004c5ab83b6802b002c0008005068e168c00488ad053a0a8c15082370aee0bfc07e810d0026220c07c888700ce2212009c237146e093c17780968003002c4568001000a0a8c150887f046e16540658133172600dc24086070026134423085ab0b161aaa000c00b115a0014151887f00020014150810100a60054021801901c6243447483bf123602042db8b8e8033017c126833b11b623b4053810114b2149c3fa885f105602bc03a86f70376099c25784b311e2233422b86b109220e4c00c8629029e2cda021c005053a0a84000801500a6048402186510b82181c11b833b057e33c40438129057202940d485ee8087000400a80050542014c0a24015800a0a8400080530202010c00a80e3121a23a409683bf123602042db87830ebe218c3f986f704ce12ba00ac0a7000a0a840d5809b032600040f6804303ae062400a83cf00a6181c11b8101053a01ac126833b11b60dfc03e80af102221bc03181bf07a501f617a82db0972031404f82f080eb217c59186f680d70404092882510de23b463088bd0c461eb43ab87d911e2236c2db8601154a0dec2c2404391ee029c15080530542181c080804305a2236c035851d015e21bc06188ec80d702c411440438202010a031c3cd0a2e0e12029c05300bf0404053804382721b3a000c005002623dc08086cf109a029c00088ef07b62d9c12840018d9e213400086cf117a010c03588ec80b7017418485230ded00fe03586ce806b217c5ed826c8053145c46f400780220242002c00b014e001445685a3001204e436a4005801623dc456813f00be001c0538721006a1b4c4268005015e236a002c0a70e42001410f86d3109626ac429895505a201f419f821f025617043288029007e01d452f403580be00d4053872100b500d601a80a7027e001c00280b3000a0b4439086d310a6212c4aa89ab00fa17043288cf10052018c10a86310ab60b5c20282848167039405a8237097202dc2a68131024e02ca05bc0e5109e00940bc81b2816708dc30380e5006604442408b4905c502be3fa8277132d01d6243868f015e19ba031ccf1006607641178063109e032202dc05b11b500d60538007000a04fc02f8035000e0cfc002821f02561c8430280750da6213442f89b119920bfc31d8371055208d424f871f016e05fc1d285f480eb01d446d40358c0a00d4390807505a2236c28e80bb01ca1a6c11b843b097218ec427867301660ed20a5c30706123002088c84f0c0e081c2e08670817f1c844be8ae1156a))) (q (q (ReplayFast.packedGroup 6 0x15c00b800f013a0064012401d8002003c00b808d008223dc00dc721012a236a00bc001002a003c009829d01ae026c00e80570e42005c367884d1096206c42f89ab0042006c013884f03ca1aac15b8673162a0542013c00101ae014402f802a8043004c14e801d013a009404e84a50b0200f409a8b670a06018437a40178026005414e800f003a015c00b802700360084012c89d054a221200dc001003a026c122822f046a006c1ac8025005e0d5c1b3803304961fe40c04021800200dc39080270d9e213440d884b1356217c3fa82450b02004c14e805f05a61bcc37a851301c20bfc010836d03ee14bc199834317261c3c00d804b16ce021436d80c70fce03c4152824300c9009e00082ad035a133402984c3098a0eb4687401d8002035c099882d0036169c15b835912e208d4013401b85860fb200cc721117a1b3c42688531096217c4aa89ab00b50056007801911ee00040dc823700be006c0008721037208dc02f80d7048a08c420b88bd0d9e2134425885f13561bd404c801505fe0c1c3a389c3053e0ccc4b486730cf606c4478401b8e42006a00cc00f11ee0004009829d037208dc02f80d70e42018c00c86cf109a217c37986f50a260bfc0a88067053d006621d869b0ce60074289801901dd0076000843b0ce61a6c02e8049003a10d4035829f06ca2e4a035c05d00920bfc37a885d13560e6c386402b8e422134425885f13561bd417f802a803b026c00e406785862e4a031c0010e4206e411b805f048a160425282310d9e105c426885f0de61bd403d830703ce0644460405d800208dc09981e9020e0adc4b84057914a0a94446402b8d5a31441b64021964a018200ec1c50001006e3678721109a214c425885f12aa26ac3798cc90a4622ec02e88e0801f23dc007810111da1b3c4f88042801f23dc000800f0202004c14e801d0b9a01f4367884d10be006c0528109117a00ac478807f004200d615288968057000411182450ca217040358ad9064a11dc13e803500d9006e0008101001e007403e80670d9e048400d85cd00260a7404681f900e6025c0f28417117a23b4010c84d109626ac42f810117b61eb4010855f1aae01d2010c84b1356067c386852708a50076007810100261b3c42688531096217c4aa89ab003a029445e80a9054a0a0444e401d91da003c08086cf109a214c4aa884b135600ac4f88013053a22f4044801d0042008c32a822d00ae1ae454c83c319e22f9404381a680af000432a8023048a2c1c67883df0cfa00c402b401d800209144b8801d04820a5402b85bd02e20eea02bc0011726085c0f7878f0bd10076000897100ae1aec131801d03e5015e0008245160e33c402b86bf0145015e0008971003a07cc031819705060a4c10982488057000442f8101035a00ac1c183010d720bfc4b8894b0dea18ec1e18134801f23b447b8001037208dc0808013053a02ac00788bd0d9e022402b80210046195411680af0d72044c66840af800209140fa80b10d0a19f202bc001009209144b880af04820a5402b8b9304c60dac13a80eb021e059a058c117028e015e000824503ea045c02b81ee8113212c4d5884d10be04046308088815f00044b8884b135627c400e81f304c602ba00ec0370a26036c074801d037902be000806305f62e1c4e5400f8002091406f823105da003c08a8155052e2de40f9400f8002091411882ed01be08dc1d684c9016209e40d78193015e003a058c00101be091411882ed075a132417380af85ba07ca055c0370336004c04682a70f6a1eec3678781109a212c42a885f1356205445e87ad17b6048c4fc86230ea501d637980750ded02a63d6885f17b6221463081ce814b226c152888281130f6c0808bdb0a061bd408f86dd0a560c1c3d68747171a022204fc001099213142f583ab03c10266291809e811319ec38740298a3a00a2024c001044605b402440858002230c1be88c0800b2754002405980020ec403b84d51662132c03881430b160162041c0010582152c03882450d96046c362404f815a27fc0008077050e2a2a009c013014d00b60418066802700b41a9804f00260214016400781ea19040034085800206e42d1824505561b2c1a380ad077a062409b86d5189a214c3398955041d013e0168353002600b400082c10372071c0568a3704261b540cc8249109a167c18087f50111004e0168353002600b42d18b6707b6071c02786d5109a212c40d885f000a034c39388bd19ce25e446f889b07220e640b0851d091e037404f8746809f004c01689ed0002168c1ed81c71036217c00280d30e4e339c3eb808503f9004e36a8013009e1c9c01685a307b60d4c04c409f86121be204cc84d1036214c4aa85a30182241c4bc81570002091415586cb068e02b41808189077a17ec33981371899004e009802c809f013c0164091818e0c3a027c0010b460f6c0e3824505560d4c3688ae1109a145c40d885f120a315c4834013800227fc1a38353055609140fe8a21002608c406f8099009d022e08c80f2805b029c01688f68077024403e4035800209041e2402d917a00d401d808b013e000404582450556035c00b802d0002008400f8131064a0342016c00112fa212c4d5884d0fea022c00b80d705561c8442781e5005a10f40a8855b0e1a19cc35285eb14e2022602a899711b500b600081e5109e) (ReplayFast.packedGroup 4 0x360bd80008007000400281d30002003c0028d6501ee0b04123831304fa015400680d50202000a007c001000a3594046800d01aa0404367884d13e2004a006c00f000a02040064017909626ac4298955000a0b4446c88930282234a006c00102ea088c1608247062609f416286d7004609ec0a4806907520b741c3808f001a0f2a007c0a7000200dc00281d31aca0c4c04682d101aa0404367884d13e2206c42f80130a76033409a850316ce003c63640138202025400b88e8801f34041f180e10121001600783530032003c00e8013000a0a7400080ad077a007c0848198803f00040568347048a2d7c0f2884f076608841ad4019801e0d4c009801d000a003c00a80a5038e145c39385a30ad500160538001003a003c02681c7000a00a4056824500260a7451b8213049209ec17f804505d500160008005003a003c009829d00ee167c000807100b201dc4ff80ad0236006404185e90766027c2198387033200c41e54005814e000400e800f009a003c00f85a3026a003c0e380450009007e00e800f009e0002002c0050d9d0076000800f03fa003c0008245032a1b2c58383230065006e44a82a510f90066000824503ca007c1dd40178072010c46f401581b20a9407c400f814e005c00a8013003a015c00780350035003e00e80150026)) (q (ReplayFast.packedGroup 3 0x46002800f0006011c0134007800a00bc00e8019003600ec368803113e20274016803311da005c00886d110aa1dc440a885312aa213442f89f10086024c003891a803300bc002801d000a00a40078003004a006419d853b04922e1c1484031909626ac429895500060014168888d00de221a00dc003000a0b4400d80a111d100be002802f006100ce4528043113500c6007808f12960092017c005001e00ba014c33d03a200a2017c33b0179000612a800080570e9c000402984320002013c66d000100962f8800080470d54000402185ca000200fc31d000100764e2800080330aac000401380f20002007c3130001) (ReplayFast.packedGroup 2 0x2c00c80050012004400080e3005e000c04e80fa8007001c0008003005e001400e8015001e038c19d801f013a009c427808b004619cc0158104800f00ec0174001800200bc080809d002100060088007005e000c00282d10002015c04e80a5007e01f2000c00d0c0e000405c884f00260082003c007094a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h52 h58 h59 h61 h91 h96 h107 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),Z1879,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z475,Z4023,Z475,Z475⟩,(R Z1320 u122 122),(R u120 Z2045 120),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,Z2311,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z894 u66 66),(R u65 Z1673 65),Z2435,Z3473⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3783,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2712⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,Z1390,(R u121 Z2109 121),(R u120 Z2901 120)⟩,⟨⟨Z752,Z4167,Z752,Z752⟩,Z1517,Z2337,Z3265⟩,⟨(R Z975 u52 52),Z1720,(R Z2482 u128 128),Z3545⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3835,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2760⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,(R u96 Z1413 96),Z2161,(R u121 Z2943 121)⟩,⟨(R u1 Z811 1),(R u96 Z1564 96),Z2361,Z3339⟩,⟨(R Z1027 u5 5),(R u51 Z1749 51),(R u121 Z2519 121),Z3593⟩⟩,⟨⟨⟨Z437,Z3875,Z437,Z437⟩,Z1275,(R u71 Z1994 71),Z2788⟩,⟨⟨(R u6 Z653 6),Z4116,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),(R Z2270 u107 107),(R (R Z3100 u122 122) u128 128)⟩,⟨Z858,(R u96 Z1621 96),Z2392,Z3412⟩,⟨(R u6 Z1065 6),Z1837,Z2570,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3749,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1126 7),Z1884,Z2688⟩,⟨⟨(R u91 Z512 91),Z4029,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1358 91),(R u120 Z2054 120),(R u120 Z2840 120)⟩,⟨⟨(R u71 Z714 71),Z4144,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R Z2323 u125 125),Z3211⟩,⟨Z898,Z1693,(R Z2458 u44 44),Z3491⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3789,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1191 96),(R u6 Z1924 6),(R Z2726 u61 61)⟩,⟨⟨Z580,Z4051,Z580,Z580⟩,(R (R Z1400 u27 27) u32 32),Z2124,(R u120 Z2908 120)⟩,⟨(R u96 Z771 96),(R u96 Z1522 96),Z2342,Z3317⟩,⟨Z980,Z1725,(R Z2486 u128 128),Z3563⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3854,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2771⟩,⟨⟨(R Z627 u69 69),Z4089,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1418 96),(R Z2168 u122 122),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u65 Z828 65),(R u96 Z1569 96),Z2366,Z3373⟩,⟨Z1037,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u121 Z2532 121),Z3611⟩⟩,⟨⟨⟨Z450,Z3879,Z450,Z450⟩,Z1283,(R u71 Z2002 71),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z668 70),Z4122,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R Z2274 u107 107),Z3158⟩,⟨(R Z868 u2 2),(R u96 Z1630 96),Z2410,Z3424⟩,⟨(R u6 Z1076 6),Z1848,Z2579,Z3680⟩⟩⟩,⟨⟨⟨⟨Z161,Z3759,Z161,Z161⟩,(R u71 Z1142 71),Z1895,(R u120 Z2692 120)⟩,⟨⟨(R Z552 u44 44),Z4034,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1369 91),(R u57 Z2072 57),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z723 71),Z4150,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1505 u32 32),(R Z2328 u125 125),(R (R Z3234 u59 59) u61 61)⟩,⟨Z925,Z1701,Z2465,Z3510⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3810,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1200 96),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨(R Z601 u5 5),Z4056,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1405 91),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨(R u96 Z781 96),Z1532,Z2348,Z3321⟩,⟨Z999,Z1733,(R u57 Z2493 57),Z3569⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3861,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1974 7),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z638 6),Z4106,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2262,(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨(R u65 Z835 65),(R u91 Z1573 91),Z2371,Z3380⟩,⟨Z1045,(R (R Z1820 u44 44) u52 52),Z2548,Z3635⟩⟩,⟨⟨⟨Z457,Z3883,Z457,Z457⟩,(R Z1294 u58 58),Z2011,Z2804⟩,⟨⟨(R u70 Z676 70),(R (R Z4127 u43 43) u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2283,Z3178⟩,⟨Z876,(R (R u96 Z1637 96) u128 128),Z2418,Z3437⟩,⟨(R u70 Z1091 70),Z1852,(R Z2591 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3775,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1909 6),Z2704⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,(R u91 Z1373 91),(R u121 Z2096 121),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1511 96),Z2333,(R (R Z3259 u125 125) u128 128)⟩,⟨(R (R Z947 u67 67) u115 115),Z1710,Z2472,Z3519⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1216,(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,(R u91 Z1409 91),Z2148,(R u121 Z2936 121)⟩,⟨(R u1 Z795 1),(R (R Z1555 u27 27) u32 32),Z2357,Z3331⟩,⟨Z1003,(R Z1743 u66 66),(R u57 (R u51 Z2502 51) 57),Z3583⟩⟩,⟨⟨⟨Z428,Z3866,Z428,Z428⟩,Z1270,Z1979,Z2784⟩,⟨⟨(R u6 Z647 6),Z4112,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2266,Z3086⟩,⟨Z847,(R u91 Z1579 91),Z2381,Z3386⟩,⟨(R Z1054 u69 69),(R (R Z1825 u44 44) u52 52),(R (R Z2563 u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨Z466,Z4015,Z466,Z466⟩,Z1312,(R (R Z2035 u8 8) u56 56),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z688 7),Z4132,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R Z2301 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨Z884,(R u1 Z1647 1),(R Z2430 u107 107),Z3446⟩,⟨(R u70 Z1100 70),Z1869,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3742,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),Z1880,(R u120 Z2684 120)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z4024,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,(R Z1321 u122 122),Z2048,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2315,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z895 u66 66),(R u65 Z1676 65),Z2439,Z3477⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3784,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨Z577,Z4046,Z577,Z577⟩,Z1391,(R Z2112 u107 107),(R u120 Z2904 120)⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1518 96),Z2339,Z3267⟩,⟨(R Z976 u52 52),Z1721,Z2483,Z3546⟩⟩,⟨⟨⟨Z391,Z3837,Z391,Z391⟩,(R u57 Z1235 57),Z1952,Z2761⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,(R u96 Z1414 96),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨Z814,(R u96 (R u91 Z1565 91) 96),Z2362,Z3341⟩,⟨Z1032,(R u51 Z1752 51),(R u121 Z2522 121),Z3596⟩⟩,⟨⟨⟨Z440,Z3876,Z440,Z440⟩,Z1277,(R u71 Z1997 71),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R Z2271 u107 107),(R (R Z3101 u122 122) u128 128)⟩,⟨Z860,(R u96 Z1624 96),Z2396,Z3413⟩,⟨(R u6 Z1067 6),Z1839,Z2571,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z1886,Z2689⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4030,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u91 Z1365 91),(R Z2059 u72 72),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z717 71),Z4145,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,(R Z2325 u125 125),Z3231⟩,⟨(R u51 Z902 51),Z1695,(R Z2460 u44 44),Z3495⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3803,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u96 Z1194 96),(R u6 Z1925 6),Z2736⟩,⟨⟨Z590,Z4052,Z590,Z590⟩,(R u96 (R u91 Z1402 91) 96),Z2126,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u96 Z775 96),(R u96 Z1523 96),Z2343,Z3318⟩,⟨Z986,Z1727,(R Z2487 u128 128),Z3564⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1252 121),(R u7 Z1968 7),(R Z2775 u56 56)⟩,⟨⟨(R Z628 u69 69),Z4102,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1419 96),(R Z2169 u122 122),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z830 65),(R u96 Z1570 96),Z2367,Z3375⟩,⟨Z1039,(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2537 u115 115),Z3613⟩⟩,⟨⟨⟨Z451,Z3880,Z451,Z451⟩,(R Z1291 u58 58),(R u71 Z2003 71),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z670 70),(R (R Z4123 u43 43) u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2276,Z3172⟩,⟨Z872,(R u96 Z1634 96),Z2411,Z3427⟩,⟨(R u6 Z1077 6),Z1849,Z2583,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3760,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R Z2697 u115 115)⟩,⟨⟨(R Z553 u44 44),Z4036,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1370 91),(R u57 Z2074 57),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z726 71),Z4151,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1508 96),Z2329,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u91 Z926 91),Z1704,Z2466,Z3512⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3811,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u120 Z1202 120),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4058,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨(R u96 Z784 96),Z1534,Z2351,Z3323⟩,⟨Z1000,Z1736,(R u57 Z2496 57),Z3570⟩⟩,⟨⟨⟨Z417,Z3862,Z417,Z417⟩,(R u121 Z1260 121),(R u7 Z1976 7),(R u120 Z2781 120)⟩,⟨⟨(R u6 Z641 6),Z4108,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1429,Z2263,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨(R u65 Z837 65),Z1575,Z2372,Z3382⟩,⟨Z1048,(R Z1822 u52 52),Z2551,Z3641⟩⟩,⟨⟨⟨Z459,Z3884,Z459,Z459⟩,(R Z1295 u58 58),Z2016,Z2806⟩,⟨⟨(R u70 Z677 70),(R (R Z4129 u43 43) u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,Z2289,(R (R Z3179 u58 58) u61 61)⟩,⟨Z878,(R (R u96 Z1638 96) u128 128),Z2422,Z3441⟩,⟨(R u70 Z1093 70),Z1858,(R Z2592 u122 122),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3776,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2706⟩,⟨⟨Z566,Z4040,Z566,Z566⟩,(R u91 Z1374 91),(R u121 Z2098 121),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2334,(R (R Z3260 u125 125) u128 128)⟩,⟨Z951,(R Z1715 u2 2),Z2474,Z3521⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3823,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2753⟩,⟨⟨Z612,Z4079,Z612,Z612⟩,(R u91 Z1410 91),Z2150,(R u121 Z2937 121)⟩,⟨(R u1 Z798 1),(R u96 (R u91 Z1561 91) 96),Z2358,Z3333⟩,⟨Z1004,(R Z1744 u66 66),(R u57 (R u51 Z2503 51) 57),Z3586⟩⟩,⟨⟨⟨Z431,Z3868,Z431,Z431⟩,Z1271,(R u71 Z1988 71),Z2785⟩,⟨⟨(R u6 Z648 6),(R (R Z4113 u43 43) u107 107),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1439,Z2267,Z3087⟩,⟨Z849,(R u96 Z1615 96),Z2382,Z3388⟩,⟨(R Z1056 u69 69),Z1828,(R (R Z2565 u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4016,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1317 u122 122),(R (R Z2036 u8 8) u56 56),Z2820⟩,⟨⟨(R u7 Z694 7),Z4133,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),(R Z2302 u61 61),(R Z3184 u58 58)⟩,⟨Z886,(R u1 Z1653 1),(R Z2431 u107 107),Z3469⟩,⟨(R u70 Z1102 70),(R Z1874 u5 5),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1122 7),Z1881,(R u120 Z2685 120)⟩,⟨⟨(R u91 Z503 91),Z4025,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1355 91),(R u120 Z2049 120),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z704 7),Z4140,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2317,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z896 u66 66),(R u65 Z1684 65),Z2450,Z3483⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3786,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨Z578,Z4047,Z578,Z578⟩,Z1395,Z2117,(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z763 u8 8) u32 32),(R u96 Z1519 96),Z2340,Z3270⟩,⟨(R Z977 u52 52),Z1722,(R Z2484 u128 128),Z3547⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3839,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u91 Z1246 91) 121),Z1958,Z2762⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,Z1415,(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u65 Z821 65),(R u96 (R u91 Z1566 91) 96),Z2363,Z3351⟩,⟨Z1034,(R (R Z1768 u3 3) u43 43),(R u121 Z2523 121),Z3602⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3877,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1280,(R u71 Z1999 71),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z664 70),Z4120,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R Z2272 u107 107),(R Z3102 u122 122)⟩,⟨Z863,(R u96 Z1625 96),Z2398,Z3415⟩,⟨(R u6 Z1073 6),Z1842,Z2573,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),Z1890,(R u120 Z2690 120)⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,(R u91 Z1366 91),Z2064,Z2846⟩,⟨⟨(R u71 Z720 71),Z4146,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,(R Z2326 u125 125),(R (R Z3232 u59 59) u61 61)⟩,⟨(R u51 Z905 51),Z1696,(R Z2461 u44 44),Z3501⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3805,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 Z1196 120),Z1926,Z2742⟩,⟨⟨Z596,(R (R Z4053 u43 43) u107 107),Z596,Z596⟩,(R u91 Z1403 91),(R (R Z2138 u44 44) u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u96 Z777 96),Z1525,Z2345,Z3319⟩,⟨Z992,Z1730,Z2488,Z3566⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3859,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1971 7),(R Z2776 u56 56)⟩,⟨⟨Z633,(R (R Z4103 u43 43) u107 107),Z633,Z633⟩,(R u96 Z1420 96),Z2260,Z3052⟩,⟨(R u65 Z832 65),(R u91 Z1571 91),Z2368,Z3376⟩,⟨Z1041,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2541,Z3620⟩⟩,⟨⟨⟨Z453,Z3881,Z453,Z453⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2796⟩,⟨⟨(R u70 Z673 70),(R (R Z4124 u43 43) u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2278,Z3173⟩,⟨Z873,(R (R u96 Z1635 96) u128 128),Z2412,Z3433⟩,⟨(R u70 Z1086 70),Z1850,(R Z2588 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨Z187,Z3762,Z187,Z187⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2700⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R u91 Z1371 91),(R u57 Z2081 57),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z727 71),Z4152,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1509 96),Z2330,Z3257⟩,⟨(R u91 Z929 91),Z1705,Z2468,Z3514⟩⟩,⟨⟨⟨Z368,Z3813,Z368,Z368⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,(R u96 (R u91 Z1407 91) 96),Z2145,(R u57 Z2928 57)⟩,⟨(R Z787 u72 72),Z1549,Z2352,Z3325⟩,⟨Z1001,(R Z1741 u66 66),(R u57 Z2497 57),Z3581⟩⟩,⟨⟨⟨Z421,Z3863,Z421,Z421⟩,(R u121 Z1261 121),(R u7 Z1977 7),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z642 6),Z4110,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,Z2264,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨Z840,Z1576,Z2374,Z3384⟩,⟨(R Z1051 u69 69),(R (R Z1823 u44 44) u52 52),Z2560,Z3642⟩⟩,⟨⟨⟨Z460,Z3885,Z460,Z460⟩,Z1306,Z2022,(R u51 Z2817 51)⟩,⟨⟨(R u70 Z679 70),(R (R Z4130 u43 43) u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),(R Z2297 u61 61),(R (R Z3180 u58 58) u61 61)⟩,⟨Z880,(R (R u96 Z1639 96) u128 128),Z2424,Z3443⟩,⟨(R u70 Z1097 70),Z1860,(R Z2593 u122 122),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3778,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),(R u6 Z1914 6),Z2707⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,Z1375,(R u121 Z2100 121),(R u120 Z2897 120)⟩,⟨⟨Z739,Z4165,Z739,Z739⟩,Z1513,Z2335,(R (R Z3261 u125 125) u128 128)⟩,⟨Z954,(R Z1716 u2 2),Z2476,Z3522⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3830,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2758⟩,⟨⟨Z613,(R (R Z4080 u43 43) u107 107),Z613,Z613⟩,(R u91 Z1411 91),Z2154,(R u121 Z2938 121)⟩,⟨(R u1 Z802 1),(R u96 Z1562 96),Z2359,Z3335⟩,⟨Z1022,(R Z1745 u66 66),(R u57 Z2505 57),Z3589⟩⟩,⟨⟨⟨Z433,Z3873,Z433,Z433⟩,Z1272,(R u71 Z1991 71),Z2786⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2268,Z3098⟩,⟨Z854,(R u96 Z1616 96),Z2385,Z3390⟩,⟨Z1057,Z1833,(R (R Z2567 u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4021,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1318 u122 122),Z2038,Z2821⟩,⟨⟨(R u7 Z695 7),Z4135,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2304,Z3204⟩,⟨Z889,(R u1 Z1655 1),(R Z2433 u107 107),Z3470⟩,⟨(R u70 Z1103 70),(R Z1875 u5 5),(R (R u51 Z2617 51) u52 52),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3746,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1124 7),Z1883,(R u120 Z2686 120)⟩,⟨⟨(R u91 Z506 91),Z4027,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1356 91),(R u120 Z2051 120),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z706 7),Z4142,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2320,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z897 u66 66),Z1687,(R Z2456 u44 44),Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3787,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u6 Z1923 6),(R Z2725 u61 61)⟩,⟨⟨Z579,Z4049,Z579,Z579⟩,(R (R Z1396 u27 27) u32 32),Z2122,(R (R u120 Z2907 120) u128 128)⟩,⟨Z769,(R u96 Z1520 96),Z2341,Z3276⟩,⟨Z978,Z1724,(R Z2485 u128 128),Z3550⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2770⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,Z1416,(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨(R u65 Z824 65),(R u96 (R u91 Z1567 91) 96),Z2365,Z3372⟩,⟨Z1035,Z1773,(R u121 Z2531 121),Z3610⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3878,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1281,(R u71 Z2000 71),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z667 70),Z4121,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R Z2273 u107 107),(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z866 u2 2),(R u96 Z1627 96),(R Z2404 u43 43),Z3417⟩,⟨(R u6 Z1074 6),Z1847,Z2577,Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3758,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1139 71),Z1892,(R u120 Z2691 120)⟩,⟨⟨(R Z550 u44 44),Z4032,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1368 91),(R u57 Z2070 57),Z2847⟩,⟨⟨(R u71 Z721 71),Z4148,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1502 u32 32),(R Z2327 u125 125),(R (R Z3233 u59 59) u61 61)⟩,⟨(R (R Z919 u3 3) u27 27),Z1698,Z2463,Z3509⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3806,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1935 70),Z2745⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R u91 Z1404 91),(R (R Z2140 u44 44) u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨Z778,Z1526,Z2346,Z3320⟩,⟨Z998,Z1731,(R u57 (R u51 Z2490 51) 57),Z3568⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3860,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1973 7),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z635 6),Z4105,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2261,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u65 Z834 65),(R u91 Z1572 91),Z2369,Z3378⟩,⟨Z1043,Z1799,Z2547,Z3633⟩⟩,⟨⟨⟨Z454,Z3882,Z454,Z454⟩,(R Z1293 u58 58),Z2005,Z2797⟩,⟨⟨(R u70 Z674 70),(R (R Z4125 u43 43) u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2280,Z3174⟩,⟨Z875,(R (R u96 Z1636 96) u128 128),Z2416,Z3434⟩,⟨(R u70 Z1089 70),Z1851,(R Z2589 u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3763,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),Z1905,Z2701⟩,⟨⟨Z557,(R (R Z4038 u43 43) u107 107),Z557,Z557⟩,(R u91 Z1372 91),(R u57 Z2083 57),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1510 96),Z2332,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u91 Z935 91),Z1707,Z2470,Z3517⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,(R u96 (R u91 Z1408 91) 96),Z2147,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z792,Z1550,Z2356,Z3328⟩,⟨Z1002,(R Z1742 u66 66),(R u57 (R u51 Z2499 51) 57),Z3582⟩⟩,⟨⟨⟨Z424,Z3864,Z424,Z424⟩,Z1269,(R u7 Z1978 7),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z644 6),Z4111,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2265,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨Z845,(R u91 Z1578 91),Z2377,Z3385⟩,⟨(R Z1053 u69 69),(R (R Z1824 u44 44) u52 52),(R (R Z2562 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨Z463,Z3886,Z463,Z463⟩,Z1307,(R (R Z2034 u8 8) u56 56),(R u51 Z2818 51)⟩,⟨⟨Z686,(R (R Z4131 u43 43) u107 107),Z686,Z686⟩,(R Z1477 u125 125),(R Z2299 u61 61),(R (R Z3181 u58 58) u61 61)⟩,⟨Z882,(R u1 Z1644 1),(R Z2429 u107 107),Z3445⟩,⟨(R u70 Z1099 70),Z1866,(R u51 Z2607 51),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2710⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,Z1389,(R u121 Z2107 121),(R u120 Z2898 120)⟩,⟨⟨Z746,Z4166,Z746,Z746⟩,Z1516,Z2336,(R Z3263 u125 125)⟩,⟨(R Z973 u52 52),(R Z1717 u2 2),Z2479,Z3524⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3833,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2759⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,(R u96 Z1412 96),Z2158,(R u121 Z2942 121)⟩,⟨(R u1 Z804 1),(R u96 Z1563 96),Z2360,Z3337⟩,⟨(R Z1025 u5 5),Z1746,(R u57 Z2506 57),Z3591⟩⟩,⟨⟨⟨Z434,Z3874,Z434,Z434⟩,Z1274,(R u71 Z1993 71),Z2787⟩,⟨⟨(R u6 Z651 6),Z4115,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),Z2269,(R (R Z3099 u122 122) u128 128)⟩,⟨Z856,(R u96 Z1618 96),Z2390,Z3408⟩,⟨(R u6 Z1063 6),Z1836,Z2568,Z3658⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4022 u43 43) u107 107),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1319 u122 122),(R u120 Z2043 120),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2306,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z892 u66 66),(R u65 Z1670 65),(R Z2434 u107 107),Z3472⟩,⟨Z1105,(R Z1878 u5 5),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
