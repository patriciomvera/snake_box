import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2476265 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2056439) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 3424633) (lf 11745435815) (lf 11745435815)) (lf 12819341489) (lf 123709890977997)) (node (node (lf 1695889) (lf 140204310388959) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 12482723847) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 1153045214564843680)) (node (node (lf 711652314142883974) (lf 3277077) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579237) (lf 116559507521576) (lf 31339638579237) (lf 31339638579237)) (lf 14027448519) (lf 62129454227497)) (node (node (lf 12819095703) (lf 3195211) (lf 12819095703) (lf 12819095703)) (node (lf 34638576050203) (lf 138553766936676) (lf 34638576050203) (lf 34638576050203)) (lf 52232641470535) (lf 1080994217999302828))) (node (node (node (lf 1597603) (lf 2023655) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 3408255) (lf 57728185999397) (lf 57728185999397)) (lf 855787295642878112) (lf 8265136760400524181660)) (node (node (lf 1712273) (lf 17249067249) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 16643981319) (lf 7449600047) (lf 7449600047)) (lf 50033081294923) (lf 15504007331)) (node (node (lf 50031738740763) (lf 3375401) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 126455917625396) (lf 846776247694688404) (lf 846776247694688404)) (lf 123709085573325) (lf 132506789388457)) (node (node (lf 3422855203) (lf 3490135) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 51133398278219) (lf 8523735087))) (node (node (node (lf 1237127) (lf 17114816731) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 12080685108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 1187926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755211) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 5839151171) (lf 6644391979)) (node (node (lf 29139809902627) (lf 3424613) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 121510733373595) (lf 1974385))) (node (node (node (lf 1286277) (lf 1153060609606910172) (lf 1286277) (lf 1286277)) (node (lf 95669055742114) (lf 16107217008) (lf 95669055742114) (lf 95669055742114)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 117110136283283) (lf 3178765) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 17046839422) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 131407143526567)) (node (node (lf 14832345237) (lf 3522875) (lf 14832345237) (lf 14832345237)) (node (lf 12416622761) (lf 123159932829786) (lf 12416622761) (lf 12416622761)) (lf 6241820741) (lf 68727060930661)) (node (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 53332555816989) (lf 132507191877809)))) (node (node (node (node (lf 286739) (lf 2056419) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3539321) (lf 127005338427555) (lf 127005338427555)) (lf 12819308705) (lf 139103053766869)) (node (node (lf 1433759) (lf 9445881521099733975230) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 704519) (lf 12684992677) (lf 12684992677)) (lf 13356277897) (lf 827491)) (node (node (lf 84122774184073) (lf 3244315) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286629) (lf 125355600674856) (lf 33538930286629) (lf 33538930286629)) (lf 14966972619) (lf 132506789404901)) (node (node (lf 1318945) (lf 3457357) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839167513) (lf 7584211047))) (node (node (node (lf 172037) (lf 141303956300009) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 3539327) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1153025970560958624) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 17249050873) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 17046683655) (lf 12819243183) (lf 12819243183)) (lf 6107521091) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3522857) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416508055) (lf 139650057355316) (lf 12416508055) (lf 12416508055)) (lf 132506252353743) (lf 16712081641)) (node (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 12765570287955625001034) (lf 132507192058063))) (node (node (node (lf 9739988966106397196292) (lf 2072701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034123400) (lf 14228168788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 29139004465171) (lf 3326211) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 15033573472) (lf 11879702701) (lf 11879702701)) (lf 7315529805) (lf 1044961022799544484)) (node (node (lf 4093878293) (lf 3391797) (lf 4093878293) (lf 4093878293)) (node (lf 1405154423310975000) (lf 131955623329876) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 102157552558725185994768402) (lf 1630362445313294378)) (node (node (lf 55528357437477) (lf 3359079) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 122610245001371) (lf 13577312605488510992432))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 16912523388) (lf 3288703019) (lf 3288703019)) (lf 15369674949) (lf 12986944728738600452128)) (node (node (lf 117110136348821) (lf 3293453) (lf 117110136348821) (lf 117110136348821)) (node (lf 11289668610479358230546) (lf 116558433779736) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 4228128799) (lf 3309887) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 121510330785989) (lf 68727060930605)) (node (node (lf 8412526037914533249156) (lf 3457393) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564831) (lf 68725718605901) (lf 141303419314353)))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 3391869) (lf 1384489) (lf 1384489)) (lf 17248542881) (lf 123709890928845)) (node (node (lf 1187857) (lf 141304359002361) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 15033171975) (lf 1433647) (lf 1433647)) (lf 15637979273) (lf 6913024067)) (node (node (lf 101715094446217) (lf 3277089) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464594523139899412) (lf 138549740404776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 136905372803303)) (node (node (lf 15100813471) (lf 3342673) (lf 15100813471) (lf 15100813471)) (node (lf 103916399648923) (lf 139654083887216) (lf 103916399648923) (lf 103916399648923)) (lf 8120967253) (lf 62129856897103))) (node (node (node (lf 1220741) (lf 1153058410315186360) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 1187845) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 53332690034719)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 11274616849) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 16577257623) (lf 123157785346106) (lf 16577257623) (lf 16577257623)) (lf 16175079633) (lf 9150666052579048063144)) (node (node (lf 12013838499) (lf 3342685) (lf 12013838499) (lf 12013838499)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 140203773452495))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 3959791659) (lf 14630821978) (lf 3959791659) (lf 3959791659)) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 15436226662) (lf 16174686383) (lf 16174686383)) (lf 100344827939109294114947140) (lf 13208364209916567371846)) (node (node (lf 10805813403) (lf 3178809) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 14630469718) (lf 12416622745) (lf 12416622745)) (lf 14698569923) (lf 8389533805)) (node (node (lf 95119098552483) (lf 3506535) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 9224371956933029675162) (lf 13577312604388730732592))) (node (node (node (lf 385041) (lf 210015244632126) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 1105937) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 7822230220957885309060) (lf 3244303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 125354526933016) (lf 12148170899) (lf 12148170899)) (lf 7449747535) (lf 1908841)) (node (node (lf 6375858207) (lf 3195205) (lf 6375858207) (lf 6375858207)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (lf 990909030104334484) (lf 132507057823949)) (node (node (lf 56627600613411) (lf 3391859) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 53332555767837) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 16712130791) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 3506557) (lf 31339370061863) (lf 31339370061863)) (lf 17248526513) (lf 139103322218653)) (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 15435874311) (lf 3154468903) (lf 3154468903)) (lf 127556637982856) (lf 15504023779)) (node (node (lf 828750302635278472) (lf 3162407) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103915996881045) (lf 12080300084) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192781) (lf 136904835915945)) (node (node (lf 8264866511433774596240) (lf 3490133) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9224227824150620029082) (lf 1549291054145634328) (lf 8523735143))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 10201636888) (lf 128105521160359) (lf 128105521160359)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 12482723857) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119860593516738) (lf 128108474425541)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107986675349635222) (lf 136351925076026) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6107603027) (lf 7315677227)) (node (node (lf 15235080355) (lf 3490145) (lf 15235080355) (lf 15235080355)) (lf 16980091067) (lf 122610379350171) (lf 1080995317645164718))) (node (node (node (lf 630829) (lf 139105067180221) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 15301910628) (lf 96218878664867) (lf 96218878664867)) (lf 11953940565910645915652) (lf 1144037465621381278)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686377) (lf 16644186232) (lf 16174686377) (lf 16174686377)) (lf 15906480331) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (node (lf 2039993) (lf 16107044950) (lf 2039993) (lf 2039993)) (lf 5704933397) (lf 7315693645)) (node (node (lf 125905692565667) (lf 3391851) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 1810525) (lf 141303419363561))) (node (node (node (lf 647215) (lf 141304358887647) (lf 647215) (lf 647215)) (node (lf 90673421238059478307651620) (lf 11274616839) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12027736550504384708614) (lf 1153045214564942032)) (node (node (lf 87421443301523) (lf 3490067) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 138548666662936) (lf 12550824099) (lf 12550824099)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 14966595743) (lf 3211591) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399003) (lf 139653010145376) (lf 34638710399003) (lf 34638710399003)) (lf 120960574849172) (lf 139104127590605)) (node (node (lf 10847144907794593103878) (lf 3539315) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866527) (lf 68725718556701) (lf 811091))))) (node (node (node (node (node (lf 155655) (lf 2023651) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 3449251) (lf 127005338443943) (lf 127005338443943)) (lf 12819341473) (lf 139103322218715)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 1035941177349128326) (lf 1153045214430625952)) (node (node (lf 1253401) (lf 3277079) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 11274993704) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 66527500738601)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 139653278580836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12617996332616565440534) (lf 1135039063399170220))) (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57728186064937) (lf 3441023) (lf 57728186064937) (lf 57728186064937)) (lf 1153025970829459632) (lf 9298167940976811344028)) (node (node (lf 1204243) (lf 17249067233) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 16644104312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5167996995) (lf 1035953273856082082)) (node (node (lf 50031738707987) (lf 3408169) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 131953475846196) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595533) (lf 16712016101)) (node (node (lf 6644080675) (lf 3342681) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 51133398278171) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 17114816699) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 12482723845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 69825364418639)) (node (node (lf 7748434236364146507923) (lf 3227907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 14630469649) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3326257) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119913) (lf 123159530176596) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 1630363545496207434)) (node (node (lf 55528088969251) (lf 3457381) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 138003542139035) (lf 62129856946257))) (node (node (node (lf 1417349) (lf 1153060609606910140) (lf 1417349) (lf 1417349)) (node (lf 102266259734699) (lf 16643981317) (lf 102266259734699) (lf 102266259734699)) (lf 125908377182403) (lf 6510338129)) (node (node (lf 99516339658901) (lf 3195149) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 92369177608216) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3277117) (lf 14832607389) (lf 14832607389)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (lf 6241820693) (lf 62129722662989)) (node (node (lf 125906229502117) (lf 3375473) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 51133398294605) (lf 141303419347177)))) (node (node (node (node (lf 548883) (lf 2056403) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 3187075) (lf 15503515811) (lf 15503515811)) (lf 17248542905) (lf 121510733455517)) (node (node (lf 1695903) (lf 9445881521099197104318) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 1106006) (lf 15906218149) (lf 15906218149)) (lf 15638077639) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3277083) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 126455112319016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 136904835916005)) (node (node (lf 10625473221738958618640) (lf 3490127) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11584834533905444192282) (lf 139653412798566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8120967255) (lf 8523751535))) (node (node (node (lf 303109) (lf 136905775456441) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 57349) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153024871049330848) (lf 1826911)) (node (node (lf 3422773267) (lf 141304224686305) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 17046757502) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 59930430971941)) (node (node (lf 102815008792731) (lf 3162411) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819259543) (lf 116560715481146) (lf 12819259543) (lf 12819259543)) (lf 15101206733) (lf 136905372803241)) (node (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 12765570287955625000986) (lf 132507192058031))) (node (node (node (lf 11342651529) (lf 208915598770268) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034107016) (lf 704517) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849709) (lf 15301640209) (lf 132503030849709) (lf 132503030849709)) (lf 6241755205) (lf 1062975421309026468)) (node (node (lf 6241361941) (lf 3424565) (lf 6241361941) (lf 6241361941)) (node (lf 1405189058262794264) (lf 136353669906516) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14698586323) (lf 1630363544824922154)) (node (node (lf 55528894308389) (lf 3408231) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 138003676356763) (lf 111225344864161882050265136))) (node (node (node (lf 1679533) (lf 2089087) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 17046683653) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 123710025212113)) (node (node (lf 6641530511650192507012) (lf 3326221) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 10201251864) (lf 1482931) (lf 1482931)) (lf 5436465227) (lf 9076843046387410583718)) (node (node (lf 6375612447) (lf 3350935) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (lf 121510330785941) (lf 68726792429645)) (node (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2089151) (lf 68725718605853) (lf 132506789224625)))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 3416479) (lf 26940786663461) (lf 26940786663461)) (lf 12685090977) (lf 139103322218709)) (node (node (lf 139273) (lf 141304359002353) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 15033491552) (lf 3288719403) (lf 3288719403)) (lf 127557309087940) (lf 6913024035)) (node (node (lf 720660063086346376) (lf 3424547) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608667668) (lf 139649252048936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 16175145191)) (node (node (lf 10805813401) (lf 3227987) (lf 10805813401) (lf 10805813401)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 6510256153) (lf 62129856897071))) (node (node (node (lf 1351813) (lf 140754200477880) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 1089553) (lf 92919941079177) (lf 92919941079177)) (lf 5570601027) (lf 69825498701911)) (node (node (lf 10403094675) (lf 17249018097) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 11275477032) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 120407194820755) (lf 3326251) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096216887446) (lf 125356808634426) (lf 855785096216887446) (lf 855785096216887446)) (lf 8855446076609906966672) (lf 7449976907)) (node (node (lf 15235063971) (lf 3318163) (lf 15235063971) (lf 15235063971)) (lf 12685107381) (lf 122610379350227) (lf 140203773452463))) (node (node (node (lf 630801) (lf 1711436585126035516) (lf 630801) (lf 630801)) (node (lf 3959808043) (lf 15033171973) (lf 3959808043) (lf 3959808043)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 16107044881) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 10537361557) (lf 3211577) (lf 10537361557) (lf 10537361557)) (node (lf 16711622837) (lf 15033172054) (lf 16711622837) (lf 16711622837)) (lf 14698569875) (lf 7584194637)) (node (node (lf 99517145063587) (lf 3211625) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 9224371956933029609626) (lf 141303419363565))) (node (node (node (lf 647185) (lf 210015244501054) (lf 647185) (lf 647185)) (node (lf 4094042157) (lf 1187975) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 141302345474257)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 126454038577176) (lf 1532083) (lf 1532083)) (lf 5302214727) (lf 62129454243941)) (node (node (lf 10805829787) (lf 3227973) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 120960574963860) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 3424627) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 68725987057741) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 2040055) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 3539325) (lf 57728185999399) (lf 57728185999399)) (lf 17248526497) (lf 139103053717709)) (node (node (lf 1187977) (lf 141304358969569) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 15436144742) (lf 4228243499) (lf 4228243499)) (lf 127557309087880) (lf 15369789635)) (node (node (lf 828750302635262088) (lf 3211559) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163571364) (lf 119858847760436) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396644407632502292496) (lf 15638257833)) (node (node (lf 1335331) (lf 3408215) (lf 1335331) (lf 1335331)) (lf 9224227824150619963546) (lf 1794139) (lf 7449927759))) (node (node (node (lf 319495) (lf 17114833147) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 11274616837) (lf 128104984289445) (lf 128104984289445)) (lf 5570650179) (lf 69825364451415)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 14227767313) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 128108474425509)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1107989974287171734) (lf 138550948364346) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 5704933443) (lf 7315480619)) (node (node (lf 15235113123) (lf 3514795) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 121510733439179) (lf 1144046262788145326))) (node (node (node (lf 9887797121271134814212) (lf 139105067049149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 15435874309) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 1144036915530023070)) (node (node (lf 117108257235091) (lf 3211529) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 16912449553) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (node (lf 12416524441) (lf 16643981398) (lf 12416524441) (lf 12416524441)) (lf 51132995625029) (lf 7315693613)) (node (node (lf 125906229436579) (lf 3441003) (lf 125906229436579) (lf 125906229436579)) (lf 1432179320012783646) (lf 53332555817045) (lf 132507192074449))) (node (node (node (lf 9961593105864873607174) (lf 141304358887615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 11275395112) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 1013431976714698912)) (node (node (lf 10268893331) (lf 3178773) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 139648178307096) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 62129454243881)) (node (node (lf 10671579287) (lf 3227975) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487979) (lf 126459138850916) (lf 33539064487979) (lf 33539064487979)) (lf 6376054867) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 17114325167) (lf 105180088500219139439820828) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 2023635) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 3473785) (lf 15503532199) (lf 15503532199)) (lf 17248542909) (lf 123709890977949)) (node (node (lf 1433735) (lf 9445881521099734106334) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 14227767303) (lf 12685025453) (lf 12685025453)) (lf 14027382981) (lf 1859683)) (node (node (lf 2214797333) (lf 3162395) (lf 2214797333) (lf 2214797333)) (node (lf 33538661834773) (lf 119858042454056) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 66528037642281)) (node (node (lf 14966841503) (lf 3293515) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 131956831289446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6510272597) (lf 1135037413527748780))) (node (node (node (lf 1089541) (lf 8121032761) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 3473791) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153025970829459616) (lf 9298167940976811278492)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 16912449543) (lf 11879702699) (lf 11879702699)) (lf 6107537483) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3424553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308695) (lf 136351522422836) (lf 12819308695) (lf 12819308695)) (lf 15101206735) (lf 136904835899561)) (node (node (lf 2886000675) (lf 3359067) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 52232909905995) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 16846119099) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 12483338298) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 69825364418591)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 11216124826914660876304) (lf 14630920282) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3277107) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119897) (lf 125358553464916) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 1630363545496207402)) (node (node (lf 55528894275619) (lf 3506533) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 122610245066907) (lf 62129856913489))) (node (node (node (lf 1679493) (lf 1153060609606779068) (lf 1679493) (lf 1679493)) (node (lf 102266259726498) (lf 16644087928) (lf 102266259726498) (lf 102266259726498)) (lf 14295867589) (lf 53332689952801)) (node (node (lf 117108525703317) (lf 3244301) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 98966247473176) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 9076870068535266394310)) (node (node (lf 8117414157133615939732) (lf 3162431) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 126458467762266) (lf 16711622837) (lf 16711622837)) (lf 5704818709) (lf 62129722662957)) (node (node (lf 6641602578041397330052) (lf 3408241) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325179) (lf 68725718605909) (lf 132507057660081)))) (node (node (node (node (lf 548899) (lf 2056371) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 3219847) (lf 15503581351) (lf 15503581351)) (lf 12819243169) (lf 139103053766861)) (node (node (lf 1695919) (lf 9445881518900173848766) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 14630469639) (lf 15906349229) (lf 15906349229)) (lf 14027382921) (lf 6778806307)) (node (node (lf 88520954912905) (lf 3490077) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 131952670539816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 15638257893)) (node (node (lf 10805829785) (lf 3178833) (lf 10805829785) (lf 10805829785)) (node (lf 105016045559979) (lf 136355548954736) (lf 105016045559979) (lf 105016045559979)) (lf 6510272537) (lf 7584210991))) (node (node (node (lf 565253) (lf 141303956185273) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 1105925) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1597507) (lf 53332690034775)) (node (node (lf 5570256915) (lf 17249050865) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 10200743953) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819161239) (lf 12482953274) (lf 12819161239) (lf 12819161239)) (lf 16174948557) (lf 16175145129)) (node (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 12765570287955624935450) (lf 140203907735759))) (node (node (node (lf 6198790635083801870468) (lf 208915598770236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 1089622) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702697) (lf 15302008932) (lf 11879702697) (lf 11879702697)) (lf 7315497029) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3473717) (lf 6241624093) (lf 6241624093)) (node (lf 1515701) (lf 138552693194836) (lf 1515701) (lf 1515701)) (lf 14295916739) (lf 1941613)) (node (node (lf 55528894341157) (lf 3424615) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 9224371956933029675210) (lf 13577312605488510795824))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 17046741118) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3162383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 119856968712216) (lf 12550840499) (lf 12550840499)) (lf 5436465223) (lf 9076870068535266164902)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 12416524441) (lf 139652607492186) (lf 12416524441) (lf 12416524441)) (lf 121510330671253) (lf 68726792429613)) (node (node (lf 8412526040113757855876) (lf 3539313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325167) (lf 53332555767885) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 1126035161941164210) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 3441021) (lf 31338833174565) (lf 31338833174565)) (lf 17248526521) (lf 123709890928797)) (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 15301640199) (lf 3288719399) (lf 3288719399)) (lf 114362498449544) (lf 811075)) (node (node (lf 828750302635278484) (lf 3457315) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 132506789404841)) (node (node (lf 15100813469) (lf 3391829) (lf 15100813469) (lf 15100813469)) (node (lf 7010609527555859234970) (lf 139654620758136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8120868889) (lf 69826572574799))) (node (node (node (lf 1613957) (lf 136905708339384) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 1187973) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 12013707411) (lf 17249018081) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 12080021521) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3522861) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287270054) (lf 126456320278586) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1728595) (lf 7449976875)) (node (node (lf 11476983971) (lf 3342687) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 122610379350219) (lf 1144046262788341966))) (node (node (node (lf 368669) (lf 141304224768237) (lf 368669) (lf 368669)) (node (lf 3959775267) (lf 15033475168) (lf 3959775267) (lf 3959775267)) (lf 11953868503918561476612) (lf 140202699612319)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 16107315312) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 12684861595) (lf 3277113) (lf 12684861595) (lf 12684861595)) (node (lf 1515689) (lf 15301640278) (lf 1515689) (lf 1515689)) (lf 1744981) (lf 7584194605)) (node (node (lf 125905424130211) (lf 3228009) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 9224362949183415074970) (lf 132507192107217))) (node (node (node (lf 253959) (lf 1720444884026638398) (lf 253959) (lf 253959)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 12027664488512300269574) (lf 123709890896033)) (node (node (lf 47830836371475) (lf 3293455) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466531) (lf 131951596797976) (lf 1466531) (lf 1466531)) (lf 6375989323) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3342661) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 117112082825364) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 3473779) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 68725987057693) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 17114783975) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 3359103) (lf 31339370061861) (lf 31339370061861)) (lf 12416589985) (lf 139103053717661)) (node (node (lf 1319057) (lf 17249067257) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 16107044871) (lf 7449468971) (lf 7449468971)) (lf 127557309071496) (lf 15369789603)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 123157382692916) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396716465226540220432) (lf 136905372803301)) (node (node (lf 2617548835) (lf 3424599) (lf 2617548835) (lf 2617548835)) (lf 9224218816401005428890) (lf 52233044189259) (lf 7449927727))) (node (node (node (lf 581639) (lf 16980599003) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 11275378728) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688745) (lf 14228267092) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 130307766132933)) (node (node (lf 981886983818403986) (lf 3244337) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1107989973884518550) (lf 139650460008506) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 5704933395) (lf 7449894987)) (node (node (lf 8338730055520019054755) (lf 3375461) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 121510733439131) (lf 9372026984762097385646))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 15436128358) (lf 102815948431523) (lf 102815948431523)) (lf 14295802051) (lf 1843297)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 16912621692) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 135805324288167)) (node (node (lf 14832378013) (lf 3473723) (lf 14832378013) (lf 14832378013)) (node (lf 16711622825) (lf 16912449622) (lf 16711622825) (lf 16711622825)) (lf 51132995624981) (lf 8389501005)) (node (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (lf 1432213954964602910) (lf 53332555817037) (lf 132507192074417))) (node (node (node (lf 1302673) (lf 141304358756543) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 15503777987) (lf 1153045214564941984)) (node (node (lf 10671562903) (lf 3195157) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (lf 100949364644900102929465414) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3342663) (lf 12819095707) (lf 12819095707)) (node (lf 34638576115755) (lf 131956697071716) (lf 34638576115755) (lf 34638576115755)) (lf 5839151175) (lf 1135039063399366860)) (node (node (lf 11342766243) (lf 3375481) (lf 11342766243) (lf 11342766243)) (lf 17114325151) (lf 105181121517887267174711324) (lf 679987))))) (node (node (node (node (node (lf 548871) (lf 2023603) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 3506553) (lf 11745419427) (lf 11745419427)) (lf 12819308721) (lf 121510733455565)) (node (node (lf 1695879) (lf 9445881521099734106302) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 14228185172) (lf 15906250925) (lf 15906250925)) (lf 15637995717) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3195163) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 123156577386536) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 13282196226605860028456)) (node (node (lf 8191210140627843104918) (lf 3342667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 136354877866086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8120885333) (lf 1957999))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 3506559) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153025970829394080) (lf 9298154428528259072156)) (node (node (lf 1812111379) (lf 141304224751841) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 16912539772) (lf 11879702695) (lf 11879702695)) (lf 6107553867) (lf 57731139264549)) (node (node (lf 10404368998033204142098) (lf 3457321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16577454265) (lf 138550545711156) (lf 16577454265) (lf 16577454265)) (lf 16174948559) (lf 15638241449)) (node (node (lf 3422871587) (lf 3391835) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 52232909840411) (lf 140203907735783))) (node (node (node (lf 1122313) (lf 1144052860663316666) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 14227767301) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318524526761) (lf 15033171985) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 66524279021593) (lf 126458065109076) (lf 66524279021593) (lf 66524279021593)) (lf 6107586579) (lf 1630363545496010794)) (node (node (lf 29140078370853) (lf 3539301) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 138003676356811) (lf 13577312605488510992464))) (node (node (node (lf 1417373) (lf 1139548160517701820) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 16912449541) (lf 1417261) (lf 1417261)) (lf 15369609413) (lf 6510321745)) (node (node (lf 117110136316053) (lf 3260685) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 102264782405656) (lf 3959840787) (lf 3959840787)) (lf 8707854109071898132676) (lf 9076870068535266394278)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 131956025983066) (lf 101716973658265) (lf 101716973658265)) (lf 12544200348022960848916) (lf 68727060930637)) (node (node (lf 8412490009117514285188) (lf 3441009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564847) (lf 51133398294557) (lf 141303419314385)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 3375485) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542897) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 9408965512754617893054) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 14630838362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638077637) (lf 843875)) (node (node (lf 101715631349909) (lf 3211553) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 128108608659625)) (node (node (lf 123705863954585) (lf 3211601) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 138554572243056) (lf 105016045559963) (lf 105016045559963)) (lf 8120885273) (lf 69826572574823))) (node (node (node (lf 1122437) (lf 140754200477928) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 1089543) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 82814444134824463330082835) (lf 17249050849) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 10201735192) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 13134568226422340206628)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577454231) (lf 119859250413626) (lf 16577454231) (lf 16577454231)) (lf 132506252353741) (lf 16712016041)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 12765561280206010400794) (lf 140203907735727))) (node (node (node (lf 237585) (lf 208915598639164) (lf 237585) (lf 237585)) (node (lf 32438613270563) (lf 14630469637) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 140202833862863)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 15435874321) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 1892455)) (node (node (lf 85837127663781805736280084) (lf 3522869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416622761) (lf 139652204838996) (lf 12416622761) (lf 12416622761)) (lf 14295916691) (lf 7584194661)) (node (node (lf 88255274378863047984037892) (lf 3457383) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 8191345281055680184474) (lf 13577312605488242360368))) (node (node (node (lf 253969) (lf 210015244632158) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 1187847) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 123710025212065)) (node (node (lf 7822230220957683957892) (lf 3211535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 123155503644696) (lf 12148170915) (lf 12148170915)) (lf 6376005711) (lf 9076870067985174806694)) (node (node (lf 4228112407) (lf 3178821) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (lf 120960574963908) (lf 139104396091621)) (node (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 68725987057749) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 17114800375) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 3473789) (lf 57727112241189) (lf 57727112241189)) (lf 12685025441) (lf 139103322218701)) (node (node (lf 401425) (lf 17249067261) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 15301927012) (lf 4228259887) (lf 4228259887)) (lf 1044949476048404616) (lf 811043)) (node (node (lf 828746454143238280) (lf 3227941) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192783) (lf 16712016103)) (node (node (lf 15100813465) (lf 3424597) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029098) (lf 139654889193596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8120967193) (lf 69826572574767))) (node (node (node (lf 73735) (lf 1153058410315186360) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 10200743941) (lf 128104984289447) (lf 128104984289447)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 14161191059) (lf 17248952545) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 12080783412) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 130307766132963)) (node (node (lf 120409073868947) (lf 3457327) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974287270038) (lf 131953878499386) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 5839167571) (lf 7315677259)) (node (node (lf 12013854883) (lf 3473761) (lf 12013854883) (lf 12013854883)) (lf 12685107357) (lf 138003676373211) (lf 1144046262788341934))) (node (node (node (lf 630813) (lf 139105067180253) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 15301640197) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953940561512599404548) (lf 1008928926708908190)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686381) (lf 16643981329) (lf 16174686381) (lf 16174686381)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (node (lf 1515673) (lf 15435874390) (lf 1515673) (lf 1515673)) (lf 5704933445) (lf 8389501029)) (node (node (lf 99517413499043) (lf 3359083) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 9224371956382669815962) (lf 132507192107185))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 10201653272) (lf 7315234853) (lf 7315234853)) (lf 12027736546106338197510) (lf 141302345474209)) (node (node (lf 10256524826167014998022) (lf 3326223) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 136349643374616) (lf 1466515) (lf 1466515)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 12819112095) (lf 3162439) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 990909030104334484) (lf 139104396091565)) (node (node (lf 10846892702916925472774) (lf 3506547) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866543) (lf 68725718556749) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 2089207) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 3383707) (lf 57727649128485) (lf 57727649128485)) (lf 17248493729) (lf 9298167940976811344076)) (node (node (lf 1450129) (lf 141304358904033) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 16107233392) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 125356405981236) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448525) (lf 16175145189)) (node (node (lf 2885984291) (lf 3473751) (lf 2885984291) (lf 2885984291)) (lf 9224227823600260169882) (lf 52233044189211) (lf 8523735119))) (node (node (node (lf 1122439) (lf 16980598971) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 12080021509) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 704529) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 130307766132901)) (node (node (lf 1286173) (lf 3260721) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 14227783764) (lf 1515577) (lf 1515577)) (lf 6107619411) (lf 7449894955)) (node (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 138003542139083) (lf 1144045712428351662))) (node (node (node (lf 1679505) (lf 139104127525053) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 16107044869) (lf 102816082649251) (lf 102816082649251)) (lf 15369543875) (lf 6510338141)) (node (node (lf 117108525670547) (lf 3260681) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 17046683665) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3506491) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 17046683734) (lf 16711622809) (lf 16711622809)) (lf 46734814781461) (lf 8389500973)) (node (node (lf 125905692598437) (lf 3506539) (lf 125905692598437) (lf 125905692598437)) (lf 1564859) (lf 68725987057755) (lf 141303419363537))) (node (node (node (lf 1433745) (lf 140204578693311) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 9445746397716005126304)) (node (node (lf 10671546515) (lf 3227925) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286643) (lf 102265856147496) (lf 33538930286643) (lf 33538930286643)) (lf 14027448523) (lf 66528037642341)) (node (node (lf 14966579355) (lf 3162443) (lf 14966579355) (lf 14966579355)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (lf 6376054855) (lf 1135039063399366828)) (node (node (lf 127004935774371) (lf 3408249) (lf 127004935774371) (lf 127004935774371)) (lf 12819341497) (lf 123709890978005) (lf 203416228479026))))))
set_option maxRecDepth 524288 in
private def p2476265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4a6c6c20b0379362e2a088ba9b131d5c4294d878bde212a6c2c2eb0641360e175831a9b031a243ac84530d5935fe3ab884c9afb0d4c18f4bdb907e0e5a5ebc6890e9e1bfc35648bf941a22fa460c8c108a22f6a499cbd700f5232e49984ab1196261a6bdc74b0e8a130c2554d798e9a35de39687f69aeb027c04e8d6a9ae7033c18648e191c2016a6b8c3eb110d22f65dd8a00917722f445d4d6f942235b63ab884a9ad70fac2144d6981a20c326b3c25104aa16ac2d4811f024612a42528bcc92ff282c4bf4d65888213542364d63835a0ca418f4d618a961742637c8ad1abe31443ba8c6e9abf2194431861d19a535761878311067e0e842154cd58a5e33526adc3551ab308141244c51879a31426abc4df09b61b126aac7ab1aa708243734d5186aa0cd26a5cd4b1a9f185c3bc88609a9731e46a54d4d832a186433e4d4b90c2218c30c8c509a93221444483ef17f1351e272806d0c321e126a2c4e108d9350e3d587f49a832d543798b569a7734dc3bc877b1a7534fe34c86c89a7b34dc3bb87751a77275c0368d39879a219269bc86110c60f2c4eb4bd9907620f45ca862f16d1275e3078bd88b4b214c50788d713ae27bc3a185a50ffd34d61f5883b1111348e1b68d229a670f2418e4d3188fe1b92697c80f0ae9253e38986e691ab253c46a8826995b05742728cac9a5b0b642114d2b88be1b22694c7f705561fb2693c41b06353496175831e9a47065c08c4d218096046268fc4690af134763d386e69a370dac4194d199096345e6228a0e9a2b1b1442e856e9a271c8c41a4d1194062672687cc151379343652d8cdf14ad259e03d83db11e627844b34d0b8ea22132684c3d5183d32c62778cb09a0f0d846444d059082222262cc36118b1235646a8a089a070bb41d9831a936b26d447bc07b119623da680c3d5197d33fe40d883299fb0e9c1c24cfb99ce21ba67cc53f0c5a16aa67bc8d7143a33d63c5886e99e70d6441a4cf186a620d2677c137073d33b63b8806c99d70f24432492991aa24a2674c7a310dd2496501892499cf31144de4ce586ba338e397883499c326f43584cdf805a00ac61d4cdd8ede336e23486c499b31dd43bb815900d9335e3ba87f699ab1dc43fb4cd38eea32b2668c81f07d6317a667cbb9129533363c78ccb8d0e1b42664c6870da9331e34786d2998b1a1c3c786f30da5330e3ab86b2990b0f7c6424cc1840a1b9a651c2f307ea328a65fc63310e532f645a8cbb903630aa65cccaf124532de3d88884996b0acc0474cb38e2220ba658c4f110dd25265098948995f284c4df4cad8eee01b2624cbb70f1e3122655c729105d32a63cc86d6994f1844652c4650add233e4678a00920b282c4824ca390860e62650c79f10e1327e03d812711de241e5068906993b0bcc1dc839899371bc441a4c998ec21bcc6084c978d36153423184ad0899325620a8398992718cc648c79910dd323e6238872991b1e544374c8b87920d342124c8985b210a2643c3bf07313216179833699070d4c4194c818ade202c4304c7f88d601b2493c81b05d60d4c19b48d191a2249a63ec723105d31ee230856e98f31dec0364c7786de20c263ac94711ae28744374c73835e0982638c7a7110d31be30d886098db213c635c9ff18d3284c5084c67916a20ba632c3651061318e41e85d0989b1cbc6264c618c5e21ca62fc2eb069a0cda62ec5310d0130e661c892698b7078418d4c5985b210aa62bc47d17853156397883098a723544a74c51879601b24ccc9ff1426252418748d391a62662627c8a9106526565098994989b0da441a4c4b93862532624c871188f27f4622ca1f1439310e3b08a56988330544fe4c3f9402280c4f34c3d8bbe213a61dc6870d6130e64f58a04923b27ec48e4c37915230d61ac883098670e0c4abc8d712ad30c644b8860985f0b7c616c02b00520c3a615c359106530a638f8c2788d21272612c70b105d308e5018a2298430d94459883092f727ec4bd4c1f8f3221c260ec4690d952f965f28948983722c44174c198792218a60bc2df074e0c2a60aca1f1391304e270806c98231a1c3574c0f81c215ca606c3c500d92fbe26b8bee98170a4c12b4c0992fe282c4b74c078d921b1c271877300d92fe62878bf8980b1ecc287808e98071a243a787449803206440a4bff8d121d5c3a14bfd941e2fee50f89d697f30adc0474bf7902e22644424bf58d121d2a5f9c25f073d2fc63c48b7097df13644304bed90260e442e84beb8d3a20525f4c7ad112622125f3c9bf17cb284c4ff49cf93d6273a5dfcbbf001d2f8e0df86ca97c303141874bdf826e17424e1c8d113852f7646080cd17b722fc0074bcb801e07345e54bd98c1a01b25ebc8ef17ab016c5e9c8c111c52f463c486d2979f22f406688bb9176003a5e6c00f1797016c45d8a0b11c12f2637f86ae978f01ec28d8bc591da282c4c64bc39022201c5da4bc1896611325dfc07b117e28344774bbd91de01ea5ddc84b1773233c50a4bb78df2209a5dac2050dd52ece37f882697631bc45d7c4690d912eb60738574975707843644ba9968e1be45a44ba7973e2e96234856e97472e8c5bf8b870de62e325d1cba316f61be45be4ba38dea1bfc5c24ba196aa162c5b74b9f97362e7459f858b16852e762c8858716a52e6e5a58b5b0b0a2dd25ccc0310166054c09c807d00d9) (q (ReplayFast.packedGroup 6 0x388456a8cf700ba391e3948e469c4333dc56887890bb233dc5688add00ba399c7108acd0d0e1d847308e65089e2eee3568bbb1381398667b8ad10d0e017473386d11396284c5088e609ccf1bc47234e658142026c6e14e638de61ab2730c5d915ba017442587611ca9397e18b86c894e70bac18e405d95ba2334050809d00ba017c314868119ee2b44050809b14e602042ec889b11622b8456a8e5f159a1a1c3b086f31c1a212c2378a15092a280c22789c10d59397e391849d0936117c2414e5d85e60cf24cbca03132d33de38b8819105e22cc67b4e1f908a387a67bce5b1582044c2ec8e5d157a17fc44e8ac915ba2b543a88ae10c6633da72ece5b00be01742aa88b50c51396e56081130c06182456485851579396650189c09caf22744194de78d0e1bdc6f34e559c422b32706c761199a38344254e5381c20c72728c3d5084d393e17b81389c9b1a64725c2eb102939261ea887082272334050809d00ba017c08986210c4e22bc3404e439c862b62723c0a1013629cc040849b093a11742414e3d988e21ba089ce3d15b2044c3098e459592390e2c58ac09403209c5008a031446324271ece3d1975390640d8caa996720646594e3f8d0e1e3c611c7ff10de308c4f94e3d9152044a71dc6f3199a37744394e338c5e33d26e3cddd10dd35be38b883482272334050809d00ba017c31286810226267645a8ad88227044c560485d8e36356a089c85d159a017402f8625119a028404e8681022622dc56a8add0bb22b143b0884b142a280c4ce833f013614fc2c78aaf0232046c079856d092a11bc2c1863b1c65044e46680a1013a017402f86250d02217456285d91ade044c56c4d6f9c762b02089cd6f0de22334050809d00ba017c3128681158a2b7442e8acd013617646e388bd0ada2b5424d889f08de2b84560863b0a7e1d5c4258a15140626742c1858f01e6044c5574d6f919a028404e805d00be18943408ac515ba217456685d9158238ec6b78ad89c772b7456688b111362b5457087610c7633da6b7c82713fe284c6b74e3998d6209a71bc3d5066938d65078a1d943e28746f2c78b10e1217646680a1013a017402f885d0c4a1a046f28e3391462b826f2c85d00be01743138ac5158218ec6128de50de21c8c393886f15b22acc5118a031402209c6138343156d38863918c249bcb3094386871f15a21e3c56a485d90ba388456a871f1bc9388671088af1c6a2b84562805d00be2b243108c250de21c347198ad09c6b225c710c85d158a2334050809d00ba017c34086211c422b5471a8c249c43028404f8e209c6b1bc471a870d15a138d6050809d0d022b2471a8ae11c671e3c7194e35903e38ba719c0a1013618bc4378a2314062734234849508de37ca717c83b110938b651287cf1b9327ac4f44c2588d2028404d849c90bb38b442e8ad900fe02043dd87b9103a2244612485d9c5a38bc46680a1013a026c03f805d0102017c6e4885d0d021ee431084690e1a1272717c07f01021a643dc4dc99c5e2b447198dc9157938ce3868cda9c631c343624e2f810238b403f86cf0f7138b63b780a1013e017402f8e2d0d321c2436287f7115611a43104e2d8ede028404f807f01021efc4498e269c571a640f0870f0d9138a63a788f09c4f1c7c3fb48f18d121aba446c8f100f5222e44588011119389638486c49a6b207c69a4e238f0e1fca710c76f0fe534d644b8d34937326ec4dc4e1f85e6205270ec45d0ae9386e5fe87449c3311f42264e138ec21ab2708c01f026e369a707c7510f91233670788cd1b7e2b626e2c5d9109d36fe44e809f013a0fac1ac8428984f027404d858f155e039c6df48cd8bb2384456e8c2713fe23345088e131bf22b526bac3a7109d309e5608e1315aa383c6e28c27067e35d4336858b1591309e050809b1766209c6138acc9c2f17646fc4e139c1e22847078e13158138561fa88869c27027c04e83eb08520d641ab8ad90b1e2aba708cdc5010201f430486130cad383e6e2808100fa19642ff865a917b2ecc3b088bc984f1bc46134e0d982a283a705ca1d1c13287c4f14cf7909633dc5074e0785f20982702c0a101361bc4381849d08d22b32701cd17109d38064258dff9a2e21ba6e3c0a10136371a6fec7051bc2209a6fdccf511af287446b8a0f1bf31d444254df7925208ba6fac7891be71a3c3684df185e60e5a6f6c0c51bd937be07083209bdb113c2ba4deb9ba620526f4c1cb1821379e0e586b09bcb028404f87f510ba1fc26f1c74d0d59378667b89fc9bbf03441874ddd9446376e50189cc9bb31c5c4174dd786ae04626eac2eb073127be46b89ef0ffd374e00e801f0d45371655e8ac11b8a020403e805f00ba32ec3368659112218a26e8c3a1109d373e0e58c3a9b97372c5644dcd9122205c6154dcb8b0a2b026e4c5871581371e378849c9b8b161c56c4dc388de12526e0c0c1027536fe1a8811a864b044c192811a9b7b0d7c4194dbb99ea2b526dcc553027136de344874f0f1633ec3574db599ce1aba6d9cbe70d5d36c640f88149b5f20244008dad84161bba6d5c20b0dd536a641e860310c9369e25a85d69b4b20ec44988629b4720ec44988609b4320ec4304d9f8d4620526cec7990da1366e3c58d998c6621ba6cbc843110d36565dc8d7e9b27084c3e44d9190a62ee65dc89c09b070d4c6c14d8f8f32) (ReplayFast.packedGroup 6 0x16e4b5805a801f25ac007494392d6250a03dc9b300f5231e4d988c6930326cc4c248e793c2239a464c9e1119123164f088c4927f278449f48df93c2237a2a4c9fb0a91230e4fd88c292db27ec4ea491793f6245a47fc9fb11fd23764fd88dc92cb28344c0492d941a24b247eca0d11f9258650589649257282c49549199416246247aca0311e923ae50188ea92b3284c4f849459426269a49bca1312b124d650f89a484f325b413c491592da258227ec9bb09f9053e4dd814e815f26ec0574913937626aa486c9bb134113464f584d0854727ac15141ab93d606aa3ffc9f90ffd23e64fb87fe91eb27cc3ff48f393ea1ffa2a4c9930a9113f64c584fc89a3262426842e9928a0ba2151c937054509e649a8278835724540d548eb922606aa0a7c90d029d02be47c80ae80f723d403d48e791e601ea02dc8eb00b52396472805a9193239c02d400f9192003a463c8c7001d2316462800e9187230c0074deb8de63832687c6871a1d32b604e8cac817f02fc6f54e118aa638426a4c0451a9134f64568d3c974f208c5d34d6385ea358a654c68f19513c1641f88649d0f01147434e898e1a3a22781c72518ed3a4617a8e909dff0dcc6904e9390423bfa73dc8211d2539361ab8e7a990f0bb46434de9904239326aac6f71bd135363508d54993b22bc6a64c05907e32725f4c04518090b0e04b82c2858b025c162418b812a062a06ac02901a90b0604b82c0839f00ac0e741f7807607da0fcc03b03f111d601e847488f300f423c4477807a11da22bc02d08ad1156016845488b300b422c451b8132146a024c83b17d1009e01380488a3b026428e4bed901a2fb275fc27d1d7d3b064548ec09cf30d946814d45806a3512241c045090514ce050853281d700c407540ed806203b2077c03101dd0b6e04f82da809b00fc0264c0b84d2302a0ccc09d03312fe60228bf88203010408040f1806203c20f6c03303d9083e021820e88db00d423641eb806607aa0f3c03303cd07a601981e883cb00cc0f24331813a0cc2732c4d51cc939de73c8e769acb00d46b24f018e4a20d277fc2f31d253bf64678a231bc93bee28f84949df31e2c7244ef7832e1a0a77ac5110a061fd2779c7ef0a0a1fda760c83f1d8108de1ef82369de3143c3dd4eef980627764f589dc9ddb012c08d494b9406252a775c63b16813ba63a289ff13b3284c4ec4ee782a2109276ac81d1b2d23be40b8d9691c73b643cf807b11de28344718ed50ebe1d7402d4ee588be1132771c4670d993b860bf83989dbf14fc59f4cad90c632b443248ed91da01ea76ec28104c13b6e327888a9db317d476bc3af109d3b56426884b075e0eb42f9805a9da718dc43940cf819e0ebc1864ed182960c32474c05b136623a24f4c5df168126de4f489eb136d3b3e0bc84289d9b18bc2ef8dfa9d9706542134ec98d0e2d1245fc8bf001d3b1e2ef8df897a70b0402d8bd312753b1602d845511ca25ce4fd89729d870e841cb4971941a25c2760c3b910c53afe0d781ea9d7b09f41304ebb836e06d41cb4eb99b323ade70587c89d6b177c4254eb38ea233d4758cd17109928461d08a1314222132757c27d072d3ab667a8b489d5714ac33d4ea98c5e32425e2c51d178a01ea4e0c3a108450cc60b98151033108de198823710362d2c59f8b9f0b1e2ba44dfc04b1a450cc61aa823710362d2c59f8821066226fc3788ba905b2092402589c0937f08dc40d8b4b137e3a8e59f89c18b1e2ba24dfc9bf06aa08dc40d8a4901f6012c5cf8197084a3a8c08d49bf846e206c4df8b49116e2e7a4dfc237066226fc5a28c5b046e0cc440d8b4b167e20041aa82f314922e7c2c78ae90e4e03ec0cb804b0492046c20c80ef02a60e624dfc237103e2d3c4108b4706aa206c343878f16962cfc5cf858f115e2ba45a6804b0ec226fc666846f0afe21bc5118a25140627ac4e089e90d5a1f1c753c44f1393145424a49bf939627245098a1f137e278c35787c9037e0aec1204ea58e4a20c211bc23719ca2d2a704ce09139108de1aa82f3066a07f41008c85150e2af45248823167e2e7c2c78ae901f6012c73d81970046046c047847b0a4a126c11b84211d470ecc1db80ee9d43223c3c38cc69d3f14fc5a04e9d916e14c43fa4c5b86aa0bcc1d98c5a9d371f244268e9998d2279274bc4670d8933b63a687d08eff1dcc676477d8efa01ac3bf4deb818237aa4bbca0b12ed3a5635786b50d161152749c2050669273650189cd0da53a46105833c9d1f01a403387809d1b152c30488651ac23a2e2e6828d02aa2fbc0364e898d320cee23f86ea86670cec4038332998320846604dab8d4220846d54dc185e620541cb839d07e63702743c3f317f13a1630e861b00d93a0e30b861900d93a0620a8405066939fe40b8899105d39f618f831b02be03b273dc3e901fa0cda73cc841108a2cf273bcb6d10862cba73ac0350d9127c64f887fe9ce707543634cb5808632d272ec3f51cb939c63d783f7110d39be16787af0fe939b601880350ae939ae1fe88889ccf072c7338de89cd32a8c04748ed941623b2733cc4b0615399622084b49a1f1b4468786ac9cc300c40af8cd29c8700c401a857680bb017456c8ac10226390c56485ff0b0e2af2721c05d1c85396e30189038c122e7a07bc07b01ee23cc4f089029c430b7c1854cf79122205c717405d9cb6))) (q (q (ReplayFast.packedGroup 6 0x1fe42af86b088af10d422b4fbd87ae1e844384fbb8a7614f445d4fb981a22b8a7dbc54711853ed64a4830f018a25142b98fad0bb21fe42d54fb387b221ca7d8cacf153224ca7d7c96f08a93eb665789490d6237b418741ab93fe06ac5024fab8d2a15144ac41ab939e0b7c34789590a8e15147d486d30f3a22344618255038206aa7d4c1f303e22efa71ece3d104d3e9e36486c5051607927d2c343104d3e8e1d181c706153e864bf88e09f3f21bc67a8f838f322e1266ecf8319ba3e5c5cf4f9d99ea2dca7ccc95b1352359c1c14cdd9f0633747cbc723186b206c61a4f958e16206461a4c238d1e1e646114f91944221ba7c4c7870fd933767c18f91151e3374708cb9516be162c5bc4cdd9e9633745ad8b030686384451188cf104e1bc438286fd08d22d647cc8b569c2321bc67a879916b23e545ab4cdd9f123d2c7ce86851f2e288c4678e1116ea0d0c4138a7b0de233745b94e118b162b6453286850d1e2e1c54984690e1a34fc36287790516384474280e50af13e6e2a6846308993e5e7cd894512923e5c7cf858b16c13e7e1a18c2f10e60f5c1ec886f0ff2162c5488ac70d2a1a5c39e879f0b62223409188c29f3b3e747c4cf89160d3e7616f8f9b12b214fc5b0858b16d13e6e4ff8a211f2e0d0c4138a7b0b161bc437e8b7308d22dc47ccc76f0d321b127cbc86f19ea1e645c68b871f2b1dbc3848f938d32336a7c1cf4b1f062c7c5c18b5516c60b7c29f8ba116fe3e4c51188f50d1e2dec7bdc8191ef53e4e437881b06b220c467a879916fa1c445bd4f839eca32ec7c18f9196ee3e3e5c98f8d8b162d727c1cf4b1f062d6c5af8b0314962afc5448b1906861c0c7a281cb05be27fc4fe8caf12923114185887310de0e941d183d907ae1a243cf8f858d5e2ef43ac8bd49f072a3c7a582df1f061a247c28b6d149e2a345618b0516d2072c1a187031e8a27fc4fe8caf12923114357830b10e621bc3cf87590eb60e947c5c3d907ae24ca7c2c2df0a7e27bc4fe8f85172a3d145894f859f0a3e262c58b0e9f0f204419b4f8585be14fc4ac8a2110e60f5443789ef13fa3d145498ad914ca1e1c67a8799171a2e1c6378821101220341ab8337066a3c9c07d820b08fa01127a2c3431e893e0e16f8b0716c22dd429f83431eba3d127c0c7111061376640c8dd89eff048c5e64f7d99ea2c327bdc3591add3de65b78b550c5a2d8a4c4cac50036005c00c89889ebb3d744ff4f778d1e2dea7bac2df12b13dce34488f49ecb3d945cf4f71969a3dbe5bb858516b93db649a8bfb1ace1d127b5cb31165616145964f4f9e9e04927b4cb17163a161458c4f659eca2d0c59f858d1ec22ba27b3c69308ed03de1eb80f69ecb3d945a985931ec22baa7b2c5890b0a3d8e5778f6186e233fa7afc95914413d763448958801f003c4be4f5b96c216145a84f598d1e25624c1c8c313053d5e40f88889eab2c6c3168b189ea72d0c5a0862d167d3d464a3868913dd3d3e4838bbc9e9b1cf42d44f4b9e963d345b0863b16a53d36317863316a13d2e5bc8b5f0c5a2db25eccbd916e93d265ba85df16d13d1e281850d09353d164138ba10e063d0e5838f418b162c0a79fc5190a2e24ca79ecb5916ae1e243a24f3b81d20f1c18e4f3982fe04ea79bcb790bbe2db279acb830e062c4a799c17903313cc63bf806d1e5f11ac3654f2d85620ad40de4f2b84121bba661cb7f0d12330a794cd7f16fd3c9e38986e48973142425c4f258a1a120a6c7c68f1b1d3c6e78d8f238eae2e0a790cb9117163c7e3c487429e3b05fc09c4f1b9e2a2e0a78cc6a10d3e3c3278bc6890eae1ab278ac6890d593c4e3a8875716f939d60198e749e23022432c4f0f806600c418f4f0d810e020c32c4f0b83060402784c46509293c1e22e849495272a9c5494ebf8d3e1b92748c7010e0a2dfa733c31d06460bbc0f34e1194ca2b640364e0d96de165c5784aab952e2aac3b08d4b96de177c5b14d3d96a233362ef8b52954f2a8c5a9858f15dd284e5098aa71095321e2ba81610add3016178854f10292aae54b8aa7909a0e9c58e85df16352a8e2c5859715d52a7e0738114953727542c589f094e300741788a70952f35d44258761163d2a4e5ba8b5b0b1a2bda547cb1d1632162c5924a8b874e1d8453b8a87999e2132541c069027129fe02280430ddd287e0d78a1e94f71c144134a778396305a538c0e1145b0c7c18e828903cd284e509884a943f09f40f24a139662177c5974a0d839230424dbc669136e1f42505c6f71ccd280e4578d4a93f7211470849f9907a34f24fbc6f31999008e530802293e329344f849eb949227aa4f0ca6913c1275652a89d4937729944dd49b394da26ca4d5ca411355269e51c89a6934b29744d249a194b226824c9ca3d1325262e522898a931329444c449f590423a424f9c83f190d26161ef8c0492d728cc4c2403f805e00fa012c02512d5023e0198ebe809b00bc0264027812600dc013401b8036023a00cc019011d005e00b808e80472a7c01149f19516008a4f5ca8700452786553802293ab2a4c01149bb9546008a4d9caab004526ae53f8022934f29dc01149a59536008a4d0ca970045264e53d802293172a0c0114989951e008a4c2ca710045021604280228107020c0114045808a008a021c043004500fe01f802292d728b40114087810e008a020c0410045) (ReplayFast.packedGroup 6 0xe9c6ba884d0bb217cc619903d209e21cc5118a21129624dc616830d14ee0e1446480c5014e240406a85971f85413e32f8d7482833b6450a8a0f1296255c0a0504d9db2333c0674c9f8c6a18dc16f83a720662854507894b12ae31141868385070621c40638c9ea06718d431b82df074e35d442685f318662f545de87a110e2288c510894b126e40cc1c24c3385be30ca268c4d11e82412e65d8b0e89a332ec268504797722132821c71d1869134602f900320860d0c1eb83d905be0e9c5a58a6315422b5c8029047142a285c5078a191cb2252c6e48957188a26e443785710bb2134402b902111ee25d44c88cc30d4a072c18881470cd2147474887611d29330e5a58b7f1f8611a40628311037e1e2c3cc8b8d170e1c7c69f44d18bb20d0c5a583d707b2412c26845718a962e945bf81cb062203142b8844f198513468028ad715422b645328a630c0e182c036826709a1412e25d805906862d2c1a0900510de252c56b8aa115b229941eb83d907aa0b7c305806d2042239c23c89110622062c0e5866909920d0c19f8b7f1f8603141888221043a412c33487d103122e3416b8428a0972b5c5508ad914ca298c28a8f3f171a1dfc38f904985ae1fda823cb4b0a960e9c6ba85d9207141160e38310a08732ec001504186b22f1640d8d1289471e7c476445987ae0f6431a886d111a2ef44618bd509461d7434a87428007000c21dcad70193162c55f4003874e0b7c0018a1512960c340628e21038206fc53b8c2d143226e45078c45142e277446783d707b23f0c413858b08b21c1402b85f50192051c544843b0cd232c45e2443b919e209c378858b0c6a21b444688c30d2a23d421d87430e9a2e7c5aa903f88d21b327e1cb4b16fe152c5d3c4690ae911662c58a89074e28544a58a7705be0c347d18c2d143226e45078c4512ae285c1eb83d908b217cc32f84d197aa3f0c43744598b2e0f5c1ec845917aa243c5de818b0c6a32c433444598b2e0f5c1ec82df074e1164437879f08f3239c48080d50152029c47a873f071111662cb83d707b20b7c1d386350cc6239c47b890112ea03543ae800b0152029c22c88f507121d04268400387ae0f6416f83a71aea3b6442685d90be640f45d3894b119e30b47d1830d17aa232406289791202197c333903f0b2e035400580a911ea000c23c8bbca07f2d2c27ec54b0ae511e6413858b0dfa11e4471873710de13f4513503d874e2b5c55d8fe50a962e945655039974a3ca25d3cba7207640e42c58a62a077162c5505039944636641eb83d911c540de7108fa303822f325d3cd750bb20e9c59f8b5b0a963f945d38b54a06b118c2b7503385be3e8c18688c9014e242c09350318b0a2d7a817c7230d9140b616f8a15141e23d44ab873f070540ae066831098673e8c1378c33128d408e069831099bb273c47948378e5220da02fc37519ba017c5208ab7164e408c58b8fcd907a182443088650a963f32811d02319762c92814c8190ddd409e34c86c6a04b18cc58c50238b222c72810c79f10dd230680e89ef0d620b94460501d8d1a1a2c45f405f99ba0dd402f8b77159240747e78b42a03b4074583501f8d321e645b8501d907a2b2452a82df1a762dbc0e589f91a6e2dcc3a687010d121abc4de89ef0a6e2d4a80dc78b16e5406629d853d117d03de1ec80f6a02f14dc5ae405fa006017a80ac53716bd404e0e58f519ea20c3a808c689201f27bc4de86aea01b0bd417b89b2a0171e645c350098f162e32801ccbb2005401e0498097045d40163198b5aa00715545cf5001907a299456c8d3b16fd3ffe1d088649a6f20f469b4ffd8f162df27fdc1ef1b1d3fe641e860f1a713fde1b888389feb16145264ff38f921f1c15e8f3e9fe314ec34a88f49fdf18cc5814fed8a6e23d27f5c2df074a034c186405f99ba32ec02f8f8e9fd305e42134fe78036005c0214fe38c662d720a0c30d02820e12261c74509861d2a7ecc78714d233d43cc8fd9171e2e2406f86990e12208437386c90416118c0214fdd88d215da7eccadd14d233d43cc8b8f17121dfc7e9c6990e121b1a02fc83d00be29b45708b13169e2e54304834310ca0e847f28d3b1705017e02f8fd29f0b1d8c28c87c69d1b1a243ac87449b6f1a243d08f849733062c334405f907a152c3048e431fb2017c1a18ad91d1634ec4fc862b16fe2e340e58e911b6d017e41e860910ca2184146854b1c860dd47ee8dbb0c563a346b085cd00be02045cc8e650aed36ee7ec883d0c1221941d088610a96390c7f18fe51fce34ec3b78dba9fcf152c3048e43159a27e467a8b7c9fcb072c38188d591aa38827f1c54b0c12390c56c89f91fc333d45c64fdf83961ad27eec83d0c1221941d0854b05be3f6e7eb8a229fb320f4304886510c2152c721837515663f3674583cd18a22fbc27185d51f9a15da7ebc94b13630c3406285728bfb016c4d885fc9fa72c047e98fd58c662cfa64fc29d193d3a2e41e886510c23a2c2e84fd394922af441e8fd31a762d127e9ca49157a072c4fc8b490e0236da7e8c5091cc93f3e41e860910ca2184146854b1c863a347e5815f00da2fbc2ea8fcd81663c727e5c54b0c1215ca7e4c70d1a7d3f1e320863f1f563ef634b88bf1f7a2ef27e2c86f07b20f5c7e1c79f177917c63818f5d104d17b62f885ed17a93f061a18fa385be3e8a7dfc30f0abf)) (q (ReplayFast.packedGroup 6 0xc6194d158aaa0e9c7f282df10e6000c82885df1aea28544a588cf182e0c340df80c51e8902960038f631446233c0528b77160e2dd41a188270e0a22b45b940a5814a2e7a67fc55305ee2052052c0a50c6634545ad40a59ec6029468a8b9316d233fc5c382df184614fc5ad4f198e121a643b786c699ff41540038b5b14422da429f8af705be256478c8cfe9f1f17848364f198a9e15344dd8813100a2b641ab8e4d04160cd41f380191d12390e3448b7e99ff288416f89590d0a1a245bf870d19fd34567c68f411ec6288c46780070686209c2c5870520b533fe2348d14814b3e3c0038f6319fe2c3c4568b8d20aa2bdc304854b144639640528b870df6373e2b78ba5089e373c5bf40a59042152c3048e43107a3c642b9856f014a173406d845d0d42021c7324f199042390c2b980a501b63c622fec4cf0bf933fe7a08a23119e165c2a586091c8620f416f83431fae209c1d087030e0a15cc2b7886719fe03942348e0519a62df27b1cb9f1ec62ddc7ce8f4b06ea18ac8328b769f3b3e74003506d823e16aa833c5ab098216c27b1c00720ce41b47b140a5902a15bc17b82f508ba26ea005c0d50016029423b8582a0db41b47c650778f322e226dbc79f1b6d3f66062830f037e072c7ec8b80a0eb05fc2ea4b999e7e2e62839c1cb0d0e3eb2838c18b11ce2442837ce650ba941b6833800719ea162c82d506b840e0cd2834c153016603aa833c633173e2d7431583751e9641962a5883d0c1215bc831c5731ac21734830c153016604e482fc44109aa022c25a4ed185be3b4282ec78b16cd416e4568b589b6f072c3818db6a0a7414c5ba4f9d915a3e72829cb9d16853f8664f8fe1098e2f52825c64316a53b461d28ed0a00740ec5444fe190da327c3e384cf17a93d9e3c58b489ecb07041874d7385be0e946b94f63972622b47f04cff95f222b457a40079976001a64fc3d907ae2ef255bc76d1419001e0038a8e8a932adc00b801b003226aa07bc757163d017e1ec83d7177a1d745ea400780be001c07b85488b3f209c37886fd203e2e2a2a4cb1320062c4c79b8d75142a252c5bc8a77170615247cb8b948a93162c5af40f78b3e0cfc07b8f43193d03de2cf800700be0d0c1a080f71ec640f42a48b6881ef167c1a083431ec632ec07b45499ec22bb207bc59f06860d0402f80070a920f5c1ec82df16d23d245318aa115ae35d450a8a0f1a2224d4622886f16b614fc47a85a90b5613dc21e8123177a223407b88bf12f63d9c2c1473d8a721cf24f4c5ef13d1167e2cf8f432095284e29c80cd11ea16a40d18cfe8b3f001c16f805f074e3d945b090531426251c6298957188a286c1c288730b3e35d2509d05320ae0e9c7108fa314ee06fc0e08b6f20ba2d845638a5315220b7c1d38375142635d43a684cf0bd623947a58b5310e614fc5118a2111ea24dc34283850d8e048c38588c30d222dc282bcb6105be0e9c5ba8fe516de2e7c82e8d7520b6251c4ab9056a0bb283c6228f4b10e5416e1d382df061a031471081bf06ea284c6ba874d0bb2416441386f10ae6203c363505993fe27f449b9057988a0e142cf8872a0a732ec7edc3a706ea2dd47f28b6f173e3f6c6298a1b1412284c413874d0de21bf47c98b709fb70e9c5ba8fe516de2e7c71081bf1fb6285446788270de21bf45b8901f88d234fa7edc3a71c4206fc16f830d1f462dd47f28b6f16c20f5c1ec8ac714a62a441ba8a131aea1d3426785eb17aa2ef431f901f1fb63eac81b501f93fe2884413886f0de2407c3634fdb926e3f6a7b2c00700be32ec7b282df074e41442ef8d75142a283c4a588cf126a3114710830d14ee06fc0628f4520a62dfa82ac1031525414e317886f174e14d439e4f45904e162c3789053101e2ebc7a25053974e2d52828cb69209f162c5a8503d8bbe18bc6ba8d1710e51cf62d4873d11e933fe27b843d177d001e0038b1319fe400e1a18341172a3d8457d4cffa006001c5a7854b16260b7c02f83a719fe28544a5830d14ee2e0c0628ba7169d33fe5a78b130a9613445ca83a71aea33fc4a689c3169e17642b7844f174a37645c18de7171540ce34386f70d6133fe2ec89b185be26c2268cb4f05be0e9c7f28b8319fe0e9c7f28b8309a22d3a7edc0a701520e2439c8958800f400c02f8007160e2d0c2a58fdb06860d047b1cf6316e93f6e4848cbb16e93f0e2fd88c9135d24265a182df074e3f945b7890919ff28544a5830d018a2e9a484cb43074e3f945b784d19aea17645d24007a006017c268800712120cfc7a08c9f99fe2c3a484ca3b15620b7c1d381411fde21cc5118a21129631a449b8e211aea0e0c135819f0be623fe472891704df35fc0e7400785be0e9c7b2800706860d042a48873144628844a58937070a0e0c63482df074e35d476c884d0bb217cc1378cbb0a96298c56b88e511fe2e945bf81cb0622029c06a473f803226ea2a4ccbb2009001e7b2854b0b360b7c1d381411f862854507894b12ae3114616830d070a0e0c65f887110e6029c31b8127121223fc06a873f11ea15240038abf193d3f0e16f83a71aea17647e18fdb10e53f0e3198a4b157e18cc0a08a892065050616f83a7028130ce2cd82df074e30cc50a8a0f1296255c6228c2d061a0e141c18cbf10e221cc0538637024e242447f80d50e7e23d42a48007193e165c56b4c3385be) (ReplayFast.packedGroup 6 0x3cfc00585df141e311443782df142a24d439e8eac80173cfc5078c4510de30ec79f8a19137224445078c4510de255c50a8d11129624941eb83d9074e0b7c02b805500b2071c2b88147001603342c28457193e23dc4469071120e264446e891d0cd2049c013851d07121e3c15f87c5049e07e411444578f2a2d62005c3d707b2002a0a3c3d707b217bc005cb490f2a1e3c64f88f711fa25f406a8b3f0a86002a02bcf3f143226e44888a0f188a21bc16f83a7142a252c64d8f451d5a051c02b80d3062207040e5818b1ec6327a0c5c99712e2406447a84570acd051e43782df074e252c64d83d707b2051c0e58311019a156447a901d121e327c0c584f10cd1051e7b181471e993d162fa8f4492232aec2f789109ec71e547a6cbc516f93d162f985ef1f161e545a44f3f874e35d442685ef1692206c3b08d13168938ee1d382df068238d450a8a0f1296311418680d11d5938d61d38e339aea2aae42685ef0ea22d22484c54b1e9510f60018105000e10f47a588b31556242432f8e351ae935ce10e87ce955718cc2a5835916b22a245558d75142a39643a8863310361aac6898b571aaa2d5269ec2bf0ed21f2264dc02900560c42619c6f11737206c41a4aab8c66292c33085f50be62afc4368635193e3e2c5cd82bf0ed225346e487cc921318cc5ac443d820a000c484843d06b230cc5108c69178a2aaa619ccf50879244604c80950cd110f60038003020a242421e88b3153a2bd45b383710bbe35d45078c45122110f6459843d19ea28846348d750b1a34f221ec2df068241345b385df207a35d45078c4510360d6421e886e9213000c00388b3020a0e9c2a589091866288c510894b1bb631a46ba85d9193634561d38d0a9987026479f4c9b85be2bd41b88573018a0c341888221042a072c5be881b1b1e20d43858b84986722cc4378359186630ee54e878f103635bc54c4c3386b222cc67a8910973717642f98573149603142b88bd492232d6440d88350de22b4c52f887307ae0f642aa82df1ade344c5c28b7d19d2072c3438c9f11da25c44888a151cb223d46aa86b10a822e663b5845492230e9c6ba8ed9109a17cc3b688e09213152c08283a705be0d044848a231442252c634830d1aea03142ec85729213000c0828007116621bc43982df0682413440d8359087b35bc6898909153a10f2484ca8b0f1e2dea21ec3a705be297c5698b8516fa33a45058c9f0ed61db45ea41058006001c08288a9162104160018007020a22a45a6843d1442164c57c837105be17b45c4881b1a262e04343901712b117b61b886aa88f307bc662443d9fc610f20a3cbbd11ce17b44888b98820b11e45118003020a051c0038b6b12122be41b882df16d6206c6b78d1316ba2e246198b8088f3000c0828147000e2dac4848af906e222cc5c7862f08f221ba484cc3b1446288416f83591036326c6b78d1317362e245c08535121130ee4598e33171d30ce29f89098d0e23d22fec9590a6a3eb20c4c5010a6504160018007020a051c0c48a231442289472c8ddb1b9222cc6198af906e217f2355c8191add17f65c782df1036326c7f189090d5617f45338aa50aaa35bc6898b8917021a1c71d8f85198a2564358842f043207c422a87cf12de145c4bb88bb0a8611d2484c81b1936152c16f89089867152c16f881b06b2326c5cdc341121335bc6898b8920e62e02355c78b171d0626438878b11662e3a0a3c0031152001a082c003000e0f641eb8147144628945138e59129637244dc8105067e22a4459881b171e326c23c8fe30bfa0cfc2a582df03120e9418880c50aea113c6b78d13171230ec5c045fd867e24220c4c33f0d56299c56d8aa5031217f2355c2bf0f921d9435545fd8682299c56d8aa5067e2e644878bd51f0a1aaa0c4c54b0b3615542ec81890ae603142b8c2df07464112082c0070006051c51389b9144a3724511894b115222cc1ac881b171e326c7f1881b15b62a941eb83d90b36155408284790ae217f41d28e211213072c355cd13170117f67d182df185a2e647f9890f0ea62f522b8cfa305be30b476881898bfa3fca082cadb154a3e8c16f8c2d07ae0f641ea85551ae63cfc23c87cf1fe60aec2fe86690312041421083a1061911e640d878f1ade2e220a3c1470c6622a45ae443d916605020a3c8b31152050667a8b8e814b41d42e6400382822e6c0a080a516ea0b7c802800316d23d246ba8a0f126a31145ad886f0a7e3d344f74003828202945878003144231a46ba85d9074e288c4a58e5905be15c2001c141161e0294003884900062dd41a090050aaa2b5c55088b90f820e9c16f887310de0f641eb843d1aea28545078a191296255c4dc8cc303960c4481088ed08f2263402b81470a3a19a221ec141161e02941d382df0bb210f450a8e59129615c221ec54b2071000e5cd8ad71542298c5ba8b0f074e0b7c0018b691e9218bc81e8d75142a283c4a58935188a305c1868a7710de07040628b7f174e14d44f785a90b5610f427b8123117e327a0a0c0a502822c1c1a189090d56414a484cfdb20ad1aae2aa83430a9624220a0c14106863d020a0c0a5074e16446198a231442252c4678c69182e209c42681bf0d561bc43a68141160240fc5844141973e02946198a2118d235d42ef814098673d0c5cf80a51a2a18bc0a0d04f0007155400181410aaa)))) (q (q (ReplayFast.packedGroup 6 0x1a2c346822b00762f3a2d7c34314f627fc4a4800704f23fac7e082df185a27f46228a051b921c143a0853912b218fc4a28abf15121e2c7e3887102463f847c584a50b5d28a604e80a10d011d065268ac10b3e2d4213cc34314f627fc657870504f21cde0e58e288bc7184c7ed427996aa18ac59f861308d232742b78a4d158209e2151c62b0c76161c1a18a7b13fe252416f83750546178c5a08b450c0620f47ff8fe48bc7184c832867916c62944562852b039631447f1830e85470a8c55e8a491682167e41e8d3a8547184c8328c9d174a294456282799016280a0e3cb8d171e071c5ac422f804e087e117822b052a0b0a0e3ca6115aa0dd431d8b671f9a062e2c38b4881eb05040038f7d01ea37842cf40f59fde37f467a8a2116b6001c6fe837505be405c5a5853715ae2a84531865d195e25244a2895919ea288c5128a29124a34446e48d5d0d4a40045b4878b1fe2308c34b81c704f21cdc25284a70e82087c3e487c7057a146c07a898f01a6179c0c5421f9b92087c11182210f9a11dc28d805b1321087e29b8feb179e3e2c07a821f042e0a8a13cc5b10b52048c08f85e31799071e1d181c7057e09443aa82789abb2bdc0cb8ad715422b645328a6305be19745bf8e9103961a2c343868d0ec62f3c19f847720462f5447088db1236263c45d8027019a357418882bb074208a421281f907aa01e428d8d68a047099c15f87651d061f4428a868288ef0b7c1d2902281eb2f544708979177a22ec23b80f50b052f3e16f8fa31fd60c3c5e788e08ec7114c3b18fdea02f405c5108cf49bfb0d0c6fe4fef800e3fbc16f83750f1621bc510902516b540ae3a786aca04b405c2c48b4aa02f2b6453286131f9a2da429f895918461a245c38b7f1fe715c45d28779101631444324fef868237f27f1c0c51fb721947eac80b0ae53e4e2348ba50d321c3469f8fa7100a06b43734f7d971a2e3c56a8a6106863df44398a23119e209c37886fd0e062e145be8f4515ea3e4c7cecb490b0e2d627c9c61308d23e4c2bc87790ef603940364f7d94c22b541ea8f4515ea065c1ab842507963144741852b0d053d162c78b588283001c7a281409ec718ec2c38b671e9b35bc5a44f45915e2e4c5c7859f140a27f46228f3f9bca372479f8b5d15f20d5c0cb886d07aa1c141a1862b0c762dac2c38b4d0bfe35bc33d8b810a2a3f943e783a10576108279fc58f16b935be2ff890e8283050451188cf115e167e5c98b8f09a30d0c53d4141915e0502003c0070b3e22cc2688b29163a40946b74d698f2e0af46b44f379c763acc47085f30ece212a759c5f51d5b0eac4274e2d85ea41aa6b7cd6f09a22c8c2cf8b29163a38b457e4e3b875238ce3b4884c9c5b38cc71d887314461e2c5128dc91bb6396440d83590d562c847168d93998a1d846c98c109c671bec590881906b238ca71dcab514fa28fc1ec881b06b238cc3c5886f144228946348dc91a7a38ec2fa8ff30ec238b271dcd13152d38ce3808e2d9a262c7a6f6c3a9109935be2688007164e22a42cf4d699c5a21c261dc69303e21b4a619c97117aa072474a49118f322c822cfc4d1151d15c63868f9289a3001c0018b130ae20e9c2688b950b3e0cfc459881b172224445c18761109a285472c8d551ade2e2a488cb1309a22e542cf881b067e344a2cfcb1309a22e542cf8b83151622cc5c8459f96f2167c6298a1b1aea176479b85ef169e243e2a58ba48b3f2de42cf9031169d167e1d382df061a031460b81bf162613445ca872308d234bc36444d1874e2de41a18fe50b222e0c5a784d11aea28544a588cf182e06fc2cf44d196f20d0c2c88b4f1e6e152c26845718006001c5cb88a90ae1241e2c88b4e91cf146426687c68e7b1a5446145718006384228ec0c50aed13c63438b8a88b3152c3048ba4801727644a285b10ff21d2a001c007000622cc0058007000622a45bb8b73020a001c001800b11522dcc5bb8b0706b213c45a184590e7a2854825894b16a62a445298ac71686327c40d83a705be14dc47a85710a3923761ec83d711da26342fb85f91f161da415f87c58a361f3239ec3a7158e294c5488d75109a17dc2fc876920963e2a22cc00b0006001c45484588ae3072c815901c89e3001c001800b11520d6440d8b7316ee0e9c58382df09e224242b88d75142a39644a58c331a262dbc0e587611fbe37b418846638ece1f1a2b8c90910da0e9c16f85d9186615cc0628751109a3a6c50a894b061a0874188451d9a262dba278c003000e002c4548b7308b32ddc22bc3a71d6504166f283a70539002e0058003000e22cc0828fef087b0e9c5868f7d053b2884127cc691a15002e0828003000e10f400588b3207a0e9c12786370c6a18cc22b85ef1aea283c622887115122afc16f8a0f12ae0e0c14e8385142a252c64d88e7177a242c816853d2032049c0e0902288af3f54127c3a710e628846348e3283531c8c3634147868235a2005c8b3001618cc1ac8057167e2afc544863316b20b7c1d38d75142a252c50b89dd1b9221b40a3824f03521da415f86630f9906a616f8d75141e255c1d383d901a618d464f89070c5e03340938389142a252c64d8a1713ba11640d4855911e9093e1888221043a072c33187cf1e99051e16f83a71936305c1868fa31fd60704066845880af17bc59f4055999e0c32005ce3b06b2) (q (ReplayFast.packedGroup 6 0x19d43fb86f10e12209c0d58b46838f18ac1a181c71fca073c113863b16b9073e45586131465071e315834307aa0b7c1d083a50746268c51781c703961c0c41389ff140a32bc4a488d1061e401c06281cf17ba22dc0638a33020a18fc64f8f8b203a1abc26686b0946714c433c41c7874218ac0e38add170229a45ee41c79156184c0e381cf028219f466c886880170d0c07a82df000e0dd40058a3301222b6c55d88ab0c2631bc7e6880b158636dc7f28acb178e1dbc4344db786860b7c1d0837910d21dbc56581cb0e063ed4537c9ff104d002e1a183d501ea001c0058fe514de2d3455e8a49168a22ac3b78c2907960f346288e83140614bc40688010d0619e42098417066a33543f986db056a14443df4c29915621a474182d7084e19d43f987f70f0e2f963788e3c94df0d0c1ea80f505be001c1ba8a6f178e22dc5f28af9032e0d5c214828507a6185407286830cfa3cfc08a852901fa196a5f2c3431fca2e0456e8a69820629a25e3c8ab0c26071c0a08c6f101621647eb8573144603140af886f061a1e1c6298a09104e1bc43f787ed050a14bc0364a6f86863f941ea8a6f17ba184c5e34bdd95f222dc13c4a6f86863f942c78a6e94d301342f1499785ae1fca2f1c5311851073e45585e280170d0c1ea82df07420e941d1837906ee268c51781cf119e209c37e8703001636ec161c58f167d002e1ea89a30586166c0058a6f0b1e265c3098615022629a45c48b810efe15c24cbc997178f22ac43281c7028221a4405876f19a615cc0728af080171e1c4378a2100162f1c2528f8a978f129c0054a6f96ba22ac30988690ede2d52161c105044e22ac4328869107a0b0a517c34314ce291c61688ab0c26314c4348a090ede209c3818a56934728bc5378aa5150a22ac309886510d2202c669857311fb05642ccc4270fca1a0a0e7ca2310de26a41bc83a3074a0e841a183d707b20f5432e8be51b76073c413870317ba1e7c7c588f720ce268c29f8598839f2f94511886f13520de41d183a506860b7c4ff8949039e1e7c64f8f8b11fa419c2a3854501aa3d9445f41cf93fe252465783d507422f946dd8a2310de0e8c1d2834307b20b7c0828db7039e2f1c7ec4dbb969a2ba445582789ae7065c2124be5944621bc4ed89a906ee0de41d183a507420d0c5f288270b1e1c0c6b9879f1b7535ce59f8bdd820a2f725f2ca2313b626a41bb837907460e945f28d731b773e2c83387f9094a1d2426785ac9ae7288c8104be58742163c59f8be5018a073a5f2cb3f020a27fc4a483a106860b7c18781cb17bb089c5e3c8ab10d236ec161c76f16c5089e5b58d6f170107e60fc82c3044d265e5c48f931701073e0828f3f0ae62dac40588ab10c9041630985ff16d503d600380f503162c340e78104887b158c186422397ca0c320e7ccbd161e10f4436862b161a0e9c0e7834515c62c0c31d8b051aba065c58685ff0cf61454111884d142e37243e38d6f11bb1bfc58442238ea22c320e7c1cf0b0e2c0a0e7c3a705be2c0446e8b0114f228ec55883a70cba35d44268e3b0ece1d841118b090bd635bc58241a38346073a46eca151296233c1858827176e2ecc0df86f11616407c584418b800e32f40c544778ea23a6a22bc8b51b79088e7e1863f1f15088614282da831703d4003818b0442041422b422188ae3d8c7d18d15142a252c5ad863b08ae3d8c1a08af71a2a283c50b8dc9142a065c4368ad71542298c31582df16d22d6c32188dd1fc214dc4f7899704461d9c3b48f8b08ee08846b949978a6e2a8456b8c9f132e298c16f865d178e13142b38ff10d2e2f725e3c3d707b22f1a111c7c704461f327f0cb4b0bfe3f8246ecad71542298c32e85d911ba3f8633d85151fc22dfc7488fef8ec21f1a7f0cd6f16953e8e22b83a71f46314c50d8d0a9f473d8c1d38c1703823e8c5078fe11fc718ec5ad4fe185be0c340628ad71542298c5b48f3f169603345ad86430a6e327c4f78695117d3e8e7d18ad71542298c1d38d75109a3b443b38f8b0c862d6a7b1c3a7068629ec12789fe88af2e341a183a71fca2df47b18b58831703d422b818a9fb717a42f58f8a9f8f245450d418b971a2d640c58343074e3f945be8fc70686251c6298c45143628244378d75104e1e1c2ec86fd1f262e127e3c343074e3f945be82df182e0c340df80c508d215e42ba85d9101e35d43648a150de23df646788269ea3065c33e4f3f8a9617fc2b949b58e021cda323c9b50c8d38a630c886498f3363c5c240f581ea32f400340f581ea2c4400388af161e31e45818a3d15662c441ba863b160a3f346ae4c79961a001c63c8b029bfb113c6f0cbd71ad3339c67a4c7985be0dd463c8d5d8b0e2c0263cc8af147a2acc3098fcd160a14fc67a8c2314462c2c47a86891fe62c225e7c9c311e52b1601b803b152a072c1154a298132025c3e748cd87ae1d8e3cb88708e831de463c45afa00e072c56542a395d209e60cb8357084905060a08a28838f00c401a8a490c2615e20a0c09d0142233434140f582820b7c003837501ea071c13c8b9316b62b64532862b0c762da43018fcd20022d2c29b81cb0cfa065c57b834101a23d4213cc007068629ec50289fd188a3cfc1a18a7b13fe25247e082df185a28144688caf0e0a001c15182791fd616bc5aa81cb0ec6401c1878bd501a2157c46d8959004e) (ReplayFast.packedGroup 6 0x326e01e8cd892fb1e3c5e9886f09f200f44388c9b02e21bcc343876114521f1c47688f7131a25f46c986ad1386285c4258db7898e198428d4d9389f210bc26284750c66146a5e9c78f0de61a1c3b08a231442289472c8ddb18d2372460886ad19be33146c9884b109a28a43e4827509960a540a68bd299b32f546064c9b8f1e1bcc3b0829f052e331470487c898ff0d8c6814c758f62223a606c4f917bb05c45de4bd19166410a528c5730aea058c63f4a139e763032504c7270b33012c24c443d8d1e2f42151c6bf0d82139a113c703104d031e00c801b0081002e11380f5000e0dd40058849018e22dc1d383d50546294466c42a3844e002c21e82a2844f03d400383750016212406388b707aa089c2cc8a5115ed1666113800b018e166407a800706ea212445b85310e3e2f745078c450b0e2bac0cb86830d02058c31583d310de1dcc7c445998686089c00580c707aa16622f1c1970235166607a800706ea212445b8141074e0b7c2988bdd142a252c60b830d037e031413c8ae906ae065c2148683050a0b0e0b183d284f31c7c2f18469005e15e436686150efd089e07a8007001622dc0a083a705be040c0268279028e314c50d822684f303d400388b70282040c02682790bc62d2a13cc0f5000e22dc0a08103009a178c1614227874e03d463a8006818f031c00583a707aa03d40038227087a166450482788b3322dc2cc443d874e0b7c2ca814718a6286c7944227818e0f5407a80071b6e089c13cc8b704f1089e1a1800b074e0f5c1ec83d501ea0b7c0038bdd142a283c4a58935188a326c60b830d087a156447a8685037e22dc0a0871f0a621b1c73a82270efe057430284250d0218ac437835714ea2ab45098aec97bb001c07a88b7028214c41d38d75109a17643a68683032e01345ee4db7818e002c1d380f505be001c0818595028e2b64629804d1b6d336657b8af114130d0c7f240c781ea001c45b800b074e0f5406382a30b3238947f282788547001c07a88b70282002c1d383d502060d040268cd9054628242ec8a151ae933665a58fe5168928261a0894b14ee2dfc2c78b54854714c41a088b702820e9c6dd86790d0618ac0ca82a3129a251c62989c3188a286c504886f109a1e1c3a687ed0fe61bc438982d7104e2e1c0368dcf1e12153479242a38c560d0408183a705be29dc18680c50af215cc22e85350a9e3c2c4d089f518462dea063c0f5000e22dc1ea80c719b20a8a13cc27915ed389619f8343084a065c57b4dbb806200d42bc4cd98e3e14c445b81410bc600bc0268cd9032e1fdc34182d70c2a184403640c7800e03d445b81410206013406385e31491031e00380f5116e0504081804d00160e9c0638c531b6f286c63acd75109a17643a68bdd916e0504298871f09361a0c3fb87ed18ea143c0c882d105ae00640f240c7800e03d445b8141020601341a0800b074e0b7c60b8c9b061a06fc0e080c717b9336645b81410efe18541134bdd916e05041ec83d50a621c7c2f1849b15762a1463a874d0efe089c5ee884d0c0a06542ec8a15141e2d0434088f5126a311431586950b5221bc27b8fbc98eb3f4c3fb87ed05a230a628787be97bb2a1455d88b702820f543a6877f044e21343028195141e2d043408c450a8a18ac45f8fc4801703d40038bc7001520de40d8836978f22c472048fd861e312c819455f88d6389228ec63f10dd07e6227851c80170f5407a82df000e002c0fc8a6515b22e4c455855f0742314430b852f0eea19e4341862b082e065c3f98af70f0e31d40a3455f915609e457b80d106822b6453289f916d214e42af901316fd157e56c88fc83f30f541ba81f90b2a157c57c88b714a3065c1ab8429050a0f4c0b185310d05157e1a183a10b2a3f942af88ab0282296457883cb14a2065c7418a698a5e1a0a2afc8ab028216542af861714a331440178031147228be0cb83570235157e16f834311561dbc43088090282157c41386f11cea31442978cd51183105c341455f91561dbc430880902820e844ff89fd1292311418581bf0d9600d4628852f0cf21a0c31584171c4621ba0fcc34307aa07e47f2859517ba22ac2af859984f22bc22afc3d51156050447e41f987aa07e42ca8bdc844f22dc2af877e83f31f041eb83a303f2089a2afc1950b3107e61a182df0d4a072c381882713fe28144fe8caf12922344616830f158a03342af88c112b2246c49d868d0d0e07e2113c8ab0282089c5178a5913f22d8c31d8b54945f0f5447ec71f11561dbc431880910d239d474182d7084e19d43fb42278686089c41385870de22d5445583d50ede218c4048e751851089e455837907460e941ea82df13fe27f44a48945188a30b443782270bb2180c4d18b630ede23f24d1c5390b5523f65288c28844f2194434883d0ede2d8c54a8acb0a721e7c0d5d0671f15002e1ea80f5000e002c5328ad917262d2c455861318de202c40688010ae606ac62883cd0a5e1a0c20981c7832e0cdc05880ea835722ac43488fd19a5002e07a80070686002c31581c7169a2af452488ab193a334c1138fe5168a280c0d5885b18a221b62978678844f2d341a183a1074a0e8c1bb81ab168a1c0c41389ff13b2292455e8a47150a2aec43689f9168218fc7468f8a835722ac5248abd148e2a1455d834307b20f542cf8b4110d218fc74182d7084e))) (q (q (ReplayFast.packedGroup 6 0x13bc5ee4a39867e0cca4d5c31d06420da40f345e3912a3682018c45308a22f2a017c5310e26125a00ac35507be3a4a009c3eb06aa0cca008c015002600440178a4100620d4c1a890b5137500c64d5802f80620cfc51e8a65149a28e40178a491fea178c52a4a4d949a28f4532858d14b128f61a1909d147900c600a8013002229844dd9045006129860188ff514b332f452a40338b0a27c2018c015002600444f58031006632f453240338022004c00a89eb218e27846dd85d900662964530884b142a233c1138a3d20a222f40115051a0a200c2530c0110026005453089eaa18f36ec3098031802a004c0088a9b00622992530cdbb0066296400a801300221d5c3a789e114c2184c52a8a4d153616345328a39114a3d82862c893110d430e0bd8100a1830cf485fc17b027542f631d8cf4a1771f5433f509b85be282a844c5eb109d420e3208872a0f3190c6745075885e008a4d5c9ab1481410e0c88428a05b040419b4f0f884a10843f488b89d4b0cd419c83e9020135f629487ec9a0b1c5c24b4c2b8c7621ca536c83b1126222252ecc691afd018640f83eb1a0900c60308cba805f00c40178f61023636ec33b806191520182508c81b113a20c24d5cc2b1e1d05ae1f58e7a82d305a40b588728567142c25a4279911e1f64444406586ae040201ac089020100ce13c8a650066206c01a902d04f20d6453240638566083a01ac279210500ce0098011002a09e45328d7d1356206c6158063006a019401989e114ba29b482180231d4a1d4437887250e16264c4d2878f0316262c1ac83df066a07bc10782ad20ea1a1440486d3072e28444e5504384f22f445324a5d84f2299452e8a611132410a52ec3eb002609e453287c11d4a1c2c6f9881b185600d40198a5d0d9620241ac889d066a221c7e4c2b5041d35f66158031006635f2752c063006a0194019909a9be7206c1ae889d1d49297603180650f0509e613c8a5d006600d47e449c986ae065c2104279939209e45304d718e3e1b22522c81f07d6365a51ac8a11ae109e651a8031002a004c0088033149a2a6c2c3827913d527263c480150026004484e899320f229ec50289cf211237cc00a8013002242744c9907914f627f462289c9148a29b4437857f13e127262378035005e2722522c0150026004484e899320f242ec4d58a7b140a273c6e489ff1292422401a80331f121f3c3a687510d9627843428809112e1b4c431821307420ee47108a44a17730ac0188033069a0c7a83ccc2b067e0d0c83c50b982e2259a85bc7890f91427600a80130022293454d858f213a28e285ac9a70b1e27c248dc91b03ed42ce0d3819d061542c63278884a15f17944274cb3916232ca856c5ef1ae942ae27c86d0a15320fc4335051806a00bc3969050a14f285442750a58e3220d2030c061006a00c403285751b76152c31250138e2e404a41bc8b3106d428e45a8838a1431e2c6014dc58742371284fccb10a35422601a80330de21bf48444fdf8ed63f7c265884a9c670eb4719509d86da178a84dc7830d9942662a58576a12f18bc43985ab07aa04741cc4d2d915a34b284ac5f71095178e018802f0bc5424e18f83ff0641424621884aaa11f14fc7ac508d900a202c442508b9192258c1d850899a7e2972843c5ef1bf1421632888888e6f1c0439b50238112408a841c72314c94206413907f93de27f283ec3e507720e5a83dc3c9064141e67878a40a0eb1e0c365507385560b6a769c3d91da541c644a8e2ea0d71e5431a886ea0cb080c82dc2cd0571415e3258888a0ab22bc432505384020f9c1994e6d8ab62562615c015002600444098c2b1cda27aa828c5310939413e38181cb1b6736cc413504d8c9e0122615c0150026004461589bb208b161c4f850258d161a3445d48fd839623f2809d045004530ae4039025202629646158a61207322c46554a87950e0c32615cc2b204a201c6334c2b8022004c00a8c2b13c21d8417589ab20720b748268011002a004c61589e105d626ac1d382f31315413600a801300221cbc38b89931416269281cd025100e40e4520904b916a320a81cc33f204a00c401790390bc628e2822c42f134940e68128341147a40c645a872f186930ae8128807114e30aa817c717205b22a44185025949a204c7369024831312640c4849ca04b29542c28a48a047022c3dc502187ca2274444501788a611445e65013902200d4019902ea00327bc5074fff8a121752478c1cd11e13fce073831c9fe301a403387849fcb112428084829fc311c42398bbe9fb30f3c1e8806c9827218c43083cf07a2304a7ebcfcf0c12219443083c10786138c0364fcd91ea3f1650a884c9f7b14c424d4fb5887e120a7d1c53f11e93e4e1cc827f073d3e263e38c3f104d3d9614c81a504ad3d8e0f086c6979f32bc4f247378d122f3c39b4c338a3630cc4c74e8d9cb2252c3578e758ff60c2a712c35306a22a4a704c84307ea0e5a6f5c4bf08a9373e5e786ac9b272b2400c801713a92f2e0e28bca97a70eb43b6884c92fb1a341708958885f1d8434386f30f1e2f4c437842f0da2343c6f589cb1bb600b42658caf18d2279c608884d14521f1c0a6827500b632c433089910a3510be3c78bd310de1bcc343876109f225f44f389e51cb231a4356884b085e364c4bc857f08e9364e26589710ac2115266cc3530669) (ReplayFast.packedGroup 6 0x459627f84d30a65458e6b285d70b9a055c27086289bcf113c6f34cdd99ba37d28b0c2010669457e0c19150a2bb0adc3dc515b80ba006400d801713c1456624c849b09b611b28abc18117f14556025824aa2a7012c1245151856a3b1602e8ec491e3010c020833c8f6f27a4425400b85fa002a0c5c211031503d643580f480070bf400147b58eb623c2374c05d02a601b204ec09d0dd1188e3da808d0f6d187e30f80690c4530ce04c8c3292c30ebc4b0400b8422002a0c5c86b031500c601580309fc300f47f040f585fa03d2001c86b00053ea601d8fa8a09f0d0c8274fb194b63ec2872c68921c9157e3b8855e941b1bdc5064d9d8d1e367255bc6f7156d41f6421907c947b026451e4c0d807a3032795c6a11e5539c64218e70a0a70d548294deb886237aa704c2f31c113e6e34d8f9aa29f1264280849ca29b017400c8017003626928a5c50d0e2e1b92698cd312291430e05c90c2a293017400b801b003229fa8a3cb0f040a2e1a65ac05d19693b1600c8ec4a28b0794365514385e636c28a0c81b22593c161dc8f04a27f28144e78d8ea27b0d341f58334a2771a3c36a513986a62f1289bc01d03b6368289ac2f9102944ce40f82f307ea0cd26e5c01d01d530c61758da11c0a00748714abd907630c202ec05d1b962af2898c81b102944be1d38a86a25b0d7c689512b8c6a33a2894c0e706ce0c7a893c5d9109544961d3884c9cab0d8418d4141903a210c40a405d80ba05026dfc70d0dcd017602e8e549b7b1c2c40c883495c3205c44e8dbc80bb01745708dbf02810dce1b98ce2a247270c50b8d6ca24306bc0f343bf877e219a88fc1fd066939fe3948e7e98ab0d7462a511b803a446a88ec83b112e33aa88dc1ad1b41446622e856e833b1a340ce86aea22f0fac6a85115903a1e9c4a74e47877242a2722c7a510e20a7c8854ad98a2e1e547c4414195b205047224ad186c60bac7f9405d95a2017256eccaf0d592b5600f80ea95a3372c55e8f7b15a2391c56a842f15ba444e4548cba9b9705046e5511190320d648174e4191523902887ce0310e1443608090e2a2171a1c369510985d63362883c7570d1235fc35783a1037e0c6a882c5df1ad92b060d681e6933b092c12481ad03d505060a0899d1582228c0a04be38e9a2f8a881c5eb0bd22f5202ec05d15b144062fc884ea1ff1c2c41850fd903e0fac44450fb86aa39ea87cc553026e21142e850f78ec20ba287ac0ed064143ce27784fb0f8d43ae0df8c109ebf1c3c5da4e05863e02c46d0444b8896120a613c2e712b108e619e8239066d30965f386b0977704dc1ce4acd8eae1aba564c81110060d5419b4ac195c2017602e8ac0956717946fc4aaf8ec22eea462c1b906692176454886085d31794425409f888a11b204dc1370ba901fe1ef839680fb14fc7af8c2a80bb01f456885870b1e162c55e8aaf159205041748acd00ba01fc3788e051566027c04d86ed840a0d6c12442e98e1a3092089c3510231028646282e8813b200c37640819042205203ec86b0142027403e80810b0e162c55e8ac921d62b346b7865b022619ea03fc86b010201f404e80a10cf6196c2cd862b10ba27f462289ff18d232bc03f4a3181ce15ca048c6b10ff60c3a03fc58f155e161c55e865d013e0274048807f00fa28c40408c27115e22dc2a48add15aa1d845e98873109a212c1ea83a1075e10847e1836d1fbe2aca42ec09f013a026c03f807d0102209c19f85870b1e2af4557811b01ce15241a1885d156543c624d8fb5093943be03d90ed923e07da875c58b1592050445b8ad5085e22bc56e4c7387be0d3403390e902a605641ca8421054a31cc18d50e9869a0c72873c2d90fdd31de40d872b18ed43963a78742a1c70ce40318336a1c3007c07650d9863e0c6c0af90d8a1bf0bb418d90dd87760ef403650db85de1a7418f831b0d8e1b240af84e321b30a340364763852e1d8a86bc84b109e1d9c1d588e0a1ab20044038399073e058c13f806c86d30da41b5804c944f244c51350d389ca058c0364fb78a8a3eda868c5cd0b9e21140b981510271433e866883f0c3236ec66983c110c53d3e2d885a902da05147a750cd907e219443083c319a539d672c894b1cea1ac24b0c3a7075a0f6c4b088e0a1970fb444350c9915a431e16c87f6a16b14c445b8682a13b00b401586b49fff20843738fff0dc9414623e80449fff11f410580449feb2ecc5f38bd69fcf152c7ff8d609fcb02f47854fd9955e006400d8017134d3a9640988051d493f5e24e8fe50931304e0af80ea816f0c7c05b8da0802300446094f3180223f5a509c01114253c360088fd8818f0044063474180221d02528c01114a13a2e0088e8a9a6f004469b4ec580223f9a742c0111e61021600880849d07004478640838022020a020c0110081021e00880868087004402140458022011253fc01114fd32b60088cac9cfb0044742477f80221dfa6ddc0111d05167e008859e9b43004473e4d5f8022357a6a3c0111a8d334e0088cd298df00446374d3b802234ea501c011140531460088c5093f300444fc49d78022275a603c011180d01b6008806c97bb058c0ab839a886731a44ac884b1db210cc2f985ef1d892f2e31d886e94cb055409c4a618f0e1bba52cca9b137529561e4840902ba05644328a4d901a0c72524c159084d29060ae8198947b)) (q (ReplayFast.packedGroup 6 0x24b45aa8e8713fa31144ff89d918d2153c2a689f10a962d445af8cf50f16242443889f3049a06bc12e90cf21622d72867cdf90ea216743a350b1a346202c76183c320a93cbe25289329d87203c03687411e5d27ce1ea854b0a9e15344f88813101620144078397073e0e840aa813b02f6342c5ae874123ae11ac365894f835a0cf2496ce8713fa31145028dc913fe27641ba854f0a9a27c40cd854b16a22afc54489f316be253c5ac86ff0d121d3c67a878b0e8a190431f87c905262ef44968c0a929f27cc5af854b16a2253c74389fd188a27fc4ec8c69157e2a24525854f1026202c63a8b5d1afe0e841ce839702fa0f5409d8871194221cc09f86410d121d5c6b687a10bd21674476874904da238263acb5f0a962d442a7854d13e2204c40590cf16a63d2c630886f07aa0e5c1cf83c302761e640bd89f516ad27ce4a7881313e641f45ae49f3929e3a1c4ff8c690a9e15344f8854b13e62d643b0884d074238224f9c813101627cc3d687af0eae006442683f91d8527ce5a88813101620146bf875707423ad41ce839716a605f41fb889f216200624a7ce8713fe2764634854f0a9a27c42a58b5110162014126825f0d12253c5af89f316ba35fc3ab8d6d1d6a1d143a485eb0bd22d4c3c384a718ea227c6cb888507f2193c00c4c758eae1a244ff89d9195e2afc5448a4b16b23cf437f878d0d5e09d447088ed02ce00641fa8c7493e7253c5af854f0a9a27c412e824d1d0e27fc4ec8e7d23b22d644f98c02a3b3224c86649f38a9e15344f88e87129e2d7c0da89ff195e204c40588050f0e27cc58183f52266223c19e835b1e1527ce2a7854d13e206d412f83f50f0e202c402880f111e365c4498b590f1226d45ab8b1923ba27cc0bf9148929f3a1c4fe8c4513fe27648ec880f0f0e153c2a689f1036a20143cc8b570f16253c5ac51d990d61a241268c030e8a21bc5ac875712122d74867c8ab219d2ebe8f08b570de2153c2a689f1101e06b40ff8b030e062ebc5aa4e87a3b247845ab86f10a9e15344f88805101e082c6d586e71d0e4764378854f0a9a27c48f08b571b56203c10588050dce143c411854b1026202c4fa91df23c606bc1cb839f02aa42fa8f1c813101e06f4796825d22e21eec0c1817501fa2a4c29891a30cf54786378854f0a9a27c440786fd0dea2c0c5aa81d5175d477e378854f0a9a27c4409880b100a203c4fa820b1b561b9c3d38be916b205ec37f839f16aa06bc5d751d9a3b2209a8eec80b100a203c3d8888f0a1a1bba63ac80b100a193c63a51d9867e153c2a689f1102620148ec8b1906862c0c0fe91daa3b30cfc2a7854d13e2204c40291d923b70f7c19a51d9867e06b468151d7827601b40be83c123ab09741cb51d381b615ca8e8d1d116121bf45bd51d18dea1c0c58550d397021c0c588405d80ba434a1b4c05d06d1435602e90d4a1b3017486c50df80ba437a867c05d219d433602e90cca1b7017486d401180ba0042798c05d1e61284e02e8a129e1b017478640c780ba031a3a0c05d0e81294602e8a509d1701747454d3780ba34da7e7c05d1f9d3a1602e8e848033017400c401780ba005a00dc05d003539f602e8e7c8eff01743bf4e8780ba3a1a6ddc05d1b75167e02e859e9cc301747304d5f80ba357a6a3c05d1a8d334e02e8cd298df01746374d3b80ba34ea501c05d1405352602e8d4898a3017462849f980ba27e24ebc05d13ad2fa602e8be8980f0174603404d80ba01325fcc05d17f101b602e806ca39f1c4c3d491cd88fe02728e5c05d1d8a005c00d8019008a02728e4c7a7103a4454372847f1969471e34386f50d59471602e860b0c0e01b28e1c8130a9a153c18f81d3008141fe83f8bb6a3830d448d751bf907620f45b64acd8d122b328dec28903d546ee34d869d137546e614583208e7f017400d873ea36f14342888dae9cd3017432986551cd146d64439151067946ce02e8e7d0f053d8e02e81e11ec61b2427190d8a363200c40291a0a1bb017486e51af80ba284c7f951ad851a0a2c1914e6781c60d8c73351ab8e2e124a85dc7d32175455e02e882106721bac8ab86e6a3533a643e351a782ae45ca8d2c84307ee0e5c158888e9dc3061477051a380ba184430a806c90eb21d46ee910a9b671bfc6d9498b80ba006400b801b1315468602e8469174a1b143648c8709ca0a2c03650a59032429272bc8171cad467e00f8100a33b1ecc447517382f645ca8cdc7090dcd466647087a111d9465e2c78b18a2a71cb48a9517f830a45fa7aecf5d1765465612a8982a32737e45915191832e1a028c7c7ad1109463616b842aa31701743f787ed05ae14bc6dd8c5110d146262178b22a30f08046a84cc3849a1d1250cc1ff048d19963c3814e84d725645108876829f37fc6b640cb8bde35b450b89dd18062ffc50789351b92285472c8a190eae1a245578d810d5e1f1c3e48451033e09ac28b829319862ef44968965203222fc60584ab0246032c7c783ab0cca053a8c2c50d1969416e0d6905b03d9460e1448396a3030834373517f8c9215228bed001109545ee59981cb15fd45e62eb85cd02ae04e28bbc0670c5145d659b8761166545ce05c8138a2e3017400b80c69cc71a1c73149e993d22d0c2f28b60a2df06fc0f782bb048545b626b84b4a2d7097c1cb5169982a37d28b3d1650bae17340ab84dd0c51) (ReplayFast.packedGroup 6 0x2d548ab842f16ad253e4028813066a0f542a78ea50fba2d7c0d58b5d0a9a27c44078ff301ce0e8418f81db16aa10bc3b08b57109a283c622847f14c221c246ac33f0fba2d7c0958b2d0a9e15344f88813035a07f458180f5068e253c58c47dd8a9e15344f88813100a1f7450a88cf11aa2d6456c8827067e0fac60ec335066e07f45818343068e2c6457580e71ac523563ee8a15119e235441388a10a9e15344f888131016201419f83eb21fa0cd419b8887040e060c3d680188fbb06ac5ae854b16a204ac596854f0a9a27c44058805101e30745ac87db16a6177c61e8eb51aea0e8458c83eb0e9a228444488870a221ebc3ab801916aa05e40ed84270fba1b1a3edc8a1101620143ed87af0f5a00641f79084983b0fac0d58b5d0a962d440958b2d0a9e204c40588050ea23ad4426912516a60e8458c88a319a20d344448ff31e152ec6026849495b3153c2a689f10dfe1c145aa8b0303aa2ec246ac805101e1bc48f08baf1a3a2d5a2f1c6130bc51f6e4058805211a221c0c2864f07da00620d5c8231026202c0d587db07920c84073856b10ca22bc54947db835630745ac87db16aa04ac596854f0a9a27c440988050a6a203c58c82df11aa0d0c58181fd1aa206f41f5824d16be1a243c58eef11e523560958b2d183a1f6c5aa853516320b7c7ae8b58835731d40958b2d0a9e15344f8880b035639f430983cb051607444318897000d06ae63a8b19037e1f6c5aa8c1d16b21bfc2a58b5102562cb455f8a891496202c29a8ccd11aa219c432874d115e225c5a98f4b16be2b6441389ff13fa25244a28c451c423e3c63083a306f206aa46acb19037e2d5437f83a111a933360958b2d18ea2c6416f854f0a9a27c40d681bf0fb62d5460e8b590dfe152c5a888131016201429a880f067e0d0c5818d51199a1014430874d202133361f58b5f07aa219c432874d115e2d4c6308a231cb230445ab871b22ad31d60df854f0a9a27c4409880b03ae074c73e8b030792219c63a833f068e3fcc5754c758e9a1f6c5aa8c1d16b21a246d94c1d901631ba4f9c81303ae0f3c190494f863e039c57547db82562cb42a7854d13e2202c3ed81d503b2076c73e894f10c227cc5ac8da31156001a4f9c12b165a153c2a689f10fb6076c58c81d516060d0c0df880b03b239f44a78867074238844a489ff176e15c45ab494f83b62c640ea81bf0ede2c0c5ac8705068603d44138b5f13fe252471083a1216124b6347907e8fb7152c5a8812b165a2afc5448a4b101614d41c68b1905be1f6c4a7874d0ede1de43bd8b59176246cc496886516ae1e2434789ef11ea278c4d489db115e225c3e3874516a63d2c3338d66925b1f6c4a7877b0256153c2a689f1102620144078d8d036a24b4131494f9016203c43385690d9524b67968dbe8fb70f343ed47e78f66221a3edc80f0e8230721c6c38d079e0f44761438d9026202c1908ea10ad61d04433412b8a962d4455f8a8914963a1c4ff89fd18d22514622892d16aa27cc3ed8b5f02560e843f383d5071a21c4650887318ea19045ae884d109e133c2f5875f23311f9e74389ff128a27f4622892d16aa27cc3ed8b5f02560e8450289cf18d2153c2a689f1157e292c409880b101e1f9c09f83c302aa2d741cf884d109e06bc3a684cf0d8e3f4c3af86f10e422d5c5ea8b030f32363c6ce8c1f10de07cc60647e79d0e27fc4a289fd188a24b45aa89f30fb604ac1d0854b16a231a42a7854d13e2204c4058805199a0e7c63a813b1e722d740bd8173109e17642ef8b53129e203c603867b0fce19f2666c80f212d04ae5af854f0a9a27c42a5881310162014407812b199a0e5c84bc1af04ba3a12666c3d510e21e1c666839d02fa04ea095cb5f0a9e15344f8881310162014407806702560f5443888730f0e18ac48491a3199a0e740be8151212e41f61f88018999b06d460f90be8257152c5a8854f0a9a27c4409880b100a203c1cb83991d76097c0d781570256054400c90c116ba33345a990970a2241f2860c76f23c5425e294867aa0fb18ac286886f0dde1e645ab4ccd9026202c29a85df212d1f6e4f9892d16aa3a1c4ff89450a9e15344f8854b16a2204c40588050a6a41f43ed91ed00da0fd41cb839904be04740ab812b23b200645ae87ad111e18ac3278ccd0b5542fe8cd8b569d43204c07483208fb70fd41d0892d16aa27cc83e8e87140a273c4ff8c690a9e15344f8854b16a2204c4058805101e3a841e1816302aa056c5ae839f109a213c0d7874d0bbe1b1c5a9889f1b2e1f6c3414ea193e21dfc03681d904fe1b1c7e981bd073e1bc45ab81ef1e723a8283ec54f0a9a27c42a5881310162014407806900d63a140d681af07ea0cf485f839e93e724b45aa8e8713fe31a42a7854d13e2152c409880b100a203c4f9907d16ba43048f3874d109a0e848f486c923da1e0c03491eb04be0f941cc813b1e72022c447870d0f7147b6033825d23d70e5c1ce83f9027547a62a7854d13e2204c405846b07ca0e5c12e8782a3cf201440588130a96153c2a689f1125a2d544f990c1101e3072867c3b7076a01b2860c1ad035e0f941cb839f076e430283ec9f3125a2d5440990cf20f947963868d30a3c7202c40786cb08d615a443391df87860f0403650cf8a9e15344f8880b035e097473e8ec3078642c644b88649763203c5d849f396b2))))) (q (q (q (ReplayFast.packedGroup 6 0x28946e4925d8f161f2236ec6a103ae205436e81bca4b721cc92ccce70d59495e1dc8866a4ab19e4208867aa4a718cc5b752518bde2dba927c31b06420d9c076524d971e2e5c5c98de11701492e5a28b4f169237845a5524996de3fd45ba524796b62d545eb8b58a48b49149238ae90b1a2d0a923c5850b122bba922cb53167e164c5754cb7903a32da139c2731f85490e42587c712d7131c7e14025849a20042cd896b004a021c0428edd04c2099c035827f0f1612d443385cd22b618ac3a8886f144231a44ec8747109a212c0a684c11f8549062ff923f916e28ca83ad075134148f60c0817b073d48ee37f874f0d12373a91cc06900d60f4a91bc8b7232148d637a910b1882209a919c71f19b548c62c38b5e97bf154c5ef522f83c20d841914e298ea21e2434786f90da21d144ec89ca940722bc7148a028f3b07cc3ce86d2a3e300648f84a69916e29a2916c4db09c21a0a66ec68f19b948ae166922987ce10a2913c9d70796183c301898507be04d4211842706ae0662912c3cf0eee218a837c54b1fce41ba911c45b092e134c226522180da31d468e521f83a6286290ec5310cfd480e2279202a437077419143dd82e243cc03d896907b9486634c870f0dcd3dfe08f8f7ea3cb1a648f252178ea22d7290ac6990e1a4682770c17f05e60e7c770827f04c1484e583870516e54846021833c9f8f0e9c8928fc70709483e17a8082a41b2af4905c865079a1d02862c83b0f5e4312904c3fb07fa006a903c575190e03aa902c2010665480e2ec856e98af1c6c62b520186b647f2838c64f20e147fe38d824280271c6c00951cd8f6247328fec3fd23f703f41994f5f8d323d7a8fcc355199947de1ef8398a3eb08141aa871523e7455c87d51f1802e006c4d9426385a6098a8f7c3e9196a0bac1a683e722e20ce28f6c7a90f5645c28f5c91711c947a63d388a11115330e6618396a3cf0bac1a78e7aa3c70e8418e51e18036005c00c89f0a3370bac1a78ccc9db7083476287b11db546663d69150a2c309ec1305103878e0662860c705161542fe0b080eca1630bac1a79160a12f01b4842c46b0add36866d080ed00ce079a83fcc691d6940f6373820d1a6140be14182daa0231d3c5ac4fdba34615ca7aec1db063d3ce610683fb06693bbe3d887b322e13b0e18f831d145a0a8c63a4ea583c643643654ea187ea210c4474e87859e1fc2742c2a705b5381e27288571152381c213842302ba0dc4036828107360e5c198817305f6180c09d4e0789ca215c143806d02ae2f741cc82a51c0d128e3d084a29b8f0d5c6424da38e2a43226c6ce71110e1eb48b84d1d81c60c72666c20510420ce2650c58716a91f8e3f487e3051d31d61e383c500d93186072806c983b3a945e1c1fd00852ebe41f88148027081441083eb0026354407e881117862fa46604ad990420fec106919d031f203419a4187831e0ff407e8186929f1c147c449098792201c400831b10c633ac14584e50f01235640c902e90db075436447dd8f32371c6c7423d83a60c6a0d5c86510c21dd4786412b91aa27fc634823d16b21f745af81ab16ba04ac59688230a9e15344f88813101e24240d6886d03fa2c0c0058b19069a0c6c79d83a1078a35fc7428b5490db153c2a689f10a962d440958b2d03562d743ee8b5f11aa27f46228909035a08f45ac881318c221cc4a78b530c562c6445b834d06360c7c509856b10d9242646a89fd188a08f45ac87dd16be06ac5ae854b16a204ac59688230a9e15344f88813100a24241ea83e707d23184439801916a618ac29488b7129e2c641a691911d49253e4ff8c69074e0b7c82c8d74921327fc6348b5f066a35441a68b0316320e9c16f8d750016416246ac23d16b21f745af854f0a9a27c4402880f11aa209c37891e1175e2d5c3738d4d0f0e1ea400c894f141e3114437862b121222dc29881910d01253e46a8827100a153c2a689f1047a2d6437891e116ae35344078baf0dce1ea400c8813129e2d541138b0307d23542530ca231442276447a8a1b86f61d124a7d1e116ae203c378854d03562d740958b2d0a9e27c42b884690e9a1b2489281db1631235646a83e70a9e15344f883e900320f5419f823d16b21f745af854b16a2204c4a78a0f188a31844398b530c5622dc29486790d0215ac0cb840315d60c741a29196929f23541f3854f0a9a27c41f4801907aa08f45ac87dd16be06ac5ae812b165a152c5a8894f16320d1481e8d7515d62d4c2ec88b70a523bda4a7c8d507ce153c2a689f107d2006419f823d16b206ac5ae854b16a2204c402894f1d4a3fcc1d08e810806284c4278c3d0a4617643418b52929f0cfc2a7854d13e2204c0d681fd063e2c0c073834715d5235619f854f0a9a27c44098805183908f63ee8b5f03562d740958b2d0a962d4455f8a8914962b6428e823d104d14764ff89fd18d2311446688d5129e1e5428e494f87b238ec7ed88ed21ad23564fe8c45119a27fc6348e3b10e6328432088ed177a440c86b423d8f821f745af81ab16ba152c5a8812b165a153c2a689f1157e2a245258813100a203c19f88d5066a3a941ea83e907ce0064274894f16320e9c16f80f5207a2d4c0cb8a1b070609340de81bf03aa08f45aa811b0ec203144268ccf0621286e49b89151442286c46688731c76213c32085e90bd624ca11ec1d5047a) (q (ReplayFast.packedGroup 6 0x135469292a90b9d4bae59d8b971622062c59352df93fe27f46348c4510e22cf492dcb911a2a2ca2617cb2d01ea2c62204c751166d0e3e3a88b9084c730bc521406380c6152c204884504c641bc09b923b0b9a0e3c43392bf0de218ac1ea844f07e20fd496f864923e2006c92d52df88ba3a0a91dce650882021a204c063257e102441e906f25523f2a204c06304c648ec96f92bf089e0f9c975862b25de32f43248408a5df4bac95f854b07aa113c978881b06b215cc954906f101a1c5c22e872f25de3a0a8bdd17b16294bc637892ed1c222a4c974871b1462001a975d2eb257e4b9c73284ff24a94bae95f83d5089e1bc497592ed06b2206c2a592e70ae6399422080870e5e0bdc977c0b121c54bb67bb8ce71c224adc5118e59259a3c4c3568ba0a5d74afc38b844f1c224ba4973844f1cca1104043871b252e29c400352e996662cb459c8b31166e18cc6f05297867e0d340039296a5cf152c96b85cea5bf4b7c91d92bf04c60f5422786f107ce4b9c315864923e2006c00b925ba2b62684344875724b54b9e91f92dea5cb0d3451652dfa476018c1ea844f0a961c4c96f92e3916632ea96fcf770de238446738a930e5a28c48db8a8ea5bb2cdc8978b22a57f022c95f52d7a55215ca969c0b902014a5e5998b391fea2cda91dc063108241bc0be92a909f9404e0f4828e9c3f005c011487d9036387a2e5c9e11366404c4d0406387be018a204d1f10036005c39f89a11bc2008a203c0411376010c4d0802306720cfc7fa43ff90522052031cd652522123c131844f07ce018c2e5887d08124aa42038a8325ba17343158511252e0ffc815885d08170f54378924b08161c6c96b502b85d634ca205c3d52056001c3fc87fb16662ce491d8b3687ff102c1ff8868a52f22b496d840110d121f66b292912526101c43e85ce8b973594948848f089e1bc42e584092552101c54185cd0c924a3c1ac87290e2e1cbc97092b105d63b0a204c48f1aca17542e78805102615442a980411d06010c20483388b97359494984070b954a4e32985cd150715442a980868b974a4c2e7801b002e192c4f589f10b0a364a031c3e7091e121c6b28263089e210494b817d0b961244203851300c61ca438b862280c7202c2e58801108205f4954880d00c6188c36d8a83067202e486892d2950710245cf47d98b222cc2203c01b002e2a0c23640639002210440683d50e261cb403184070a261f6433c92ad069a3b0a203d1710f7e101c19c5297900220341f38d6504c60f5422786f10b9e061496f83590e521c5c39790e3252e45c2970cb810d1249d296fc841030a18ac400880d091e0f5422786f1251e006c00b8cb522e247bc4f589a106721a24204902b255b210437887130e5a4ab296ec8af10d2100c34152db915a1fca96cca6510cd4b5e7bb902ba5aa21cc5118e59248e161c5bf902b17194b565af8587172921f643e88608813102c20452a981664aa2969c0b902024aa408d52d18aa2154c042440988121a0a967cf7724ea49ec217927ca59b2e048158b8ea5973c4c42652c9885e2e32963cb4d0b222dda962cb4d0b0e2d72961cf1b172d4b06868867aa567075c147426384c64acc95fc18502fa4afa7f3c8091fcd4ae678992b917014afe73285cea57b097c0de52bb87ee0fe400c52b98e9e2e3a95bc87310e249ec3c7927ca56b062c59252b387ce0062957c8b70fe54a969188b4e99cf339c5ca5291830a05f42e7c5cf1016174a7f3c80d0379098e22783df25224a94248848708d21194045854b003a0f541318fe6a36f000c59d8aff25162cca131c54b011a022c00e86f11012200441e8573255246dc95592af0c92098c9568729254d4abe2a58573255620f4400880904c64abc3948cbd254f4a9c958c007167a2ccc59a842f166d4abe957873084c70bd400e81fd06aa0ce413181d118c20402957c6f10e5a48fc956c83d1c22339c0038b2d0b162cc2955c2f5253a03a40eb806ca36f20044048dad236e142c2e752a982a604e2953c0071675098e0de826304814a96948854b07be022c00e88411fcf3f9c09c81530ae54a565c08bd7171d33f616f8cfc836f207437781b710294a46948869d0d824a5427f850903524a8e92a8b9ea543228c33c529f969214dc5ac52998d1e2d1a94ad2910d821a740d4929107d64a549479298a53b31d494dc34d06354a663868623090e123c28952958e3e4a461ef808b004200741ea844f0de211b46b2806902724a4c94887290e2e4a5c2e9862b0c9232ec7bb88a925294a5e949880b107a32ec2e78f77116a18ac94ad2751e2649b44398a231442396463486ad109649469288b44a5230f7c0458d65003a0084236806902724a42949c8410ca6174a948d291251e174a948c80b0b9e4a3e3248b9e880f102c20387f2a51b0d8c7f9528b8eae413a673cb7f170e2e4c60f8ce71e2d4a2643892878f322dea942c89f0cf14a0e5cb8b9516262e0c791904f16514a0618d832106a203b293fcb9716ba18cc5bb5253a4a62d5293ecb710c662d5a93dcb9116b218cc5b952798d42300293bcb910fba2e1293acb8f172e2d745c08b770e9e1ab4939cce71b353dde3448f76a4e32e5c3ee8b88a4df33d4936cb5f16f216145a7526b8c46144a934c74f24c5499e5ad863316e949965868b7d171a2c8c931c689209d49865d08b7ea4bf) (ReplayFast.packedGroup 6 0x22dc16887f30f0e45444378f7d06654cd64068801116e42d494187f30f0e4544999c86f066a3df6511833f1ef94a0e20e82d122e20cda4e0cf7723e24b0c4e18a17172e2e0c9418d7f069a22dc16889c0a65f083419e40c7802e031c762833ca6134c443f480630de24cd4389872d1eee18ac227933708ca38449999339261247049975333a6662ce41a68006a6733844984932f14e23a0c7858333035a0c7c2b680e91e3a41ba999c33f104e27fc4fe8caf188a21bc9999286a66f3ddc6a2846d1aca17540348f1d22e605fc00e8659011a083c199834d265e384299ac7e926221c4c39693349b2b365478b53359eee16dc5498e11265e28c45cf53338f323c5c5c4532d9002203411c53118fd24c44389872d265a22dc98d9330a65b3ddc996512397062e5c89192c2a65b458c2328e1126124cbc63a834d20c615b418e53118fd2203499684e11a8a15b498d872d0e2638447bb9311265d4cb63f48063265a22dc998c48f0cf14cb65cf8e110e261cb423285731eee4cb4997ca8f000e46dc59c532d9002317c95580e100814cae2e690631ac94b9e2e7867b02e64b9a994d17304711fa603188410fd2201413c864b26421ebc4508886a64f072c59353258c123512991c2d10fe54c863298655261d4c7e00b8138a63b192c44f8679263717fc6a247e980c62104389881f04f21954329931b0d4606ec00c81b90f5e221c3f482b8a6372104031881f04f2192c98cc81526134c2417a82f713760214041930c9f071e2c7c153178c92144a898c2f322614c061769300a21b2dfc344910ca62b1544422808185e60202709cb831722384c5cb5249a49227fc3198caf248d4c4e3448b54a4130614904530185f207a297dc71b1eee4c1297ac2ed25e9018e1ef8062a5e327c497d89ba9baf161c6178b5e9a77207c7254409915234ea192c007167906a6302806c80c70c94234806281e3375c204884a80c703c403183250d821ae427081a90e4e1c7c8c9929d8a924a5e97692f70b0e30bc95251938c962e7a849c08525e103c6192845f01e1375e6ba919281e30c9423480f09a4b0d3c69240f1864a1b0435c806303521244243848f0e1a1c9c38f83eb01e20c9e3018b9e81e3138419381610c52152407780f1016216fe0cb8dd68a930bac94e43278c460f9c1f485bf064e204c2dd8548864f0f9c980929726120c9c1979093022e4bdc4c592ed96562d3c07a8b16931716542c38aea8b7f20342df8549a126144c4c5854901ea47c28c8c8a323214ab61a88d24a52f4c049848814a51348ec2eb4a7385d64b92205c2f701850c9603185d907aa113c378840b0bfe15b430483eb14e60614192865906b232ec202845d0e5e1c5c984831d2511339e63a831c864b29cc0c2862b07d6018c2058609238a15b42ff85d907aa113c3788ce70cb2140c2888a930922265c208832499cf4ae4926884b142a283c72c8c4510e64b0a539c3eb00c6102c304856d0bfe13842ec83d5089e1bc4673872f0e2e4a241b28c7514e54a260038b3316761d5c9444ce780c6138420583eb0c1215b42ff83d5089e1bc47088ce725da4ba438d800718ea4a5c5394ce7881611741f580630a961bc422786090bfe38441f3856d07aa1c4c3968f7719ce46dc54784e118ea0f5422792ad26024c2487452ad901a4ab4988cc7521d14c3e734930d80364c2e00c801715354c2617a82f7010d4c1695c910d17421ab44e18a1710963e367c68b76a6074ae49815301a412399400b93010bad4826045817d1cca175a886cb7f17262abc5c6440b80c613842278d65091e351404f801f0aa21244980910d107a175c8899209030a18ac307860313ae20f42a8801f260a006c2888c5125b6102c43182eb069a0c74208881501da0cbc08c52db85ae4b6a982c603030a023432c510d80c635146b285d907aa113c3789305221a06141f3801b251e1924394871725c24ae4944510d889e018c6b28487091e351498285d90de20f9c88687290e2e3ddc31193090a2649d400d8177116a1a02886c551003e4c042eb93050bb24c1c1ea86f1221a4ae44258a15141e396462292c310e21e1c28983e900354436400880d0042007c1ea86f10e261cb498587870f7e022c67392891e4621c451188cf104e2e7c19f923722194c2e0108513003606041ea8ce725123c8c400880d07aa438c19f882713fa31144388757250d4c2695c83d525133ddc9445307969a2d742c38b92a513212c50a8a0f1cb2311496186ad25114c1600f93010aa221042eb92098ca64822981ccaf18d2212c966530182ae05f409c52f5a1ba0c82978c01725fe1cfa96bc54b25ae1742964cb7f172a2e4c9648b86a57f119c03652a39bba307a031c3df00c545fe4228bdf2476173204dc8450aa6026a031c06308d245fa92dcb3917262e3468a8b249bdf31d41788dee94270bac1a68a1306352aae555884ea4ab2cf492d8b96a2ff0fac95f80630d820f9c92a8805100e200440d92a30e4e119c38f929d22fd4a8e95185cca4ab018c39183e707d64afc031925525ea4bc4393917ea5ff2e7c324801b002e4bf68f092fb8b0e27aa8bfcb9f0c9245fc8f880f513154be63dd9148a5ef2ce495acb95256a2c3a97ad28f23dd49565cf848f24a94a8e73284ff25453f1e59c8b8d164a0b7c3a88fc6a5e7310421e52f18e3e018a977d29d069a))) (q (q (ReplayFast.packedGroup 6 0x375c9764f5781763d5c2348b9ea6870d5c79990fca6830bc44dd4f5780c63d5a99fc0fd22e13d5e325884111463d5a6aecd5d16054cf6324867882170cd4085833ca6633b148b88332a633363c59a53119cca45c406382010b9e0cd4315833f1c794c1659b80f5164509ce3a88d0b1bf21e2c3e487c7029a131c13952fb8172010294ec0bb0d8211a4393846725394ba60038b30a5cf201440080a4a5a7060c96952e5a4ce2e52969c17b0b9d405680a8b4ea583193496085ce8fb3001c3ec52c182e619fa11fcf0f047e109a924c2c9051d483e5988633165939561758e5499f70a141e9406590262014995806519f547c68a88332a29b21042e885d50ca639928a4c16d024d33ee4098805067a3b1467d80429d473a8c5ad8b4b0b122bda751c98b1d45424e59680571ae93b9e0aa8ee69e57123c33d4cfb90262014103833c983b10f45b84bc390263cb49684a4982be292202bc05716a5071e32990928177071c41e932519f6154c2a5848f1aca11b40348f2b1786020c24888050176113c8a4886110ce0f2420a841b01de046c60e88670792453497651498112022c41e8d6500c619542e9888f02f627d43dc4f2b838e20f49928861115e071c41e8cfb0a963594992855308da01a409c85d30c56218443380bb089e3cac92583c9082a106c8a680ef1dda3072795c1c7264a2af253fd1491e5629fa111c223104d464e058804099f7071c992883d19f622bc4304cfb838e4c9467d9309173d453643392d507924ba25e1c64d178541d60e882409c27005c83a44f1970613c47095075a2b6453400c907523e1418e0e881bc9fcf2cdc6ba8b22980b0bdc90745c78ec244920e3c0bb00c6113c37892b9038e202c2a585531a8a11b42478d65090e01a403585c70e363ddc5cf8bc30c56192c6024bc38ba619ec0b981388b8f154c2a5881310162014407873126222e7c325864d0c924be49688f2b04123cb471181ec818f171c06346dd977244922e3c201066a0cf41ad92d28b87223c69385cc838f02ec031844f0de2071c36e85c71786170a6d7c1dd06352f0e2e38573100220349968d5101622f0a3f4d1251639171e2e3871b1eee11b403492b9089e1bc45cf87e90c56301692592d51f0621bc5118e59248e1ab42c38b7e8fd31c6c31184871aca123c33d85130b9e064498f917320a5171e22786f10b8e1b762ec931b25f5171e9a088411a8a09fe6b291930b99071e05d8063089e1bc498c87e9038e170c2ec856d238a4c6c13f800725d62ccc59b8689155d09fe378873104fe4c1452c86851042301213fc2ef0dba075c13f45c3a0c641bc7be8572838f1fa424784870e62202440688010b86171c98d8f3f038e1bbc69392e7067a0cd4058810b1e15071e3989343091e4cc433d8195083e071a2e3d3450b871fa4232848f0e62170c98d8f3f01d2038403685c70db6349c97386490f760ac404281d71fcd349e2858e648b8f20044068809091e121c53f933f03ae171c998867b083e349a2e1c801101a20243f484870e62170c2db857301c236bc36d8511067a0cd43dd8041062e3cb22e1c80d0fd2121c398844f0de2384496085d90ada47142e1910d25ca1e1c36d933d145a0cfc9248e3ca67b203440481d7037a09fe13f8320a5cb200440688090dde36bc538832901854926413924924f54b06400880d0ae628c407480e11b5e1b6c19e91730202417c2e74daf900220246d78a7e8fd31cc46a2846d1aca01a499e87e9252d3b0e2c38c2e8fd34b943c3880d1aca351495c844f0fd23b0c315924d24964b544378a23144239646349247259614dc2c38b3916fe1a245304ec3891e4cc42e7867b2582107c00e80b31d851fa639892e50db611b46a287e90a223c443dd47e9900220340348d650fd2173a972c801101211b40348d45090e1cc437792e5268a4d1c3268649041a45229a3c801101a359424793310b9e19ec8b9841f066d4d162278e1125d3001c97453438c9a192410692f8a67f20044048a7f1e564b04326864900314b96400873125ca4cfc0588c5ea67f202440084870dde082c53f52e59012200439884870dde082c40692e4a63302ec3988063089e1bc4420881d267e4d042ec931b260a1a1498c53419082418c83785730caa4aa299fc731108235142368d6500d24cf62e685d5014a3c7405c8e4f0db14cee0c890b4a56703a40708c7500da4acc0414be7800e2ce45998aff22f62c5459a834317cd4ce61d3838897cf209c5f39032a66b17347be85d493834aa419047e9a2e60cf205dc063089e1bc43f480bb100a202c409854b0aa63514236848f1aca1c4c39689f91381388e4098805067a0cd41a88fe4938301a4988862b13822e7c32686492656388c4dd873f06ae081c941c1010679388e19f8e3d116e42d49418e22a6570cdc19a8041040e45c24e0ce110c9a19244e053118ba604e40b9867b173d02ee4fc80baa61320f48378fcb1efb05fc95446d99042205436c833c99f720f499540bb8fd2018c37893112612123c389872d089e193432489c10c5602ec5bf8b93170e3c5c3cc8cfa8177113c98d864d0c9227043158f7d08ca22dc85a8195032e01b44cb878722a221bc51188cf104e0cfc19991731e1641bc05d880106693df6227931b0c9a19244e08e650c5611b47be93350ba94cde0cb90b49efb01a43159173263e) (ReplayFast.packedGroup 6 0x4bc37880a524ae18ac17c8845089e493481692cb07420e5c12e825f00da0064935c465251d40b650a8a0f1cb231147cf8f1a8b871cc417c88450b9a174426a8d65025e09742e1880303fa418a2e1c01d102a15cc0dc810b01d5031e0638a01134e123c2e1931d2642386e3d788a12645170e42e8033108a018c2e188032059031e42e8033229a04d450082f9134e06f403187311c36194c40f80c69c37211440f85c2940306f4019885d00c61bc48bf862b1fa2026c4dd89a51472386c50089b29c372174019917f1fa2026c70d502d90ba00cc17c88451b61269e42e8033205a018c4d344d5908a17342e884d5025e01b24d3c84505f2119c9358fd1134e1752935c84505f2269c2e8502d8e3e2174019917f1fa2026c4dd8063147206f44d2862b0de240b401189b324bf1e2471e4a398082010c51c502d806621748bf914d0caa04dc23481c683f707ec0364a7f826a0e7a0fdc3c110cd06f6389870d00662174422806303f641bc09a813714fe06f45f94f2da4be33d20dec6a105f22114837812f08ca01b412e83970512082c0de4bf3889e45fc3158bf294ff20742e18653090e386c35080190f6629fa70dc64b010a4c820fdc70d006621744228025089e11b46b2848700d61c6c04d80a50b9a07b431581fb17e64a3c6ffc2f90d4243d4104801897e726ec4d080231bc226ca0fdc81d0ca62fcc40881fa97e7101c35090f50db629fa0dec25d0379171640382f926b907ee0a082f9038d00ce0fd885d1d8207ec65d854b03f62fcc39480330aa61c5c9a7802508da01ac39781ed00d203bc24884871aca123c409880510ba018c41685c525a60cda36ccf831bfd17162a98813100a171420d811b205900ce0fd854b17e61cbc394846d00d61c5c42e802500c6226c0f6854b0aa6204c402880f0066227436c4bf38e4607ea2e2c813101e21141cc8ebb0b8a49ac87a4bc38ea2386c68546d9908a222447786531e5a1ee20fdc85d108a495c0fd4235846a0ae20fdc85d0db207ec2a5846d00d6009439681ed1aca123c5e18b9f26a62fca822d32716212fce409880f116e4cf49ad4bc38a96154c978482ba08a27aa0fdc82b0a961b642438d65091e154c42e80630e622f0c9a78623173e4d4c98b8e1317e6097c0fd823b057131fe4518b9e9787152c9a88b9e90571b642a5846d00d6009438d81ed0e26121c6b2848f10ba018c415855310262014407935d18fe2f0c2a58b9f1026201432493170cf619e436d841f06694d76042808701064be2415c54b10ba018c4158b9e9eaf3d5c5a4528593b21d125f9c813101e4d7236cc54b0db22e7a4d3c12f00da23c61da91d48db3154c409880500c623c4233881310ba211403186d90c9219342e28bf300311b66247881310ba2114031867b0cf2106c0ca86d8924f0974036482b900a211432588a31111009642e884500c60bb4493802509c215b48e290dd1d5e4bd2012c0250e2e249c2a5857310ba211401283bf00c60384074882b05da11944d390dd00da205c1cb881504ba1a8a4d3c2ed08ca1ca486e806d23aa4d3a415c2ed0d721b0423588151056437a4c9c2ed07664a32012c025124e152c2b980e101d228c442e884500c6119417690dd00da0e5c12e89bb13aa165c4d346d9a3aa01b2012c06310ba249c42283bf004a152c2b980e101d20bb4422846521ba01b41cb825d00821b62012c54b0ae6009407080e914620bb442286f1091e1194396928521ba01b41cb825d137645fc4d389a5132626cc31583471401009601280e101d2152c176884508ca4374036839704ba4d3c325917e804b197407080e90a96155417688450de21ae4360846b102a437c86e806d067e0e5c6ea825d026a26ec8bf862b0c9626cc0128e3d00461e6438489a4924f2174176884500c6249c2708d4521ba1b0439183971baa0c8409b86e904ba4bc29aec01903f643d2019c9eb00662752977c20705714b9e63492ca98ff1a84422808b011204d497387bb073e06d43774927a5de11b4035806910ba2114031892701360bb41d9839718fe02141304c7f85da21141d98397013606bc63f535b803243d479682a70fe54d662e2839ea6af0d4495953558032081c87a5353826a19342e753518c964a82992cb470b0e2d5a95ecca1168943d695e80189787201453f8bc325f131fe17683b318fe43d2942c64b25094bbe42e8063124e026c36082ed108a119c86e8dd5025e4a02493c2ed108a13546b290dd0d820e5c6ea92f5026e1ba412e923a90bb02ec82b8927107a4c9442e492781761c5c49352b3a5a60402493c0bb0e52249a788c08d1e21249e9779057268a02ec39792a7124e119405d872f20ae4d141b28c7514e24acc2b691c50646075c9a7c085010e020c70952b3924e119463a80bb06ca4bbc2a580630ae628c4074906100da203418d827d050610849598198a69b10bc599534b841a0cd29a4d19321c5249e82b934501761ca43978717124e4a9c977ccbd0175249e05d90570e2e1cbc394846d1a8a4d1403186f1269201ac1b28d65089e249c40d82eb19b24b4c0f78ac125de0c6c31583a125c249dc9658a15141e39646228cf525854d2605d93479036412a830c54b266a4184837534581764a761ac8e56a0af1c8c05d405780ae2d727abcb8f0bde2dca44dc8171082226c82b40bb81761c7c7ab929c9baf)) (q (ReplayFast.packedGroup 6 0x188c0a885130b76104e2e0882882a3018c011845f00ce02ec42286c1018e13844fd8413135604d40a8808293571cfc00c92fc934f19d421340bb8176031c4d3884100c6227401249a7934e21144d549a7934e26ae22e885c934f031c01189ab090e269c30491c50a96018c3118829091e117409b85c1026a4d3c28982f904ba384c1cb8207050a0ae24d5c7230175269e39480ba918b207c13c44d5a61a1cfa05dc4d5108a117405d48298bae05447c982fb2475135622e80230bfe4714270806310ba433c1798399072e04dc12e8a5887ff0b5c867828e83db433c1cd40c7818e16cc26a8063018e226c0f680230b6e13841ff862900ce05740b18bec87ff135401191c500c616e42db83ff08ba4d1226ac0c709aa16ce4548d3689ab13540f680c7004618ac2ec844f0de21c5c8918f771f3e4c0c51044d58e46031a0f6c729018f008c063860303da2e7a1c8c2eb2501031e0f68b9f03da18ac01185d9089e1bc432580c70722492c88691230b0e2d646f08b54818f008c270860500da19bc335866d018e269c0f685d900c6113c37882cb0fe61e1c1c8864b0c9a18ac983912310de2884634884f074220a21ffc2f31f250e4622f80c683db117406341c797722b32063c02300c6217427085b921aa16dc2d9862b0de2031c23684d50e3e1c3417d82f903da020c0e340c78b7216dc8e285ff02a23e4c17d80c682a30be412e839e818f02149908e828047018c011801f004215442208445018e0e440a885cd0b9e45fc40688410e52231422f872f0e2e4a9c1ff80891401269696792528fc70d7c95943ff82724aa4532806713550e4641e886710c2175405283ff072229920a8c7e30046031c2a8801f00c6269451c8841229a195478e8a6500ce05445f6c72f102e22742138be7a0e6221a51cc9a50fc6008c0638063147202340448cbd0cb128e64d3872f14031bc4227845f25c2008440d8717041e442495849c1903644224d3c6490c9a006a4d2c023018e1544222887c91e30e5c15284228827433c209806c91df203419b47e38e52031e01180c70fc6007c2208551118b4344795482d85b2231211fca651381031e01184410aa2007c063823f107a175405292d8847f031c0118063047e20b43f1845f10822004406862b0882007c22786490c9a006c22e924b11e21c6c477929691e31bc4227884125aa172c400880d0e623e0c988932c91df083419e9357066920b601187e3004608fc4068801003e018c324864d0036123c3268649116e0b4485a87f3032e4544941427f900220348c3423f8046154413f823e8fcf20743f3423f804611042a885d5018e4cd4052806308be20b400f8f1d02a2019c5328021047e079c22e8d85252d08fe47788b9047d23be324801b059a23161aa8420905b018c01180c70882117c2a885d5003e3c740a880a514ca113c37888291e1e1c4c396834d17cd20a645b8649084e0b4400d40c78046116c06341fb962e072c58040c78046211422085510baa04bc0fd80c68b972dfc5c6874f0b9509fe22f845d04fd031e01180c70c961f8e22e8b9e818f008c06384452629172e5bf8b8d1ad23c52230c3b50827096c92440c7818e008c315844f0de2104c22e924b25923ddc95c846114463e7c96a44619cb21ab4650441388be008a063c023088221142a880a50baa031c389812f0826116c8674413908a018c22786f108be104c17683970b962e5496189c3140a209c952833f08c20c6c13e806c8b9721141768397049a117c7bb844f0de2172c5c98b8716fe3c5c3ab8799137a2fec3a245cb908a0bb41cb845b004201b412d845d25fd104e3968412846b096c11a828e8827117c01081e908b6117403687e304b64a3c00d41bd83962c3a063c0230882154442285d5014a04bc03180c705da116c03690dd072e096c13d80330035031e01184410aa221142ea80a508be04bc031845b0e5a01b4867802103d2031c00d825b05960a3a063c03304f637c2019c5030a221fca012c8171111008e063803310ba211401280630046104c5ef85cd22fe2fb42e58d650ae644c460988030379172e35c91308827008c063803310ba21140318fd1013617541c8841310c22244414882d114e0ffc4628e828827031c94e841289ab1ae440a4413818e008c1d087170c56113c37884d50e463ddc2098f8310de288c5108e5918d24b2c96645c396521f7459044d58e52031a011c0c700662174422802500c6219c011917f09aa0be48ea4023908a113c7e8809b0baa029409785c31136194c01182f922d60062011c6f113c2275439480230b9626843448aaf0bde27ac57080eb0ae5172e042870b0f72227447745c3908a3f442ea812f014a18ac22786f10e52170c17c8ebb072e097412f81bb00da006428685110c9240a439192b91eee119493a902d109649447ab8f17137a311493745c39fa2026c2e586b910f907b64dd89a5004626cc51c925e818f031c39681ec88272e0c6ca8b9683db269c012885d108a00cc2e18fd10baa04bc05280c714020be403181ed072e3aec50f825d037643d4935806c83db21147e885d5025e029417c83b503da01b4232841310060be45cf864926a9104e00e8b9f0c9229a4209932a8b87217450082f90066211403188f109a906f60dc810a818f2174422803300c600940de89a71402031c2e18fd10baa) (ReplayFast.packedGroup 6 0x1af404f4983a19e2172089c0a30d7e044c1a68d028b873e0c43841138e3e028c35e874d0de21c9c17983df11961e0c25d84d909ca137c5ee811314c62a8456b8b87171a2e545c98b0f164a2d2c5ad85370b8618ac67a8f2d0fba308c5118a21057e07c41718ddb18d2018c6fc84710bf22f322e1c09b07be0bcc37885cd100a15444c189bb03de3aec3ee841b24cd044e05186bd0de21c7c39382f307be232c3c184e509b22f7426f874d06ea2f7c31581131f063e7c71e8a251b9235741a18b230b8608643e44bdf81360f7c17985cf0b9a04d4402855100ca2a0c4c18ebb08362e7a5ddd27f24e1260e19e833506ae4aca465c3b505020e5a089cb9702262ca242ec2f323ed20ae8e28d608827194c8c743198f5a1fca05dc3c113ad028e05d87270146008c3658319143e0bcc92b89d7051201fa05dc0a324ae275c1e083df1022104c05d44d387e641f225ec1350031122e17d8bba86330efc0f189d68147028c5ca92a51ade3842089cb8b17221e24347838f14d62b7c37880c718d227646fc8d0b1c663c843a2814d098223a449889411eca10f44e78ddb140a279c41387c906860a4c16040c78de227fc41383430e4e2c4a051c71f0de2166c7c180c702261a1418c862b1f3e288c5108a251bb627646e4848b14c62a845c38b8d172646ec03187dd0ea2028c3a187450f8e13ac25e8437095606944c1448b8c561aec1768f830de238f419f831f0e4e1a6c34e9193067e200c8714319901e0bb47c18319171a2e4c8dd875111362f7c1ea85d9064f346443843198d760bb418c833f1a050c667c186f1101e209c4fe8c4510e20f5444d80ba8227031c38f8f8306ea008c378859b0d960784089862b1f3e288c5108a251bb631a44ec8dc906322e1c5878b8d1726018c61d87510d1e3cb43a187450f8e302c27584bd086e232a18cc0230d96076c18c85510a96154c968808325fd0c6601186cb03b6078c1768023064e15bc2458137046a0c6406180fb1d45122e1768023091608d42ea84d321b9122e011812f0b9201b4273848b0a5611344f5859113a90c9e17685d90b7247140d482351ba24b1a089c0c700461b2c0ed81e305da1c7c378882b171a2e4c3a88327100a154c0894327972634dc4dd8c131a6e26ec17685d9064e1704425844d142a11bc6ed80629057076c0f1885d0aa2152c2a9882a90bb217469bc2ed026e0c9c5ef485d90ba17442e6812f00da134e25884d3008a00fc24a485da38a2172063c727018d31fe2a88c138ba2173409784b100d92fb66fa8b8e94731764500c49f0b99031e38f8f830de20f7c06386851006203c408869d017604dc44d839f1f260e64315824d04c20e841569333171a2f0c5c9489b826e2f7c7c983990bae47140d4816309ae18a205dc69d0d36204440180bb2421031e1ef802311361b2c50f8a01026a031a500c6cb143e0f7c50081e505f20e7c1cb85b90b92433c27385030a563c4400c49a5849a0e5a44dc3df0046226c09a86cb143e031e06382f9073d226e4d280230e3e28040f282f9143e0e5c1cf815500da2f740f281ad143e188c44d80190572106420b8a39173d2f762a58a59a38a15ba51cc1a90cf9226e011851f095e226c8e282a29403287c14489ab87be37c24d2c0230d95106e33c841b0cf5226e28f84af09ce21760d48b9e818f287c06381e490530d8c910473f802e1cfa26acbdd0c5106a630081a88923460c0f244878bfe15ba236cf9323891106259801a882704dc1cc440780d645da193c5d709ae437411acdd5073a0abc1304113a3762054365855103b626ea063c289073502ee34d869d0081018e6ce8b868047027c38b8063013e031c0898841103a223c69387b11112467401180bb046a217422e8c7e846b13844fd82351a8a4c6c2a585d7026a135211ac551003604d42eb41138046396c04f80230bb2044c422885d0e1a117411a4113813e031c01180bb064e21742a884410bae055c8b9801f027205cc2ec845d089e1bc424887130e3644346eb81131d450c9e01180c700c60c9c2a591c508260c9c2a5809f018e02ec22785d7026e11b4040880310221114350840688db1c4c04f43278176008c04f85d9046b113c3788713260e443495c884b142a39649238f1502a3161c5a240bb8e1a027e04f85b30176008c193809f8046138405d815108da15440638063013e08d4420889b22c508d60118151013e1ca422786f10bb23ddc891930314423e7c65e89a4813f02ec0a88023091e359424380c70bb2018c22786f1013e203440088411eee08d496487310c464c0c28989ff1d46209c19f8828846b02ec5cf80bb018e26aa04fc0bb02a2008c270846d0aa2007c2478d65018e458c2eb8605046a027c09c817311461a0204fc02309c202ec0a8846d0aa208d404f9142846b008c27080bb02a211b42a880c722c618146b285d7003e1244247823522e604e40b98681116e1cc46918ea2846b008c27080bb02a211b42a880c722c618140368d650bae123c2438063026a280439886230a26006c16390cf0469280601184e1017605442368551018e458c4d5c48f246e3a8a0a8c15108be415a414c27f0d83393499841518e46054405d80c7173e21142ddc8a321f905463918845018e008c270806302a201b409781630732204c17c82fb2511054638f8845018e008c0318487091e)))) (q (q (ReplayFast.packedGroup 6 0xd1c579932517be49f24bcca5b15322b3c6578c6913b22b3478b8d6d1afe09d4265814d00b623844c3865f17fe128c3228b568cbf13d484843db9436028c378859b0f3238dc1ed8a3b1562197c4378a231bb636744b489f9162125a64378a2113b231a45118e59029e2b3478b8d7f17fe132c13a814d09e63e84848465f93f218ac5588a3b0f322c4421c8827067e130c4e58d9d0afe2c0a261cf1d10262034063443993fe28144fe8caf18d2273c6228acd1e2e35b46bf8d9d1c8a307c13a84cb029a326a1edcf771e1e27e419f8f7708720f6c56d82eb1e3a272c6ce857f157d10e61a3879910de1f7451182151cb22b343588af9089e2eb496243db8f323ddc2cd8439139628846ce8c1f1e4226f44e18bfb07b510e61a3859b195e31a466f843915f24b145ef927e88733c5c55b8d6d1afe132c32f8561029a3f0a1edc4f90afe0f6c14d8bf5098610dc23a84ab12ca25e21edc4f9007a05c403d888d12d225ec1ed843908ea23cc21b837d0e953c866c78d9d042a15fc5668b5c9e3b32bc63491069e1f27e441389fd188a307c50289cf1b3a27fc6578cdf18d21e6491a8e3d1e3a05c427c89d903e600ec03d888d12d225ec1ed84391e1e256221cc4f90b0210e423a4f1d95b60bac1a691069e1f0b9c1be8fa9086e2fd271bc0a316121e6450d86f1257a38dc1a38af105d63a969468bad18ea138c04f4e379c7a18ac92092529c53065c62e4bcd877221a2530c8ab10d1286e4fc80a30de2286c5528adb17122e045889077164e0d0c4138e3d246a28144fe81f3139e31145e68d9c9437028c3788a611435309e2ff8a3294c33ddc53085551eee166c3cc8c270eae38a44e58a211b3a21bc2bf8b03209e2c62714ccaf18d2276478b8acd19be35b46bf8bff099609d40a68deb12de25d44bf805b00e64242613c79915962a545848b1f0686209c71e8a0513fa273c6228d9d0f3a2f3660f84f902e2002c4b34a1b9eee286c530cb0b16424a2c5bd4a1b9eee1e6450d880d100221145e68caf18d2276453092bc979b272c4ff8a211b1e209c60f81ef067e38da530c7571e2e2b346b68d7f0e8a07ec8bd837b0ab63d6250dc7991eee4af403f8a2110de2e7c751862b134b14c491b407f8eae32bc63489d91e2e2b346b68d7f03f60e843a2855b049a256416e830306f601fc58a496185e60f7c4d2466183962b32063c9d918d235b451c8bfe81471c9c051866117161c7c5c8883d172a21140638b97071e166c73b880d1016202435e86f116260d3435f8961238a2e924b0c7890d1e40547148c6913b2256450d8d0a8cc3028c41e88450d7a1bc43308b390e3e1c9c58780f5164a309c5c98b4b171a1d445c387990d1e2d6c5e68537049f2884530824e8cc31c9c35e80a3107a211438f89610cc2309e6b78df08cc3028c41e88450e3e258437886bd1002203433092c51aba37c44228c271d072cac2c38b2c8cc30d347c18a0513fa273c62285c31f3e0f540b8833503de4c641eb8c7925e619845c447d9a3de0cda35fc06b1d49167e3cc8b348227038484c40a38e4e167c08986bf0e3e028c97b459f8226167c35fc2eb069a0f2418d86bf03c6275c433459f8e4e1c7c05181130b3e22bc22c87d925d9396e24f87428147044c0518741025e2612515c9dd1449044e3938a2b02261c7c5ca8b13172e2cf45c88b8b0de20e3c063878905d60d347148c691a1637e41d085d91cb60c72714c789139638a46634e5b8d1e27643a18745093e0dec99a85351eb138a64f289ff1c1e086453d40c79652495463480c69b0b17e42fb88e094571c9c38f8a2b1726044c59c80f5164a0bac5878b8d0ea22e1c347878f0de20d345e68a2118d227646fc8d0b0e8617641d08a61093e0c7429a9334979b2d6c5c68751170e1a3c3c78ad71542298c7cf8871119a366c83c92670c8a35bc47b8b4b132214dc52189cb13ca30ec03187c71fc2427c17385f722f9290e63489d9179a342a515c7271b0a290c38f86bd0de228ac6f88d6f1aba309c9624de181f60102613cd6f264a3e743c78827184e288c51287511bb637243e482191b1d309e6b793250b863e7c6f08c269be32e7c5d68a929bc30f641eb859b0cba1d4469b8dd70afe15ec714837d19b9375e55f8a890c8d375617586cb063e200c34d869d2691309e5ac927b0b0e3d32515c9fd188a28144e789ff0de23e0c2e18f9f07ae0f645158a6715b62e245888c3b0d1e36745ae8581184e3f82515c9fd188a3e7c1ec83d71f061bc46ea86618ea227fc6348e3b140a372451489fd188a213442587c721e60eac2638661213e26344c788ed14562f526eacf83140a273c4ff86f115a6297c5868b85187636745ac85811fc20b9c7ac4d858e4e044c59d8a430e3e1af43788aff1b0a209c1a38ae7165a2eb46e8c5871655361659a8b370f1e1bc42cd89ff140a27f463489d9139e3114438886f166a1e3c55c931903e61a3c3a88d9d1bf21d0c6068d37086e13044b284aa9acb1a443684bad8a962eb269bd0f309f2279c6ed8d9c97c72524634912517c6305a521c1130e3e1c9c4b0c6f125d625840038d6f252d258698287511f06290c55c8b3515fe2c543478343176e3e2471e89ff140a4b7c63489cf02e2342c6fc879d098e258268cc3a705be0e0a609c343068e2b925efc54b0bfe28c25e6c3a907560ddc2618f8a8d7b) (q (ReplayFast.packedGroup 6 0x4756139809f230620f44578ea31e7e121c7829060a31f3cfc2439187a0d241ba875d0eb1691460e30486030b2316447c8cf9115d116462ca859115dd43ae2ca8af49f23165c2ca8b4292c72c541a28ae6813f09cc05180630e621bc4025836d22f6027c5c38b8d25ca1d3c7cf87dd1e5a288c0f782bb1cb243ac12049039eea3e4223ccddd13ed027e05180630e6209cc8bd914d0146018c3988273013e460c343917b06da012c4818b9f1f5211944b18781137a0b4c1458c1508f209028c1c06301461cc4139802322f6240c7d48b9e9207028c031873104e645ec4814bf3826e021a04fc06301461cc4139868722f620f48c18b490a9618248e985730ade0394232845d20c2258c5f989bd05f2311460f809f00da0f5446551838b222dca8bdc36d0096180c45781971a4619f4324864d245645c28bbcddb1b1d45ae1448285048139b613980a300c61cc41e48bdf107a39b44338e8f1caa077403684e31be139b630689d703ba15225efc8af1b51280650090e49237077472a44f18a661252139c27309e23842219cc69109a0c0c219455ba35a4712278c273172e018c5c880a317062e2c964873104221bc42cd865d0ab6209c19f8bdf16520d1457d81970096046c5af858709e2272c19f87610d0e2aa45358e6d142a396464c81c5060223d42be85430a82332436888bf0f26246a736ca6b15be44945e9884d109639dc59e83a1075e3f0c1ef82f310ba12ec1cb842104f61ba2278cb290cba2e445c18b970ec22e2c3438a6b15be1bc42cd8caf09e239b464c4bdf80c6028c964827317be43be57d858f16bd2f7e03180a3259209cc5ef92a48ab7197403182731722028c5c18b970ec22e2c3438a6b15be1bc42cd89ff195e13c464c90ef04e62e5c0518b831716018c5c889ff195e326437884f10cba1d843438aa914d62b7c2cd82fd18d221344258275029a132c2ad8fc2a1df2ca4736c1cd18d2213442583af0606132c7368fc28ab731a4426884b04ea17e4845855b11c109ce03180a3259209cc5d0827300c6028c96490ef229a10bc86a858b16ed45365b8858b16ad43be5b9858b16b1123e5bb859715f110e62178b7284e7018c05192c90de2166c32e843914ae2b2c5be8b7b17021e3c5aa848f04e621ba247c4390146018c9648b5517022df45658a570cba1bc42cd90ef163e123c5788345229a209a139ca21144a31a46e4858704e5123e0cb862b16aa161c5a285ff091d45364ff8a0518d237240a8855504e543be21c80a300c64b245aa90ef2592450e5aa91018b1e2bc2877cbdf02a110e632e806301464b24378859b08722b3c52d8b8517121d848808b5721de2c842c38f8310de28845128c691b92212c4268bd3029a490a877c0a300c610e49648b5721de4426579858f16ad43be5ef90eea20318ac5ab93250b1e17fc8a68af2a1df161c5a3443980c6028c964868708722e3c3c790ef258a21bc5118e59220143be031843901464b24378862b21de17fc884882722862c9c1a28af9229b065c247c67b091e121a8a1cbdf15f2163c86a51098d0e4422877c0630872028c96292c892d321c44ac829f034e43ba21cc68700c6028c96486f10b3610bc5698a5f228610e47c1886f1446376c4b486d0887310bc34386f10872209c7c190d50afe15ec2c786d115ea272c5ef8c6912b22c8c17f92caa287018c21780a31f3a4b2221cc42f14be2b4c3788438a2472d1c2c88b70a24305640ad831ca23f2d242178b4ca1ab2d642178b5ca17302a406a406380c62e5486a90b8a21327fc657910192c6121a86acb5f254a17fc85a819721a3163c57d50b980c638427f4c5911729156e228855b12b20b9c17288ba9cc306147f442af855e0e626dcc2df13dd174e2e68db90ba5357e41e86091abe21846698e6102aa41bc84c4bb1832e2ec284fcbfb137941f63bb83cb10d1396e5fd8e5a9b27006c6c95057a19e0f842134fbf995e25247df8958a05b007407640638e5a018a814cdd305f620527d4c54b0add3cae1ea8f2a9f432cb416f8b189e9b2cc416f8b1c9e5731441aa8d2c9e430bd488f4cdf8dba337a787c7b517722f4a6f6c5f30ed6212a415c3bb03ba0bb418d46dd8eda37b2229c08709690ec645b8c5880ff0db40cb842a80c727e41d880a316fe1bc42cd8b9300c601fc315924125c9018e5c3879915ae298c4b4886f1bba018a03fcb4b01462dfc5c98757161e2e1c378807f1672114c59286dd1aa9114e3158a6315422b5c5c387570f321a1c2cd834d0986272c51080630f3a30ec60f8c0d203205c44b28b5b1fc20b9c6e788f508a6197c4ed8bfe80ff18ac5c38b0f0f321a1c1ba8845105601fc1a684c290572e1c56b8aa113962884031879d183e13e485c4669826a3e4c415416982d219a244dc2fb11353a963d184730da138de27686d09bc714b42734dc59e1a219a66fceb31f15326e6e2867e8f4b07cc3d2910a9437133c356497b807a00ec36a4979875e4402243c54b090d258e378844f1bc6027a1edc27d22410ec650d80a30de20f6c5858b7b12f2258c1d88c9a92c71bc44ff8827068e2bcc1758ea526490ec652d8a99159e0bf46578c69159a3c5c6b68d7f0392113c265814d0762288c46788270ac20d1c5a38bad15e50ec6464896310de21cc3cf8f8b076125e65bd86f10b3625ec4ff8979193727e45c4497b904e) (ReplayFast.packedGroup 6 0x1afe35f883d0b6622a41b28ff9079233ac48489d71a3647de14591ad24ce0c6a52cce5918210d4e03084c305d60d4c41e85b3115233ac27290d90516275a35fc83d114a48944eb81aa898747dc52c910d0d7e2e2c9268b3500c249045b884c324be2c82261c6bf17122dec8868b85171601843788f8306ca130c510924aa49b47dc9265267816a03b292fc72f01e9493603086bf221a2e145c58cbd17121d445a38b711b0e283c622924b9b362d5a924cb4716e216145ab46bf80c21c8c35f5243800e2c52920c48724771df4011521184e20cca35fc6bf23ef210489180608d7f018439786bea383283c42946bf80c232f435f4dd5a60a2e42538cb8f0f1e2e5a35fc6bf221a4a9a52cc72300c1235e0418087010a2f7a392c3651cad13c6022808709e11afe46b854b00c20d4c1758a710d7a1c9435d86bf14b11aee35d86b71ba929c603088d7221a0bac1a9881b0a961df40118ce5175a15bc2ba8a710c0e4aac871810119b30bac40d808907d2083c66c48d780c21c8c46b4e1f8032387a68bcd171b0d44de1779136a353464c51648d791ae4d1c03051a7a352212a6b0cd611679235e7b8806111ae49b44209123913a43f246bd10d00c21bc446b4d61a69a2cda46bc8d706a6358246bcb7d16de49445aa88d71b35443639480609d3306b40214d6190361e6417584c3139628846c78c1f03de0f5466c4a1392222ca2109d2871705031e1418289084d028e81180a280c3031c39388c500c2470406386bd00c61bc48919023042509c62e691a70bad084e5878b87108209c46b08607238a084c0f18a1284272e345c987510f122ce4347925b164a285416f83a71296376c74d86d30426086418542718b762e7a063c06116722e1c462806310821bc42cd87310422443481191c11726031c402854b169609c42ec85ef16ea228c33e8889032a4902138cb93171a37e474c8270a38334d4031510d80c2231439880630de234d45c38841018e20148e040c797262dfc5c6874f0f122ce410888410b36031c4f287c9057609c42ec85d10b9a127c5ff89db13ba396450b8c9924b6342c0df836107420c8c95483ef02e61082138cb8d0f122dfc3a787c90f8e2e4c8868df9098a285450b8e5913ba326478f8c0304e247da018c0d3006142361f683ef0e7d3fb67f68b5a9d17115428c87d083b31dec0ec86ca94cb07846924061918a0184031921110822254301908d20463a2c40285531b522224532923b22b93a2e30188951d1549068ae850b0ba548ee28585cea423018403188971f9e2e7a8fbc4eb04a6490416041398116007c25981390bad42363018895211a3a2a50dc4cb1435018603180611cd721042dd4dc38a1e142c2268086954f228c7354061973e448c46292110f720ad4044915d00c21af403188410de23584303853323ee12d434d84471f1a152c6e18a15119e209c553833f0aea12540848332a423448c03080631082022c2858b9f23ef1af42a585d7255215d28c7d16b0841424e8498b18a247018c4208a009e3f1a3c78f4dc38bb24714425874d0d96078c0784a01903e4702032c3eb11150186032806100c5019603188a300c913f699880fd05d608e2032c4fd00ca4b1a2c8d23b05810196462877d00463ddc27e918f0e62018c42086f1103e47dc8ae87b9224602243c385910aa2154c0324591a572459c2c889db142a212c2ec8f57140249422c8cddb0da2370c2c84ce786c2339a8fbc0631082470227ec8c50efa008c2438f8d118a1df4011854b231e1cc4031884123ee1e1c3dc808909fa1df401192b91eee1bc42ec8607109614cc50a8ddb229a2a9c6e186d0a3ef018c420921107de47da908d18f00c6210496b854b1082182c3038bdf07da47de40f888ea3ab0b4c2104dc38096370a8c7c8c50e62018c1f5808b1082207c1aa888f1e42142c54185d72526055c8c751c187d6223a8c7ce4f265145ee3d783ed1115226e2a9889a89af135c2eb4fe985d647026b0cd6125524262462cfe900c621048c788c522f639a28c7c3eb00c5309e44f8c268827210440f83fd07f6104c39f48c5908223127f4c0631fd22284420864b21f9460e4508060a2f71ebc51ac81f14693fa603188a11082207c87e8a35082619543d7930c9cdb0d0c53b4c278c96309a236c5b908d9369e40f8ea08093207c0244bdfa63e006c6d34969832a19fa3c9c36d0851172e00c8a9a89fb1744954857684e7201c18e40a387de1954445406380c6027c0518273107a172c5bc8fe9169e18243c9854b09fa15bc27190610f020bcc1ef88ca8f27027c13985cb16f23fa45a7860900463ea2323c9cf1b921e4c88582950f9100c606680308b97028c04f8063172a09cc398917b21dd13e67828fce813f028c04f8b7f00c61cc41398ba116f62df43c78a9515960844378859b0cba3ddc8bd8af10c8e2c7c1a288271c7a27fc50289fd139e31146ce843d183e13e40b8829f0b95191e1e48bde8b9725a42c08646813f09cc41e80a300c61bc4736809f23062e1c5c68af70f1e463c8ea91f71696152c93385cb1922113c510909913b241a4872849f0ba947568ea8b74801f003c23a518f813e39b4139883d0c06463c9085241a12248ee4c08940a423027c75151f78b262dd28eac6090b262d2a8c3c5371205460e1398e6d013e460c41e91d50b22152c2b991871f51))) (q (q (ReplayFast.packedGroup 6 0x21146944f6b9bd61aca41cc839168d3da603480670f053bfe03381e3180d3b163b88e969cbb1b2c01186c69c6b3b148b88e5c9acb1e247c18b909a933e4c1304d4188e2359221ac471086a1b42694c6551a2f0fe44444cffa2824912679cdd319fd02ee42288610176218a62acf7711e927e60f7843c923f31146484899a1aa2d5241ccd49169d1afe39488388bf32884649400f801e2e7a02fc1e10e4e1b2486d8f6308be4d02007c00f00bd14f60f1882880bf49247b4853d00be4b8c7b891390bf214f4679862b087249b47cf92b91a2d17e629e8b4f1a921c8c925405f99e62104329865500bd14f620486be80bf227440b836507d6270402f9330842f0bdc080409f8e4620e202fc2b5110d003e02f800f16962e1c59c853d0d1e192c5ca809f05be2d6c29b8b8715422b5c315859b1eea3fb44f789cb1442276c50a89bd042e20f45018b7f13f22e345d1878f13ee3a9443b8471193e25948728d810955085e3258b950c9a192439f85370c562e4c10b92251719085e1d385371eea0b7c4f789471442272c1488aa115ae298c45b82d10a623a743fb87870e9a21dc42987450bee17e4128825511d23e2c48f84731d4a158c36b8311042e07da29ec00f173d14ee1ad920489db1ce468c400f997a003a0cec5311a51003e02f800f0d1e2d5c5a382fd033a499c77f9240833b205c44e8c7d1eed003e924805f0c560bf444c8f6b18aa2cb45af8a4b15122cfc5ac878f10de240c5118a21144a14f429d8e591bb631a46e4909316ba10242d98b551a821d3466289f70f8e0674276800e98ab38d49498e351ed6226431582df0a6e0bf47fc84090b6622a43a688f31386206c62a924d16fa35545864ff98a6e3fe493a8b73244a2de27fcca711ff138d67b588990c562cac5a48b43169e1e3c4378a2118d238d45a78b490f1e21bc5118ddb1cb20bf420485b3168a1d3497686f30d5e3314796872f06de45ba71ace3516993dae5709244913322647b552938b0a2cc2945c371106d226617e889925154a3e2c48afaa4eb14dc93a528b916631dc00348999082194c32a889906b20fac9984899902e0fb444c45d3802e006c2e9489991321ebc4434eff80961cbc7a38659030605e477f45d3803227aa209c4df0a65017e6798b870d1e4a2c67985d316fe017c41e8a0280bf33cc59c82df16b62d2c29b8b9313de283c02f8412a0f30b4c0ef915488270bf492d405f99e62d2c59c82df16b614dc47a8a2313de283c5c38aa115ae298c2098b95074e21344bc8c1f20f21d7c02f4413a51622dc67984128ba74a2c679928f115e174a948c9dd11e54a3e352928f1cd64b22947c8b71c523a8a27dc4fb09de1f32209c841103e104c444528b99e62e7a66bc52d19ad48963c789028ecb1d940e68c10886700ac21948e38f42238a127c751049d435e71d90d6a3af21ac95b44fda16213f209ec01d0279023e04781ea8d771ae435d45c585f61712770c6091dc1416e32e80029c0f0614703485f90be3b02733c3c71ccd31fe4228c7e9b5b211444d4d4f904236b252ac3bd14a906ae45592251b7606aa501c8af1406353c6284c33a13a30ca74ad09d1d2913c601f84f089fb0d9c27e413da3ae04f2047c08f20b546d640f91b4801721ac0054bb18ce22ec235dc6990d75191e37986468b8b20442e248f187c223c211ac2ed04693b869849280883f107c9a14e138036384a0dbc6a1036d36364218d8c9c0f0224770485f90be381a733c0671ccd16de37a8e4483170bf40c5446d8b6e11b23d2c6f70f490ffe03583fea0c315b483050f585f243d23cec68f0f39462e45b918aa3931c4c8e4512f85be44ba798c83d1e612a9e3288aa6a51320849a552838eee4b6a915c2df2671061e3288186a3a7153c8e94dad8d4236b279cc81f1e7136fe34c8dbea3670d549155117903e445a8cec4e5236531ce40e919c94ab0bac63944118822295283ec8ad20f945ee450917a83b31a740ec52818c123ea213fc3e704fd197e25f865e891721142454409907a1022815c34d20553d7e4108f5e9ebb0bbc7ae4ce5903633921dfc83f077d424625f90908abf1a642af405d851a017293ac2df0bde40046ba515586da4552939c81f111e0cdc3d787ad267d49c626c8780a4df141c24d45d3907a180c2e98860a4d70c346dc8946a4970d94508924b169d39560f08e54a4972d1c5a4878f167e2d0c319886f144227646348a851576291c5958f3725321d443a28255049e362e2a18d8aa1b7076c86d4cf380c2206c67952418b122bca8aeca2110e127b649489eca23f36e4507510d916a30d27fbc8b51fed10e65bb8b6f16e210e45bc4ff9972e2d7493f91869a93447c5a2483986ca20e267bc0b302a603b25f7c6f71599130e27284dd0fed0186261883d00c2152c30483538ae641842b7406180c21c8c030872f221a0d4c261883d00c222440128cf7102e35247fc915d0a1614145f7883306e2013424a8d450aa204e26d4c01f0aa60acc2eb4bef907a224401288611d1e49021a9c0610e460d4a2e9cda90c0620f47fc8c5117de137c96085d286a70184397924b06a60184261924d24bf229c65d524da49a497a933c0071669497e3e08b33163e03d45c1524da49a2cf45948b13202a0b7c39b524da486001c5968aff166249cc4da524b80c21cbc1a980610e523752920d2910ba5) (ReplayFast.packedGroup 6 0x1ec436d91fd17bd36b67da8d2888db0bcc2364beb85ea2faa6d0c6530caa006a6a6ce59193132de00b801b007d2eb60e28d8a94931c0455747e78a961f9a2adc0db0ae90dae2a58a3101ce0dac2ad836b175a008c41a47e7a66a15ca075cf312501009644e80eb004a21043298cb6804b210444e80eb0d7a009457080171a991af61f687e681d71af4075889d102e31f46e946bd804a227440b854b1082368432990210d7903ae012889d102e152c42088151b5a007417c80eb0032194c35ec8850a1645e2075c817113a36b4420854b102a0be47e782ef003a39fc57083ed110e0aac35e8a4901d536b62a58817113a36b4420881505f63f3c05a8e7f0d7b20bc2a585750d7a48ea6d6c025102e152c4208da10ca6021c259902122f136865708d4d804a227440b884122460fac1ac88871e1647c2012c89d108219541f780249a9308141ae91f29a0b49342239250980336845164bf38e9a1b1495c4035a4922064422803517e619548104bf3806a21149248819113a0f9481087e70ca638d25d7c36b0d5529fe1fb8c7293c3137429940578f6212043724035a49200d4350869f1022211440c83df06b24a2402b8137150500d69248bc1006918a6044808305f62a0a2e2ce0310dd00d601a89e1030a49242e2808901161eec40c82f90c51217e1ef885e93c3492438b89e08b93172425881ec93c300d44229249103227ec97c89d50cca2784409935893c3492442292932492206401a89e113f7143428886e48c531c5c53f45c5a4921c5c4fd8629006a492440c92751e2249244228629006a206497c8135030a11f42e28a839a920e7a4fdd249103218a401a864d13c3275492892f90cca33bc828487d85560a9c3734665855a0ac43734629a492206401a85112295122e38b9248880f2d3c9478b5e806b00d41f0d249017722d46ec40439ffa2e0a01ac84524920f8438880bb006a203c3508043026e43e426b85d7080e0234257848a89af211409b84d721f100d692483e10e2220643148d4d006a022c3324629a4920f8438888451032278401a87a9249a1b942eb848117e500d61f080352492206438883f313a9122e314826102c6122a1f0c3e1108a21f440792490d421a7c04381370bae141c8b2869921f235148d5487d90fa492440c83e1041645624f8c25d073927ae240844c90fb0f844228a8322610f86422887d07c2203c600917f026e135e26b89fa87c300d4924881907c60f8497c49e18aa2154c23049d5a4a232d45fc86e690fb492438b924910fa1a64350869f22fe18346a2926693670adc3dd487da49200d4269887c93431d0c515887090fb20644d0887d0aa24d724d0c55305f62eba01acd05006919963d48d3080871a7c3508699136627544f5804313e201144f089a10bde18cc332809c9a0b49245e0c71109ab22cc61a4461808601143754035908a492442f8dad18022064230803509aa2f0468291598e2e0cea682c0211a8a3aec86784dd08fe46aa5e0cc0124922064541935d22c612045e044d5811a101c40c870b06763dc436386c5035a138413084d498034924407869f0d421a64682403590be36b460082f9006a4922600d24910be36b440c935d0e2e206423e92748fc70bb46004461908a492440c90f922fe11848b3935d0b8a11fc3f14d4f8a16141c6a74461a49211842a8881921f24d74409803488c343e44229249103217342e8813525f211842e2927926b911868ac9297108a206463f8447076a49d493683970e164c043be8460a52f22a4782529385f249e28b3c08d0116154422085cc8fc720641058d4f13ea0cd428587e29a0b458c8b38045007e341293ac6eb0dca0ad43dd526d90321c6410186eaa2ff4924350869f101e211487c85cd22fe01148b291aaa037406c5bc4a7f908a1b9c10481b514fe472a01ac71710323ffc10589f5066a1eec1af8034a4cf14cc4fd8045007e125a928c6eb22a21b92926c50b0a0e1b92902c50b114a175c09b92051b85492e8678424a49332f40075241a19a2be2677c84519dd489e3478744a44b1a6c34e8084a40b1a6c34e808699df0bec67751d79d961dfa758ceb110e5462619e916fa1860e7a0f5c28b03d545b60d48c7ea2b343e412f825b18fe021289acb33166a2cf459b842f1675415e1649056a1ab424c36284d900d9226644c8b56a19b2bcc57a842f15e1424e364828b0d893f9e1f28888952f2a5c7f34ff996422ca45939189163d1b6636c884a9f27295c54a8acb12653dc627287828e570dbc459872b1061217e454885e9e7b0b3c780c2010491229634e9134855f0abc1ce40bb914a02ec866860f19a5365e427884d0eae4942694c49b0932136c2994cff8bae45b42e84445893211148ac49d7a54636722d9c86709ce477a204c35d1e01028e0ef86c680af01040218338801f208c007884500ae205c44e83e5111234a46cb4057a5c6028c02b8b5516be2d5c411800f0b66435202bc0a30812015c411800f17a2275a02ac055109d275e5a98b5f08122d745ab8a89157e0dd45ac868f0ea237e450b8a0f13ba311479e8cf523ae0a6c31b863512cd028e97180a290eb0f5443a40a39046003c42280a313ad217e42f8f0493af33fc4eb84390b0a20e24ebc823001e16ce45485b31e0a275c14392268147205c44e83e5014622246cbcd970ca645441ac91329a53)) (q (ReplayFast.packedGroup 6 0xfde4cc8826842b11a4420881d0e1a3f3a0d9c1b30c121df48e2808f0a96210410a845d00460fdc40f82f307ea205444486a3037209748b343f78a96210440e8a7f1d42349c3d885d7097a135a10ac1b30c0e4714047854b108208541fb881f14020bcc1fa8cf3204620548678101234a382419e8ac904ba083a1fbc08f0cd108560d9808f004a152c4208575042a0fdc50087b90a1e141437743f7811e21041fb881f14020bcc15a810a842b181c8e2854b1082207475087b10a6608541fc81350bae33fc2238f0703da433c0c6811104f61082205c74317fa4b2a10aca7f17d2006465b84948367152c420808f0b9a3ea46938da6811f00942a58841011e06cc10a840b238a181c0f18d3b1bde46ea205c469004a152c4208454842b00940d9840b16722e34047854b164a0b7c48785d9238a18245c9925b074e28544a58ddb152611a490a8575170e031406d878900aa0c448dd90930de21c9c6638215161d115608991bb1a7506ce0478469004a37c40128a93081600940d986090b6a181c2ec808f08d2152c42092150aea036c22a922523421bc4393846d104e2a3c1a18f4288db27fc5028c69139e03c45c48bed08de3e6c5f5808488ab19543298da1003213c2205c1b307ea11b21a9cb8f16460e9c59b423fa2b22cd20d9c90f011f00940478e69171a2dfc34481b306a6113c11f85d9238a18245c9877d155e008c5248ba3161e1ecc10181dd058e102c04e423f86a63f44232845d089e0094047884120de08fc3f344359b8a3a3c3c08e4f1a9d0d4e29d81b3804a023c5bf8b8d0e9e1a2473481b3089e0d4c2ec91c50c122e4c3be8aaf1096008c5248ba3142a2c3c3d98e59058e080c359809d037e102e244824486a706cc7e8846508ba113c012808f16fe2c945c6874f0d122d6c5ba8aa114c621042cd906f047e2ce416f835317462e1c3568dcf0f12343c4de8caf0a8615042398bfb13ca3c7c9138f85232a12aa1a9c025011e06cc227845d08ca3f44420906f047e2ce408e8b2516fe2e3473487b31dc22e4c92d8fc7142a283c1ea8e5912ae26d49158b0f049a419211fcb7f0caa194c420809b025e26ec03691630742477c1448b931bfe2e8c6ca41b3804a023c5bf8b2516ea2e3473485551f5217643048b931ada285450b8a0f1cb2376c6e489b5161e08fc59c81b307f61ecc38d881d04061b9c40890fa847f009471a8e6883670e9c5bf8b8d0e9e1a245ad8aa114c62e8c5c38d950d5e1e24473843508aa2eb44b7408f8caa194c0478db0817f37ac6049090811f0094420808f10f2102c44086550ca6152c3d98ba306a616e4227845d08ca3f4405f85d50bb22f744ff8827067e2a4c8d782f105de2a6a05fc0bf010a0bbc40a81b3047e43748b145b98a760d4e012808f0f662e8c7bb82ab108221e420592b90efa1954329915111060d4c2ec86070a6616e422780231aa636b22dcc5d917463ddc20592b90a9611b45499261229a16e4413833f066615d408384288b7327fc7988caf18d211bc35780f1092a012c8224353804a0d4c42086550ca63ea422e84651fa202143f390cf22c5102e304886110ca45fc1468780811f19543298db10816023c00e80e10b712f7695c8f408b73207c1fd90b114e5023e04786091c6a102c01292b90efa47142ec88410b72113c22e90610046021417781d717ba0c7c5d1833f104e27fc7a0ccaf18d2212c94a45b9881614ee0128df08817023c2dc80250a9614ec54980db01f6102a29dc6550ca614ec2e5cda10b9514ee047860925721df432986070a6616d48e285d9004a152c29d844f08ba008c0428bdd1eee2e8c8788d53952649840259265155e43e25eec81d089a354a29dca93257215d440f83fb06ae38b40428f411eee4984547904f17ba0b241ab804b0a760804083918e9e83113470c4f3193fe281463489cf10962fb271ac84107ee3ff26d8cda126152eb63448bad1b71353e6e28f0d237133be3448b8097bb3d0479846ef89261254025873086a7474c54940b5803e00742a58841213202d405883530d4636c21a9c81d1a9d023e047854b10820d4a047c6550ca638d404780250b93152c5188a92889b1a7c3508084811f207c047854b1082113481488410ca619548679163010a11747d4444d88ca01ac5ee408f87ee19543298841103a3b54226808f096a433c8d5408f80d6023c6ff808505f604dc67782af055a3a02226c54b08ba11f434f86ef089a0ab42e451ab8136458c042517f88ca4a0279bc8ed1e6d45268a483889c6b207c71a517386a20cda8b3c2f31d0238225f5c81f17d5458e17c801904be4aec1cb515996420e9c5c4514b884a33ec21450f997022c9c8278b10a1ab1a649268e650d8a3da486a5051971e1bfc5c050218d3e1a840414c7387da31ca809c8a10d79357e4498d5e8fd31fa45984fc79f8e2e4a7fed1c50c0e16e412d81ec80af207434f80568cd3210453f881d1b4e0fd417987b10cd238d27e7c54b0d3222943629093102a467463f82fb08c13ed65bf875717253cc65ba8b1d209e2c1a26bc54b09ae3c46788845d007e01146944f118a9615bc30384f10a6611f42494e0384e212d467f806922e5374e101809c87770bb497a83bb04fa0e725fbc7a717ed353e1fd932e95b30994809444190822b646e9888f07fa45e45ef84411a9e114a6e9cad91082) (ReplayFast.packedGroup 6 0x2ebc7cf4c0590361bc46784bf983060e425eec69919823d7c32cc3e917f1195e03687411d2d13f602582d91ab5111622d801b08f6301207ccce501f2012c1b6811701ce348c5cf43918cae009432c423b89ca18820c9c1931dd9041e5c6843d170d03e61b680fd196a038c0838ce701f21494295917107ce309a07cc04b06da111407d82eb18e632d407181070476339c397872d0e4e03e46319191103e0fac32784fc84770f245ee83912326077411d806d0842116c19791ef08f63bea673c2eb18e611143978b9e996f11ec24a4cb585d631cc222872f06da3bb40cb8b9e98e70db407391c30aea339c2708a3080c700940314c6390724b245fec58711312fae29c853716a12f760e982ef0792493a222c0fd06da012c2228beb17fa45c423d80fb17b92ff61b6804b188111161b6804b01b2038c0838bfd2326111424c847b22e231061668f0097fb00845ee4445a326116c63a806d05a62ff207cc36d00961c6c90f8c0901f245c423f8beb0936126407391930a0a117c2228cc081f31c6c1b6804b243e03e40c0818d01063bb423e80e30936126426d8c2798ea47540364c0984060b341244c0788fe301628f849697fb0924196842097db023404482cd049232d42104beb86da012c776849b0932064c26d8bdf98ea486c036489991322d7a5eec04103a607f41234bb58d3e11f45da4bad9016202423e922294ff20344048a499cf608148ab49bb995e2b340e287b518d21a246b68d7f14360c0c1d7895911ca3edc7e149998d3238c2487c5050a221a02473c7232361237629c8b6c91af0d748529248918b2cbc8928b1a91372ce48978b24910320f483044f9915e180c27c486d8d121d3c92c8cf490830a1c14684268f27078c36346ef8036387a325c9e50fa10096012864b1cd51b8e3ae875f11c91a8e40f8fe68cd3161c5db8b568cab146c3e346538ece42522ebc51b0582250c4c845d3988237d22e5c18d0f25114e3d78440804b114c42080252245172634c87090dc916e671d8d8521ad16d602686db0dc634a22adc6a11459135e17584d68a7720747af820509e248045f444f1840a486226bc0fd22e512f62c38a88836712245c681b316f9122674888dd161d121e6858b72890b301c0ef806c804b00943298655090a174c8f085851b251216012884108a6492444e86bc88db108c21490cf18ea0a340ad83d288a700945cf4441903e432a165cdf916b90ae659b86891b71082638d8dd2811f2dbc58e89b5160d00960478c270049043e213810f0845044e8e88826804b00948c1808e816b149c3f8409b840a4732012c025011e044c10486530caa005c05a809b011e471416584690f5e210440f83fb19e6083404e82b9090a0a043f8409b816a3f4432986550412005c420809b0fcd044e38988c4816b082404780b50e3e114c178811301c247140be844088a7082405a808f0e3e194c32a80170f5e114c30591c50efe0b2c45087ee88a7023c38f87af003e00742a588410136426406f93350efe12d4366806b0a5a3a1c0f240b5811e194c32a8209002e1ebc012854b108202d430591c50596404c45083ed118a1fbc02e84270ab63cca226c20d222902d610486530caa02d400b409b803e023c04d84b50a5a136470d444183c61b3221ac77f246509661568396841319543298025261e082422e808f0f5e021421a91c5059609641fd92ee886b023c3d782091fa211942348d5f004a210480988a105a20fb446288870fde201c3c288cb0fcd0ace40f83fb040e0bd419e42098caa194c01282090b9639a2104c08f0f5e00942a58fa90c1647142da82cb0412231445083ed0fde017421184271e66043c2ba427186b6012c79e4209889a386488a8209010906ce3818b0c82fb01748dc41399702332c5c441338e4e21b2047c54b1082023c2ff864b0b9a04cc7328525254104ce243808f804a152c420808f036604cc1388b8d0272113c234846502fa2dfc7bb8ba305662e1c3a78b930f122abc78b85d9137a396c2e64271826606cc047854b108204e4234817d04e2009409c8469011e06cc099817d1746210423282b3089e201c2e485d917ba27fc4138a93067e46ba0bec8410a96207450082eb1a4e20542e6860b02f90ace830854b0c12318c2e6905f086905f64208a01103e152c63987b10d3e1b8467f8e03067a05f498f4139804a37c4099c13908d206cc047854b108204cc40f8271940233cc8118d2722f104ce138860b0272119422e81b3011e152c4208c7314021ec45ef8cff1c06482409989f511ad09c609c808f0a9621042e68d27140104e6047884102723ea430391c5036606dc03090930d3a152c34d881110062804159827107d60cf45648fc8836f1c3434c909282733ea40d9808f0a96210409c8061036e45942e084930a0e111c67f41b7827221040db881f19e506de420854b0366023c09c91792046280209cc08f1082152c23685d71f52181c0db81391b5228020dbc021096a0acc28381b68273023c420854b08da175c8b2881d03663ea4303860b08a604e423e85751e0e481c7888111088111b6420808f18e611b409980170f622802236cfa90b82023c40e81b30a9621048bc9021102a38646024455a04605f4447421586da34820d9c08f036611a47d48609042a11a42a58841103e280417983f5102a48143dc889b2449)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207c1f5883b1a6a2a9c443864f0556005a86ec197115a0d8c1e48c590856399c16b8cd31b76432a530c61314c1435e48989dea1970f2485fc8af10d108ee432823b10c540561e89014a163193c00b4f5596323d5431980251651289e51385aaa1471a740f242f185de0bc404140e381c60d4418e40dd81ba020a3c9c77b0f2541963279064a13320ec50150978a220e4284ac42508560aa416d50658ca2005a831c91312bd0bee17d8082a01b14340c18016976b2ed48069061059f0d540f5c2050e2a39ec666818122ae47b435082050e2a02748e78017059e3cf48ff848d03d61fc2830c2050e2a466c8f3818123da027423f8fc4976b1c544108bb4a0bf0d6c8fd4fff916631da778c8a91f2d38de00e8dab1de23ffa3c8c6f30f2238dc3e34f8190323e02822c355190924be2b984e10ae9069e1b88c4e81571a1c228802d1bb614e4662878f11ea25ec43781a7144228944a289d91b92268c51480ab118624bc3a78f2d1806359c60549e193c243c2814c78f17953c0e40d8f02a04314448118390a02b3a3c4314e018c5e3802465c3991196055c03640df81be020a5edc3b917b53cde31b8f369a47348c5c450138d3234fc36384e321b13ff689081989d330d341758823173e4a340738c75255a11942ba88050a9e153474c833492d322dc4b442458a9e1534041880f026711a409941d183a209148314fe788fa11742494f459e8a2bd27e3c70d1f8d3f668d190969f8f3a8c7b192149f7b03a430a85729ec7153c2a6808303b6407a699c78b15f5346e26f878099d71a6438689ea97bf0a2c0f349eb93f6494205bc813016d18864f58b628aa72e0c5b7862f16c5136684e8a5681db03e4076433b80da1884169807e81db0d8407682f11f7a34ca0acc6e706761eea076c4d907920d84076922f149a33ac2728bdf02ba316474740ed89b20f2423080ed217e05642a98c590e1e3a3a2a9c3c906c233ac404880d149a3d8c0768e8f2242316226cc71b09b115462a985510105136641084d893d71bfc5b344d989b222b444b83c908c20d844f58d1b0d323d8a68dce2b08be346a4f5ce8f23ee1e0226cc8ad112e138c26c8fc51f8e204440989eb1a353f1e034846106c234cc0768fbd816247e268dc81105de0bc49ae446186c2118468284e309b213947e38d1b07923ef418d4fcf9152319268dc4611a0a138c2728fc71c560d8468d81ff03a61df47e4c71505b2090a7e3c0e10a9e15da68dc4611a0a138c26c8d1a9f8b20848f791e69f7b074c68dc0830d3e153470c4d0586c23cec63a8d1a88c3204440382ef05e21c6c230845d0e36201c17882ef102211844098fc71f8a1c6c715877d05b2201c17882ef10221184409836118ea11f470c86e51a0a1f4c7de4fc58e36201c17882ef10221184406881306c231bc22e8e2b1f921e041458fc49f93204c4088fc789b238627e2c78105a6090c101847d1c321b9492687bb004a12da7dec42b02ee11b27d4c4e30aed3e6e5a585e516d11eae3d587a9002d3d064578c5108493cc623f8f26864b46dc1924ee7972617145ca4cfb884a10a47738cfa9e47227461a4f1186b20cda780cb630e022c1277dc8a30d793b865a286ff16913aae13d82da9d4f202c2b7857308ca3a86074806c808b012c0224e9f803e481a74bc53922f93a468e28a3081370fec1fe809b002d3a363098864854321bc150887299130db46444e878e4e336a72fc83f07821d0430c83c310c931f61b290a286d31c8c5e2846911ce31f41b4849d0ce62e942bc880f1cbd27ce1fe8016810f39f42b589f2810b138c2b74083810e021404180169cd706bc75e4e698ec23ad2709c3cf10c5364e381866095371d7c1d6884c8ddf1d74425424584f609122dfc83b18dd0116298872d093500fe16c872d1d39006e8d38ea7155d00661f58332802f16fc54d86ef002e4a2c7ec401795361bbc00b8019003616fc8f08045007e16347348d9295372a6c3e085bf0d562f1472b91131c2539a63948fbc95370d642df473f8a563c222dfc73f0032005c00d803f22e2478454d858f0b7e3f6272dc6130ae5393e29884949c6b38c44058a0299e733cc4048c6e9c63184c5d24c0f830604047f28c0e89b7058c313439b89b6138433f4395873620341ca4e1f8c223aaa701cb4f0bde2e5a6ffc2eb1ec537c6026849c9bdf04ac2b9479b894e1e6c3a14c6d98da209a6e9c54d08c615dc6e6c05d0d9536c61b0882a9b5f2b0c0128ade9b5b210c7f34da99d1a3f126d0c0670c4936165cb862f16d5357e5a98b5d0bbe2d42600ca2d016230026adc50917f1354e40490609a7740540128beb9a762fac59f4d4f9e462e5a6a4cb630eae2daa69dcbeb1d3d21f643e8d429a4f1c4440c8c209a472e5c538886e9a43080488b49f185f227c268dcdaf00d933fe0f1806c99e71dbc9194cf188d22e942bc880f018a1b24673c1bf062532ae4598caa996b04ac2b74c7393d22dac5bb85db16990f0641f886310c20f046dd4c2785c21a5c4ac483190321c644184c0588ca15e25d7c7191a91028640d80a11a3631a4175835f195e20d4378910711522e3a050cc27172237345c785df0d4a4ae434482fd0a7e18b452f8a9d15a6318c5868c05175e2e1475a917d142a283c72c89350d5e1ab455b85a90b56070c25f84311efe02ac0504c6390360dca613c62d1442) (q (ReplayFast.packedGroup 6 0x18b45ba88a3032e19f4340852b0a4a189c26d908d00ce222c8398426835346a475191a500be2e5441d88010de243541e891a9101a0d8c86d901303c620a423389991ee206a21e8c80b1012117c70c41a986c606a45268c7509be2e7c4518ef683530364751412994fe0d6c751405f8de22e348ca886b0de22e3402f8b0f0df62e1c09481a910121e4c32b83d100d220341a685492056436c89080dd2162117c42a89988b9f078c233882883532e4c378886b00be2e3458786fb170e46a40948b4b231e0dd4400884721aa463c5c6878b0ea20dd4400880d10120d340d4833918be08341ea91ef07d234c443883270a2228842ec85cf18d24aa48f18d0a835320341a6901303c621ac4008b5b0b0a2dd40d492d3178611fc00b91ef25112f0e969880110121b9493a8ceb0a0a173c1cd90c282534ad48c7405fa3522d2c094880917860d3c02f4bc3970e1a3c5c6878f231e0dd45318aa115ae2c9416f8fe31726496c3a883a7142a285c5078bc311ea2774622825520323c7c7cf85c309ea327a7f1c83d16d214e47f1890282531bc48c840c3808204a406151a98de2202c40491a1234b1bc45c69195974612248c8c35514fd463e59c8b8d108a2da44218b9516b642f45108c690c76463c41f8b930ea2202c8ca9191224e2e928cacb8d1672463c421883f1016202437891a125920054244519197262dfc3c5880b10da480c0a7518f967221145b48843172a20fc5c98b8d1f3637e45078c45217a2d6a521c78b1485242672089088173009405c47918d0e1e428b8c823001511560bf8454a06b0bc48d4479b8d1e1e6a314c1310c511d96379876498af152c8b840e385d6038a2a7c54d20690bde62b80e081df153417b40e185ea03ba041c0e1010504b60968082825304a404141318262020a06bc0d70105036e06d808281b303640414137826e020a060c0c101050bde2a78082816702cc04140ef85ee020a05ec0bd0105007e00f80ee8277007c09d401d803a04ea080c01d020146365748aed215e2be268fcbb7104e1bf4586461581ca185468f4d239b0a348a8b9c0a115e9101e8a08406a16310ac8b984249d6f0f542124e039c062de26e1c8cd057a3ada17dd0db01ba0c7217cc2f905f5339e1d08ce68737065c33d423187be20fc1dc8f052306218a058d18d18ea0f1440f833519a2105c1538e8520ca42c48f38f210462222c1cd88091016408c8a88dc301620c7a8c6c81f066a108c153831b046240ba8c1c4e5084a108c0ae828700d93a4632e862d1d2249ea8bfc3c901da218a8bcc80310220ce40dc90e2a2e70aa4817517181ca182c2b94e91804a2d9a700c0e72559318e2ef8e00814317b41b880a116ce00949248bc504e6206c65e8ce5189e20d495386f107be0bcc93d917084e7152c1b88e9106d6039c1e28272814345045be8ae118c62c8c65e8b7301422d62631d14116fa17b45c28c63161a1bdc17e83711036313c5c78b9116b218ec22b92b107be0bcc8b8c33503de49da22bc81b08ad24ce0908932a2db1c5c7fb50ff903243fa888c3c7084127560c289d4a0df25bc4ba892b11da22ec02d8c0b0c62151c7c750478a9647142b7857320de11943744e5396e21e645bc44ff9cca13fc025926e8d6b411c35a48819022394c4404a418856108c0bb8a40a14b0d7485243c3878644449244fcb915230d2440c69f0d42020a1e1c3c3250222047e543c38c124a5a157c39d055e098205cc2f307ea1a8c443851120461ee48da82b11c120e7c1e180b902752ebe409880f175d459e9208afa98e320746384f2f894e3cba8b2c2df11f13c2e19b83351e16007410750c58c2e3142656ccad085536360c18d8ca09b022c04487be88a74134862845313e5458e4a38e208187030c04150c5a18a419453651598d122c7a717c887030a38ba8a6c3ef084d03fe59e82df1651010607f804091bb23745a74ec5856a0a9c3f74e2d9086205c44e8e14930313d412b8931130201ec320865e9863065c45b842a981f1c7c76247e185d60fac40f8335181e419444591e90f5a45441078191035a10a42a48c310fc2184433f4c0f903e0fac66882eb05a245ec8838e2d084619c40ad866f1c36303c3bf8bdf1c0944be22990b09e870a1c6dd4d5d85a20fb421444198fe210643f648cb8eae2c2223bc4630d950a76272805d119503ee07d8f42831f425c44340fb95fa0d14571833f032e063c45788b711462c44586914d162603d457f8b0304f60e841db83b501f620144108b0b0f1e10bc584829d160a18ec2e285e51fb22c0214ecb13161a2c2c2178b091ade357207dcafd067e0d140c788af162222dc58688a3162603d457f914d15c60bcc581819704f60e8414e83b5076e39346e3833501f607bc23b813b1a1628545078ddb188a33d4315916d0106082c58586f9087911de1cf81b5055a2a0a14ec845160a0a7485e427b85e6108423b806704f60e541cb8801108a39346e380fb027511de17982db1d0a0a9419a8801072d063e571819715fa44bc8a68429084a0aec8a6828505b641cc74284771626207c0c7888688ef0e848a68b0d01ea2bfc17983b925122c4458586f90f1e11da8a6c3eb07be2c4c07a8afea25f2b8c0cb9107266e35748d182d7085610a402e83e9002e14a40198680a24736ec1e5918ca20f0b4491450b1903e43f455390b08c9f) (ReplayFast.packedGroup 6 0x13548fb88b71daf36ac2ca832e9d7f208c3a681710c8221c46a4878700c61fb2714cd5d0eba1e740874daba34628ca6bbc5311aed32ce7898531196535e62f58ed69abb06049004cb39e260b6445b8d7889ab3c4c45b8e291e261d3465984d520c932ce3a68f13030222dc0cb8d5d0c5632cc19788491a9e36ac05a8e3d0f0e14c43418997234536ae3a68f13116e065c16c8c8900660f9a6aec6f123a2431c64490e70a0a0adc44187be828714e42f2875d1e262124622893510de21cc15089a30b521e1c0b684f7007e043c05a81429967161c74c4629a3463d4226ac5311c350c662948318891b0d8416c83eb225e09fc40f82eb1ad647c419a819123310cb644f88431ce2419444243258ca2443a0a1c5eb18da050c39985ac85870fcc31441819e261d343898e990302022c1618d7d10920c947da42c39e2606043d4874d116647b20c0c181091a3c4c389882105861a7c23e8ebf24a21e9c1968d271966001c38e82f307e63c42196c8491d323ed42c582071e261c4c74c85311fce3e02161c2c306ae03840c0882107ce0cda161ce9923ee0cb478991f7109232cc7da858f1d3106060c0847d08fe212478987130e9a0b0c7da83291afa14c445b819103061a02194ce99064b162c10342c387ce038441088b306b23574777833483033a64424848d1e261c4c410874d1b560c9407e81750302060c02091f7009a1a7c375832905860cb62c6820685871c4c298802f116e116c212921d0fee47cc14290cf05850c9678987131b561234410874d10921eac793809d1d7e1a14404881103520834194832d25f6156c00b8a8301ee47b445b84d5146a0c947da448d8e9a3c4c1aa8209840a473c17b87131cf633340c080170f560aa479e8209091a1fc218cc8a10631480e3f78ef30f7d48063ab8b7aa3ff2f1c78950c78de2431c8e848d7804a4924693803511ae47f6003871ca3df0b5c8d14d7d916e1eac6be8d5ca21f0fbc8f44d5d8f56005c16887ee8d7f074c7e442078eae2dba087c75f0eae3e4a05ad2b9067e1afc10382eb021e208472687ab016a317c9448335002e082c6f0869f1e6102d695c810f0d7e081c17588211c9a1eac3a691ef23da081c087882123de4ae435f82eb1c9a1eac3a6840f0e2602d2087c10f1aba3a62869c5d9266d357619f86bf021e081c6ae8fb521a60bac2c3858b065e38047f980e707420f1463a8ac108ca0cd42bc83d507d617648d18d4f1ca6443a869c2eb100a434c8adcff3125f039c4978c74a1a73a647c0c587065d3a663ab8b549abb1afc94592b8840f043c35f92b91196081c07b432f8eae2d12153c8b31f01043e35f92b91622043c593820786864a2c7da410f8d7e4ae49458fb5021e22dc7c6410fa5720cfc35f928b1f6a1d34197810f01fa456c88381971f19043e1f387d910420ccc0878089041e06b470092c4821f0f9c19982eb22a2456c10382a7145a043c3f9852d18e90f9e1f383e9002d1f6617587d8865f357495c86bf25163ed4869832f25724a2c7da91ff24010cbe95c85271aba1afc9458fb521a60bac3a691ff23fa265c19788291d324b143088ef6a4032d7495c85271a9e0cfc9458fb505d61d348f687ed0fe62e240318d490c761f740f7833308023fcc96251fd96ba4ae42938d4f067e4a2c7da82eb0e9a47fc3f991fd03de0cd42008ff30b0e2d328ffc5111c523e328fed2b90a4e1d348f687ed00c62e246a4863b0fb9357695c833f0d7e4a2c7da82eb0e9a207c1f58cd11c9a0cd46ae808d0f5a47c47c64d5da2a2456c4458d5d1c3619c45fc46bf8d7e47dc465834723f73ed497192b88d7f2c4457c83471f6a0d0459392b911661afa8fbc75715e147ce45b8c75084a108c0ca82d700d947c6832888aa3db1c4c29387ec9d7b0ecc1768a55069a0f7c642833523c60e5415681b51d7a340a8f1d1e302f600728f1d2fb02f604ea7c3c8031f0d35ae4518d6aa29b06448a651e1a46e42ae70d906499d31dcc91947a399d21e8c85551d3a2ae0cd28e6c71b00c5470e3878062a377179407851b98a563d028dbc687195e31a44ac8c99060621328d7c197116e32222e9c5d3176d428e12291a09bef0604080471d9ef61c72646c1ad03c9306e6fb89c692fb190c646471da08225f2299c71d1835104e23484130a66336c366806b214546ae6ff8a6521b6358634d808292fb4a749718b351ac2444c59d47f9838a1fe44be51a98b1e2b9a8d2c19706ae10a2229c89508a54656102882105ee0cf2881c2f10641341e16c88a107d633448c78d0702ea440a8c7c3eb06aa108a81bc2d90a621cb401f87f70ede1ddc6698d4712d206547f1c5111f7f398421382b7002d0e361c681db01dd114e41d881f08a53bbe105804099d71c3c5e1cbdd21f5215617180cd061d1fe63fc87fd1f7d136e832888883531a7c350919282531e24913405f971a017c5ca883b17261d440128b69231e298c5508ad716b614fc8d48f9b1096285450b8a0f13ba04a45c387890d1e1e6c78f922711ea3db4254825504a60b9c31e8bbe825346a43788129171a017c5ca883b17261d448d480251f36212c507893512ae28544a58b4b234a2da45ad853f231e298c5508ad71002203458781a9164a16241d38af709b6359c2d585a91a32048c08f84a9094a0f5481b833f1c9a0cdc9448eef23c9136e0128b690c56))) (q (q (ReplayFast.packedGroup 6 0x1aa46decc69065e4492354c8230d522aec4a48c69074e0b7c1ba8dbd158636bc2a59125109e1d342ec8e870006470c7ee8d53818a0c440df8e5d1aa61b32743c6a9157636f46b78ac29b7b36f429f8abe9b7b31a489282df12b21a143548abb0e9a36f43548abb17c711a45f14dbd86863a1c55846a998d235d42aa89490bca2b0c3548ad7249236f406885ed155936f62aa924900e601c40378053009e01441d382df061a0c4419f8dbd1f26072c7e5cce515611aa62c38abe83471aa40d1451788d215d42bc880f0bb2145c365462780d6019c3134e399c72212a78dc45d15aa15d2778c1df207d2f0e3878bc29dd7008c5898343172918f62b6863c9cf31c240314d4d8e2a018a69ec3c91a470bac94d4bc385ee2f0a052c0a50722173261fcc3f0fa1326e86d869b01b103a6074874098fb1a3417289ee989b15bc29a89ee9213208494486c08f6f2c1458d818b165d1b6606d85748d170f9c4e444a18512057c03641a78d16048c7bf901d09422ef2055ccbd004612fc62687172492069c2a98c73087220e437892b90db22e045c78b6b1712348c43680ab1445154e21c85531a9a18bc6c2842f16c9069e1b283c9115224240d387b718fa203411dd015047531f61e48dd306363ff4044902e989b12fc63e84bf189a17b49224c7d86ca3f3c4548908989b20e421c8585113112fe3919141097e31f492244bf989a492401a84bf0e39313677891410046326c62680bb1e9631cc69e8e039bf62d2269ed1451e9634f44374c9b9de245046268ef11f2e22d46398c9b004535365b3862f16e534f65108c691bf23c445b94c9b9e963e7c5108c691bf245cc5a4858916b112fe25f8dd8989b2d345ae8c0b8b122be2473c52b11bb119c24e47e79dd62cfa318ce691a9a2852011c6312516008a318cb5f197a2de42c68afa8b8b039c31e45178e9a214a25fc8b5000d122e2f2863b0b8910c664d87ce81d703ac9244407872e0fc61f983f1002d032e04680890cb5008e20380cb1652008c50a8e59172240c445a8b131f2e26d45c14407880e3394589440781962ca45c88023142a39644da8b83080e070e473912d0fcd032e0118a0f126a285c4ee8dc9142a396456f8a6b15522e44839881b09162c4c89c8b830e9e300c872870122262e5c5668f1b06ca06fc0e181c9086212fc73c871d04a6412c5bc8e0f0f8e145c0658555017e41bc6f540cb96f22e5c344874f15be29ac5548b4f1c06032c41a871724922db446e86311ed9122e40d8c4c804732f42458b4f1f96008c3f3cbc506ca0dbc0268fe680472e442459113172e1d445bc8b4f15be29ac8398b830efa39a46b68b6d0bb217d42f9854b19ca2c4c380856f089e008c78a89bd195e2fec4f28bff180634f470787c7093e23a402d85171262261c255800d18160dd492a87e706ca200441a4fcb89162d3c7e5872311ce47fa7e5c48b169e2e448898b9716f22e0c3be8e691ada2db42ec854b0ade008c5cdc37117351ede45483650792108c215817708220662245ccbd09163f2c5bc8b91210e2e5a245c555091632f43918b8317221d3c5bc85550f6e2e5c40d8b790b26069c57d50739ef641ca902c819240236fa04dc09b23cd480690a846901de06b469f51ff86e220d2855c8110d421a7c041855a905f22444175073a0e645148558f23172147de347917ca33314e47ac516f86ca1aaa8a2cf7b1f05443e34f86a101052a2e1a08a8aa18f1e245c546b98d7215d2855d0ab0e2e3e0c94e8b90a1571c5c839cf830f124a745c54a7194e22e225dacbb5172141c63c590e49ab3204c2b7444187ce005c8ea820122d50b6e38d8d58850b0fac40f8357032e469421282851d0a0b6c8398335101a11026e9c3c921620c6a528c81d1146136e35e84da8c7b18f40f18a510aea0c7423182f08c7b0c7c6e983228c7318e431e888c9bbb40a46ee8cc49fcf11a4391849d093214042094f818f2a18fc71e4dd39022374c1784f3d9cfa0f3c79e4d618d3a358279ec61d1cfa1d040f18f3d0642204423b82f09e7b39f40f1861d0e8215b436581d91ac13c4e03587792289345e421839e855f419468b8016825b1b2436688090d3a1a6c3bf8773076e04b41574f118b2645ca777d0a1171d3b5e2f588e49d7f27642d08f1e9d5b04ec17c4e9987420e9c1cb871c9b3f03046cf4885910a11048324e2f907641c47178441002d38a60c880169aef210c179916f236935768c091f09a9f06442128429078a0b6a6a4caed01a22d0264dce0b1795232e657866089ab25bc6f5432f9092050c7da92e31e250ca642481431f6a0ca48ff8206865321241948d4f0c663a62194c849004a35241978329040d0cbe424814323fe3ed2194c62d1d31060606d811682870ca4789874d119614c4855874d1e26060445b8531218e212465980b5104e27f462284d5009a232c31588231a9e21bc3c392af0fda265c16880631a92050c19791a30d064cec0ca801700da143478448cb9092232c26a91f71e2622dc0c0874d0a62431c65980b5104e27fc6348c9b05ae3b5a64dd17b116e0c6400b819119364532659c8b705b235da465cf13116e208c6ae81811eee1d344248d4f1966232c05a91d1104e27fc50289fd18d2273c622897b0f4614c477782d7132e1fdc3c380631c7a21c43698d491d7e07cc714804f0bd63ab44b34eef9e26) (ReplayFast.packedGroup 6 0x44944278487068a16540678277099e165c7e141bd8d9a06f40018c69074e213c892874d014e06fc6de87db0d823e423edc5ef0b2a2bba0decc6903f621243669125074e213c053874d037e3d245ba81bd215a2d2c81f8fb48d9b07ec41b8af70d9a07ec1d38c69014e06fc0e58b7f12920b7c0a38b4b06820c3406285168d9b07ec41b86cd10920bf41ba8b0f116e0d543ed48378d9a19744a48c69074e21241ba884f09da20dc7688830906f22dc17e833f0fb603ea418c2df0d52029c0158c69074e213c89284cf0346256429a82770cba2524186855d1f86121c4d88a8489db029c634912504ee0e9c42784cf00561aa449b894905be45c41a18cfd061a3b44276855d106d121e0538c69224a09dc1d3884f099e00ac35484871dad06f673c8d4d037a2dfa366c6cd0cba254c0fd8aa109d2029c01586a918d20e9c892884f099e09dc4998b690bd63e2c41849538de213a4053802b03f631a4892893312a615544bd8a750d2e2bb24bdc0a718d2449413b83a7109e133c378802b03f61aa44a482df068a033c4138fc3140a41644e783d900163e2c1eb81a312f629e438a8fb092a7029c634912504ee0e9c42784cf00561aa44a4884905be46341a28595019e209c5428b411f164162499ce79065d1b3629488b7014e06fc63483a7224a213c3a685d91de61fb416b8511065e25a495f86cc8e7b00a42fb855d0e7a239243fc197015230c241bc5a31f851f6e16c83e71a2a32ca054c5291de61fd477a805d2175029e4a482df074e0c440148e210d5224dc6349125109e133c0a580a9106e2324485890110fe0d144ac873907060e240b680a70fb6049a43fc2df03f602a463483a7224a25241888dbd12661d3443f8af701a215c45a5487f82060b240fd8b9518d20e9c4279125099e252416f83110052052c354883717aa254c0548e21069613b6634912503f624dc16f8959001613b241bcc690ebe449240bc8b723491fbe0208016815336f44a482df074e0c44634884f224a38840fd86a90ebe02a42ae85350296176426780c50052232448080d5068a3f745a547dba15e0352388c65d1f85121e63483a7109e17ac89284cf0d5224dc16f883703462562164c1fb0fb6061c5c68487074e0b7c1ba87ef067e228c0128c6910920bf43a8871110a6205c2ec8f9b101620346138af7032e3d44832887f0ae610a421280e505920f4a613c33f068205ac5874817903a228c52888850f6242320c3c48711461f6c63483a710920bf41ba8d0b0fde0cfc1a18345161a2bd41f58197234a33ec21291b305a6061c1e99065002e47c4282c1630a0a19fa3f7c0250fb60e9c6348d0b16ce2a7452f8949182e1a5e3548c69074e449442785eb0d2e1b8a3edc487004a1aa44a48c69074e0b7c892884f0e9a0cbc40b87ef185a305c1868ed10dc61f6c6138d5d151a42bc5424d5d85be1a5c5a0855d019a1cf639e8958984f001461386970aba2d023edc48718d244943a6832f102e1fbc3ed89b08fdf227c17e833f068603ec16c872106321fbc3d7801707de410a4d8cc69074e213c2ec894913611a5e26786a9126e0e9c16f8697106e256240bcc69224a0cbc24381fb05be227c40f83eb225e202440b80250e21205e3d387091ab91a5e34b875f102d3456211923908d92f8e5a285e516c52efe3438b548fb71f6c077471196d21c445ad4aab9542298c5df49d5903e22124c4c80310122222499cf59170d20c60fd8a6315421aa449b8d1919fa094c08f89328e23423c5c346c18e4240fa29dc357103e0fac8bd90fd111620343d686c0890f1c4401281fb129231a41d3884905be4494427874d0bb231cc6a58f49090e14ec3a88b671312305c0df88309313009417e8343068a03ec576872105b20fac8738ef30b961ebc4c4453b804a07ec63483a7109e3d243888d4b109231cc16f82fd187a27541a1834501f62bbc29d8b71211e357a4eac3a718d230f45298a91109e17ac89284cf0d5224dc4a482df182e09dc472883712b21a145f14817926e3eac39c8816906f168c7db819f2455121e1d38c69106e30f44508486906f009463483a71142342c5b348319fa62d947ac85351749205e7bf83888e231a946de41a384ee47ac0d146b993f627520fdc1fb08af4a7401143e1901e1ae20fdccbd03f63ffc00141fb98d20e9c96581c318d20e9c1f081fb08ae42b42438bd116dd115e63486a507c20e9c6cb41fb87c207ec63483a71686115c3528d9688af31a41d391250e9a49244a48b450e161a6436381bf1c420cfc87f88b315550f861f081fb98d235d422b8949074e22d4388916d10620cfc1b781fb1f2a205a0fdc3a705be0c3460b82fd14ee3ee40fd483198d2115c38888b5074e43fc40b85c7106e31a41d38b490bca362240bcc69215e2d12388c8b5129231a440b83711fee43fc3888b630b8e2d9a40bcb41074e0b7c5768d49028e0c34582833f1061115e4a48c69074e0b7c40b8d1516822d8c6ba88b508ae2bb40a38f03160935d64248c731ae9345640b8c69074e0bf41ba8d15168a2f444358849109e4bb48188c729a2b31a41d390ae902f31a41d38817168e42bc5b2481785be1a1c5f589588d531aa456b89491a2a22cc40b8c171ffe2ac40e58f97159534565698c7798d2345240bc8b3102e2b7c65e8c770005205e40b8ae10e562ab41a08ab08d53)) (q (ReplayFast.packedGroup 6 0x192c5698701159602ec7f388168c970bac087434b821e0c843608ad686430d0c1758ab4859332bc325410f80a2014c037807100e6013c1648f9306422b5c381810f037e0d2c55a8343099d165e2cb8595158e184c55d434b86962b6c1908ad70d2e40aa1a5c05100a601bc0388073009e0b247c9832115ae1c0c08781bf012e024c56689bd138e3114494900704520cfc0f78821066a1f6c1ea83eb15be37948e78ad286430144029806f00e201cc02782c91f26043c0df86c106421c045e08ad28643025c04c90071246249465789e7159a2b6c7208ad320e61d3c3e542c9821e0d2c3e9873915ae2afc190834b021e1f4c39c8abf05922b5a40cc0c703c91ce65e38739158e2aec2c28abe8fa71c3434c81bf04221f4c56b88190dd6480479184be8fa72b4c38686990e0a208404b80930dd61b940f78787045227b4514434b84222afc1a587d31576205c2c38ad6902f4a7425f47d386962b4c55f870d021e1a6404b809908d215c4849874d233a1f4c56b90731bb21aac9028ba5067e15e4405854b01de1f3418b8ac3035e279c4f18ab5129631146788bcb15be224443d8e9915b51f4e2b8874d06962b4c23f810f037e025c04c87050fa61f6c49289e70fa11f6e04b8093200e08a419f81ef07ce0cd23e9c80524290d2e55f834b15ae2f1c56387390b0a2aea39cc70d1bb248143e9857086970d2c1908abe8d5303bc2ba43218ae21dfc2c7858b155a1854563410f86422ad40878ad70d522b6c39e873915951cf61a181cb0e06364c65c90068e73043c56b8321156a0d0c3548adb0b462b4c38487119a7e11a41a545a3812e026438287510b451aa61908ab5021e2b5c1a186a90de21b34569870d0b5d1aa63548ad30d9b0d0c028807300a601c4027806f1e323e4c0e58703099d1aa61a187050d5216be039807100de014c02780511f2616bc65c89b48d531a64276410f821e2b6c7208ad307862b0c40c8321156a1aa44f389e31cb231144da8acb0e162afc85e882f15bd043e1908717156a0144039805300e2013c037810f1032025c04c86cd1f2632ac56990730f9a2f3c4da46cd957e2ad43668ac70b0a407c55d46cd821e206404b8099178e2b4c83987cd13ce39644da8acb0e16319a360c33f0d55043e039807100de014c027874d021e1a6438586c686430c848b78ad68d531f04839809701321f34514874d0e9e1bc48138aca863f0d8c18f432186420cfc34b831e86430c8434bc277157d0c8641183210de21c0c5658fc706a2404a190c32120f62b6a190c82713fe31a419083a11afe21346858acb0e9a3f4c569464398ea184460244cf899e209a276c09701321c142768a7b037e28143638dc919d917ee40c8c648b4730fc53d455d8686089a276c70514f6133e61c9006890f15341a5cabf0593161c55d42778b1e161c55d80e7155909be321863f16a107063b182c0837b2e5c83b8138834700141a18a6e83170bac874414585e2341209fc3631861033e4838b78815b0d8468140a785a601b203ac805194d002603691a3194900161d382df18d225240fd82c9014e06fc0028b9500122c4c7758e6d061a2e0c06280751fd6145c5a7407583f60bf41648005172a0024003865d12920e9c16f8eeb061a029c58981c11f822aa401586a918d2449442784cf119226bc34b85fb019a1cf2004c13f019e08441648005014e00ac354893718d20e9c16f8b79187a44944278277099e23244858075015a00240cf9148827f0b2463b800517220b640fd8b95116e04fc19f834515f646bc1f3872d10fd04fe1648c77000a2e440fd8b95014e06fc4a48c69195e0e9c16f830d018a0b64659872d007e1d348aa885315f617640688b4f0a2e2e0c2bc933b089e1eac8e38b8a824f32cc02e90b4819f0b2463b8005172207ec5ca8937129231a41d382df109e3acc0a28ed116f20e141a283d5235e2bea03ac0a7126e34640cf80ac800b07ec0028aa1019e029c49b8c69074e44944278075024e34640cf80ad04221ce4053802b18d244941d3884f099e09dc35488e105920b7c17e869712b2001c7dd8710824f029c0158c69224a0e9c42784cf04ee1aa4067800500ea23244aa890103f6040c4a482df0016068c1a5830d12b2157485c407583f631dc5c6893712920e9c42482df05fa0dd409f85f5028a3b445ba8385067e22dc0cb83d52295001606780a7037e07ec49b894918d20e9c16f82fd109e062c00285f50bd6051476884ed070a03ec1ea82d9102e2d846a69154800b31a489283a7109e133c053827700561aa449b82df11922394485891700ea000c1088005090e02b4004819f07060e241ec8126815b029c634912504ee0e9c42784cf0d5200ac47f4005800a09ba03ac0a7005631a489283a7109e133c13b86a91192242c470818b019e24dc16f82fd0cba22dc0cb84ed034620c44ac80fb19120f5468c8cfd033e02b42d18fc3024e01d47dd418b98d244941d3884f099e029c0158c770d520b7c54e818b090e06f4360855512f2068c94f89588d8331dc5b98b6703f60dd416482fd1baa31a489283a70e9a252416f8b4914ba2df48e18d531e7d06f663b818b153a121c42481fb06ea0b2417e8dd518d244941d3884f014e19747ab8d7f16ce1d340df8b7d238640fa067c0a7005631dc0fd86a9129231a41d382df037a2e3454e8af50316) (ReplayFast.packedGroup 6 0x2a14548822b0c2a24843bf8c151bea2a72268c70d1512161c2c5858f150a2a4453a8571242a185469f824501de1dfc53c81db153a134453e47d38e26207443e8d4310120aa463847cb85d608148f3834f2336455c0d4831c8e7b1e644eb84371341168e7aa8b1c8b2f27bc67040938e5a439a027c04f15ae024c7e544cf8df21e247c444a1a346121e0ca90b488c71f54341434b8a5e368a196c5291dea19e2195c61114d10b3e79e857708d6118c78691028593091490a42af8dfe1d3c7c4429d8e5a14c47379065007e32cc16c87ad002e06448a6805d0cfd06c6421889f065a39c43d682ae82c309145d2409585b2025208dc72703c20c6c4088d2b05e1032665990370eea314204bc787007d02561b6915280e70ee440088071e0a0a7443140718e4e1b1a037c36d1ae5014e4008807115e0ee41e0829d10c901460cb83550e4e26fc0258eed20f203f4473806d02be05845f680170a4a3d1c1cd404f957e013c0498ab10192163c2c38ac7155a2aec30a82450e4e41e47ec404f809e0b240d8881301c2014c0498ab100a20cac4df405180a22afa029caad0b2a2aec22e8e9e80a30384409809315620d540d88ab50b1e161c5568abb032e46bc025845d04ee3bb45698c872346184404a91d4809f0144029806f00e201cc0278f9301262ac41aa80c9158e046c1678ad3157e163c2c38aad1576065c02589bf1dda039404b84a115b6121c30984ce859f024c55891af0695046e028805300de01c4039804f1f26032456381b1156a046c1ea83df07d60f9c55c8adf059e3ec437a868718922b4c5378529000a3dd456d85970c922afc29f8ac28b2f22dc91b86790b2e2ab2167c3eb15be0f540d8811b01262ac41678ad30b46026677e8826812f046c04b80990b462ecc3b08c3e8e730d3c39391aa836306c41a5c34b155906c617581b08877110421d471189da326c53246cd83c234f208dc11b05911b0678e89fe8d2f1de4865464b8f523f12194c8b705b227fc4fe8c69188a21c443783d523e6108c1d0884d0652190e3908cd48bdb36ec0ca8cd3219516be45183eb1a4247c22d1c09315621bfc37c8acb17862b3a276c7271bfd110689481d301dd10ee073912903ba3f6a08dcabf067e024c558858f0b0e2ab455d804b032e26fc08d80e501fa10ec2508487099e468c2208525196d133e0498ab1009626fc0cb811b01ca10ec2b744a18876464c0fe84a100da387c295873f093a1c6c79244a185a641d221dc46508ba01b48c9832185a607f483a427781c211746ac409581262ac4039807100de014c027805118a2433c03684a115b62ae4169916b18ee092c6b582db03de272c3938adf1f6233147c94093812a2b5c049832106860d1c55a8aad03632afc2c3858b04ee2aec563810f8c864a32049c09300de01c40288073009e014c0878fb10f3206c2218c2f323b506c6037807100a201cc0278053021e3ec404a8ad70dfa024c0d88e3d0c562afc2c58ac7086226945564431812a2b5c1a5c58f157d06c6049806f00e20144039804f00a6043c7d8809515ae1bf41088ad30f1e28a44f388cf1a3d024e04981b115b508a61a687e103d308a429d4093812a2b5c0f48ad315be01bc038805100e6013c029810f1f621bf40498827067e0d1c55688a1019214ec5638229a0ca065c883409395be01bc038805100e6013c029810f1f62025456b86fd012e024c50288d106962ad42188347155a0da40f78abf0452161c0df8e01157510c61a58ab5140a234456f806f00e20144039804f00a6043c7d8809515ae1bf404b8093045a07bc1b4c81f05d644f21a5ca0511a207a45698adf00de01c40288073009e014c0878fb1012a2b5c37e809701260d0c0d1822d157207bc1fa82f3103e0cf44508d8d1b5907a604a8ad703622b6c56f81e90593032456341e98f82025456b8211114607a41a38285155907a604a85a315ad06c656f81e90362225441d911d079236ec30b8863051615220f4cab5012a2b5c1a181b115be01bc038805100e6013c029810f1f621bf426781cb21322b2a0d8cac70876025604a929d15bd02560d88ac700de01c40288073009e014c0878fb1012a2b6c7208ad30df60844435878f1452278c62281e9159612fc22c8ac30c5e3e7a0f4c06f00e20144039804f00a6043c7d8809515b63904569878f0df628a44f18c4513ce376c72c8211198a07bc0f48ab501ea355455c874d1d8107a672489c083632afc94e8adf012a2b6c453810f01d62b0c037807100a201cc02780531f623904569878f0df6025c04c8430812b01bc038805100e6013c029810f1f6208449718ad30df606c455a8abf012a4a7456f80ab085e0da4565409595a601bc038805100e6013c0298fb1158e02545618daf249210bc0e18aca812b025c04a80990bbe18b43a889b683634b8c56981b120822b2a0d8c06f00e20144039804f00a6043c7d886fb012e02640e5876105923262087c64b156a043c028807300a601c4027806f042217b456b834b15a613b47c9873d15b61b340d881e889db0d2c569864b0bda2b5c087881104221c2438881b11f4e117c070434b8c962ad42f68ad70696043c40887050b5e1c3427645ed8c962ad41a585ed0d2e2b4c83985af157e025c7ca889d115222d456f8adb158e1d4475c45ed8bda1a5e0878807195517b610885ed009a)))) (q (q (ReplayFast.packedGroup 6 0x162c2c78a9114ea065c01c8a7d068629e438d89bf1dda208417b82050352455c085403987c22a84544858f14ea162c54884bd01ce0bac0874037951200dc54883e1207500de1f68a0511a227fc63483e1154200e455284bd00c62a6401d8037069629e40a186990ae211a43868a89236248543a686c901de06fc0d682250b1e3a2442682bb14ea0e843454143869629e41f68a0511a212f41f08aa1007600dc54a87710e0629f411581bf02861344250881314ea039c18f414380722a941f08143154113461f68a0511a20d2c53c877114fa27fc6348039154a12f42508a75224e28c2250ca8907c2163c550434b87c22a842fe8a9d09422a5437f834b14fa03e453a858f1511128625e806305922a621f6c3e1154212f40318a9907da128453c86f3152217f454e86ff09a117f60318a99024f0b6445b8531007e1eac0c8812709f3398434044a187da1bc41f08aa1097a018c54c87030e0a2a5454e869919b62a24674877f0d52128425e43ed87c2209c550434b87c22a8401c8aa500c62a6441389ff000a005454042fb865e3ad201ec2f105f500e61f08aa100721b5c5484039807212f40318a991406202c90a4039897a018c54c8a950de62a4445784f90c262a347828a810bfa29e440b8a7d05be00f401c8abd10c22aa4406834b153a1e2c4188a211c9243ea1a5c4bd0de62a4430988af007a00e44348c510bfa29e4031834b153100f62fe8a790de62a444578a9507c22a8437f80c9153900e63798a91115e12f43098f051502205c53e82df0bfa29e427c8a8d152a20c44cd882f00c62a6410284bd07c22a8401c803d0ade356429a812b222e0fb42c1482f897a2a543798a910c2613e4546881714fa22bc7828a8105be1d34344844f105e373a418c68912b220be29f8a88902f17f453c84bd0de62a4430980631532118486545fd8de62a4445784bd0c263c145408a950d120f84550803b006e1c0c2fe8a75068e205c53e90cb07921d34418882f045520c64918caf0d5e20be0df8d22902f0f845508347152a1c0c25e82df03961dc4491858f02563eb22feca9507c22a8438186f3152222bc25e86131e0a2a04344881714fa0d0c16f81cb0ee217f44914817897a1bcc5488613115e065c34190cb01ce43741b191ad1a351dc654a83e115421c0c56246f387c2400a36bc58b1511134654a846909a11b5616b8dba8bc7208472685d38f5640f225eca8507c212f45504533914608a414243e180c63dec54c406380c62a22086c36102361c840f08c750ee23b8a075ca0514f5018e1f08aa900c6227403183e1155204342998a950de603aa299c06307c22aa40868f0314f21bec075ce7f1539018e1f08aa9021a03ac546853f007200f455086f90dea2a7454a88a100c61dcc29985830b16161c3158a911b562a12299c10d15421bd454a86f9153a03ac54683e115521bf453c8533154a2284031868f0ee214fc4cd8f5905ba178c53e80051502210c40f85d28bc72a840f090d906ce163c53a4063821a1bd454a86fd14f2018c2c38a85207e11a412281df0b162a446438fd88ba714cc55283e1155200ec01e899b133e00144e78a810dae1e1c70a4533821a1bd454a86fd14f21be454e83e11552018c449883b0ede21842e98457a07e077c73e43e181d62a3429f803b007200f431d83e10b0504360758a8d0a7e00ec01c803d021a2a8422b8583133e273c89d44578c76115a1f6c63b15510f0e1f68840821b03ac546853f00c61b3c01c803d097a2a142c5858f152229d41e189cb13a2273c657890d140a160c315863b155214cc54a86870bc6471c227810d154a31a4413833f109a25641d082ff05ba3fcc53e410d912a184c33e856f0af204347eb45e38e9a0cbc2f18aa48a67018c35284690a661f6c8d043c380c600ec01e8cc90daa2a5434284690a664682075c0eb15420f0c354c58b15210f0e0758aa107862a9425e84f915090f0e0758aa10786174e2c38a8487870094554879907862a740758aa1004a2aa401e8d6f0a622a5437a8ccb139e2894437858f0c5648dc53a43c381d62a840128aa9085e12f454a8d6f150903ae0128aa900c61b3c924854b078617fc2e98a9d01d62a9421786a881d7229c07546a9974a2a522e9c8b118690f864cf89cf19510f0e54880630b1a2e6c53a406380c62a841e1872915390f0e01e803b0de2174c54a8cc913a224340318aa100724a74554842f154a0f0c1f045d380c61c8c55043e1951a14fc31d858280c71bc4367803b007200f44118063151a14fc2c3858b0b1e2a145488a7507c22a5466489d1121a160c315863b1552269441186cf0e62065c451836d0c520b4c6b543e187c229f438f85d287c31b3c4118063151a14fc378803b007200f42c3858b0b1e2a145488a7507c22a5466489d1121a160c31586a9134a1cc2354c2eb08750f862c38a850b1e29d42c58a910e3e1c9c23486a907c1174e3938a9d0de229e41a185d28fc3203c3edc69d0d361b622e9c03d0ba50f86073857507c215e440986cb02fa468a354c6f1037e1f6c53e81db01ce1aa23edca79153a00ec01b803d068608ac8b489208a67201440786cf152a3f5c36286c90fb603bc54285850b0e16245488aa114ea4a74299837301563e9a3edc1bf152a076c0ea8a7d14f201343ed914115411f6e01d8037007a161c2c583430dfa) (q (ReplayFast.packedGroup 6 0x398c6088f1f0a8e071426a4bed8f12272c4f28df50f8e11bc28a8f0697cf1e2478f92271f0a1f244d78dea97ab2f3c4118a9300960d6c5cf846508ba01b408b832101b5045e1ad8117064237825dfcbcf10462e7c0958a93177e2f025e7c82315262e7c07288b302ba37ba5e0c04b06b6060400b8201048e01b4232849d09ba15ba5dfc82315261dc6025835b058f03f40c681188493208c549804b06b62e7c62b91cd058e06045df801701fa08520c0c04b06b61dc4036914f08ba091c0fe8de10301091e123828304911dc6232851f09390b1e1008249058e0aa403691c50ee209dc19a4bbf90464734549804b06b62efc6208016977f208c0c68a92977b3d1c5fc839102f20462459c35b1dd922a694e84eb91522d8445987c111522d8440d904b09d6008c67287b697371e5c6e144eb91522d8440d84eb20962c6a275c8a916c213ac459cbc716cd13ae4598b6310be2dac1ba802319ca2c145278f010f1626d478789bd138632bc5fd8a1713ca300c8388df91a16383c7f784c1075e0af42758831125625fc12b800d095522a645492e316cd22a601188b316c622a45b5842f1ef62d9253ac795119122a640d88a914ea1c74641865d19ca001a53ac82314e92b7e3948c2091673e5c45a88b31eb62d02459cf97116a22cc0e14491943e124256dc26f11612b5e3918f2294eb217c5b4477b811a02241c8441f912e20ec432886307d6225c20f8dbb108219bc69a441f912e460c272883b083e2dfc3a0877b02ba109c40f835517cd107e3528e8f0f02107c42041ed9076009453a81ed072e11547564ad3911a24740fb4acf98a242fa565c5fd0eee2982563c25304a2267a38cc97111911a2e576862d15dd0d761ae871914fd14060c2918485eb0bd43454499810633648cf444b88d2126424e850108963f5c8d04ac592fe20c24bbc469178a2e943918fd70af209144bb44578e4e18743a08456958703bc2bb4087810e03ba55fc69b1bc245e255dc06b1b410bbe17786a110292ad604185728b8b039c55a85c49573039c6f48351156b3d740774ab19d222d62556c9230b552aae2bb846b18e92aa61e49054954b09544914aa18af215d473e81d901dd29f634f8e1893e7186c3ba84651bc51106409844093af334c4348e7d05ae29024c6c965119125de088804c8dcf208437349438e420d3c8d5473d99fe15221fdc3fb13e5199e0f08727207d175e38f903e89e72af4431861b18a111d627186c30a91000637c800104db1a3c3c78d3710de288c5108ddb13b21b442798f1e80031be43c784750cce33d400089dd13b2285c4f2884b1b6e1f1a000c6f914fa175c0b8888d123a229c4c388c90f1e3c7c9138001142a285c6ed88cf1b92363c41387c9034a08640fb4001909a212c0a6826d0982167441b80010955199e37c8a21144a31a44ec8dc910963c7c3e384c10cce146a23ac6f914fa1e3c4c6899108ea250c4378e3d0fba3cb4510821918d22764160884d04da489a2ebc6f914fa1a3c3c78871064e275c62489a11446288451284c109e6376c63489d91b92363c42692270f921f1c333826d0432175a23ac68f12ee22c40b8864513ae1cf423a4a7d8d1e1e3c5508a251bca1d8c14d8a7d1c1d2a863c78dc9139e1f2414a8d8e953b41cc8044a998d361a7406c44f1904213c2056c1d301592a560eb846500d92a460a688e2951b201c408847d1e4d2a268e88e38950b0cbc42548759e522e4a3afc339066e07bc43a4065914201923aec75f0eba20c2540cb7516b64b94316802516d129f694289e494f316c42d6890b0bc221ea53ac89707ca01ca52ec807100a456a521c1c3097d28f6461888c89ab22ec26a4a299d922d1a4f6c61b1cfa31443bd886293c72004905886093a32efc5ab49c1917620c24ddc8b1106126de3158a3293632c2c2178b08834f433c211404f809e2aaa01bc037009e069a31cc037009e18e24b5c04f12d526be01b804f20dd267e02780371e5d259e01b804f12cd260601b804f1301266e01b804f1e6d25ee01b804f202d25560278037137516e602785b88dc7013c3714953806e362a499c04f006e337a018c04f006e00c2494c04f211510ce0278432924b013c01b8a4287bb00dc02783dc924700dc0278f7e924300dc81244a3806e013c251451d809e00dc28e4917806e013c7a7490d806e013c7b6490b806e3eda483c037147923fe0278c0c91ef013c7f048ed806e4062474c0372039239e01b804f193d239602780371f15238e0278fc2918f00dc46348bf806e22fa470c04f006e3e62461c037118522ee01b88ba919300dc0278bbc911b00dc027888c9163013c01b88ec914f00dc02788f680f700dc027807a9123013c464487f809e23a202dc04f00b521ee02788e4906f013c5ea4831809e2382417c04f006e238a40bc037009e359a3b8c8050c0e3292379cb0b161210bc58646d78a22196a354cb0f16fe2fbc5c3468b867237dc19a45fda3463a9a268c72d092508ee01283c91076225c11d44bda05a1286870919287db1bf45c243e19d6e21ca1a5cd1d00d90c7e1e48dd3212a00ec4068e12854b0a9475542259046089c93041e996061c145ac4143a1ee2d52087c10f160629ec5ac410f8b0e209c58087051691018e45181e8807710ac143909480730bc440980e71c3900de01b833f07c22a840318a991512) (ReplayFast.packedGroup 6 0x2e745cf81c702923e3406a8b6f08d234bc91940d58d12364c4de89c713de314c2a180d482930d0c3048b610a7e05242ba880f246617c45b74149889e11a45b7870303961a242cb40d583961c0c1a1830f061605241d680d511f62404490893f11be2244013876b043e32e435741c7904600e4547801b008e162c5498b9f018a039406d81d102122dba0c9c82315262e7c0c981c701b5074634e843482130d0c08441c7904600e4547801b06860844023858b15262e7c13b81c716e21bf441389ff195e07a40e8880f0d3a07620f4c805174a07662b78de716dd07464118039151e006c1a180470b162a4c1088b9f04ee071c5b886fd104e27fc0e8802516c214fc0ec8f4d1eb10766023858b10462e7c13b81d1004a00e4547801b06862a4c10881c716e21bf441389ff129231a4062884307ea47640858f8d1d760e84189884d109e072c3a692331a9507464118039151e006c1a180470b162a4c10881c716e21bf441389fd188a28144e78e11183e0f547fd810a838f1a84410820b0216473c88a84d325d1064e41180470b162e7c2bc846916de1a2400d882300722a3c023858b173e15e42348b6f03961c0c22783430d62270c5028226814b3f54637401b808e162c4118b9f15262c1c00d8465014a01b40aec0e502b9021e40785728037011c2c58823173e2c1c043816116de2a4c02580a50af2039403681c716e61bfc6ac8039151e294c5ce81931f1a0cbc4aa8f0f1396006c0258599229e11bc1f38df521f62dc20e3c72d0a5a12720c9c0a510462a4c5cf80470b162c1c043857901ca01b40b08b6f009600e4940856f0a6a202c077854d18de2dcc37f819309be3c2424e846f0e362dc42418cdd01163d3400e89848327208c5cf8c6f008e162c583808702c22dbc3448039151e219c55e83b91c22406c7a58903166105761b6819282331e1c665411786b6378419c40a590462e7c023858b160e021c0b08a93009600e45478b9d022e3e340528809101620342b9856f08ba036c1338b6f160e208c19781fd03a2006e8e6801b16c10296023858b160e045c7c6806b04ce208c5cf808702c22dbc549804b00722a3c5ce80a516c214fc1978689003605740e38b7303121bfc08c41c780960b54376415d82c20cbc033806b16de012c0ae82d502c22dbc5b886f50096294c4aa89cb13fe209c19f9153177a07bc0c0827722160f9c9398e5282bb2dc437a868916e6062408cc44f1b9e3fd417f8d9480371a245838a530de21cb438d8b7316e22fc44aa89cb13ca37d46638e0f08de0a54160801b127617a42f58836814b01ac043882315262e7c8e6854b0232029425a8e65088e166208cc04b229e3d1c27f85cc822f208c5cf80871526012c08b854b239a20f494084ff014a3d1c2e64117808e162c5b0853f1046021c5cf80671526012c01c836d20fa0b4c1e58b73022e225c70890bd1446376c08c88670e820a2c5b7915504821bfc38d81ef18390466405883f174a3d347b98b6e822f011c2c58823173e2194434880b10761d042b78e111e9637f45b7408790462a4c1ad85d910462a4c0258039151e011c2c58b9f010e045c8e28e7d00da2d847c6846509ba14fc24e86f10e4e1cb438d8b6f16e62dc434388bd0ec2212c8be8a150602296208bc823173e2a4c04380470b16045c08c8b7102ba1c9c8e68b6f15760f2c023858b16c214fc3438b7305a6208c549804b00722a3c0e38e111e961e3c6ee890303de2cc412082f307be20fc75741c7912e463a0aec04b0302278208cc2d300960b6a08bc82315261cb427e80470b16208c549872d20f22dbc025811905120a2c0df809503de0b4c5cf8b710dea05747c681c708ba15b408b41c796e22dbc2cc846f1992272c6578207182105766d288ad1d8a480a08cc72d05aa092a043c0e502ba3bb201cc0470b16208c549803901f22c1a01cc823173e2a4c0738039008e162c1088e25251a4ab408c85c5074206fc5b7870303b215e42ec80871f1a081c0e3885283b3011c2c58823173e2a4c71285c516de1c0c07392ad037e00e494683a1089e11947868f8d040e1ad2088c47f0a4e126a084c70303960fda023c823173e04ac549824902322a3c02381d908d2485438f85752362468422588110d3a044408490e283b32c0c5a981d918de16fc41f8b5f20b62cb20eccb550e060d0c5ae818d844e058e46589fe823328c471285c50072039c7f992ad145a15d40b18a94808f208c5cf812b1526011c547892f15a1011e0238b5516b209249348b02808f208c5498357008e2d641248b03173e04ac2349215174a17142ba8c870bb22a3c062834314f627fc63489490232063422c8e7d03b2036c55f813b0d9626140df8fa1061d063663485d9059504663a082ca808f2d6412481e91606208c5cf812b152603f41ab818d07d2046454f83331f0e011c54781ef068629ec50288d1045a08ac15d81bf039610845aa84691b9a2e92124c82315260d6c02582c717aa208c5cf812b0aea2f545df872716aa2d4c3968b590e3627445ab86f1179e09245a8821110462e7c0958a4b15262e740738a8f06422d746af87611cd218c445e8aaf142a285c0e681c5060223d46e48647121615142a3893d11760b044b78e8a8643012c1ad856f1cfa135419086d889ab2d645a88a4b085a04ec80889851f422fb465789d91eb2))) (q (q (ReplayFast.packedGroup 6 0x5de16c842318b2439c0bb87aa886b1dfc0e3418f903e063c87e440b91ea2382204d19916950fe64548b6907ef16545a043dda1860e521b9c19706a20ecc1ef8425116e09ea1b8c9ff18ee147458d4229891a08a20e7c807101a221203dc07b1281029629888ab0c261a0c0e7907d014a065456a806d097227ca18cc5311c3641946d5868105ae064418c801686d7209c1afc95513fd0d7638f84690a620d6c24e81df00990d6e38f84690a62468c0b08df084e30604138801686430d34297852907ce47ca189d2831b750b6e0cb8613065641f463080a4859722dc39082d923ae439a163cc9116150a9e2f986ee81b31a8434f80d90ab5003e65e929d25c6003a12ccc45126a21cc43782a10b5216ac0b684f712cd003e12c800f144231a48438f10801f003c7bd8f9f00450a56839886f144231a4542411b823638ac2338c7484b3096497188491ef610e45a9858915c22bba133ce2d113a206c1ac80db08623214288915e84b3096456b8b7884b321ac0c9424987562392120c53f0c7609aa117c2e706fa22fc43b8641119108b625484a504a22702115d25f0385089e2928016844b314c5f08e5a83874b8c0e142218c82259a0e1c1c3044200d494e8ce501564baa110c1c3169a08848188f6e84432d740e18b4d1816070c94e84eb16ba2d3411082250e2e3fdc2c28b76844b2e3c820929d172e2e046ee8b8884430dc40e1929d0156206c0f7843125d5087e49086b08387070c57c8b5d197a16345bb42078a36016c4c841fb9036338a0f4c43107be0ed40dc8259041d070e40d83730385074623c886e8387206c8ff8717197a2ddc971881b23fe1bc47b0835f20822e0494e8b97171229c40e192a706d60bac0738ff31b0a28b47408d630ebd070e65e881b23fe1bc41af929d086207bc5dd41938e46443440d8cab0812290a0a3c5d912ee31ca09eca6521c504260d6820e81ab0884212409f908602241fc8a82801f070c04f8f4b006a206c09e800f0e16035442490d50c560d64084835d040a2ebc5ee92108213027c0e1813d01aa12fa04fc13d01aa064c0e1881b0c56009444e8dad1be622a44f48f530e3a04246fc8a151296027c2d183a705be051c0fd837103d1027e44e809f027b035440d81d100462274641881b0c5603540e88023113a36b438e8193004a3de434481c313d237e45078d3b1b72168a06ac1c301aa21ac46b8f4a81ab2f440e18023004a206c315872b0212035409e89e91ef22a1437b8a151cb2198456f85a28387206c65581c283d31a2c57541c383d2008c0e181d083d31c942d1881b0c5607a47a5889d1b5a1c7416f83a71152081c1978f790d124b8c839840b0b3a1692103c1e915ae3d2a0fdc81b0c5622746d6871d074e064c6858a0f12ae285c4ee875120e637cc08481fb13ca21ac50890ff0de204f474d8f1f057a0f742d38cfc83d3339401280070e3a211401280230a96206c315835907be44c41798431037207a410782ad073e0e5c09b83b5238a31fa0f4c2a70d3207460e8925283b31c74435800683a3064c217927d0ec221ac7a5862b214a04240e8871d108a00d42a581d90b4626d44de89c317f6285c8388a39109507661b290ab0fc507460c9842f24fa21ac852916f000d064e5588b72829305548f140d3819a034c4e0413d96e203ac5ab4109960e2c0c075c6330c5a008c01288a881b7210c35140d5a3d22fdc40483ef2391023e1f785ca808f0d5417b8a488073450c7fa8f448037208c5cf8a93008e162c01c8a8f003608441a180d524262dcc0478b6f08d2036c550882713fe27f44a48c4508b22d8423480c501ca1d042b88b7120522de441d80eb101e15ac3658ce710cd03ae2348ba50fb639f43658289037e287c1878e091e99036e4118b9f008e162c0478b6f08d203545b9801b0422484c01c8a8f06862a4c7c681a3104e2cc44ff8c69129203ac70b80e5018a11a42a78ba501b6203c402880b0a9604243a686cb037e287c18983a11b81042642683a106ae0f7c75d843081d7209c4ff8c691c2e15e2047c0470b1603545b9801b042200e43528823151e0d0c0478b73138603aa06ac82300722a3c00d80470b16294c5498b9d173e0354216845d0a9a04f40e38b6f0aea03140e587030686089408489ff0ff60b841718caf209e1ac445d84cd1f5d04f64118b9f01aa153422e8c870e9a006c4118039151e011c2c5877f24c62dba06ac7c10036208c01c8a8f008e162c5298a9302062e745cf8193027a05247c681d103b21dfc06a8b6e83b30524272805d0e9a17641a1806701ca182c0ab8b610a7e076459883a710a628544a588f5061629dc34281bf16de11a46b841d984220be43c284690e3e15d4407880b0d92287c1ce41d190462e7c0c9813d02923e3402e874d0bb200e4547801b0686011c2c582dd1e9a074471c84690e3e1dfc37e91b102ae321c5b8880b01de082c74484d30731052630e8cd2827b064c2ec882300722a3c00d8343008e162c5498b9f02920b743fd8f4d038e2dbc38181cb03a2187409e80ef0db208942278c2483a3006c4118039151e011c2c58b6f03961c0c3e0834314a62a4c0818f8d18da38e411283af075a1dac502887f106e23444a088db045d04f630d8e7d0c1220fc8ef813d13e1071e23487e1246505260c987c10036208c01c8a8f008e162c5298a930206) (ReplayFast.packedGroup 6 0x2d9c624826f05930b245b243ef91522da41f58b6d07aa22dc5b3837198922d9477e82c996ce22a45b4882714f61bc43108b0502c20b2483c8ea284df2dac0828a4f06e209ba04cc8a916d20ec45b58099020a4abc3fa874d0de2104c41343b1813222bc1d883ef16ce4abc189840d99a6100e0ca868287df0ec41f58b6d01320f541f788a916d21f044578c4916ca28744fe882714f61884582807f05923a8a200c8a916d201a430b88690e822d8c6f28c4717650fbe4578c510806185c34143b18a4a0f9a194c52b18a10aa62988b66844f22a45b48b6714f62edc4138b0516ca188440e921881330aa404c832907de089a194cb6d11522da404c853116ce0ca41ea8c4916ca13c41d843298132145429882bb11522da45b38621104e28146e4905d0f9d0266200840f07aa22a45b4810506522d9c2068b630c4202645b587611766104e4ff8c6907be231204cc099237e21947a1886281332d9c454809916d1103620682a9081e104c832868088270ca45b383d516da0ec44548b69189213c45b243b191522da45b38b0514f627f462284d286530ca4154906516a22db431582d9160a0f540828b1b11522da41d88b63191e15721d8cb6d10e6311c27f4329881a103c340426f87be2cba082c26f16ce22dc082822916d904161378b67116e041414488a916d20c841d8882713fe27f46348c4508260b6419487f509ee1c542e58d0916c9104e3188104876309bc5b38321069a22dc4548b690de20ec458286fd0e062d945b186991042303c43e8413096b0fa48f943b184de2d9c4548b6905b20ec43258b65021a12d234bcb630dea2d92345c8a916d21bf43818b650cb303945b145cb85b20d84211432986c20ca227bc3a118ea2134297874d255d10be3b5883687631bc41378e9d16cd09be1378b6510420ec475e8b2e876322a45b4810509ee2db4144826f16ca0ec441389fd188a1f0421784d3a0ba21c21d8c7c111522da41d88620885f22a45b48289149e0f541ec91e7160a134c53d8b4113fe27f46348c450b3a25f45a8426f820a13dc5b688a916d20a245278bb7085e31243c786f913fe27f45b18e3d18d231140b88659165e09bc2ce8b410e72172a32cc10507663af462d818b10020dcc26985ed99ee21722b8c81d11463bec55385711109165e40e88a3101a073c77d8aa70ae31ec400b44f78f82228c175834d07d602c48d284f715d90ec64548b690e0a2c1408dc361023504165b58d3d16d622bc1e483b110d204142cb43b18c6617b4405885705160ec43c084e30ae215bc5a043b1851618cc2f6880121ba0ec4320cbdf15820d3417a45ed915e3064554828b1a8d0ec61e483b103ba17b2319c8af079234f40f181e11b7618cc86581950ede0d34858463380da36ec34b46318b2e134e2e584d28c5b11ec64b45f1869a0bac1f384211ffa05d404487d90666208408445cb869a0bac79d8b05051222a45b485cb1fe6062c18d804d0be24aac39e806d01de020c5ef8b63050611742b785d9117a2d9c19092af1c9e19648f945f18c220d34175828911522da42dc81db16c61c0c36088268b97172c0268c75078a468c2dc8021069a119429580750e7e127420d82f50dbe3c922e5c3c5234631d421dc0e718090a264548b69067e091c2698571168210ec582834715da039c2e28a5d1c020bac0c58289158231d48d18e8109d714ac77b443b848e0bac4548b6909a615c45a0843b09d62bb22d3c2eb1a0a184419085a3116e29a433c81910b4e100c2dc81fd02020cca2dcc0ef18f6111a2d3c2eb1a0a0b64211831b07ce074c01980ef0109168e0cb832b1fd1167646688b10b710ca63c3832886630cc441642479636091c269c8a900362da2138c15d0ee209c40258bc10302203c2a68d29008e120a138c72d04e1091e4548b69067e0d0c582834515da165c1238005165e0f7c7498b65235e2d9c37c8c69195e01442698b630ec2166635783091099091e0cb8a21048e166406588a32365091e0cb824716ca01444d2815d1c3e2d8c5b3806d085e0b4c6b58b6c848f08140cb804b0e36057470f824700d91666315906516da21bc43983d5235e41722cbcb410ae322a45b4856b8b0e2d422adcbc316c9151e16c8c308a4f1c9c38844ff91522da4582858f15da13fc19f8343163617142c38b4089ff22a45b48587104e2d0437e80e516c905864548b6916a2161c00d8b412346058227ecb5111522da42c7858715da071c5a044f791522da4275c58f16a113564548b69176e27fc63486f9149e1e3c4258f89098e2a42269c6850d0e2d8c39390a2899b05241cb44b9968216545764049903e29b402483fa883b105c20e8322896b1bd45b1448d971600945b2447996c600945c1410b872a0e64400810a88271eac8f2410b8cca0982072c70d0d324684402824508d206dc3868d3f1ec632346df88130d32336c23c80e50faa12741ab804c81cb039423481b70e1a1a6466d919d0af10396402824508d206dc3868d3f1ec632346df8e8910261a6466d80e50826042c1fd89b288271c3434c8cdb048a201423481b71a7e3d8c6468dbf01ca15ac74480ef101601346e5849d02be104c82a8f6881cb11a43bf87d501ca37c223cc70d0d3220848e9870d240111661b08dfe82671a7409941d583aa1c3c50c40df81de15bc2b9846501be01b2223c0ef1569)) (q (ReplayFast.packedGroup 6 0xa2454389ff018a2ecc53d8b63160a19f45d3862702c101ee0528b6700f62dac3a88162830b0d5c179890880f701ec0528b6711522da40828b1b115e06140cb8aed068a073c4348acf07420ee459782df0b2a2d0443082c9101642120e7c8a916d206140cb8aed0c260fda0c2c0a516ce22a45b48105163606140e78b050f6e0fbc53d41cf91522da40e7861304de12e20e7c8af00f62b3c295867e830b22bc03d886b014a014c0828b1b11522da41a18345160a2bb48d9826f159e19fc290801707ce1ef4102905e80f722a45b4810516361d340b18b6b115e01ec0e78343068a2c14576819704de19f203dc74d02c62dac0528b6711522da40298787020a2c6c4ff8a0513fa06146578dc9188a06543a08b630c4226d467a8de50f6a1f248798171052e01ec0e041cf8e9a058c5b580a511522da44138621193a1d020c2c74d02c62dac45780a516ce22a45b480530f0e28144fe8dc9188a073c33f85150f8e1be4310818516c9073e45780a516ce36ec77c8840830b02940828a03101a20fc67587b682c702945b388a916d2014c3c38105163619740b187050df218842ad8b0482c70a244548b691c72209c4ff8a0513fa31a46e48c451c6621341d781ce814b014c45b80a50faa06145b582030bb219e4029862b02c62db43d7906482c7014c052818516d6080c2ec8289116e1e1c4548b6908c6058c71e41858faa1f5c45b877519a6314430c8195084e19fc15b81850a22005a101c28900a602943ea87d70e9a22dc4548b691c72058c341890f0d0201747df4163814a014c4548b69032a06443bf87ab0d2d02964548b6919662c14052870309fa2d8a052c1630bb202945b58531116e080c4ff8c69055e0aa48d182d710961fdc38f832e855f22a45b48105163632cc58283430a62014c3c389a523c218ac71e8b6c840722a45b48105163632cc7d28b0482c714c445b8ef700a60aa418c90b51466064436b40a591522da40828531116e058c77b8aed014a0fda0b1c8a916d2184c101409985b2190a029c05316ce058c45b8099044f14c438f87ec82531bf43ce868f0f46307c648817112cd026604c805316ce089c0b182cb160a22a45b481290d16080e2b58b40830f21c414d8186825322a45b4812916d602640298b67116e089c0b1877f032a109c3f2874d0512080c71c416396c60abc0298b6702522dac0828b1b007e2c140b18105163622a42ae8b68855f014c5b388a916d21c0c19d422780a62d9c29883a100a62d9c45b82270e9a01741578b6308061dfa157c05316ce0abc19dc03f16090abe0948b6b051222a45b4810516361c0c0e58da8844f0e840298b6702522dac14488b711522da43f687f30de2105c63682038bb21a0a094c09900a62d9c09488b7044e0abc10186710fca109a157c22700a62d9c45b8313081a21a2113c05316ce22dc62886170a5e1dd446087f2825322dc0948c510c2e14bc3ba867f082e1fca094c8b70252080c66987e51d95080e29788b723162b3c3f589a6825322dc189886912d2334a029c09911522da40828b1b0f8204a45b588af04060dd441f8053140622145b1862116da1a243a7905d044e36cc7fa8bb31c7a07140e689ff13fa276450e90e518060a6c4c042038406089e0948b6b115e089c0828b1b11522da41a18345160a2bb41378ef684072cbc0948b6b0f8222a45b481051636080c58280f514f62db44ff9099195e0ec2101c355020a2c6c59782df02522dac45787c1013222a45b48a4f014e12ec30b820320ba0cec5b1862105920abc71e83a107460e9427788e508010cee0948b6b115e02644548b691406278c278880d1aa22d940f786f9227e2eda164c7c111522da45b186210d121d3c7fa8bb3044636cc22789fd006231345a0420382522dac04c80a70c2e22bc3e08105163622a45b48b6d237e42648f8888710c2415431082cd100a138c1d08223085215bc0cb8d48839f22a45b48289149e21bc4388203106e073c4c780790ec61f12101c8a916d20a243e085f7098e2d0426a87c716ca03943104129820a2c6c09482c913fe31a47198d0b1bf20ebc2ec833a839f05c44188837116224ec48384fb129e07020c3c7450e8e1a5426084f5158a12aa094c75111522da404c810516362db445181cf23e2080c4ff8c6913b2061c68588c51cee0e8476a839716ca0934094433b8ea222a45b48289044e1f0432e8a4f0592417400089ff13fa2d946348c451bf233d4315867b032e0aa42aa896b055e1962154c3f915d9089e1548b6b044e0b264548b6905121f045db82c8844f0aa41138b6d11522da45b582890a2a1f040828b1b13fe28144fe8c691b923114719905d0ea2379467a87cd129e05c414b81c115b624e2113c8a916d20aa45b582890a2a02640828b1b114647c410189ff030e2cbc76a8b650ea2133a101c8a916d20a243e08bb7044e29ec5b2820316090aa645787c111522da40828b1b05522bb41a2833b160a1c141b88b6d104e1edc1f7c9ff107e32bc50183b1936a2d8a1b8c81f1c5d0cee04c83550a56029e4578c511e82108c0ca80a6855302641ab8197237102664548b69020a2c6c04c824706860d145b58b0515da22bc1f3826f0a4a3bda137c8af0c2618646dd861707960cea04cc099055222a45b483eb16da0f543e0837081330fbc1f583b116da0f544548b690132) (ReplayFast.packedGroup 6 0x3b1c5dc8660803b003c40f82f307ea0cdc19f833d03de01ec421802500a6027c1078f77036a3aec00e839f074211540bf81b11b4e1e1c0988b7f170e2c3c43a86f7139a2852098cf77022647444ff8a0518d2273c3698b8905f62dc204fc81f05e60fd419b8843004a27d454180c1088604c4130839702aa04ec04f841501b50626295849682630fd44fa881f05e60cf4421802500d6019c09d809f1b4e1e9c36d8a511b8e01340c4407b87ea0bcc421881f00f60cf40988ebb1c12328c1568edd1cd606b4107869902821b2c22180c0835b01ec0c9413185e60fd440f807b067a210c09881b5055a0e4c5414131903e0bcc1fa807b066e0cf442181ad02620a343c184e3047227d4102827304be34fa11cc02510860bcc1fa881f035a0e7c22a801d02aa04ec0608815103e210c1798131004a0fd400e839f02aa04ec060823900f60cdc19e8ac9082a371c13c8d7684731adc40a413180f604c411c8273903e0bcc1fa8337067a1b6c20a8a44847301ec0d682f307ea207c098823910860e7c19b833d004a115400e820f011a09ca098c81f00f641140d682f307ea210c1cf881f00f60cdc19e827902621154139413185e60fd440f807b067a09e4421839f13ea1a6410686c5002e117c098427987ea0bcc421881f004a022c046801d041e1ec434c89fb1b4d09ce20a91b4835b0bcc1fa8843073e055403d877f032606b212fc315092106b640f81b105e60fd419e81ad04be0ad43bd8da6835b207c17983f510860e7c19e80250d3a06b400e817f04f21b1a12fc843103e083c3d385c90e12369c2868e072395064e40f904480f70fd41798843004a064c03d83968327009442182f307ea064c0fd82b11b4e1dec0c9802510860bcc1fa81fb0562228c522422b8d36110c36541fb9506098403391e283270fd41798843004a076412f819283b348f400e41939086064c0e1d0650b75064e17983f5004a0524899800f06ae2a4a00ec397003a0e7a0a3c357020103ae179802507ea05241aa913281ab113c56e40bb8f4e1c54660880913a902ae0078a631672048c08f83a280c303542144035907613ca011ca4110d1003e94e8061006a1c8c886802310363dec5e88c372492051c0e18f4b001e380a01ac06103b202ac01a871d0176443400340bb832602ac01a871d0e5202ec42480ea8157076497180aa83b3064c40d872f0e5630dc05d419390361c5c0c98d2701560bac2fd87cb040a3a020c9c35911aa070c0078717221a2d0c59f8023006a1c7440d8b17000e001410282f7144234046a840bb8386003c41c406180c202ea075c22b000d02ee94e8023006a03ac05d86ab06de0d940ec40eba53a206c655911303262262050c635133501860308035014202ec6ec86ab113a0dbc1b291fc8143206c65583591036344c72b8833189e22d421c4061903619741ac8cab03f6344c3559113253a20d40e180230de201840298273014203ac4d84273a2260d6440d8d130d564a7401181c319561634866406186b2206c68980350e3a07ec355929d1976001c175883504e6018414a877b1e160bd40d684051b0503ae0e180eb006a1c7429f85df08021e3c3ca8a5b16f61d84734907f141e288449a8cbf0b56239c091837f11d245f2200cd9918c6288c51087610ed21d9c6ed894514ae2dec6a08c3b01d600d438e853f0bbe2ab201bc68d006d0fe649183ee87ef009402943ef94f217742d643878e8a2b1c3a140d99022036214ac2eb103628b424c90e284cf04841c341e9a0fe272a042c4e5010900d61ac8ce504ce0bcc42280351036152c40a86ab03d2411a133c2670529052642181b51d76052468b429587de0d645e292e31ef632f442480530046154c21c85df052a008a12ccd690cc100d61338375006a0fdc42f82590386003c1fc8b17178e02aa1fcc375006a014c1fb885f0386008c00787e704b20fe459f8b01178e2d2485e8a231cb226d425f8be287f3003c011881b2072380a12cc1c3001e008c3f38beb00a631cc7018259141e2f4454243f790be070c007823687df217c0e143e58e3a2ce21d8c02317290e8e25484a513810dc616a828e86770bac19c911b21c50b3e2bb82cf08d61b0c6e2420391ee0b8c10141f783ee06940068d7a827b1a7434c8803153237841a8813c85971a6c23b42c985c6230a157c9ff13fa31a4622882f10dd0aae1ea82a985ee43ea0f6c83f18de0ee444b83e51e0a218c73e861b0c3a0a040f642899076225c4f6826f9076225c9064247853e259a0e7c5190cc5058e1a682eb066900760aa801c813f05fc04f4019840a20ec1f588970032060c0c7405391522da4029801a82c30d442e240df81de446406f41058e4e3bc2065c0ef2232111a052c2f3080e01ee0a4839e80a70294082805300f6144406587ba820b22a45b48b51020a163c576410580a601ec83282ab1106228c8d2407b820a01ec5b68161048e34d45b54161814a2d9c4548b6902c22d940298787020a2c6c0b18b630d12073a101c54312b1073e5db89ff195e1d9450289cf1b92276437c89b50e9e3fd43a187c90f22191c2c8909082c722a45b48105163602945b3816116ca2edc4ff807b16da42645b58005165e01ec5b688a301b5058603d8b6d114602945b3805311522da40828b1b0f621ecc2b88017101646fc73b819116d60b7c00283a70ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x15e4a2895913460b944914011802220ec404881f00ae022c04687b123ca0592061d21716b1015e26a8011101220ec02b80c32571037644f91f081871e9c40f8713222a3c9c2268d31041611f42eb40578022202c404874d09aa030c3d980170e1a266422f84670d8e076c02b40c389aa0044404880b103e030c38686e48187030c00b870d09e5030e3a6881f0e1a26646df847d08ce1b1c105805783c601b406e80c280230fac02b8179002108ae0d8874f01b505e644a835a8023015c3a684d5002200d411d889318e1004602b84d50e9a225c34c8de9103e004444488870d8a1b6c7114057903e135402b817918e20d6c444888723ce4ae43d890971bd2135c2da8e2282f31af440f83fb07fa1ec48f2874d09fa4ae202bc3eb00ad059627292b8817b0bd405e833881b31a8434f82eb06a2378466680d880af015c34c88a12571015e26a874d103e0fdc26d820d0416015c3d3889f111e05947e9801b23f5059617587130dca27ec8068017066e05fc0bc8317062a205407785d5092205941978c0f19fd015e26d820b041a1d3417583f7257237a4077844320ca21e41ae85d519a202f45fc8fe500ae08ac28182a30a79110e26d820b257237a440f888f0f621b6c8a88bf30886175e0208cd089b7207c0b144358ea206c21aeca011ab633421adc81d09b509961588264858b0b1430a8434858b0d741ad87730bad067e6fa8d0f1396376c657894513b2279c357874318061e6c7c287c9095237ac0cf82c489ab18f4324863109aa052440f880d1c9a19368cb8ae48c63228c1f586310292005c58c82d1234a192e2c78ae484ff0d5416c827f1c5210a21e1c3c320c9192658c88a30292163c5728197050a190e8d985af038518f600d81488c630fac4508149011a1eb48f8801a8c4f0bf41a28499000a2be2312c2fd101a272c4ff8827068603ec4fc91168b5f2004406827f1c9a005c00d81971146243c2d745bb85be49aa06cc69901b1132641086a10416474a252c7c909921f3a1d4ca0f22490b1614985ba838307041624037824200da058c34d016105de38a81768173207c05c427b87be09ea1c6c4a507510b3e1c682ce80031d440004035912e00d209ec69b0279166e2cd865a8c43166c312461f8b36211a09dc59b027517562cd861e896f166c25b40538baa014a2e6c5cd00a517462e88052826f04dc02944b38966014a303c60700a5182e30580528c1f183c02945c18b82014a097c12f00a504d609a80528b7b16f402946098c12014a258c4b100a5183630680528c3b193402946058c92014a301c60500a5180630180528bff180402945fb8bfe014a257c4af00a515462a880528a97152c02945f7907a014a2f1c84500a517764c2801c8b7709a44d742598e020962058c2eb016105de1b081768b6702246a740b9908602e213dc35704f5169e3508e368b2337b449943a999de4b32124c3a90491063e1f5818e8b1b0d842d3458186ea2a5a2b5c7130bc515362a68f1a83d703840f54569a1f206b22adc83f0b6512163908484859f3cf416740d38052034a2a9c0e50895045e070811681870384061428591460a1229dc2291a0d14be4579122877700b44bd42f180d60eea09ec2f1027906161f3818482231c4c088409b8e36026a023c71b008d149e450853a89db0d3c27645198ad218f214ec8a1053908a644f822889ff0d343ec44fd8f5247b227dc699215513de02e9182819322bc06444f390424602277c8950c9d13963d48f3089ab228489744d380d6415a247c48f03590d9e1b38526899f450c06d44cda21203aa263d0eb036112fe770815289733e340d644a5a0a206b224cc96307c9124696281ac89133cd41d844779c1a036a231cba902a503ee07d81ba88ab161c0da444788be282221ccc4508e61a3c6488c1f0c8a16046dc8966884f231c87644178f56105a20fcd470cf1105e38a8205104248646608415902207aa209cf83036203ac06d8c911456300a207c6f90da5003e007900a8813003c20441b3801e06ca206c00f1501101e007841e8807003c43a404f801e013a200c00f0d510fd60078e4280bf003c02f4393801e3b9a1b7c00f1f8d041e007810686cb003c44d4359801e122217dc00f1fd90ace00792c8855b003c92d4295801e3a8a13cc00f25ed09ce0078e1084bf003c9234239801e451a005c00f0015083e007900483f7003c54941d9801e2f620ddc00f161d06e60078b74836b003c53141b1801e2e320d7c00f117106b60078b9282f7003c5ad4155801e2e7a0a9c00f169505260078b248263003c57b40eb801e2e1a06dc00f16fd02960078730804b003c5d1401d80f60fd41798843103e009400e8089014a0cf415982ad041a0e5c1cf8d9f02aa04ea052c01d004a210c04683f5014a0ac46d380db11461dea06dc089011a0fd41798843004a29148da82b10149007600e80eb148a036c0c19065212d03ae179802507ea00744218131029244cc64a82f3004a0fd400e884302620524899833f103e07640dd881501d609340d7817b23c643d4034815323ba4bd40d68da706ae3f920d6c00f00f6009402987870a221eb406d92b9036649940c988a3013d064e7bb8ee9022504c654181fb099900760c9800f103e0bcc1fa833d1086007440a81b9041e1b846d390651b8e2a4a04fc00f17262dfc5878b75164a) (q (ReplayFast.packedGroup 6 0x426404941d98c0217dc0ec41598d320b2c387815887f70d041fcd0cb02910fbe0d881bb0df60ec413c87dd03de058a1ebc7090d320f3e41085d2874b0f3c2fe430b8bfe180c036427f8936143c878419d84fe054c049819d0c260c2a0cec093033a48fa1ccc1910f550c2e04982c523f509fe0bd819d012626942c48130833b024c45b874d033a47ec1fa827f061622dc4348dbb0cde19ac18982d71fc50c2e628861710c109fe2298399026220fc1f285f71002203406d88b702f614fc1d283e704fe166c0dd81910306322c19b8149067e0b7c6dc81cb128e0c2c6ef83a114c2054a1d2c131107e0f9445b85290066144416c83130376432c4348149074236e40e5834122c50e660cb83570a5e29a456743839406202445b85310e3e303c3fb86d5159d067638f874d012622dc1cf83830732067400b439f8a5214443f64399916e19448268226870722dc34c8d7d10421ae40c8818318be27d48ca88190d8d026645b8098846b33dc8168234851314a4302867e838f14c471341578f0e089a049c09301b6055c1d881c7086a06b41448154838f071c0aa4381981e3bfc91041c78126036c3a681c703f50b2e34c881d0e1e0f5c27882051ebe1b143d8843f17d20fec07080410679055e0ab815483b315442e64159904208140ac407183b2200c03841d98bc601c440881d907310a8e34d8ee483ef31d401e873c82af024c06d874d073e06b421a815707ca039491980eb035a07dc0868149000a0e0a0fbc86b000e2044407813d07020a8a0abc09301b603941cf81ad086a024c06d815703721d34075800f074a152c0bd840d03ee0b2c17682a283ef324c51089d918d2288c6ed8751036a052476c8c230eba1b8c48c897f12a625b41f7870703eb1a3c6c78ea503ea07da1f7cc931446376c0f8857d19510f5e34e8e72874b0f5c075439f8126036c0ab81b90e9a0e7c1dc90a90c1218bc07283a501d50e7e04980db07260e7c3a683ef0a9617dc4338ca518a10fbe0ab83d7837218bc1d2c35b18450e7e1f2809301b63cf44358457000d028e34c870f01450e4e07280ea82f3183c0bc438b826e0e7a1c4c01d07c90e163aa8753106108ee2c281b8843717dc1a8415782aa07ec04980db0e9a055c11d821b21520e1210dc09301b607ec0ab823b081a086c0dc83a10772433c0d6801d086a177c1d8855f001e0e4a11dc2dd07ca0b7c1ab81491fe6039c63a8f5d08d62b0a10dc1570126036c0fd82dd0a96086c1f282df06ae05247f980e71555086e0ab81fb0e9a178c10d92570359086e04980db0e9a086a0abc1fb05ba024c06d874d02ae181c1c485e304750e261f28fe905be05220abc1fb0126036c0ab83e505be0d5c2e2814882af07ec04980db0e9a055c4c28385835a086e0e3843482af10340bd85d90ffa024c06d811d0b562514510815705120ec485e883f18de06c20abc157023a176404980db037206b400e8621086a0ec42af821a8597181c305806d03c60ffc12e92f50596020a10dc00f04350e0e510840d19210e061a68f3b0a321cf426e855f24660de64a1804d069a1a6c6b086bb0316106424b850f09050d7629688dc85470d3479d873d08d609f62bb8d612465099e24f85cc84770f7c303860b219e260c036839704fa0974165813684371ff43178a2710dd076609b85bd0d3620520cdc3df072e10c447884231d7645820bcc60d00d905964568bcc824717dc43188610c1a3142049c165012504861a08130823f14dc0bd409382f21a9411591fb0e9a054c4568c6f101a20fc1f2809310d239f416b811f05be048208fc6a50456054c8fd88ad0e9a05e404988691cfa0b5c637880d023e04860a4928d069a008a08fc6a5045647ec456874d02f2024c43485d902a631bc41f83e50bee07641d8875b0eb206d408f83a51062048c3cf873504ce128c47289ad024224541c54123915a21a430d8c6f0bee07641d8868902463cac1ae4123836a31bc41f83e5074a21ec17e88ad10d239f416b85d90bee07641d886890336048c4ae893713ba28843a584a711ca21da0cdcc6f0bee09541bb890b04d5048e1f28123094e2fd44ef89dd122628942d6837910ed048e0da887b10620f9435288e50716048c09088b105222b640cd890b07462fd486b85a8823f22b43a688691cfa0b5c30d85d918de20fc1f285f703b20ec43ad87590d1206e40da821b047606ec0e58381061625344a389dd12ae24d415184a70e76047a1c0c33f08460f541c2423b876206d4795838484371e7c39a826720c6047a049c15318de20fc1f285f703b2202c45683b10eb61d640dc81b50e9a0e8442d83c902920b7c1c087870f3e1cd408f895f1226086c04981ba823f0e241c1811f11c9086e0e587330e6a1e843cf82df0eb61d6434482670bc220dc41888e5119208ec090895b07de252c1eb88eb043642ca1c0c35b07621d6c3ac81b507010f5e72c894b0d6207e4188438185be1a241c2916511ea0f5c1ec891313b63e3c4cf874b070216c21c2c87704d628842a28937070a2a941c1435d84d60d6e29f817a86a317347be8052862f0bcc0dc817b192603ac04086a10d3e04dc541877b0ba10c56485887a85471d2c2d482550a8a0fe2133c79f0f421ccc2d68121023e26ea11dc73504ce128a0bcc6a5045647ec0b285bf02a505962aa815480af251402b84a90b51) (ReplayFast.packedGroup 6 0x2cfa164c2e105910e1e0da80570f120e1a08cc46f0231126e7a28bb3099d020634c808080a7014c2bb449583923a52243c1b30136009222bc2e706fa2fd425484a71479114e63c8b90870b37ac3a4405380a63f442e842cf89660e12074c0e9059d11362dc806c874b06ac1d28acb0355112e0358008888320140778441088f07f417a44378962020a195c19706550fee99b91ef23490dfe72c88cf11ea1abc1808826867b082c17a42b78c5e38f2158d1b303850a463fe837f0b5508b602b81b50e8608b43a2422f82a614e402b81b511e623d413589dd13520f643a283870bce205a0b2c0eb066a04c402b822f02ca0a3e2438cd282cb03240dd88ab219621a40b2838307f605241d083e52136036a117c0eb066a032402681bb0a6222ac3cc886b00ae1a3c0da86010c2636ec86283130c32054c16b8777209a14e43fb83830de2036c19e87bf05220adc158828f037e30444de8c45182a2fec4f78d9d18761d0c913879b05ba10dc1178bdb07c90cf606d81530a721e6402b868f036a13a42878495089e351478a8dcf085a04ec4de8c45182a2fec3d28c3b244e08bc4c283e4866b4cdc0cb83570a5d05f60be88af0c2e13aa0bec17d02a907b6649817a82fb186c19e80eb00d605f419a81b10f12186c02b868f03da10e451089d9244e09346528465088e15e40738148888f14d44098f7508870f9421fc3df17b507b619a81b10c3603ac1378035223a07b426a80db004a137c1f282df02f614fc66e873708de06ec0258f08887306e475483b0867b152c65243358c3631bc4058ca482fb186c457819702fa137c1ff42f988ba29f20a3c02105f20f7c410820b066a051c19e44198e921d143cf84aa84871cb4121440fa51a204c518423d902608f407743298bca3a5a03fc8af00fe43141948ef687ff48b464043f98f2e29d20eac19703a901fe457807f10d20b4c6dd424b80961cb44ce828b04950b063cb82c0842b065c10a877c87df32bc6348598842b22bc1df878109be05f20eac04b1dda08540ea919308fa111a1e0c62b07350efe169828d00fd0ede31d85e51bf50e1630285cc86730ed41db8fd8866f20ec2b84281879a195a0bec8af1b761a0a0acc9fd188a28146e489ff13b232bc2aa878b10e233d40b892530d121d3c3569071180643cc6f5829b0e31049637d86f90375030e0fd817d020a049402680e508d238d42a980c30de20562122c5fb0a962e920acc133104e27f46228a05139e0134122868f1aca1b4423784950a2a05640998827140a273c34786d11b9227f43a887cf16222e5c15e8438848b2e143a88b8882fb0414092804d01ca11a42a986f1099a04cc41389fd188a28144e78dc90d1e3594368846f092a14543e3815997222c3407a812882670bf41a180fa824b0bf42348125026638d40fd4133867215e2092c46903f638d419c8ba5101e03bc6e58f690d96041450f906902be09e41ef8394820b091411581051c6207ea082c245174a1c9c12291a102fa049419c8245174e0314099880910221a6c0598337077e468c0828281051a1d341ce838502fa08ac5c78b2302b24b721c2c3bf02fa049419c822b070a2d742c78af8877f05f4092801b06710e160be8125067217648d181050e9a38e437c83c0867317640d881ad076205ec1658dfb0c7617ea19bc33f02661a6c1228ba7232602cc408880910061a1407287270aa617640be812504560ce419b81ef040208cc1ea903f0e9a017476e839d070a272c51085c31e8a1334049840e870b31a4313884b164d0b2e0d881ad081a37ea0bec727048a11a43338bab102235842bb817d1ee104961fb80e50456135409282cb070a0f041df853f16b2030c5db86f913fe3afc71c43c181ca08ac26643bf870a0b2c26a822b003a05644968f44870b13541fb801d01ca05ec29f80eb0d1e08ac0ac900105590b2e07284d5045604941fb82570a7e0b2c075868f003a126488f82ac859713541a28af315ea007434787510932447c892425782f60d14575422b8e4e0394025844a82b30b7c7d091a907c904961fb81ad16ba2e2457c8b8f0a7e0d1449680c785be030600e8b3a8127431c5c84057812606741158435035a015c71a815280af06741158435035a024c0bd853700ae030407590990762031c400883f0bee18ec079c3e707ca0ec40d887890d1e0fbc48186cd0291031e049819d045610d450181ac81831d34049819d045610d40d680570d321c344cc86c708ce155445783e7159e36ec0638077832e0a5202bc19d045610d40d680930e9a0234165805710421a64744870d1332056410586c708ce117c73580e100ee0f9441f808123be03041ce407786ea1d3413c87931b762b3a02bc19d05960ec454e81b1045610d40d6809301d6188c02b852502f614dc2aa874d07ca0f0403b85d90c0219b433b863b1796288c5108d111bb625142d4849f0a2611bc6ce85830df60a540798215037501de1f2868f0a6e1d540da874d21520efc8ef814908ce156c24f84af0c762f2c6118a2105c20b8c4a289d90b5216c43a585e7070a2414495812500ee095a02bc0eb033a0b2c1d88a9d012605ec21a81ad0456015c501868f0e9a17dc1fc83b10c76461a02bc0eb0d1e067416583b102f614dc0d887530eaa10d40d68093036a1764300863b00ae0ff65108f9e859706741158435035a))) (q (q (ReplayFast.packedGroup 6 0x1ce14a8335004500e631a879f1c79008e011803905d60d340398154813b0d3469e83c9115a00640b1842305ae2b02039c3c9115a4a3479d89d68073008c01c8cf302a901c6075800f0d1e08ba024c68f18760e8c3a140398036052406d83f5004606e4456803907ca20fc1ef82f318de01cc0a9825d06ae164c0984039807205ec29f8023003206ec0ce8db9137a3554075804918de0552024c809101a15ac0fd403980c2008e01a81b9007202941d880490c5e008c69e81db20560d34175817b0a7e055479d80e90106039439e8801107e18b407980ea809300e40118d3d03c60d3417583c90bee05e44338779069607ea01cc023009209bc01a840718a2138469a883b103e225c1f588870a22006401c8bf90d3227d47894049806a05ec01a83b100ae2a7401181b9003206c46cd8a21128a276413c898505e6089408e843f19f209342ed92270726054a011c035003206ec0d980db004620ec44b8d35014a05240e5805707ea1abc4de817b07ee14fc0c78db902fe17741f24023806a036c00c81b3037206c41d880231a7a06fc02b83f51b6a366c0bd4023806a0ec406d8019037606c40a4827905e610fc1268a9d136a427c60140198032008c3b78721219222b416c8ef306aa0f9c03884231012355c628402380320324011801905b20d5413988ad107601241f58ecf031d01c6456807118a21dd4261886080e322b465640618bee22b409140238032032400d802302a600641fa82d9115a08441aa806101d608e438a8fc9232245fc0f5841700420fa48de842280c30d540bd853700320b6445686cf0f320594206872d19ae3144696842b07aa0f7c1f3826b07ca3bcc16f8cd308220522011c01918de20fc1f2880d10120fd41aa91f502ca008c0a482df00c1008e637880d05b222b41e4928d1a0a1dd401140618032003c0bd85f70c7614fc16c88ad04d63cac3968cd6803300d4030807100320ec2038c035013a054c030817b06aa01c4075870f14fe280c11d4071806a01843668149153a02740a9817b0d1e01c431d823b115e397c1f282df045d01c601a80610d9a052454e817b013a054c29b85f714061034038890307c902760828061806a018410b83b080c300d402b80610aaa0d5406d809d01d61a1c012817b042203b429f863b033e22bc11883e5034a05241e4844105d6246c79d8008834b015c0d880eb0f1e0b7c7ba8cdd0a2609ac4e5847304aa094c1ec8240833f18ec02b81b101d61e3c43580db0d0e00940da81b908721f74209819f10da09b47968a21144a069414c826908e225144ec8dc917cd03b62aa803502f606c410d81b9081a366c436826d144202fc076406182aa00d406d81b1013a03ac3c783550d0e22bc030823107ca07643008ef705290906569810683b305ec31d822f05be052407c8294814b00d41e48406813b02744108205008e1a8434f811703f5027601a817b115e029419b814907620d544108231040a0f9416f871b008e0bdc34286a1153a35441ea83e708fe027428585110482076212ec83f0772066a12dc19107d210a2091c1230eee334c0bc8d3881db276483840a5915e0d841e480ed22fe432c406831a8073426444b82a28033426400c4035807200d484c801a806b00e412d84ef050a0a5401c889704ba13bc12d8285009a20ec0528d35103e0fac4438511006a3a3462884df21e113be01c889704ba0a8e41d881f07d6221c81190971a69097601c83370035096e01c8217912e20ec1f5881f0032070c2778aa71a42077e82991a5042d006669a883b103e225c1f5888720420d5400c8d3480e30ee41ef898505e604bc21f87411c8e05e40ef825d00e108964c282f3087e04bc09a87411c8e05e42e085bd04b6097400b813708f60a8a074cf3d079203a443342158e3609c205ec3e71211029e5748345162d00e601c801a8113261c27940398072022471a92a4811300e4952803917062e4445786131e0a02245898515165203fc7758737136a072c29a8225138d022601c821521dd00e601c8e35011200e471a807f80a20a5201cc03900fe02264578295032e0d5c18f82311d864bb2030c3550a4a14ac0534039915e184c10d80bd0072065c1ab8f510d06140c1f3859b0112018201cc5150c26086c1ff81b31e8a1e2c01c43ff982603ea05ec21507fe3e0c01283550a2a086c30988af099e3d1426680390a5e288c72c8ddb221607bc05e8c8108ca2b3a05ec2770e9a3a3c2a691c7089e15bc40280bc8a5f13748148256814f0f9c0534039807238f4227863b19690ffe3098086842b184c4578197042a0ffc567407f80fe0a5228cc05115f507561b681d480ff085403f426799ea41c43158266835314e476f408784ee011c8fc81a9010d14563098aa9219634f414585fc843722bc3098f050bee152c0918a031d1a0a349388c5104363ea2289d2910e89143e02b90b68123306c357402d85922562015c6890eb607243574029805a00a40158091147d115622a8a4a89e727646578bd7212241c2278c4510776230c49185e70c72268a275cb5504262f2a26ecb1914262f2a26dc6891689135e09a861d0ba10b0e41084f30dca34c423e82c2894b0b24496431b894a0c6a123c171048d12960ee8dba840f129410344b38d122f22255c12f00d9129e30e8016840f081c3e744a382e2375a237cb49217a) (ReplayFast.packedGroup 6 0x640d6815307ee179406d80eb0d0e1d844258a151cb2326418082fa806306c400c81ad02a60fdc2f280eb0d0e1d840a48aaf1096285472c8c9900620d9404fc0190039004e00c801f004e06c40a980b9037205e41fb85930262004c0d9809e82f3006400f8153035a009c05c81b90bde006416583b0817300640bc8821067e007c0a98149004e02e40d98205086205ec156853703b2283a05cc019004e007c0d8814901b606b405c859707d6007487d83e503760a1454581308173007c1d880db004e06c40a9814902fe28545078e5903d600640a480b9035905fe00c817e82f3006400f81ad01b6052401381b10ec2054c0bc83f70bca212c507853907ea048c4f74179804e007c0bc81530292036c0d881b30356283c0f5c17b0a6e076600a804707ca1a146dc41ab803206b42e381a5802a0f920bcc019003e036c0a48153004e06c40d28a15035a1d840bc836504f203140688131032e22ca0d2c019076205fe0d6876105d205fa0c7c8c907f232c47f741799cb205e20bfc019035a1d842e3884d07ca0e842f183df05e605e41cb89bd049a2fec8504179803206b400a80b98cc206ea00fc01f02a9029e3428046803f0064013801f162e2d145a68b490ec2029c5148839209e0fdc580823716560b7c8928a15035223d2053c01f168a2c5c0138b49097e02e40538133022e16bc2b840b980322d3458b8a470cba0d7c5d9401f994200640bf83f70a72228c26a8027031e05e419f8133068a00741f58f772572007c2f280b9032e46948d9842505a641948f883d3033f14143dc401f803205e40bf84d50266207c19f83eb1e42228c1a28af9032e26fc0258de1084a28bc0af801e831f05fc26a8597031e05ae19f816b0265063e0bf857110860fdc29c84d5004e02742f288bd01e20ae4507407980f21d8c103417f8032009c5fe803b004e045c0bc8ca0822f006409983451042005402382f7040a1a8434f90fb022e0f5457d862715ea34cc8ae417d99de15a20bcc0190b0e009c2488f9d176622f44ff8561195e097a08cc015166d03de0dd807386aa10540234027804e0552030c01901ee2c9a013c179004e0cfc03981530292036c030811903760d040be8063026105f61d888b7067e03ac34381cb0dee0d0409889a5032e18ac0bd82fb0a6e288c4f789bd128e1ac42b2831107420f820bcc0730292009c0308119003222dc17f83010a6206b40dd834102623bdc2ec80571b2210020a5c29d0375009e013807300c203ac06d86f70376046608f829481d30c346678852804f009c298807300c2036c075868702a60524074844f0aae15944ac89ef1396251c18781cb037600fc08c84d081d3009c030807301b603ac0a98149052a03a40dd811f823e32ca074c687039640cc47e89bd0ab227ba013c07300c203ac06d80270dee06ec378853101d20a52048c8b707be32cc01f82d906aa354427b825b065a4542013c14905c60b84075868702a606d40a584511176236402b82950206009c16f83e5116e0f7c8d791a503760aec0e58090829705243fe80eb0d0e054c0a580570d5a271446985670bb2059699b8294829700640d68563060e0c1473a90a68247006416f8388823f0b641b6824a81930eb40e68da880e701cc58b806101922d145a380190dea2d34523865d06d5032658b80c9014d04761d78c6d0296088a079c01909aa0b7c076c01d166502e605c8ae680e701cc65040958bb22a12039c03b052a03242988061013a01cc37880e923a101164d28045012a14048d740738a62209c4ff8caf1a1a01cc2c38b030e5a03a6025827f007d032619f81330a8e4cdc02e8cb2813b0064248406180c2054c0bd853702920a5402b83f5003206b499b809d0bb20f9405cc3a7014b36e48e0409d916e4cdc1ab818507be13dc27e4077913e1e9c38985310fa61fd43f69065050e107a030c061162e00645a68b4509b60cbc8278127160101ce38181cb0aba27fc6578c6912921fe45e989791fbe215441883bb043d018601d80190b0e12445aa93130eae413c0938b028077161c58c40358376008e45b82d906aa096c20b401980c2008c319802300c238d40398035029200ec01180611406215c86285f7006a22bc72f83e505be42641d88809003201dc0cb835721621b1c0bd863b0e1a01c203bc13102f616240a9403b80e6008c01a8295032e0d5c01d8acf00ee05f201dc02300c2280c457801910b200ea03bc023115e21a41e5802300c2280c404870d050101ce01180610ede0e0a030c02300c201cc1e488af1d1a200430990cb081e006469e834d05160272039c02300c201cc4578019069a01dc18f4073804601841d28073219641f40d5880121ba00643208d3c813b2f7c56082f480e718640d58801101a437400c809d20560d3419083e7205a438481a83130f52438a030c023115e006403986131e0a02940dd814901b60fd41f282df00c206c410d835b0e6d018601188af0c263c141f280190376072c02b8c6f05b60184405813106820d6c16f87ff1b72314c4de830f03f21aca052c073006a008c309828f18de202c309907d115e21a41e6800880e701cc01a80db02a6052400c81bb0362008c45783f5136a26f405283b1066e34ec6dc80b907c9029601a81b1003206ec4da89bd17f62a74601824d023e00640dd89b5137a1cdc6dc82dd0885)) (q (ReplayFast.packedGroup 6 0x19742aa8b8914b601dc012836a80ef0a7400c8b891616364c4e38c531cda007459a40438032009c0098077008605647fc41718d0e209c4ff8c6917a632bc3b088bd236e32644268a1b038a053418a8a9082b3155432e8025104e27fc6578d0d12a902863b6884d04ea1aba021c077065e009c7bb865d0026155402186f51c72209c4ff89fd195e31a46228d0d1822286c4268275152202844aa8b2881431bd44aa84dc8087010c013811f099901de00c802717121a1c37a8b97164e010c1088827140a27f44e78c451c8a00645c48b97104e27f46228a05139e27fc5339077037a38f4438817111fe25945ae87a3111a24744ec8bcb03ea080a021c043004e1974009855500ee0cbc7bb91d10226413c4ff8a3b12a901de197802723a22ca45908afd1222209c91a8e3d032627fc4fe81f303e232bc63489d9188a471c506884d17fe21c41bb8980808700640138b11164e47440898a0513fa273c622801917121a1c5cb87a31c8a41dc71e887102e245c44b3402996062cb453b8c4b1b25007e3898531003e01848d1828d050e1fd43d5819109f1009e00d8029004e135403b8b7d0142010c4ff8178808700645c080050085028600c8b8106b22c240d180439666210c2b84029804e13541fb80130aaa028437f8bb313fe32bc63489490052010c7348954808702845d9802709aa00641fb8cef0086044629f8b5c8087006402140c180324ae2050c01b0142009c26a83f701820cbc5ac853f01bb006400e8b3705720ea2060c027053a006c01380c103661e9c44f85310fa615c419280dd10124722060c65d0142009c26a80130aaa209c4ff8caf12920442050c019004e2e3c03b84b8808727f46dc80c0805700645ae40278026009c0158043170600645cb8bb313fe155453586ff04e6022632e8954808700ac0138013014205f40218555174200643e092b90dfe22f45d981590be627fc4fe85f5195e31a462284d91c6641ac02d80888087004c05080430bf6021a0acc0190f824ae437f8bb313fe32bc26c89548087010c0158359104e0564009404382fa028401580270cba00641ac882713fe31a47198caf0f82004c2aa92b925962a1426c83af152225ac2658f891e2a010a0bec019014200ac5c08bb302d327fc4fe8caf13b23114053c01917021f041c68eef20e233d46f2829b09ea197c0b8898c814300ac01380130aaa02840be80a702d23b345b741698ec222f45d985df13fe31a400a87e8814f0d6441389ff18d235e471980a7104e281c4dc89fd188a27fc0bf8a5716de20dc2ef862f056e41fc1fc87c302d1029e73480a682ff1d9c2f48e388143004c2aa8027005619740be80a701421c6c0259142814f1bfc053417d803200ac5c08bb3023327f462280f5803242f45ae40a18cba00ac3e08027002615541ac80f50142029c41389ff18d238cc6bc8f810cba295c4fe8c45140a37243e0804319ea379403c8220814f209c4ff8c691c6635e45028dc9195e3e043b088bd213a17a443f883710f625044c789730a363a547f787d103960b02050c019170200ac1ac882713fe32bc01389b5162101762f184d68057028402e8027003600ac053817913fe001408c4179904e126c378804a8057004c2fd802a814f006400985fb014d0286009805d01422df40bc801a807300645c0882713fe31a442683ad13fa31144ec8e390bea17cc52b8039055e20bc0c38f9282f317ec00f415d838a1a9c05cc30312a62562050c01b002601742fd801f0032004c32e80270aaa06cc5c78a5f06d50176050805d00e62df202ec0a1176a05f405c80a10036209c378805d0936012e009836d02ba26fc0258c0901fa060400b405d865e05e45078c45116e0b6401f8cb300561e1c3d5805d10e20644728417d8172009c4ff8c69014205f4039910516e505f64ff8c69000a046419781799096176401541118052255205cc019171e01cc05040a780562e3a050c01301422e0c0538b7d01721bc400d80191702007c2ec91a310960b5c5078e9d188a1e1c5e58b54817300645be8b811c7217642ef801f16dd029e00c832f1701028601380a1091200645cb818d1625028601380130142029c05c86f103661c0c00d801f0bb2468c42582d7141e3a74622878717962c0a05cc555104e38e44ff85df195e42744aa40a7803205f4050c013065e006425c8019171e1d34030c8b70e26007c2989049234500c61ea8eca805742d41cc803e804f00645948b1f164e004c2aa802b117a2ecc4ff89fd195e31a4622803100c200645938761109a1bfc51f8015162a233401380a120d61644439402780322c9c3b08a3f014e009a030c019147e2c9c28e8015162900c600c80130aaa2c9c51f8b1f165200ac57e80610a9622f45d989ff13fa31144ec85d90062490c2f18266806300640098555164e28fc58f8afd00c222f43b08bb313fe31a44268caf0dfe19740184061917a1d845d989ff18d221340a686ff1f02147473485e912522ecc5028dc913fe32bc37f82bf18661f42018d159004d00ae5918b1f00e62bf43818019104e27fc6348caf163e28fc5938afd0062001c58e8ded00c238e442685f5005624a2018c01916462c9c0308e390bb2007a013c14d0d5e286c13a88e2803f1c4c99b933b009a1eac0888e9d05a2005a009c019004e007c06d81490362004c15980250062) (ReplayFast.packedGroup 6 0x24ac4e98707018d051e76c82a7028d04b607581b903560f940028a2103d902ee38f80bb10061c7c234854b0bc622947d388110d3604b409b8a1f03ca0ed41ce416793fa3114907859f10dd057637e8827140a27f44e78c450251052e0be81f51921051e54d88308177178c66d8c0f0efe04bc4c14087983e32441238d8e80fb00740a380bf113e004c03e80eb0176057203ec01d028e080c1fa8149017e036c0a5812307ee072c37b835b201d011e00a8355008e0bdc04383e51cf605ec34285fb05be0f5403e4147828e02fc009807302bb22dc00f40c9a2a203220a3c0bf0026007401a80db01d61bdc0dd86f1076205240a383e501230bcc45b8cb305b20d541ef809100ea081a0a3c5310356001451088b7007e32cc1aa878710de21c431583d509ee19e2080c3df032e0cac1ab924a80bb0bcc02e85e3040207f400b8a83059e04da064c2d906aa0f9c8d282430666108c12d8101237900d600e83b1017e19740a480db035606d4009855502f6015c064895513ca288401a81b1153a42f467a897d0f92152c2fd86450ec622c449c81c1042226d413c89bd0bc62fec13340358026155400e8149036a02fc32e80db03562554510805701920fd40a3863b0a7e30ac5e582a1001e1e7c01a80730376072c3308da9201e26f41d782e105c624d41d18916828f02fc45b80130aaa00740a481b50cba036c0d589551442015c06483f50bf6051c0ae83e50bc601cc0dd81cb0cc236a44de89c307422fec50b8d6d152213044b0874882bb22dc4db8034828f03ac4db8c90806b05240d583a71d62002c01a40bf803a06e40d580b907ee177c0a4805707ea048c1ad917c817300741d8814901b606ac20680b9017e06c40f881b30ec203de0d281ab074e0aac75840bf817200740bd81b90292036c0d581b5002603dc07483e500ae0fd405f8a231442396463489d920fe08945e98ded1db2178c1d0805b106225d40ae86b3002615541ef82f3072e09341c240bf803a004c0dc83b1081a052405c80f701d2015c43982a110de1e1c3cf823f142a285c5078e5913ba24d41ea83f507ca1bc40bd814901b606ac009855500e6259c0dd816702da072c0a386b3017e177c67c40bf85e6178c05f82c30e921a7c126838a847f0ec42068013035606e407483e500ae21cc1ea80db1ada3ad42ec854b0bc60c5a07bc17b081a0ec40dc80db035606d42aa80eb0d0e015c0078c93029e288c51085f30bea396463489d9044a2f4c5ff883100b605744ba8f6a817300740bd83b10372052406d81ab017206c41fa823f1b3502e600e817b081a0ec40dc814901b606ac00980b901d20f9407b802981b605240d5817b1e1e0fd40da82251bda3b6441882411446288472c8029159909060d580db1bda052402b8f0f036a3b64418897f1d6a178c11283a107ea21cc43783d5105e059c03982f310ba051c0dd8397026e1984126842d137a2fec20c40e980e6001a05cc149035606d407580b906ea015c0078c9318c628842a585e318d203a205cc14903560f943ab80b8847f3c3c3b08a23144236d472c84331e2903de50a8e590cc203da00cc019059508ee00c861e847300643134231803244d2117c019091d01ee00c807a844b006420140b5803202d2111c01914e1088600c9166843f006444c421b803212e210bc019047d084e00c8352840f00642364139803204e2102c01921a9080e00c91fa83f3006441c41f5803249fa0f9c01920ed07c600c82b283d7006497541d9803248e20dec0191fe106be00c8782835b00640d741ab803206b20c9c019164d063600c8af8830f00645a6418180322e3a0bec019171105e600c8b7682e300645cb415980320f4a08fc0191701044600c877c81e7006458840ed80322cea074cc631e1e1a1c6f68d6d1db2176443f88371262031c31586350c6e1734464849f13422ffc14f917713b5031e64887dd14423d9494240b98d0e0b7c00283a71416272c5108da90f46363c7228ed3038a2b4a016c76d085d007600c80b9003a2e0458f802716f600b45be8bb713fe001407640b9803200745c0802716f600b45be807780022e0a016c01d005a009c7bb80f3002600641fb8b81065e2d5429f88f5142a01dc45084cf0632065c19589a507861e1203bc01917023ad45b740398e5a09c2016c019003a2e045c18b1f14ae009c01c82131eee13ac510832f18d227646bc8a8515361d0c2f4887b09521684016403980720074013801316aa01dc8e8811f220101de2fd88b71706084c4db8e3c807300745b78027002600e437891d104e211da01cc01d1706009c5bd882713fa3114754801d004e2c7c00c8b811706084c1978e3d0c6e00e2021c56f0aea176406280e88053071405c401d8036010c009802709aa01dc37a8a6f0052010c00e8013004e135403b86f507ee19742aa8caf1a1a04445ac853f018d044637a8170818f006437a8caf0d0e4ae435784d518d2256418192ca8053010c00e80290032228c5ae858f15f2065c3214029803213540148b8f07ee2c44088873680530064063401d8086004c01384d502b20a741978077003205e400e802882f3027c2c783f70a7e05e4573806386ae018a0bcc68705be0e9c47a8a0b142a2b8c869885282b3010c14e80430026009c26a815913fe044a0acc0191622227c03b8caf1aaa1d3418c40778032)))) (q (q (q (ReplayFast.packedGroup 6 0x20947cf8a210006297c0448b22807f0bfc00192e6801b000c5c88b8516fa1a1c0098555164608c410982df000a272c5108ea50b6e00ec4468973007e00340e28311129a270c3578b990d6100fe1088ad308a500ee3228fb28073000c00e803904563e7201cc105098d00c640f90452186328a011c64512ce0a7c03c86d30ff60472005cb85166e2c3437e81a2800f12ac4c14003800600e4005802301f6001c014cc1302420522003c0390006008c45b8031003e004a001c00b0072208419f803b01f6001c0d5814903720d04098800307ee027c3d383eb0a4e177c02b83e5146a0e9c404880d10a2242450a89fb1cb21bc4384866101b5000e003800b007200ec07d8149068204c4410833f00521c2400183e505e606146e384c90f52378424085c88007001c01c803b0292000c1d84029800e0ec40058039007603ec0a48341026206e40d58821067e036c10781cb01d20f940c284311b8e1ea41058de10d3e120437286f1159a2ee401440078072002c01d813309aa002c01c803b02660ffc410833f000e2c5417984311b8e082c6f0869f0ad500ee5e18072807300e401d84d500160a7403180fb0266048201cc039001600ec04f84d507ee00fc09981ab024603ac0dc805707ca177c34783a710a205ec7d18a14807f002c19f88a107d6027c16c918f085207640ad8207090a00cc79989888073002c01d881f013e13541fb833f11420fac01c81ab01d606e402b83e501b6177c1d38851142a39646aa81bb05b2463c21481d902b6081c0198f33033243f40ba88ee80670b644508527011e00cc1c84039801600ec26a813300260d1401c8aa315dd00ee005833f022a025c0a4803b02620d040dd82d9007e02643908cb3116e1dfc103819507ce02a4215403f822a025c01d80eb0762036c34380130292002c09888b7068206ec16c817b036a06ac19f803f19661cb4048849905be0e9c052832d0bb217ec27b853f0c760f5420540a580160cfc45b82d904b6032201dc1150202025c0bd80eb029206ac162933702a6176429b803b07ca0e9c02b868f014900ee08a8101058a025c01d81ec8203045445b8097076205240d5801302020f940028a21116e0fec4d283d50c56003c43b4097825a025c326412d812e2c6408a812d058a0592096c115116e025c58c8b29002604b4315863b0bf63d42096c097163e04545948193266e1764509814e812f04540058345026601145798afb001604cc02288b705b20cfc04b8099025a08e45108c1f07aa081c659412d87be069a04bc00b068a04cc0228aeb116e004c57885550dea04b404b862b0c7617ec519412d868a28dc044818c812f288404b886e822b006c0a481b901d60ec40d5811518d2276400283e500ae003c426907f244e0e842f18960822b05ec0dc85f9076103f6404869b06a217448c9850907ce2b2206bc5e3072e2a0c8678135088a04da03ec3ab2111002e005807d01ae05ec0a985890262018c0aa40d7801601f400d8063052901f6005809f09aa0fdc0b6807d035603ac0bd812300ae0f9429f868f018f0e9c7e6407d80fa0b1400d40bb818e2c5a005c0bb00fa002c0fa8031916e065c1ab91070062022c1f480fd04b6109408a82d702be06140ac403190421c2434c87ab002e1b9c2e48529041612043f68de10efe035c08a400b8062002c0ce80bb00fa079401dc2950e3e14c445b8149266e00ec1f1904d025a1fb201dc9a5266e1c7c298817b0a7e0ec431d88b701d6166c02b800f073e1434249844f0076288443b83d5025b0d5c27b403b8356054c2f2899518d210242b3830510a100c605d807d006200ea02ac587169d00c605d803100fa0b1404e4031817601f4005819d058a4c9416288b706ea01542f28031040227fc50289fd18d2273c62282e90e9a055c5e58129160500c645b809919660b6401f90cf0e9a1dfc3c38031064d01561ba82370259002e005822480770b14952400b8176002c0d2803a8017002c05d807d047e0b1404e83a705be064445b853126761a042ec8295030601540628357022908fe0d28e828017002c112c3e500fa02ec0ce814903560e9c16f80eb07620b140a985e500ae003c038868f0b49002e05d807d058a027405d807d058a002c01d41658b0e2c5a005c0bb00fa0b1495280bb00fa05942ec819d058a1c7c45b8295134a18ac2cd839f0a221d3401f884b141e31146488873058e002c59a4165817601f41628164833b067405d807d116e1c2434c85311042139443e80170322187433f860306161dfc824420383da0a52097c5e308ce117c8678983135604bc49381368403209c2c386fd1605067605d819d03da07d60f2829483db22dc4d28197266e181430e830b09a6005a0cec1e5033a2d3c91883b0833b079405d81ed0292054c1f281ab074e0b7c075817b033a14dc34782fb0b762854068885121a604c20f6c1e50176027403e81ed03ea00ee01d8b1683eb001474141ed916e14c45108295134a4cdc3158603061621bc3bf8787132d079605d81a5858a01f20b6c0e500f902ee0aa807d01ca02ea0aec12915c5051e5a3812d82ba2c02063c187000a2caa05dc155003601f40a480c7000e0f940dc83b1035606740078c630175031e10880eb03720ec40da81ab0d4a1f04096837502f610340ce800f19261a3c5108c691db20a9c54d8147106e) (ReplayFast.packedGroup 6 0x122025c007000604140f8401d800607c408282788033000c00381b9076206ac00e81530bde0062013c43518c5007600e80e50171007600381b900060ec40d88149036a06ac075878f003a06ec092817b1b32288c5108a251bb631a46e48c3b1a823b6471981cf106221ec4a982c91eb100760038003017206e40a4817b0b0a054c11580c2800f001c00d801d09aa165c0b58007004e007400d85970006012c02a818719d60a142ca818c8097001c013801d003615c442183f70006015414a804b13fe0754087404b800631a48dd80ba80470efc051401d800e000c00e8193022e007402a809c803b000c003801d0046045c5944023803a008c58c804b02ca001c0728b1f00360ffc0cb80fb00062c8c51f800710420cfc02d8b1500f73214218818504f6082c86780ef1bc211942568a7c80b7001c00d833f00f618ec29f87610aaa1c145cd805b13ca28844be803b1856063c4b88089142a283c72c893500b200de01b85eb20d9016602c8494806f20dc2f49067052245f401b85a88113000c2c0884d0bd2092202dc00700360cfc03d87610aaa1c1432e8003195e31a436e85810bb217ac2f48277106e016c05e898f12ea13a428d8e9511ca08746158e0b0fa101ee2fd8277017a01e630285250735012e0038b191786006c003871b0096192a011c023003901be1ec908280c7039414a401d803a015414a401d80de0074001806317222c4c53d89ff18d201545598b4e80eb065c410835704f610c419c820b01dd018e001801d00de006c0cb800700aa043c4ff89fd18d23114031827b074242bc237406f80de2c64003802701ca0592037c01b003a001c001806f17222c4c38281a300ba2cf2031c00300c501be001801d000e006c02e8063985e000c01380e50b0e4bb202ec3571042065c642818504f6178c21890cf041617fc6f08551059d015600380e5004d002e75a800a8047000c08b8006803b001c5e1802680170ba45a14007800e002c006c18d0b1e00aa005c00d013e00341ba8003000e06040c9800b0266018c4fe8c45140a273c0be86f902e200ac4be8086801b000c003800b00360a140f5400b8016001c001818103260074015800d013e088c0b88023023e05f437c80551396288409c857f10dd01563438003195e256418080c10d5d003600380ed0016001c015836d0036065c0098055114635ac8d982d3001901560be811f0d0e064c16f80030302088c0b880231c7e3dd42bf89cb13ed008e08f817d0afa15ec0e840078036000c011833f00aa2c84099834515e6065c0038b8b11460fac6b5809f00de46cc169906523e2067c0ac400780aa006c0118b2102660d14579805100aa006c59080070006004c0128b7b00ba0dd43b0855516ae296c32e8f8312aa279451087c912fa3e7c2e187630c8a259a02ec00700aa2dec3b0801b00462c841a28af3000600940998b57032e0d0c59a821705be00142e389e5144228544be88cd0076252c45888b31272031418881cd0382497202ac00700f2001c011801b02660d1402a805d012e027c5af853f00ea14645c140758df21a1c3b0837f142a213417f8309201d017601183450266001c37c801b012e01d402e808f0a310176099805d003501d600d80070046025c02a81330df2000c03a807b0a7e0224047c8a3103e0fac31281c3154e348416681de81132cf407f8b830d0e1d84063407b82661be410f8257114618940cb82b080eb000c0028b3322ea1a1c1f7405d80a208e202ac023068a04cc00d83f7012e2bec02883f7012e006c011805502660d1457d83df000e1be419f8003002611e42a585fb0d0e1d841f789e5012601743e48431057601d486789c880ab0fdc0118345068604cc00386f9012e2cf407f8a6b000a272c5af8587169e029423c86870ec2449450a8a171cb223d43238c990afa15042a181c5084e3322011c0070122008c00e8055011201ec5c54089811e01545ab80070c76026404490c11c7902660018f82811f0154246802316ae0dd400380031f06023c0318b0b140a27f43828dc9188a38f44be88710c8a259c14b8e0e811f01540474089803a000c04440558046001c04c8054814b08ac57d4099803a00045db89ff18d235e437c817f1c6628144e7807b16be29ac29f887b0f12350425240978002001a02ac3f7000e0074000803996be00e402a40238046001c048cb2100f313540008b288047001c00d807900c627fc0028b35165a19740018023050a46a203cc079011f00740018b570113161c0828b4680f301e400e800700062edc4ff8c6901e204142f280ba80f30074003801b07ee1974011807380a21332011c6f9176e27fc50289fd18d225240028dc9139e31147198263165a2cf44be878f1892008c71e406394f62edc585403f832e152c19c827a8073091400d400da0ca18a2005c0510035001e0018f450006001c00d800b050a2e42005c003170a2c8c00381331a3e27f46228a05139e002c1ba81291619001e0018b23003600e41a28af500a22df45ac800707ee14fc06080dc800f000c00d803916460d1457a805116b22e145be86871722001c29f800d007e2562006c63b07f9001e0018b9100362c8c01c834515ea065c028801316b222cc0628825067e00341ef85e300c618ac70f90cf23aa001a031c03900062c8c1a28af5003601440098b7d0aaa)) (q (ReplayFast.packedGroup 6 0xdec2d0908080ab00a402a8013007a033a02ac055002500e60148039002500a6034801b00ea00a4009808900ba209c08780730df23e7202ec05d0a3a3e72044c003069a0bac0b08f3b0e7a01ac2358f8300120414095804d1fae18ec5f240698006006c03a8013069a0914044806900ce06541e3860301c6062c72a91370dd2043c2a889fd188a023e0018067069a3e7c2e1862b07aa174488888011d0a058a044c003002601d400d873d0bfe09142958f83011218ac4378e3d1446118c46785870cd22d62044c39b052901fe235854b00f7181c2b74075802600f402d405d88aa291a01ec00306420d34086871f0092013402e8069078e00f48f9845f07ce11ec24b405d80060434024804d0e3e0c8445b877f0e7a089c0e3846705a230a424b405b8006043401a405580060bac1a68f3b0e7a11ac3bf8049246614b41bc405180a2000c45b834d00d2065430191f305120f9a028c003021a0124026871f064222dc3bf873d038e089c2ff846705a2062427385070f7d012e27384370aed00d638f8049009a0d740018049009a1c7c1a68c750e7a152401e869b08be12748a780350d890126001834d0e3e0bac09e8380808f000c1a682eb0a963cec3bf873d08d6181c13e404387da2c3201fc003069a0bac03383c72242395484a40358fca17c2014c013165a00a44138dd1165a2cd44fe8c4502ce091481482c5166d00a60018b350dfa1be457f810d166d004e009809d0026047c0be86f5005605c441389fd188a00a40f98bca8053000c009811f02fa1bd441389fd005200ac2a585fb1462163c0c6402982e231140a540238196000a009c01316aa054400180130052006c01a8023004900d65c18b550c764a1c71e40298006004c5aa854b174217ec5189100804716348e840138046000c00991d101f21332009c0130005008e00186f50027004c413401d8742348a00cc00303ba074c8d1844c80270d3417586c0800f3c74001400585fa000e00180070032008c00280130b2e017c0dd82850051004e0028019000e004c00e8029178606ea00ec013000e05ec001800500462f0c13c807500ba00740a94013800e0ec400280230032052400980350052011c0dd40358026000c00c80051042008c19f8007032e00d403d8278806b001c00983b1000a012401140058006001c0d88149035603ac002803507ee027c21a812307ca1a3c3c483a702f614fc6dc87ff11ea23e42898a0f122a276c128825510a23c7c05585d90bca17ac67e8153070e08b4234857902de03140574035800e00d400c80290376012c14a40358046065c00380eb000606c41d8878f000a06ac02881bb024a09e413d817b007e0e8486781530916008c295800701d6000c0d883b10f1e00640d585ff0cf610d43158e9b04321f72002c0130032001c00181f107d60cfc40f8035005206ec79080ef0356052404f83e5000a272c09183f70362036c3b080eb0d0e00940bd843d0a7e07bc6e79117089e3a7c0704035800e06ac0a48023000607c404f83e5074e06c4075878911460fac06d8761004a469415d8e9a804700d401180e502a900d601180070372000c0d881ab01b600d41fb8e69142a3964021804f85ee017a021c0030362036c0a489b5037500d600381ab000606c406d87610032008c0a483b1081a00d401480f7037500d6003840d0762036c0098023000606c40a481ab042a09640dd4023800e045407581b903560fdc2ef817b0a7e013a00cc007029206ac001801907ee00d402d88a30ae210d4091880910860f941d3804300aa054c2f28851142a252c60b830d037e0344098807f0e1e008c3638d3f09c606ba03fc0070006006401a805b0ae201540a98149024606ac42183e5074e10d41fb85e510a228544a5830d01a20a14098405580aa010a02fc3eb21f5010e00c83f7000e000c01a805b002606ac2b8884307ca052406d817b0a7e0fd41d3880b024610d4021844f00be373a02dc155017e015607280358032027c00c83f7000e03ac01a817b0a7e000c0a481ab07ca0e9c21a868f0b7636e40628a0f128e214460b85e5037e145c0a9404f829206ac0018435024647da01ac00701d6006400181b10292004c06d8025006a027c1f2403583561d8434383f705be0e9c0bd853f11ea373c3ff8a15089e314c428830d0bb203142bc40198006001c1d881b1035600640bd805b076e054a00ec0070762000c0d583b70361006602a8019003a00d4001804f0e1a178c34c882105e60f7c02e804d00fe0834332918880ff04bc1ef82f30e1a1a642d380d71dba1b1202dc01d01ca00d202ac01d006a0054027c003000e2f0c13c4035800e000c0d8803506b2004c00c83b1003a01260238148803b001c0a4800303620ec400e8153009205ec075878f03e2006403f804f037604944be886f10e2021c32289671bb60af44f3850e809f000c00381b101d604940dd8149076200740a9804907ca05ec3c78019036a06ac5118a211296376c6348c3b1a8238cc4bc865301a621ec164830d0b120e84098819704f501260bd80eb036a06ac16f8005074e288401d88cd12fa167450a894b05f60c343488693019a013a00ec0070762000c0f880190292007402580c3007f000c00381b101d604940dd817b0f1e05240da81ab007e40a429f8a231442376c63489d91c6635e421a8f5905c6) (ReplayFast.packedGroup 6 0xc002808b00160cfc17580bd09d2006c02481970206005c0d980891f3a3a0c0168a15142e283c72c8dc913ba311449a8011119a012c0d4806f116223244a8896f069200dc2c38b550ec231f49898de50f16115c1944037835223340088b45167e1d8402c863b006e30aa025c5251f3a13a4046865d014e19ec2ec804b0b0e37ec2518de4809706cc5808b450ec23d9c707821d096500b6001808b00160cfc17580bd003602242928e83002e3e74274808d032e197402481b31c76025403e80bb148e00b45118a251cb2372402540bb8b0e050a025c01116022d143b0884b0bd221ec61989730fa2087474a402d80fa2334037859d11922d14016804a812b029c04a867a8117022400b821f0b0e07e2044c0030092002c19f808b009a0bac79d80890e7a02e600d802380061844072852b0e7e008c2a78f2503b6106c691408980060124005808b009a018400b833f015e006c0448a730106000c07782eb1e76008c0048611078a152423e8f070ce619d485840af816a43341a386f281170124001807515a2399c1e280bb0035012e36e884b00fa17a441b4049809201a414a40498006002c00d82eb067e110479d844b1a0900be001802f05b202bc38a8461065e012463a8d05028a22040bb880708fa2a3422e87df0dd6125c132823306e23a841914049800603bc29684650fe21e1c6318607009501063d485230fe100be00181ff0d7d005e024801b01720124005833f003603140638089009a000c410801701160fa427f91f30082116c23e802e818f004c02440c5a0c2000a05ac0f3068e0632052c0030882032c7de81fd03a6002416a82428093012400580a5031a0d1c07980b50136030e2ca8186816b012411780a58092000c10d85a30139012600580a50092013400d833f052a008600183210042468c30883c523e615240c583e703ae15b465b80828043000c45b8a3300460084792873f18ea4aac0c540498006030c00d85a3014a4a9400185a3266e17640248197116e3174315800b035202d44258e83142a283c622893510e60a4462a40c380160cfc00d80bf052a030600185fb0a96008c2b7857308ca4aaa05fc003064222dc0cb9107014e19fc2ff830b18ea0b5c09f40a78c0a129a052c01b00d20a5404dc58d00050186589834715f5017e00182eb1a0a181c2208ca4801b165c02f80788017002c00680610006026c01580a500f2162c0bc4061801a018400580e501390186053800b00c2060408f8bb313fa311407a8170814f002c0308181023e2ecc4fe8c4513fe276465780a702e10186030800d015e02e401a406180160274001800d00c2118400f834d002600e601c8091811203ba00fc8b7003d00e6001871310420d34009803909f602240268c75079e00742728bad012101860068061017e000c1a680130476082427d808901de0072030ccb300c102fe001854b0e260d3400980b7007213ec044804d14e631d400e8bad010501e600188a300f102be00187090d32116203cc34d07d60da42d98eda806717ac019401d80062084725401198861362005c003003a0034057807901ca1c3408d82eb000a000c008834d07d63ce4809902f07ee043c4ff8c69109a002c1d088a30845007600680af00f2028c14a80030136028c1b4820b069a334424383f701de40d417c919f011612dc0358ac1003a01ea03cc003001a02fc03c847506de000c0db834d0e1a0bac34c80bd105211fc6ab8492817f02bc088807980f20a5403c800d017e08ec001882105d60d3479d808901de205434f84fb1102051487d91f9078a1014042801a817f000c00680e5065e01e4057834d011202dc0d98e390bb2008a05bc00305d63f1468284af08ca147c30384e68157000c2a881d3016d0226410833c80f3000c057800d06c603e417580d9011202fc0d9832f00f2209c71c89ff0bca02ac5238b4f0a3a2d2205fc0030e1a26642e786c680f3000c006836305d602f4057808901f206cc1978e390bb201e40aa4089800603e40728ad10366022205dc003234610ec03640178e261eac6be8e9d037a0b4416b806d002e138c603401f8006007c2308cb2815f006c057800c8173000c1a6869907ae303c25a40af916e049c00f80968157000c57f8b330e063c72052c71300060bac3d3881d146a0d34668806510123ce40c1900d13d5025e00982948123010427f40398006004c38982eb069a132441080e50f96220469184e503ce0a0c2f8401380060bac06c856a801b004c052800c8027004c01c801b012e024405280a98006228c175834d07d60da4668803f0162381439e8d6b04b607840848467233e023415a84831762222a052c0130147006c00180f90a650266001834f088d025e009803900360244049c003114633440b0803f0e7a01ac04240918072004c00d8003004a228c1a683eb0162108c044c3a100f50216308852b00123f9433c407b904e31ac965407582c2000a039c36919a2000c0738d6314e501a607c800280bb14ec00140558452000a01cc003002608a400d403387562142014c00304520d34175853b006634142208084802700a40be8171002601d411181810df238f431d802a802700a404e8013048a01d40098003035a152c01f873d08d601ea014c029167a00e402a8b8b17222edc4ff89d918d21be41c78093109621349138f1f0d1e))) (q (q (ReplayFast.packedGroup 6 0x6e2018c001001e0ec2011c001004203ac1d8800f00ae0f9401181b900a2001a015c001000a02340a985ef1b0e0c9c50b83d513ba330a011c0010016001434781530bde361c1938a17141e27746228745225609541be88e711da45f2010c047000f008c45b80070056008408d8089013a031c018880101ce12f46424031811202741ef811b13562174211842507b633dc093402b811222dc01540078002001c1d883e5004200c40dd817b0c760004005800501d6036c37b81530a72179434383b100ae01c4007890d05ce0b944de8a0f156e3c5c01983ba806300840118045052900860118031022e0082018c09b00470014000800701b60ec40dc85df0c5e000400283b1001e053a003c023000e027405f829480470304003c15500020ec407580230002036c0dd86f7012a02740dc817b000a001c2fc4023813a017a005c001036900160d580018002001402580310003008c020800b000a00043788069011a208404e8c850992038a020c023000206cc030800480630394002402380160054002c069052a0014000800b015200c402140058002474401280050016022403480c707be0104090882d100222dc0cc81752089001600091d1014a0092000c00b013e000400280690016022404e80c70082042406590e11002464c6424001800a0004034800b0152086c02680c700460432000c00500b2012c02c8001000a0cfc03480cb0016023404480a9011e031c02090e11002464c094405980020cfc00280690016023405480b1009a02e4086400180d2001403180008097002c0448069104202740638109019612846424019811a33ac0448821013a0f7c063810901ee00d4642928900fa40bc8c9826108420e540b9813a800301a44c5801900d2000486880190002012c41389fd188a00140058f9f1f0618ac5e5854b0bc60224063810901ee043442e807d00b202ca000c00116b101662f1860709621732025c059169100d60358085017900664138005001602a401a859500310106005808900d217b4084403580160014054804b00630b1401a401993fa311450289cf00d2002c1ba8afb02ba2bca002c00500d2063400c80c280570f7c0904019801600c4015801900f500ae04c80050082060403481710056022c07980b5023229ea018c00b0106210c09c800b011201a40184083800a0264020800b02e2088c0158083010d02660028041030201a400583f702e200ac04c80f3016a05a453d40998bf60234056812301d9010604c804100f50266015806901160086026809d0041021e0028069016a05f40058375022638f450289fd0c7e273c62280868117002c041c089011a01bc07480b1025a0022015c00500550066044808d00de04b40788140800b01a414a8005003201ee4108069001601de044809d01ee0f7c642801b87b60f7200cc00500d2002c046806f10420334154809907e6467c04180d1011e022c00c801a80a7001c510401d8a96178c410801d021e045434f813700a5018600f801a8083002c0448069011a1c5403780ad01da03a416c80ef01e2010408e83f1116e0cc408540058266035c0058375065e3ddc06a807700c201ec5448113029a27fc6578c691a1a028450d800480c301a4057806081ab04d409e8f77065e035c034801b099a133c0a180d5027e4344095414380d2013419f8020827f0354413812b13fa18ec48f404b80d2002c1ba804b028e2d3a09ec00b0bc6035c09cc08913560f6c07b40d781ae04d6034829481af04cc03480a50442163c10f40a5801601bc06b80a5003504ce04f800a80ef2df403b8b7a81ab38e441385d913fe03542b740a5a3460292000cb5700022d7a02ccb4700022d3a021c059008504c604685e30a962052001c235000504be2438002825b08f400141298676000a093c41d0005048e2dc80028243172c001411f86ce000a08ec1770005046e1b98002822f168c00140ad815a000a08ad10f0005043e1778002821b1cf400141098316000a081cab900050406276800281ff1ce400140fb86d2000a07cc533000503de69180028107020c00140f59c02000a078c881000503be230800281db341400140e99b62000a073ca4d0005038e600800281c3299400140dd85e2000a002c0051251036681a800281af20ac00140d39326000a068cd250005033e2a48002819b466c00140cba26e000a064ce050005031e52a8002817b437c00140bba1b6000a058cf3b000502a662d8002814f37a400140a399a2000a04ec34d00050256175800281270c8c001408f863a000a046c2ed0005022e1de800281130ecc001408583c6000a03ec1db000501ce0f0800280df0d3c00140698006002c03483730035004604980a88017000c008800b00de0fac668833f0036228c11480b10852108c0ad8c75078a021414a402b82f2162c015406f81460042033c0730005012600186990aa2007441082eb0e1a08141e8806700920f9c27f92890fdd019e0fb800280b31be486040118022022414a404b96020d1c57440178006154439e8c7500ce0654301818b0dd2023a008c01101120272008c003002200b4175800b067e005c05e801b00931484386847f08ce124a00bc089002e4a9201bc52b0bfe0f047cf4017802e02240009324802f022400b8f9c805b000c175873d00ce20a2008c089052a02249528089013a) (ReplayFast.packedGroup 5 0x7240dd400d801a001c0018009009e06ca006c001000a004c50a8e5901b62b340df8009000e000c00680f503f5004e0038001001e001400880090006036c734800d037100461fb8009800e000c009801100320022009c003002200242f180810aa2082c0018821013a10c2008c01f000a003c00080090762004400b80031042027464283df01120054069801a8023000c0038821013a0024218820b07be031c0448015012a00742f189ab10ba066c15283db026e06b44e490e10125002604e801f000a003c0008011001208ec1d88013002f054c1748a0f188a42f40bd40138006029c0818090802300041f28009000e0004002800f07ea0ec454e817b217a14fc1274009801200440018007013a1c3405d804902a900460728002801300041f283f50012054c0038001001e0014005801f07622a740bd8537049e25f401d8de50b3a285450b88f513ba0df43a2400980060004003800f000a05ec04e811101b602541d880c1016e06e40d980531b35000e0038003014602740048013002e03e40084017801e0004003800501d6002404e80030146004c09280fb03de10d41fb81b903d2041a009c09500e603fc08f80c88013003c00380050002000c1fb817b0a7e009407587890d1e10d404f80fb07ca07bc08389cb18d227647ac803305ce0b941164003801e001400380010006004c1d881f10012054c1db817a8013001c04e8095020a01d4058804d021a01ac295873f0c22002406f844900fa3c9420d80f68007000400381f10026091404e8023002e02242f180c7006a000c08440178002001c002800b001e07c40098245013a008c06583b1003e03ac010812504da06ec347815302f614dc32e878f07ca093c5cd85c3002e00ec4538925097626444f28654804700040038005001e07c4009802101d61a3c122815302f614dc1d8878f023600b41f2824f006d008604e8245015201cc08f80e1020202ac06780cb19ee17fc07e401f800e001400084348027001c0078005000203ac1d8878f0372009c0038001035a07c401f810d02aa0004003807f03e1003e00380010361001e0078097000d003e00380e50026003c00387a700ba019405180fb013a060c105919f01b1004e00f8012803b20842a585e30262043c00e81150d3e181c305813701ba01b200fc0071042003c06280768037006c07b40138026007c00340138026003c003809d0071004e0008005000e06e41d8806f005d003e0098007800e015402d800700aa0554007800700ce07ea007c029000f00140008021000e0ec402b800f18c600f40dc40218002008401183b101d600c402b80010d1e02242f1802b0406)) (q (ReplayFast.packedGroup 2 0x14008801301b600340a985e5150a285c4ee8a151cb22b346e48e0f18060a4c507893507ea2abc8d384c502f6002c1944013800e0024097800f003e001400480010022036c006815307ea17945578a85142a39645668d81141e24d43c6832902f6027c005c0090006002c008800103420f94173804f09e2) (ReplayFast.packedGroup 1 0x9000e000c00080e50d32040403c81548003001c004812f0012027c0078001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476265 : (runProg 6 (evenMask 217) (s2476265,get4 s2476265 0) p2476265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h61 h64 h91 h96 h100 h107 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476265 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2935 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z929 91),Z3860,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1615 96),Z2357⟩,⟨⟨(R u71 Z303 71),Z3254,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z3951,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,(R Z2486 u108 108)⟩,⟨⟨(R Z522 u107 107),Z3417,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1271,Z4037,Z1271,Z1271⟩,(R u71 Z1991 71),Z2660⟩,⟨⟨(R u71 Z729 71),Z3663,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1442,Z4151,Z1442,Z1442⟩,Z2181,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u91 Z3040 91) 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z3882,Z966,Z966⟩,(R u96 Z1634 96),Z2377⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3299 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z3973,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1854,(R u121 Z2529 121)⟩,⟨⟨Z596,Z3508,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4057,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2039,Z2686⟩,⟨⟨(R u1 Z800 1),Z3722,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,Z2281,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3143 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z3908,Z998,Z998⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R u65 Z412 65),Z3320,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1184 u32 32),(R Z3996 u107 107),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1914 6),Z2583⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,(R u57 Z2078 57),(R u53 Z2719 53)⟩,⟨⟨Z847,Z3778,Z847,Z847⟩,Z1516,Z2311,Z2859⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3205 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3932,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1724,Z2437⟩,⟨⟨Z457,Z3372,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4014,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2633⟩,⟨⟨(R u70 Z677 70),Z3596,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1412 96),Z4132,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u44 Z2128 44),Z2764⟩,⟨⟨Z886,Z3823,Z886,Z886⟩,(R u96 Z1562 96),Z2333,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2939 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3864,Z937,Z937⟩,(R u96 Z1619 96),Z2361⟩,⟨⟨(R u71 Z311 71),Z3260,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),(R Z3959 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1829 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z555,Z3445,Z555,Z555⟩,⟨Z1280,Z4041,Z1280,Z1280⟩,(R u71 Z1999 71),Z2674⟩,⟨⟨Z739,Z3675,Z739,Z739⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2227 44),(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3083,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z3886,Z974,Z974⟩,(R u96 Z1638 96),Z2381⟩,⟨⟨(R u1 Z377 1),(R u96 Z3303 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z3977,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1869 53),Z2548⟩,⟨⟨Z607,Z3515,Z607,Z607⟩,⟨(R u91 Z1356 91),Z4062,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2045,(R u100 Z2690 100)⟩,⟨⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R Z2297 u61 61),Z2838⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3158,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,Z3918,Z1002,Z1002⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z427,Z3327,Z427,Z427⟩,⟨(R u96 Z1191 96),Z4000,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1921 6),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3564,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1396 u27 27) u32 32),Z4119,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2086,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z858,Z3784,Z858,Z858⟩,(R u96 Z1520 96),Z2317,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3210 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z3936,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1733 100),(R Z2459 u64 64)⟩,⟨⟨Z466,Z3378,Z466,Z466⟩,⟨(R Z1237 u27 27),Z4021,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1958,Z2643⟩,⟨⟨(R u7 Z694 7),Z3611,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,Z2148,Z2768⟩,⟨⟨Z895,Z3829,Z895,Z895⟩,(R u96 (R u91 Z1566 91) 96),Z2337,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2943 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3874,Z951,Z951⟩,(R u96 Z1623 96),Z2366⟩,⟨⟨Z315,Z3291,Z315,Z315⟩,⟨Z1110,Z3963,Z1110,Z1110⟩,(R u100 Z1841 100),(R u57 Z2502 57)⟩,⟨⟨Z567,Z3472,Z567,Z567⟩,⟨(R Z1294 u58 58),Z4046,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2678⟩,⟨⟨(R u96 Z775 96),Z3696,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1460,Z4164,Z1460,Z1460⟩,(R u44 Z2235 44),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3100 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3900,Z978,Z978⟩,(R u1 Z1647 1),Z2386⟩,⟨⟨(R u65 Z396 65),Z3307,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z3981,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨(R u91 Z1368 91),Z4082,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u100 Z2054 100),Z2695⟩,⟨⟨(R u65 Z826 65),Z3749,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u32 32),(R Z2302 u61 61),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3182 u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u53 Z1013 53),Z3922,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1701,Z2418⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u96 Z1198 96),Z4004,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1926,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3581,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1404 91),(R Z4123 u107 107),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 Z2107 121),(R u53 Z2755 53)⟩,⟨⟨Z872,Z3791,Z872,Z872⟩,Z1526,Z2325,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z3941,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2470⟩,⟨⟨Z473,Z3385,Z473,Z473⟩,⟨(R u121 Z1252 121),Z4025,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨(R u7 Z706 7),Z3633,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1420 96),Z4141,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R Z2165 u108 108),Z2791⟩,⟨⟨Z902,Z3835,Z902,Z902⟩,(R u91 Z1571 91),Z2342,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3027 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z3878,Z956,Z956⟩,(R u96 Z1628 96),Z2371⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z3967,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R u100 Z1849 100) u108 108),(R u121 Z2516 121)⟩,⟨⟨(R Z578 u108 108),Z3498,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1312,(R Z4053 u107 107),Z1312,Z1312⟩,Z2025,Z2682⟩,⟨⟨Z787,Z3713,Z787,Z787⟩,Z1477,(R u44 (R Z2245 u36 36) 44),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z3904,Z986,Z986⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z3987,Z1158,Z1158⟩,(R (R Z1904 u69 69) u117 117),Z2570⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1372 91),Z4087,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2070 57),(R u53 Z2707 53)⟩,⟨⟨(R u65 Z834 65),Z3762,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1511 96),Z2306,(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3193,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3926,Z1031,Z1031⟩,(R Z1717 u36 36),(R Z2433 u107 107)⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨(R u96 Z1207 96),Z4010,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1941 70),Z2624⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),(R Z4128 u107 107),(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u44 Z2121 44),(R u53 Z2759 53)⟩,⟨⟨Z878,Z3803,Z878,Z878⟩,Z1550,Z2329,Z2890⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3245,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1079,Z3945,Z1079,Z1079⟩,(R Z1770 u36 36),(R Z2482 u108 108)⟩,⟨⟨Z501,Z3408,Z501,Z501⟩,⟨(R u121 Z1260 121),Z4030,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨(R u71 Z721 71),Z3644,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1431,Z4146,Z1431,Z1431⟩,(R (R Z2169 u108 108) u122 122),Z2796⟩,⟨⟨(R Z924 u27 27),Z3841,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1576,Z2348,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2936 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z3861,Z931,Z931⟩,(R u96 Z1616 96),Z2358⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1798 u107 107),(R Z2487 u108 108)⟩,⟨⟨Z527,Z3427,Z527,Z527⟩,⟨Z1274,(R Z4038 u107 107),Z1274,Z1274⟩,(R u71 Z1993 71),Z2662⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),Z4152,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2196 u59 59),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,Z3883,Z969,Z969⟩,(R u96 Z1635 96),Z2378⟩,⟨⟨Z368,(R u96 Z3300 96),Z368,Z368⟩,⟨Z1132,Z3974,Z1132,Z1132⟩,(R u53 Z1858 53),(R Z2537 u117 117)⟩,⟨⟨Z599,Z3509,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4059,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2040,(R u100 Z2687 100)⟩,⟨⟨(R u1 Z802 1),Z3732,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2283,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3144 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z3911,Z999,Z999⟩,(R u65 Z1675 65),Z2399⟩,⟨⟨Z417,Z3321,Z417,Z417⟩,⟨(R Z1187 u32 32),Z3997,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨(R u6 Z641 6),Z3551,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1390,Z4115,Z1390,Z1390⟩,(R u57 Z2080 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z849,Z3780,Z849,Z849⟩,Z1517,Z2312,Z2862⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3206 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3933,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1727,(R u44 Z2440 44)⟩,⟨⟨Z459,Z3373,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4015,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u70 Z679 70),Z3602,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1413 96),Z4133,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u44 Z2130 44),Z2765⟩,⟨⟨Z889,Z3826,Z889,Z889⟩,(R u96 Z1563 96),Z2334,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2940 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z939 91),Z3866,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1620 96),Z2362⟩,⟨⟨(R u71 Z312 71),Z3261,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),(R Z3960 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1831 100),(R u57 Z2496 57)⟩,⟨⟨Z556,Z3446,Z556,Z556⟩,⟨(R Z1291 u58 58),Z4042,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2675⟩,⟨⟨(R Z760 u32 32),Z3686,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1454 u61 61),Z4157,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2229 44),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3087,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3895,Z975,Z975⟩,(R u96 Z1639 96),Z2382⟩,⟨⟨(R u1 Z385 1),Z3304,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z3978,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2554⟩,⟨⟨Z609,Z3517,Z609,Z609⟩,⟨(R u91 Z1360 91),Z4079,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u100 Z2048 100),Z2691⟩,⟨⟨Z814,Z3739,Z814,Z814⟩,Z1491,(R Z2299 u61 61),Z2839⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1003,(R Z3919 u107 107),Z1003,Z1003⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z428,Z3328,Z428,Z428⟩,⟨Z1193,Z4001,Z1193,Z1193⟩,(R u6 Z1923 6),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3566,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4120,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 Z2096 121),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z860,Z3786,Z860,Z860⟩,(R u96 Z1522 96),Z2318,Z2882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3211,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z3937,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2463⟩,⟨⟨Z468,Z3380,Z468,Z468⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4022 u107 107),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1962 7),Z2644⟩,⟨⟨(R u7 Z695 7),Z3613,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1417,Z4138,Z1417,Z1417⟩,Z2150,Z2770⟩,⟨⟨Z896,Z3830,Z896,Z896⟩,(R u96 (R u91 Z1567 91) 96),Z2339,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2944 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z3875,Z952,Z952⟩,(R u96 Z1625 96),Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3292,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z3964,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R u100 Z1846 100) u108 108),(R u57 Z2503 57)⟩,⟨⟨(R Z575 u108 108),Z3481,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1295 u58 58),Z4047,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,(R u100 Z2679 100)⟩,⟨⟨(R u96 Z777 96),Z3701,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,(R u44 Z2236 44),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3101 u108 108) u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z3901,Z980,Z980⟩,(R u1 Z1649 1),Z2388⟩,⟨⟨(R u65 Z399 65),(R u96 Z3308 96),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z3982,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨Z619,Z3525,Z619,Z619⟩,⟨(R u91 Z1369 91),Z4083,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2061,(R u53 Z2703 53)⟩,⟨⟨(R u65 Z828 65),Z3756,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1508 96),Z2303,Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3183 u58 58) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u53 Z1019 53),Z3923,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1710,Z2422⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u96 Z1200 96),Z4007,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3582,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1405 91),(R Z4124 u107 107),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2109 121),(R u53 Z2756 53)⟩,⟨⟨Z873,Z3794,Z873,Z873⟩,Z1532,Z2326,Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1071 6),Z3942,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2475⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4026,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1971 7),Z2648⟩,⟨⟨(R u71 Z714 71),Z3635,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4143,Z1421,Z1421⟩,(R (R Z2166 u108 108) u122 122),Z2792⟩,⟨⟨Z905,Z3837,Z905,Z905⟩,(R u91 Z1572 91),Z2343,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 (R u91 Z3029 91) 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z3879,Z960,Z960⟩,(R u96 Z1629 96),Z2372⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3296,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z3968,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R u100 Z1850 100) u108 108),(R u121 Z2522 121)⟩,⟨⟨(R Z579 u108 108),Z3500,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1317 u122 122),Z4054,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2033 u36 36),(R u100 Z2683 100)⟩,⟨⟨Z792,Z3718,Z792,Z792⟩,Z1478,Z2276,(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3132 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z3905,Z990,Z990⟩,(R u1 Z1658 1),Z2394⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1163,Z3993,Z1163,Z1163⟩,Z1905,Z2571⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1373 91),Z4088,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2072 57),(R u53 Z2710 53)⟩,⟨⟨(R u65 Z837 65),Z3763,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2307,(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3194,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3927,Z1032,Z1032⟩,(R u100 Z1720 100),(R Z2434 u107 107)⟩,⟨⟨Z451,Z3352,Z451,Z451⟩,⟨Z1212,Z4011,Z1212,Z1212⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1409 91),(R Z4129 u107 107),(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2122,(R u53 Z2760 53)⟩,⟨⟨Z880,Z3805,Z880,Z880⟩,(R (R Z1555 u27 27) u32 32),Z2330,Z2891⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3246,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z3946,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1773 100),(R Z2483 u108 108)⟩,⟨⟨(R u91 Z503 91),Z3412,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1261 121),Z4031,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2654⟩,⟨⟨(R u71 Z723 71),Z3645,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1433,Z4147,Z1433,Z1433⟩,(R u44 Z2171 44),Z2797⟩,⟨⟨Z925,Z3854,Z925,Z925⟩,(R u91 Z1578 91),Z2351,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2937 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z933 91),Z3862,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1617 96),Z2359⟩,⟨⟨(R u71 Z309 71),Z3258,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z3957,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1826 100),Z2488⟩,⟨⟨(R u44 Z540 44),Z3441,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1275,Z4039,Z1275,Z1275⟩,(R u71 Z1994 71),Z2665⟩,⟨⟨(R u71 Z732 71),Z3668,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4154,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2224 44),(R Z2804 u117 117)⟩⟩,⟨⟨⟨Z35,(R u44 Z3072 44),Z35,Z35⟩,⟨Z972,Z3884,Z972,Z972⟩,(R u96 Z1636 96),Z2379⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z3975,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u53 Z1860 53),Z2541⟩,⟨⟨(R Z601 u5 5),Z3510,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1354 91),Z4060,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u100 Z2042 100),Z2688⟩,⟨⟨(R u1 Z804 1),Z3733,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2287,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3150 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z3912,Z1000,Z1000⟩,(R u65 Z1676 65),Z2401⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R Z1189 u32 32),Z3998,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3559,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1391,Z4116,Z1391,Z1391⟩,(R u57 Z2081 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z854,Z3782,Z854,Z854⟩,(R u96 Z1518 96),Z2315,Z2865⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3207 u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3934,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1730 100),Z2444⟩,⟨⟨Z460,Z3375,Z460,Z460⟩,⟨(R u57 Z1234 57),Z4016,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),Z2641⟩,⟨⟨Z682,Z3606,Z682,Z682⟩,⟨(R u96 Z1414 96),Z4134,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u44 Z2132 44),Z2766⟩,⟨⟨Z892,Z3827,Z892,Z892⟩,(R u96 Z1564 96),Z2335,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2941 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z942 91),Z3868,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1621 96),Z2363⟩,⟨⟨(R u71 Z313 71),Z3262,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z3961,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1832 100),(R u57 Z2497 57)⟩,⟨⟨Z564,Z3456,Z564,Z564⟩,⟨(R Z1292 u58 58),Z4044,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),(R u100 Z2676 100)⟩,⟨⟨(R u96 Z771 96),Z3689,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1456,Z4162,Z1456,Z1456⟩,(R u44 Z2230 44),(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3896,Z976,Z976⟩,Z1640,Z2383⟩,⟨⟨(R u1 Z386 1),(R u96 Z3305 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z3979,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,⟨(R u91 Z1365 91),(R Z4080 u107 107),(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u100 Z2049 100),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R Z2300 u61 61),Z2840⟩⟩,⟨⟨⟨Z188,(R (R (R Z3180 u58 58) u61 61) u64 64),Z188,Z188⟩,⟨Z1004,(R Z3920 u107 107),Z1004,Z1004⟩,Z1687,Z2412⟩,⟨⟨Z431,Z3331,Z431,Z431⟩,⟨(R u96 Z1194 96),Z4002,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1924 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3568,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4121,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 Z2098 121),Z2753⟩,⟨⟨Z863,Z3787,Z863,Z863⟩,(R u96 Z1523 96),Z2323,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z3938,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,Z2464⟩,⟨⟨Z469,Z3382,Z469,Z469⟩,⟨(R u121 Z1249 121),Z4023,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1965 7),Z2645⟩,⟨⟨(R u7 Z700 7),Z3620,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1418 96),Z4139,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2161,Z2771⟩,⟨⟨Z897,Z3832,Z897,Z897⟩,(R u96 Z1569 96),Z2340,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u121 Z2945 121) u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z3876,Z953,Z953⟩,(R u96 Z1626 96),Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z3965,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1847 100) u108 108),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R Z576 u108 108),Z3483,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1306,Z4049,Z1306,Z1306⟩,Z2011,Z2680⟩,⟨⟨(R u96 Z781 96),Z3708,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1475,Z4166,Z1475,Z1475⟩,(R u44 Z2239 44),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3102 u108 108) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3902,Z981,Z981⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨(R u65 Z402 65),(R u96 Z3309 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z3983,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),(R Z2567 u58 58)⟩,⟨⟨Z622,Z3534,Z622,Z622⟩,⟨(R u91 Z1370 91),Z4084,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2064,(R u53 Z2704 53)⟩,⟨⟨(R u65 Z830 65),Z3757,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1509 96),Z2304,(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3186,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u53 Z1022 53),Z3924,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R Z1715 u36 36),Z2424⟩,⟨⟨Z443,Z3339,Z443,Z443⟩,⟨Z1202,Z4008,Z1202,Z1202⟩,(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3585,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z4125 u107 107),(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2117,(R u53 Z2757 53)⟩,⟨⟨Z875,Z3795,Z875,Z875⟩,Z1534,Z2327,Z2888⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3236 u59 59) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u36 36),Z2476⟩,⟨⟨Z487,Z3388,Z487,Z487⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4028,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1973 7),Z2649⟩,⟨⟨(R u71 Z717 71),Z3641,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,(R (R Z2167 u108 108) u122 122),Z2793⟩,⟨⟨Z911,Z3839,Z911,Z911⟩,(R u91 Z1573 91),Z2345,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3036 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z3880,Z962,Z962⟩,(R u96 Z1630 96),Z2374⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3297 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z3971,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1851 100) u108 108),(R u121 Z2523 121)⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4055,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2034 u36 36),Z2684⟩,⟨⟨(R u1 Z795 1),Z3719,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1479,Z2278,(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3137 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z3906,Z993,Z993⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨(R u65 Z409 65),Z3318,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1170,Z3994,Z1170,Z1170⟩,(R u6 Z1909 6),Z2579⟩,⟨⟨(R Z631 u69 69),Z3547,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u91 Z1374 91),Z4089,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 Z2074 57),(R u53 Z2712 53)⟩,⟨⟨Z840,Z3775,Z840,Z840⟩,Z1513,Z2309,Z2857⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z3928,Z1035,Z1035⟩,(R u100 Z1721 100),Z2435⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨Z1216,Z4012,Z1216,Z1216⟩,(R u70 Z1946 70),Z2629⟩,⟨⟨(R u70 Z674 70),Z3594,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1410 91),(R Z4130 u107 107),(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2124,(R u53 Z2761 53)⟩,⟨⟨Z882,Z3806,Z882,Z882⟩,(R (R Z1559 u27 27) u32 32),Z2331,Z2892⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3247,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1775 100),(R Z2484 u108 108)⟩,⟨⟨(R u91 Z506 91),Z3413,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1269,Z4032,Z1269,Z1269⟩,Z1979,Z2656⟩,⟨⟨(R u71 Z726 71),Z3651,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1439,Z4149,Z1439,Z1439⟩,(R u44 Z2172 44),(R Z2800 u117 117)⟩,⟨⟨(R u91 Z926 91),Z3858,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1579 91),Z2354,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2938 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z935 91),Z3863,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1618 96),Z2360⟩,⟨⟨(R u71 Z310 71),Z3259,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z3958,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1828 100),(R u57 Z2490 57)⟩,⟨⟨Z554,Z3443,Z554,Z554⟩,⟨Z1277,Z4040,Z1277,Z1277⟩,(R u71 Z1997 71),(R Z2673 u36 36)⟩,⟨⟨Z735,Z3670,Z735,Z735⟩,⟨(R Z1452 u61 61),Z4155,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2226 44),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z3885,Z973,Z973⟩,(R u96 Z1637 96),Z2380⟩,⟨⟨(R u1 Z373 1),Z3302,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z3976,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1866 53),Z2545⟩,⟨⟨(R Z602 u5 5),Z3512,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1355 91),Z4061,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u100 Z2043 100),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z806 1),Z3735,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2291,Z2837⟩⟩,⟨⟨⟨Z141,(R Z3155 u117 117),Z141,Z141⟩,⟨Z1001,Z3917,Z1001,Z1001⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨Z1190,Z3999,Z1190,Z1190⟩,(R u6 Z1920 6),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1395,Z4117,Z1395,Z1395⟩,(R u57 Z2083 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z856,Z3783,Z856,Z856⟩,(R u96 Z1519 96),Z2316,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3209 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z3935,Z1057,Z1057⟩,(R u100 Z1731 100),(R u44 Z2446 44)⟩,⟨⟨Z463,Z3376,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4018,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1952,Z2642⟩,⟨⟨Z686,Z3610,Z686,Z686⟩,⟨Z1415,Z4136,Z1415,Z1415⟩,(R Z2142 u58 58),Z2767⟩,⟨⟨Z894,Z3828,Z894,Z894⟩,(R u96 (R u91 Z1565 91) 96),Z2336,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2942 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,Z3873,Z947,Z947⟩,(R u96 Z1622 96),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3263,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z3962,Z1105,Z1105⟩,(R u100 Z1837 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z565,Z3470,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2677⟩,⟨⟨Z772,Z3690,Z772,Z772⟩,⟨Z1457,Z4163,Z1457,Z1457⟩,(R u44 Z2233 44),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3099 u108 108) u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3897,Z977,Z977⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨Z391,(R u96 Z3306 96),Z391,Z391⟩,⟨(R u71 Z1150 71),Z3980,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R Z2563 u58 58)⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨(R u91 Z1367 91),Z4081,(R u91 Z1367 91),(R u91 Z1367 91)⟩,Z2051,(R u100 Z2693 100)⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R Z2301 u61 61),Z2841⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1009,Z3921,Z1009,Z1009⟩,Z1693,Z2416⟩,⟨⟨Z433,Z3333,Z433,Z433⟩,⟨Z1196,Z4003,Z1196,Z1196⟩,(R u6 Z1925 6),Z2594⟩,⟨⟨Z656,Z3570,Z656,Z656⟩,⟨(R u91 Z1403 91),Z4122,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 Z2100 121),(R u53 Z2754 53)⟩,⟨⟨Z868,Z3789,Z868,Z868⟩,Z1525,Z2324,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),Z3940,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2465⟩,⟨⟨Z472,Z3384,Z472,Z472⟩,⟨(R u121 Z1251 121),Z4024,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1967 7),Z2646⟩,⟨⟨(R u7 Z703 7),Z3632,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1419 96),Z4140,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R (R Z2164 u108 108) u122 122),Z2790⟩,⟨⟨Z898,Z3833,Z898,Z898⟩,(R u96 Z1570 96),Z2341,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3026 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z3877,Z955,Z955⟩,(R u96 Z1627 96),Z2369⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3294 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z3966,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1848 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z577 u108 108),Z3491,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1309,Z4052,Z1309,Z1309⟩,Z2019,(R u100 Z2681 100)⟩,⟨⟨(R u96 Z784 96),Z3710,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1476,Z4167,Z1476,Z1476⟩,(R u44 Z2242 44),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3103 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,Z3903,Z984,Z984⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨(R u65 Z403 65),(R u96 Z3310 96),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),Z3984,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1902 u69 69) u117 117),Z2568⟩,⟨⟨Z625,Z3540,Z625,Z625⟩,⟨(R u91 Z1371 91),Z4086,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u57 Z2067 57),(R u53 Z2706 53)⟩,⟨⟨(R u65 Z832 65),Z3761,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1510 96),Z2305,(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3192,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3925,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1716 u36 36),(R Z2430 u107 107)⟩,⟨⟨Z448,Z3341,Z448,Z448⟩,⟨(R u96 Z1204 96),Z4009,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),(R Z4126 u107 107),(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u44 Z2119 44),(R u53 Z2758 53)⟩,⟨⟨Z876,Z3801,Z876,Z876⟩,Z1549,Z2328,Z2889⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3237 u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z3944,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u36 36),Z2477⟩,⟨⟨(R Z495 u27 27),Z3390,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4029,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨(R u71 Z720 71),Z3642,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,(R Z2168 u122 122),Z2794⟩,⟨⟨(R Z919 u27 27),Z3840,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1575,Z2346,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z3038 91) 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z3881,Z964,Z964⟩,(R u96 Z1632 96),Z2376⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3298,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z3972,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,(R u121 Z2528 121)⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4056,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2038 100),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z798 1),Z3721,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1480,Z2280,(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z3138 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z3907,Z995,Z995⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,(R Z3995 u107 107),Z1176,Z1176⟩,(R u6 Z1912 6),Z2580⟩,⟨⟨Z633,Z3548,Z633,Z633⟩,⟨Z1375,(R Z4113 u107 107),Z1375,Z1375⟩,(R u57 Z2076 57),(R u53 Z2713 53)⟩,⟨⟨Z845,Z3776,Z845,Z845⟩,Z1514,Z2310,(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3204,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3931,Z1041,Z1041⟩,(R u100 Z1722 100),(R u44 Z2436 44)⟩,⟨⟨Z454,Z3355,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4013,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),Z2630⟩,⟨⟨(R u70 Z676 70),Z3595,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1411 91),(R Z4131 u107 107),(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2126,(R u53 Z2762 53)⟩,⟨⟨Z884,Z3808,Z884,Z884⟩,(R u96 (R u91 Z1561 91) 96),Z2332,Z2893⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3253,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1778 100),Z2485⟩,⟨⟨(R u91 Z512 91),Z3415,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1270,Z4034,Z1270,Z1270⟩,(R u71 Z1988 71),Z2658⟩,⟨⟨(R u71 Z727 71),Z3661,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1440,Z4150,Z1440,Z1440⟩,(R u44 Z2175 44),(R Z2801 u117 117)⟩,⟨⟨Z928,Z3859,Z928,Z928⟩,(R u96 Z1614 96),Z2356,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476265 ok2476265)
