import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 11611234469) (lf 125358017388738) (lf 68726792429645)) (node (node (lf 100615582834835) (lf 125357211287616) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 132506252353741) (lf 141303419117745)) (node (lf 14966595743) (lf 101717107875993) (lf 68725718605853) (lf 1157563659344281792)) (node (lf 56627600613411) (lf 139100905971885) (lf 1062977070778040516) (lf 3473719))) (node (node (node (lf 148439304618014) (lf 138548666662936) (lf 148439304618014) (lf 148439304618014)) (lf 4228243499) (lf 663623) (lf 139104396091565)) (node (node (lf 101715631349911) (lf 128657222615126) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 1745044) (lf 1859763)) (node (lf 123708011454621) (lf 9150418326558640242840) (lf 1008928926708973774) (lf 3178765)) (node (lf 127005875298467) (lf 106115691405487) (lf 9076870068535266394310) (lf 3391811))) (node (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 120410416439491) (lf 132507192090855)) (node (node (lf 120407060603027) (lf 131956697071716) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925142) (lf 794711) (lf 1153058410315186360)) (node (lf 12013854883) (lf 855787295844221098) (lf 6778806339) (lf 3244315)) (node (lf 128104447402121) (lf 11806208974138999439392) (lf 1117024664621465828) (lf 3408231))) (node (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 1062963875027697860) (lf 1657386792661942320)) (node (node (lf 10805813403) (lf 2031736) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 1794139) (lf 17181941996)) (node (lf 99517145063587) (lf 68723570810925) (lf 8634112179769926238370) (lf 3522857)) (node (lf 129205167038635) (lf 13356277955) (lf 1071986469458690250) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 1630279) (lf 139104396091627)) (node (node (lf 100615985488019) (lf 138551351017536) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 5839167571) (lf 9445818464107209818288)) (node (lf 12819095703) (lf 106115288703129) (lf 68725718556749) (lf 3162371)) (node (lf 56628540137507) (lf 9298023808194401697948) (lf 1892455) (lf 3522875))) (node (node (node (lf 13825851550) (lf 105564391079976) (lf 13825851550) (lf 13825851550)) (lf 11879702699) (lf 1663051) (lf 9298240007368016167084)) (node (node (lf 828750302635278484) (lf 125358956118106) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163456660) (lf 1761367) (lf 16712130743)) (node (lf 1008911880453079196) (lf 94905178124558541550665770) (lf 1843297) (lf 3293453)) (node (lf 1035927981128999074) (lf 105015911309487) (lf 9076870068535266164902) (lf 3359067))) (node (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 11216124835161333678124) (lf 1053955576194228418) (lf 132507192058031)) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 712729) (lf 8389615723)) (node (lf 8338730055520019054755) (lf 855786745484361882) (lf 6913024035) (lf 3277089)) (node (lf 8560118009301034123428) (lf 106115557171377) (lf 1117024664621449384) (lf 3391851))) (node (node (node (lf 810733705035423890) (lf 131953610063926) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959857203) (lf 14027448519) (lf 141303419363561)) (node (lf 12684894365) (lf 66524279119897) (lf 104576584825608357357895706) (lf 140754468831420)) (node (lf 125906229436579) (lf 106115557187757) (lf 1603340847750594596) (lf 3178801)) (node (lf 129205167022243) (lf 15235342531) (lf 1071985919098699946) (lf 3252619)))) (node (node (node (node (lf 1245321) (lf 105563317338136) (lf 1245321) (lf 1245321)) (lf 15906349229) (lf 56630687883331) (lf 130307900350669)) (node (node (lf 819742003801809042) (lf 123159530176596) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608782356) (lf 6107586627) (lf 1007699)) (node (lf 53330676293657) (lf 136901614280857) (lf 53332690034719) (lf 3227907)) (node (lf 96218610196643) (lf 1564735) (lf 1612349146650951718) (lf 3277119))) (node (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 58829979607107) (lf 1957999)) (node (node (lf 1269787) (lf 1785946) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 122060220711062) (lf 1117028512710705334)) (node (lf 2886000675) (lf 105016045559963) (lf 140752589668560) (lf 3244303)) (node (lf 26940786663461) (lf 864796144299262110) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 7315628109) (lf 1080995317913796782)) (node (node (lf 2214830107) (lf 131957099724906) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 6510256153) (lf 8255266875)) (node (lf 55528088969251) (lf 33539064504365) (lf 15772459235) (lf 3309861)) (node (lf 1400875) (lf 7121298999747529801888) (lf 109412288176133265261609002) (lf 3285391))) (node (node (node (lf 954862087519273109) (lf 105565599039546) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691405331) (lf 14966972619) (lf 141303419347177)) (node (lf 4228128799) (lf 66524279021593) (lf 14899962010) (lf 141304224686305)) (node (lf 125906229502117) (lf 103916399665309) (lf 128108474425541) (lf 3375413)) (node (lf 1417261) (lf 55530505150531) (lf 68726792478821) (lf 3449251)))) (node (node (node (node (lf 1679517) (lf 123155503644696) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 127008023109831) (lf 139104396091621)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 51132995625029) (lf 679987)) (node (lf 123705863954585) (lf 136901614182553) (lf 123710025162959) (lf 3482023)) (node (lf 127005338443943) (lf 34638576148527) (lf 131407277777095) (lf 3440961))) (node (node (node (lf 5570256915) (lf 138549740404776) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 129206509478091) (lf 62129856897103)) (node (node (lf 10404224882845128286226) (lf 138553498501216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 6510272597) (lf 141303956299961)) (node (lf 11476967587) (lf 105015911276715) (lf 140752589553824) (lf 3227925)) (node (lf 10920724719606218129416) (lf 35738356260913) (lf 136905372803301) (lf 3457381))) (node (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 15906480331) (lf 1974385)) (node (node (lf 6241394717) (lf 136355548954736) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 991329) (lf 1711436586065690716)) (node (lf 55528894341157) (lf 68723570860061) (lf 15504007363) (lf 3375401)) (node (lf 102816082665643) (lf 9445602264933327044768) (lf 130307900137643) (lf 3441009))) (node (node (node (lf 47832446984211) (lf 1523770) (lf 47832446984211) (lf 47832446984211)) (lf 12148170915) (lf 16040845519) (lf 132507057660081)) (node (lf 4228112407) (lf 136901614297269) (lf 53332555817045) (lf 141303956250817)) (node (lf 1026919682631049378) (lf 106115557138605) (lf 130307766132933) (lf 3522869)) (node (lf 4094042157) (lf 125907840311491) (lf 68727060930661) (lf 3219847))))) (node (node (node (node (node (lf 141841429446674) (lf 3473789) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 125358554259650) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 123159329751244) (lf 9445818464107210014928)) (node (lf 10671579287) (lf 136901614297257) (lf 68725987057749) (lf 1157563659344150720)) (node (lf 30239724216359) (lf 139100905971869) (lf 1062977070778040484) (lf 3522871))) (node (node (node (lf 1433759) (lf 1245208) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5436399625) (lf 139104127590605)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571348) (lf 14295793812) (lf 16510632114)) (node (lf 123708011454617) (lf 9150449853405299277976) (lf 1008928926708973726) (lf 3195149)) (node (lf 127005875364007) (lf 106115691405471) (lf 9076870068535266394278) (lf 3162443))) (node (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 129207314800843) (lf 132507192090831)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 9076626847213796245654) (lf 8120967255) (lf 140754200477880)) (node (lf 15235080355) (lf 855787295844221082) (lf 6778806307) (lf 3277083)) (node (lf 128105521160357) (lf 106115691421881) (lf 1080992019110461608) (lf 3424615))) (node (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 1080969475564880044) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 10537361557) (lf 2064508) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 51133398278219) (lf 140754468831420)) (node (lf 125905424130211) (lf 68723570810909) (lf 1876069) (lf 3162411)) (node (lf 102816082649251) (lf 13624713411) (lf 1071986469458690218) (lf 3391859)))) (node (node (node (node (lf 13020446866) (lf 92369177608216) (lf 13020446866) (lf 13020446866)) (lf 15906250925) (lf 6912794691) (lf 132507057873101)) (node (node (lf 118208171532435) (lf 1572928) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 6107603027) (lf 9445818464106941382832)) (node (lf 14966579351) (lf 136902151184565) (lf 68725718556701) (lf 3187075)) (node (lf 56628540203047) (lf 9298023808194401632412) (lf 1612349146651181126) (lf 3178813))) (node (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 50032947060803) (lf 8855504637150434525356)) (node (node (lf 828746454143238280) (lf 126458467762266) (lf 828746454143238280) (lf 828746454143238280)) (lf 1499191) (lf 122609976533143) (lf 16577781975)) (node (lf 2617548835) (lf 94905178124558541550665754) (lf 141302345490641) (lf 3326221)) (node (lf 1035927981531660455) (lf 105015911309471) (lf 9076870067985174806694) (lf 3391835))) (node (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 6241755211) (lf 131407411994831)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 8120885273) (lf 8389615707)) (node (lf 1351717) (lf 1548349) (lf 7181459523) (lf 3359011)) (node (lf 8560081976655523119240) (lf 106115557171361) (lf 1925227) (lf 3441003))) (node (node (node (lf 954848893111279762) (lf 136351656640566) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187619) (lf 14966989007) (lf 132507192074449)) (node (lf 12684861589) (lf 35737953443865) (lf 104576584816600607743361050) (lf 141304224751857)) (node (lf 99517413531813) (lf 106115557187741) (lf 1603336999258325028) (lf 3211569)) (node (lf 837765199746654370) (lf 1017924579749298371) (lf 1941613) (lf 3375481)))) (node (node (node (node (lf 1376393) (lf 116558433779736) (lf 1376393) (lf 1376393)) (lf 8707709976289488486564) (lf 118211393151171) (lf 130307900350637)) (node (node (lf 963857191877664914) (lf 125358553464916) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363446580124630417428) (lf 6107586579) (lf 1007667)) (node (lf 10625756950164884652056) (lf 106115288604825) (lf 123710025195735) (lf 3293443)) (node (lf 100616656707747) (lf 35738356244535) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 5570207763) (lf 125355600674856) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 12175328513094859710530) (lf 62129856929895)) (node (node (lf 50029859676187) (lf 125359358771296) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957911) (lf 135254830145686) (lf 2039929)) (node (lf 6644129827) (lf 103916399648939) (lf 123709957996704) (lf 3260687)) (node (lf 10920724719606218145828) (lf 864796144030826654) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 10182981046451145187346) (lf 138550545711156) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132503030849705) (lf 100344827939109294114947140) (lf 1080995317913600174)) (node (node (lf 1946378261) (lf 136355146301546) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 991317) (lf 8255135803)) (node (lf 55528894275619) (lf 33539064504349) (lf 15369789635) (lf 3211559)) (node (lf 58827831861283) (lf 9445602264933595545776) (lf 131407546245323) (lf 3309935))) (node (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 16040714443) (lf 132507057856689)) (node (lf 2080595991) (lf 106115288719541) (lf 122060489179290) (lf 141304224686273)) (node (lf 810742502202319010) (lf 139100906021045) (lf 128108474425509) (lf 3391797)) (node (lf 3020251173) (lf 6778626117) (lf 59930565189677) (lf 3473785)))) (node (node (node (node (lf 1679533) (lf 125354526933016) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 117661570228418) (lf 132507057823949)) (node (node (lf 1677910037) (lf 1736788) (lf 1677910037) (lf 1677910037)) (lf 103916265447573) (lf 51132995624981) (lf 1666398938913718322)) (node (lf 123708011454623) (lf 7084382990303170461848) (lf 123710025162911) (lf 3514795)) (node (lf 127005875314855) (lf 34638576148511) (lf 135805324288167) (lf 3473729))) (node (node (node (lf 10134659219) (lf 1376296) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 120410282221763) (lf 62129856897071)) (node (node (lf 10404368998033204142098) (lf 1835104) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322663) (lf 712789) (lf 136905775456441)) (node (lf 12013838499) (lf 105015911276699) (lf 1859683) (lf 3277077)) (node (lf 101716168335525) (lf 96716463925156082222497824) (lf 132506789388457) (lf 3506533))) (node (node (node (lf 99516339626131) (lf 116560447045686) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 14027432133) (lf 62129856946225)) (node (node (lf 4093878293) (lf 138554572243056) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 794649) (lf 1711436586065690684)) (node (lf 10773132750418941878306) (lf 68723839311925) (lf 15504007331) (lf 3408169)) (node (lf 129204361732267) (lf 9445602263833815416992) (lf 131407411962059) (lf 3457393))) (node (node (node (lf 47832447049751) (lf 116561118134336) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 53331750412365) (lf 141303419314385)) (node (lf 10805829787) (lf 106115288719529) (lf 68725987057755) (lf 141303956119745)) (node (lf 1026919682631073957) (lf 106115557138589) (lf 130307766132901) (lf 3359031)) (node (lf 4094009381) (lf 125908377182403) (lf 62129722662957) (lf 3375485))))) (node (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 1026937276964839618) (lf 110016382146554406048989228)) (node (node (lf 118208171548823) (lf 128655746220096) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 131955422773452) (lf 9445818464107210014896)) (node (lf 12819095707) (lf 136901614297241) (lf 68725987057741) (lf 1157563658807279808)) (node (lf 56628003282983) (lf 7084401006900703232156) (lf 1044961022799544484) (lf 3359035))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 663621) (lf 139104127590573)) (node (node (lf 101715631349909) (lf 1753174) (lf 101715631349909) (lf 101715631349909)) (lf 828761849185206420) (lf 14295793812) (lf 16712130791)) (node (lf 864779649745649816) (lf 1531963) (lf 1008928926708908190) (lf 3244301)) (node (lf 819750800968704162) (lf 106115691372719) (lf 8781695141208057757862) (lf 3490125))) (node (node (node (lf 801725406134829203) (lf 117659824472116) (lf 801725406134829203) (lf 801725406134829203)) (lf 11215908654132681343016) (lf 129207314768067) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651826838) (lf 6510272537) (lf 136905708339384)) (node (lf 12013887651) (lf 855787295844155546) (lf 7181492323) (lf 3178785)) (node (lf 128105521225897) (lf 141300197744829) (lf 1117020816129425576) (lf 3457383))) (node (node (node (lf 117110136316053) (lf 126456051843126) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 7449747535) (lf 141303419363565)) (node (lf 12684861595) (lf 31339638497305) (lf 51133398278171) (lf 17181941948)) (node (lf 99517413499043) (lf 95509714830349899919622172) (lf 59930162520101) (lf 3244331)) (node (lf 129204361715875) (lf 15235326147) (lf 1071986469458493610) (lf 3424627)))) (node (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 6912860231) (lf 132507057873069)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 29140480991253) (lf 5704933443) (lf 9445818463007429755056)) (node (lf 14966841503) (lf 101716973658265) (lf 105180088500219139439820828) (lf 3195139)) (node (lf 10846928735012546469922) (lf 9298010295745849426076) (lf 1612349146651181094) (lf 3162431))) (node (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 58829979623499) (lf 9298240007368015970476)) (node (node (lf 828750302635278472) (lf 128657491050586) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835947558) (lf 135804653068439) (lf 16577781943)) (node (lf 2885984291) (lf 94905178115550791936065562) (lf 123710025113761) (lf 3162383)) (node (lf 1035927981531652258) (lf 864796144299327662) (lf 132506789404901) (lf 3277149))) (node (node (node (lf 29139004497941) (lf 128654940913716) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 6241787981) (lf 131407411994799)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 794709) (lf 8389615675)) (node (lf 24741763391523) (lf 35738222026805) (lf 7181459491) (lf 3178789)) (node (lf 8560118005452542083208) (lf 141300197728441) (lf 59930565173291) (lf 3457387))) (node (node (node (lf 954862087250813074) (lf 138550679928886) (lf 954862087250813074) (lf 954862087250813074)) (lf 3557187603) (lf 16040730831) (lf 132507192074417)) (node (lf 846764701413228692) (lf 66524816023593) (lf 122610245001371) (lf 141304224751841)) (node (lf 125905692598437) (lf 139101174472891) (lf 1603340847750348836) (lf 3244337)) (node (lf 1053937981860438178) (lf 1613893) (lf 62129722712165) (lf 3408249)))) (node (node (node (node (lf 147339658756124) (lf 117657945423896) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 127007486173379) (lf 139104127639757)) (node (node (lf 963870386419859607) (lf 128657088397396) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464594523139899412) (lf 1744981) (lf 811091)) (node (lf 106113677910173) (lf 136902151184553) (lf 123710025195727) (lf 3416479)) (node (lf 127004935774371) (lf 35738356211759) (lf 128108608643239) (lf 3375425))) (node (node (node (lf 1812127763) (lf 128654135607336) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 113813212455107) (lf 62129856929871)) (node (node (lf 50031738724379) (lf 128657893703776) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 135254360244374) (lf 25233924152)) (node (lf 87650737709102135901454371) (lf 103916399648923) (lf 140752589668512) (lf 3293455)) (node (lf 10920724715757726105608) (lf 860289795624386718) (lf 132506789404841) (lf 3391845))) (node (node (node (lf 86321931657363) (lf 1474612) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 14027432139) (lf 1080995317645164718)) (node (node (lf 6241361947) (lf 138554169589866) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 696345) (lf 2072701)) (node (lf 29140078370853) (lf 68723570860085) (lf 15369789603) (lf 3227943)) (node (lf 10994520702001000833058) (lf 9445602264933595545760) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 30238650343447) (lf 119859250413626) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 14966972615) (lf 141303419347153)) (node (lf 4228112411) (lf 101717107974313) (lf 14698496154) (lf 141304224555201)) (node (lf 1026915284316102818) (lf 139100906021037) (lf 130307497681093) (lf 3424565)) (node (lf 7315234859) (lf 6778691653) (lf 68726792478797) (lf 3539321)))) (node (node (node (node (lf 13691617436) (lf 128653061865496) (lf 13691617436) (lf 13691617436)) (lf 7449485359) (lf 126457663250626) (lf 132507057823917)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 12544200348022960848916) (lf 2023651)) (node (lf 106113677893785) (lf 9150449853405433594024) (lf 122610245099727) (lf 3547567)) (node (lf 100617059360931) (lf 11732417495893935505438) (lf 127008828350631) (lf 3522881))) (node (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 129206375243971) (lf 61030076833871)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 7010591510958326464662) (lf 8120885333) (lf 141303956185273)) (node (lf 15235063971) (lf 105015911211163) (lf 6913040483) (lf 3227927)) (node (lf 128104447402149) (lf 11806208975238779568176) (lf 136904835899561) (lf 3539301))) (node (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 15906513101) (lf 1657386792662171728)) (node (node (lf 6241361941) (lf 1966192) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 8120967193) (lf 1711436586065559612)) (node (lf 10773348923201055662114) (lf 68723839311917) (lf 15772442819) (lf 3424553)) (node (lf 102815948431523) (lf 1597507) (lf 131407411765419) (lf 3482023))) (node (node (node (lf 10256777031044749778962) (lf 119859653066816) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12550856883) (lf 7584096337) (lf 141303419314353)) (node (lf 10805829783) (lf 106115288719513) (lf 68725718605909) (lf 141303419248833)) (node (lf 1368103) (lf 139101174472877) (lf 128108474179749) (lf 3408183)) (node (lf 7315234853) (lf 125908377247941) (lf 68727060930637) (lf 3391869))))) (node (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 125358554316997) (lf 132507057873125)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 131956429430988) (lf 8892402629997261095088)) (node (lf 14966579355) (lf 106115288703145) (lf 68725987057693) (lf 1157561459784024256)) (node (lf 56628540153895) (lf 9298023808194401697964) (lf 1062975421309026468) (lf 3391803))) (node (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 5436383241) (lf 9298240007368016167116)) (node (node (lf 720660063086346376) (lf 123159932829786) (lf 720660063086346376) (lf 720660063086346376)) (lf 846776247694688404) (lf 14295793812) (lf 16712130775)) (node (lf 1008894837821505688) (lf 94902964506261946789871642) (lf 1008928926440472734) (lf 3260685)) (node (lf 1035923583082487970) (lf 106115691372703) (lf 9076843046387410583718) (lf 3490133))) (node (node (node (lf 1220629) (lf 119858847760436) (lf 1220629) (lf 1220629)) (lf 11216124826914795126824) (lf 981897982156300482) (lf 132507192058063)) (node (node (lf 120409073901723) (lf 1867876) (lf 120409073901723) (lf 120409073901723)) (lf 9076653868811560468630) (lf 991319) (lf 140754200363192)) (node (lf 15235113123) (lf 846779546229620890) (lf 6913024067) (lf 3244321)) (node (lf 6789194545579406164104) (lf 141300197744801) (lf 1117024664621465768) (lf 3539303))) (node (node (node (lf 117110136348821) (lf 128655075131446) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 7449731143) (lf 132507192107217)) (node (lf 10805813397) (lf 66524279119913) (lf 104576584825608357357961290) (lf 16980476092)) (node (lf 125905692565667) (lf 106115557187765) (lf 1603340847750594628) (lf 3309867)) (node (lf 129205167055019) (lf 13624729795) (lf 1062978719843958954) (lf 3473779)))) (node (node (node (node (lf 2751668233) (lf 100065759117336) (lf 2751668233) (lf 2751668233)) (lf 15906218149) (lf 6912925767) (lf 139104127639781)) (node (node (lf 118209782210711) (lf 119860995244116) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782372) (lf 6107619411) (lf 1007715)) (node (lf 1318945) (lf 136901614280873) (lf 53332690034775) (lf 3219847)) (node (lf 10847144907794660253730) (lf 9298023808193998979228) (lf 1612345298024710182) (lf 3211583))) (node (node (node (lf 1812111379) (lf 119858042454056) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 58829979639883) (lf 9298240007367613317292)) (node (node (lf 828750302635262088) (lf 138553095848026) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947542) (lf 135254830145734) (lf 16577650871)) (node (lf 6644080675) (lf 94905178124557991190806554) (lf 141302345490593) (lf 3211535)) (node (lf 1384489) (lf 864796144299327646) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 6241755205) (lf 1080995317913796814)) (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 8120967253) (lf 8255266907)) (node (lf 29139809902627) (lf 68723839311931) (lf 15504023779) (lf 3227941)) (node (lf 8560118009301034107016) (lf 141300197728417) (lf 109412288176133265261609034) (lf 3342701))) (node (node (node (lf 954862087519248530) (lf 1490998) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959873587) (lf 13893198023) (lf 141303419363537)) (node (lf 2214846487) (lf 66524816023577) (lf 14899962058) (lf 141304224751809)) (node (lf 125906229469349) (lf 103916399665325) (lf 130307766132963) (lf 3309873)) (node (lf 1053944579064430763) (lf 6778560579) (lf 68727060930667) (lf 3424633)))) (node (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 127008023044291) (lf 139104127639725)) (node (node (lf 963870386419851410) (lf 136353669906516) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608667668) (lf 5704933445) (lf 811059)) (node (lf 123705863954589) (lf 136902151184537) (lf 123710025195679) (lf 3449251)) (node (lf 100617059377319) (lf 35738356211743) (lf 135805726957799) (lf 3408193))) (node (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 120410416455883) (lf 62129856929839)) (node (node (lf 50031738707987) (lf 136354475212896) (lf 50031738707987) (lf 50031738707987)) (lf 135802505339063) (lf 1108007568553853078) (lf 141303956300009)) (node (lf 11208532131) (lf 103916399583387) (lf 1153045214564843680) (lf 3178773)) (node (lf 10920724719606218145800) (lf 1581121) (lf 136904835915945) (lf 3424613))) (node (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 13758980293) (lf 1076488969238724782)) (node (node (lf 2214830101) (lf 1917034) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 8120868889) (lf 68726792364093)) (node (lf 55528894308389) (lf 68723570860077) (lf 15772475619) (lf 3309863)) (node (lf 10994736874783114616866) (lf 9445602264933595480224) (lf 130307900334251) (lf 3408241))) (node (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 16040714439) (lf 141303419347121)) (node (lf 6375596059) (lf 101717107974297) (lf 122060489179290) (lf 141303956250849)) (node (lf 1026919682362613922) (lf 139100906021021) (lf 130307497681061) (lf 3473717)) (node (lf 3288703013) (lf 117111747289283) (lf 68726792478765) (lf 3187075)))) (node (node (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (lf 3154468903) (lf 4765294601) (lf 139104396091597)) (node (node (lf 101715094462613) (lf 125358687682646) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 1745092) (lf 2023603)) (node (lf 123705863938201) (lf 9150449853405433594008) (lf 122610245099679) (lf 3383707)) (node (lf 127005338427555) (lf 106115691405495) (lf 135805726941351) (lf 3547567))) (node (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 129207314784459) (lf 13503516619794991923246)) (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651925158) (lf 5839167513) (lf 140754200477928)) (node (lf 11476983971) (lf 102816351084699) (lf 7181475939) (lf 3162395)) (node (lf 101716705222823) (lf 11806208975238779568160) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 117110136283283) (lf 119858981978166) (lf 117110136283283) (lf 117110136283283)) (lf 864788446912544936) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 6241624093) (lf 138555109113976) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 991257) (lf 1711436585126035516)) (node (lf 95119098552483) (lf 68723839311901) (lf 15772442787) (lf 3457321)) (node (lf 129204227498147) (lf 97322144410151951708749891) (lf 129207851638955) (lf 3539313))) (node (node (node (lf 87421443301523) (lf 123158187999296) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 132506252353743) (lf 132506789224625)) (node (lf 12819112095) (lf 136902151184567) (lf 68725718605901) (lf 1157563659344281824)) (node (lf 30239321546787) (lf 139101174472861) (lf 130307497435301) (lf 3424567)) (node (lf 11879686315) (lf 116561924366530) (lf 68727060930605) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15242c647918c7218ec010879107392a560f4834095271a9c3624a9182de2702547c34b0db52a362fc8a8a8fab19743dfc7d50f7d2a2e32f86db136b1ff43eb462986920d0407289188c3b18744da46278c4e006c3144a8983360afa543c1a1058d0ebe00c80170c550eb637284f109de0844072894100390b161d7802307590af6162869f057926b635689ac950b106c23484770d0d2a0e49c828e9503006400d838494ff11f431985ef0cb925ae35a896b0b1d29f615282a101d601aa53dc2d304de0e4c1564a798fc61a6a53bc26904ce215a539c15714e628b225bc109096d232629e853f119129d607284f4935726ac0da472d8fee1cb2539c96d051d29c61f18448939b162c4e6856694df03ac4ce4a6d84d20a3a535c6c90be21b62534c2430cc5299e13e86a294cb1b6447b85688f6f1fc43db4a638df22682530c5df09ed1e0e3cf878294bf177c1a44a5d8086032a52dc54f14b309d43514a578a7a17e44fc49a58d4a269252ac2430bda284a529c187001e06d2528c391057d1f6e3ee87da884f109c0dc4a4f84f61a8a526c5ed149714fc2b447318e620082524c5ad0b01291e36485ef0db1291636683550db91d7e366875e9487061c15849438d3606d44a187e08fdf1ad42fc87ee948314f45024a3f92ba1fea51ec80712ee0a3a3eac8090fa928ee13b834294731fbc35a4a37860a02b251ac6330a8a162a519c267051d28c62f586e2943b102450e4a2f808e2822516c15712b128ae2f585669453013c1494a27830e163238ac1870d36163438a87e28eff1fc43bf47c38fe21f0a512c157051e25b44ad4a2382ae0a5a510c243036d268e35489a2943f090c32f4a1d8c62162a50dc34b0dcd286649d85688f3b06842d5471d8e3a1e7250bc44909e923de47b87b6942b11f432e4a1388fa198a508c40f0b1d283e17983da941b0fcc2b34a0b87260aba504c3ed0949281e2f586e6940b061c2c74a038d9217c436d4a018a7e17b42b347f980061d4c386c7f90e191cbe397802093ff07ec0fb83c093fb099c15749fb869a0efa47cc2e304d20d3414747218e4200523f7c8f90fdd27e61fa856692230e441a0470b8e1624424fbc35b0db927d6027829093e7159c47c87b693e310c4216890c8f4725b42b444058fee1e8a1c4c3e308ae10121c3c389002e0e1a379c6f30c4125d61bf897493df117422d858093db19240cf85a293d70bec15f49e98c461b824ebc41913ad279e047802893cb002420b85a10b4e19240d249e38c921a2a4efc6e10c4618944ef49e18a9e1612310c6e10c42187c4efc01d13bb0dfc37249db8a3214c24a7c649129d27163f986b48ef31de44e286b493b3083c00e49d78c8e16824eac52f0159274e18886c293a3061c0da49cf848606e24e6c95d0f651e4639987d10f21272e2a289c9881e162a4e3c5510d4525e61838978938b1c743fa49c384a20f424e0c27706ce0a824dfc355065526f61f0841c9377099c14949b985f21b124dbc0c9069126d630d801c8ec31c743b0475d8fe21d724d9c9b10db9267630f899c936323dc3ba49af8a7a163a4cac39f132926b60cd85a293571ed43ad49a9846e00a24d3c5b90d7d26962d986be93470be4361478b8ee61e5a1b2c78b06c9268618586c28ee71ffc3b9499f8a2612ca3dac7ff0f692676310801c8eb324243ac47958d4e12ca3bdc77b10121e5238bc7170fdd1cfe3fb873e933717e44ac4999888a13d24cbc25d07b1265613e82c093271fcc3e2858c93230ff400e498f8d5209d417c82c08ebf0d3c36e47198e321d7a4c6c69b0ee220243f0498b8a3a110c27b49898c4a00724c3c5b7130b0c5436049838dba26063f687fd8ffe1ff24bfc6a712fb1bec35f497b86161b0238ac7150f8125e612e83da92ef1c743bc497586fa00723d3c7ed0ffe1dcc149471b8e361e9a4b9c6ef0d8525c637686c292df0c3c362496d8f721dda4b5c95d0fd525a63f787f10fb11e1627d86dc8eab1fa43aa471f8e3e1e124b3c5af0d7d25962a2869a927324e43b9496384ea1aa417c82c292c31bdc35f495f84d20d54147495d90121efa4adc3f50ad5256629e856892af0dec1bc801c92ab16142c1845f0c3a00724a9c5850b06117c1ff494988ee25224a8c1e90bd1253e3238028929b1a94351494b8a7e17c42e74949847600a24a3c45909e925160d987bf128720243ac494188b21b8249fc33509e124f62aa86a292771ed449cc7ff0fd924de3c087c58fba1f1249ac189031623f647e80029267052c2c34931868624be08684f0925b0324278492b87460d0a3dcc7190f7124a603b82ae924f1c543b982908e1f1c3c025870d000524962c385810b7a05ca491c377120d24861bb891f86ea007248ec28312370a1400549198bc617a410884590039245e11b81488e5f1cbc48ac0150e471c3c39149138c661632488c7090005243e2ae84450bcd243600180150e121fdc390490b855a1fac484c8090ef5241e30b86150039241613b83670685240e2fc890186b61b6a47fc44107d523f6010870d0ff21cba47dc72f004123e636c88f78e2e200247ac3e507c61782479c087096923c60cd85a691df019425148ed85c62162475c4c709b22272474c4c710b9239e472885905c620f2472c2d105ae2102261c8e511ce2234261889091cf133c25e889c91cb225c45184b9116d) (q (ReplayFast.packedGroup 6 0x2e2618b86a70d851236246854b0d352e1e0278ad9170b1e2c1484b838abe077c2f14b8184d20d4c028829081a70a44069832a96ff003c0db4b7d8a9e16b42c1477982ae1de45364b6d82ae15b253acb6d0521294e52988e3064a226c1d6c6e50dc208441d68a750c1e188c00e80e501d613d42528b0188e229c253ac6e50dc208441d68a7501d600744a084f5007a2c0253ac211094a117c200801d07c629d2529c85514a622ea47ec5470a9223f25bcc6410b41294e5298b411656226c4588b79099e23825bcc89b091620ec5bc88c716622dee268882296631a9c35f86c30b5e16e41828317119e2cc446e4b798d4e09a426888230d7e1b0c1648305062e21bc44583930fce0d343b887730e661e5c29e83bd16ef233c12185b311b92dd6173835184d20d425b9c2810d452dbe4b6829294a7294c45d449389261c42479c6af11e52d5e35386be967f055c5174a5396ae2d0442a826911c620ec4638b3f11c21a9c3618a53166a1f9c1a687730f2e2dc412188dd134a2dbc4674b718f5e1f84411830510dd2dbe35386c305922c9c5394a5382ae09a435386bf0d860b2429f8a53119e16cc46e85ed0ad21ef44bb829316db011c2504a5382ae09a436182c90a7e28bc3ad8b6d0f7a25dc3f3888b05fe2cb44378a5310452db60ab853f0ad62dae1f6849e945f1ed43b9856b145e0a4a59fc269118e20ec0ab82e70d6a1fb43da87730fce0a3c59a834b0a7e2cfa5b4c08709652d9e2a58b6589221e7a5abcb5716c72d7c4704b618c321b825afc4d911752d762c28581041e05ca5adc24307792d6604382c086a30d440aa828e96af2d045ab88e2966321bc598888a96af1a9c35f849f0af21b825aac8bb114a12e444d4b53898222925a8c60f0dc12d3e18b86c6969b11dc20d4b4b8a9e16bc35285a0969323ac4704b478486284a5a2c54f0b012d0e35486c29683229426088ba967f1ba42f58568967b1aa459dc3050d852ce605b890c966f1ce43924b3591ae2ca44454b338726222a598c34d165f090c3d44b2d862e1b0a595c6d311612ca637086e506fe241a593c5eb0dc12c9659282ed05c62092592c82905ce2102591cb2305b60b9c41e4b23904a0b4441347e7869a1f9a287c8bb114a143c4584b2184de0ab258fc1db0bc92c760f486289637019c1bd82a29633041c0664b17917613ec45841278202049a58ac61d003a0ff42c34b13846a08e40a44b11833e16aa587c1e91582178a586cac10bc12c2e01384710bd21ec40f54b0988ea11c41f540958216025257fcaff160f235c2f888c6960b235c46e88cf160718cc2e74b01820e032a57fc8d715d2231a57ec8c90be2159a57dc8d7118e222c1a78a0295d314fc2b348c195d223442f888c095f3208c520c4db11751666463883b119e290443745218a4211e42928023021619542cc84b495ef11e432a8af58046149a291c55f04f21a8a290c523004a1482579c6690ce21782578c6cd10f12bbe2ae86a2903f207c45bc4d909be206240fc8b709b6207a576c5590b412bae13c86a3027a0a82574c5ef0bf222fa573c0cb09e92b962ae8ae38abe002a56fc08d058121d636586cd10e92a1e130820b03fe178a53cc3e307ee1ffa3f8c00504f61fc24f2c3550d9a17e43fb89b10db5202600c80ca8fff17843d8862e8f5704e43d547f782ae257a3f8c05f0fd30a94151820d02e91f9e13482df0fcb055c14747e187260b4c1de47d1888a0faa3d8c5e1040a17a23d7c11105d60f023d5c20102e51ea6137839305a6061c156877b8ef60ef23d2c55913c91e863568a868f2708a456f40158f260052010c7af0041000e3d780028e4f1f4439347138fa21c4a388c7e90e211d3e3f4874e8e7b1fa439e47398fd21ce23c6c7f70f191d8e3fb87628d371fc434d479f8ffe29e21efc7ff07bd1e263ff87aa8f0f1ffc3c3473390121cca09ac80902691d2e40487a88e6b1e7c3c444538f62114a34dc7e50d351cce3f0869a8e571f9c34d44538f4a114a1efc7a107bd04d63a5813480431cd401047278e66008200ac72b00291c9639280148e271c9c00a40038e26000a388c711000525462af895094cb17e453249cd8a7a27324b5c53d12d5272e31989ca930b16f44c24a8784fe2a1a56ec6ad15b92a263568a8894b71ab452d49ed8ab627b24c3c6a5130d252e364894a954708045514ae186162702548c307152129c622b8a708e9b16f436247098a7a151c2a4800302ba1c243fb874c95bf07fc1314add84fa2a2256dc5510c22160a56cc11105c20efa56bc01b071d2b5622184ee95a7110c2f3496586da1b923f1c7ff0fc62592568c12107b51a3623c846b0d1511b6342846d0d192b3e22185570c9617823eec3e10b4d1f363ee87cc959b05b400e49d78d56275a565c5d909e91dd63f8877495931aac35147c98ffe1f22563c0e107a92b160ec823c9587041c1a14ac18c16183400e472d8e5a008221cc4390bc12afe10281ec957b141c55dc3630db9089e113822505592ae6026836305212ade06e82908e5300543d78728956b1b24559c5ef0db52ac627d888e955f1a1422e868a955b01cc158470d8e1a000a391c245002a1c8c3b54aab843608641564aa983ce0d02553c04705212a9601e80e300dd2a8e09c8178954311943314a9f828204fc1a04a9d8d962a6e27d86d8953314bc1e84a978312) (ReplayFast.packedGroup 6 0x29cc0c387b306b62574484858d056230c615680f90f2130be1a78b2e843f19744b486b483ab087c09881d4985b05bc2c14c2b84861982614c2830015309e50f8c258f6a1f5a5eec53f17ba2932611c7b70eea15a4610c697051d307e37086e50422306c00e845d0a6214e41e58c1d8202049260dc0eb094130661fa848b182f2f742b34c1582de304e309861105420a94075801c9823150c135869a96f3155c5bc4c0f86c2180c36d4c0d8a8609ac3cf49c186122702605c103012130262ac855b0015301e024826d0521301646b88cf122715144894c03824602ba3bcc2e70ef1300632085a293b711fc4ed4bff896a11d44de48a389be13244514bfd88ee26f25fdc3fd14912fe6240853897ef00ec0344bf58fda1ad25f9c25b0d112fc649c829097df04b40f981d6825f04bc0ae4bed8df62cb2387c6fb16851236246854d0e1d2fae2fc865c8e6b1cd44034be9824614d24fac2e113e92f9e108838497cb0f8420049678d4a259a5f1c5350a7211ac2424a4d82ae29325f0c51b17bf14640144bdd8f721caa4c4c1570369188e311898897b71f5c32e41b9837206d410c82488137026c42a4bd98d4a16cc36245078a0e0d6436e49dd84fe27725ebc35714a717fc36d43a7874e294a0c0c549030216325ddcbbb0bc52ed624f8afb87c61ebe22b84008137026c192826910761ebc578835516be238457d82df11161be446e8bb5118e055c2fc86db10021edc3ba8b6d052a0fb402384a307ea226a5dac83b16be238457d8bc1176a226a5e0c4cd11752ed6166886f0d520b2436282cd10de127c1fd857116e32e4c3514afb90762d7c4708355064a2bc445d8b71118e27940ab87f711ba1ddc4bb86f90f72201c52286db15f617ac5de88bb0a06226c250849f00b20fb45dc88cf0d4a19042ab86a311ea178c0a2800a96e320ec5af88e106aa0c9457888bb04d22dc43b889771212201c52286db162e140c2f5889b0982128426d88a5093e208c35383fb07fa0164031800b003a15540b385830b7216bc46e88cf0bde235c0ef86a30bce2e4c221886f083a061c55684b496e322ec5e08b708f5f22ec04d88e316c61ebc5b8c4cd11351ebe41d86ef11161bac46e824305be0d345da87730f2e1f843d783c116e221bc411810f002602b4260808711492ed641d86ef11160b7c1a68bb497ab133c44d454b8a961c425e9c5530aaa002a5e8c04709492ebe03184a08e4f1c9c089413382662eba5e7c7fd0ef92f3617289f4936326c4148442b85c210aa51bc087146d2f2e20483ea979312844d384f08e931d242774bc78b0e2f163d585e697771eac2c14bb78ec6075a5d0c27f170f157c3514b31934e13d23a4c10709e91c9e39387489487068c2d549dd833a0afa4d3c0e3007a01a2485c7870f2d143e48386e689b309a426c45058c1e1b9a26cc353156d10ae1348b868137026c42a435186ae1b6c0fa832881a7061c48586b481372774069883b0a0a20ec1aa8b17148a1fec38f832515e209a452188b1065602d405b8ba1100e1c743a588010efe1dd445d8a6d06a20a443fb814f118e1364470850f0856269c437809b055d10ae411805316621cdc39d88a50e161c4c247842b09cd290e41d8505162e2914400877f0eea22ec13483550522011c26c88e114862ef24d3c6a91686222c3d78243134e2372287c83b0a1e2cc457c4ba1974222ea558c50315612eae04386af0581034e41d80d30a0b0b3417382e510de238459e882281a72eac45d84e104d227741aa832515e22eec06984d911c22edc3b8897712121c7c403832b0652291436d81f50a0a1c4c3a18bc3055e21bc59e8bbc978703cc01a80ba97830d545da4bbf8942226a5ddcbbb1175290e41d8b3d10de004c1c9888b165a0c5c35280ab119e01cc5214bbb89b223845dd8bbd89b6208a10dc21b036d2eee59e886f0726222c5c48b52977314f42b54bb786aa226c5dac26914e92af628687130f59034e1348355157a20043fd87750e3e034a59bcb3700a52ece47b86da97631abc04382c1096a09fc140849f07c2002a5a1c2ff16852ebe2e681d6912f128444b4bad87f6127a5d5c9dd117620ec5d0cbab05ce0b7c17288e11116208c5c48ba09757140c52288010eea09a41aa84cf05221fdc470804f118e208c5988ba097531f1439549dd93ba21525d3c6a50b552e962a185410e19277645d89dd11c52e8e2a88582973b153c5a5841712a52e6609f81ea972b1474529c3a5005128963ad81b293bb294c4ee86d111ae20ec3478b2911160b7c594888b069a09a45128b51118d2dde1ff858693bb09a441d84cf11c2277416f82e511162e6441149dd9076133c4708269173a2ddc411804f13ba222c5c3c34d170d27765ca8b9f13b92dde5ce883b099e23841348b9911162ddc5d0c4b911492dde1a682690d4e2cc459d86bf118e1b0c43787e70ee21dcc4848797055a2dc40c38b7697332e245cc8b9f891222925cec83b099e238413484b909a222944118b9516762e6e445839310dd27764ef89dd0dc2231c483815711ae0a4c29f898c973320ec4ef89dd0dc2231c2f5890702ae235c29f8b978e661ecc2b44b3b8d4e2cea5cac9df13ba2e2437088c7104617ac4838157009e235c149853f0f452e4e13f828100152e4628e8028971f10640144b8d843a08940d94b698d5e2da25c5c3f50ad9))) (q (q (ReplayFast.packedGroup 6 0xbb435a4d0b8d4e1a8a684c3e70839341e30486e09a0b0d6c13382909a071abc5334a7987f629e2680c6550bc533fe00280ca99fb142c36e4cfb860a1b124e7c00f05d6273a67cc6cd069e1b6a67bc06b054d33d622284ee91e316c44784cf38e8a044a678c2a5007629f2677c3e9083933b631985ed13992b661c88ad899d703241a34ce98be215a24f9c5f913e5339e64383be99cb032427a4ce394fe140c3eb87fd148d338623e83f50cba337e612856699bb0f942004cdb87ca32da66cca9f0349335e05780ad0076025a2d4c69d0b51335635686a299170194250490b8c220fe42f0847707d518162d8860491eb0dcc13b83408f5f23d43d742c18586322c16047e1872609bc3f0890b0651334e0f485e6999b0a9415080eb1999334613b82a1199f0dbc1b8801c999b084400e49178abe174c10789170c51332e2db896e99931b6436e85fd06b21c824b4c2430d6a25a432f4cc78bda27e2249c4910925331613b83809987002c01d84a099831b94370837713390e0e48383830dc932fe2da8cbd8332168a506c60114191f3e3538c5884f709e413d800a8c0b16d43174015802a1f3c3024cbb8aca308249dc6b512762802621cc4309e132e613382cb055930ce1668c32996f117c2004b298dde2ca265ac457088d32ce07280ca99631bc43704caf840207aa656c2d104ce2a0e54186b499570a8c153830f02e932a635585aa994f155c32085a4971b06145c6858c994b1bd45944ca385f60e7c56e4ca182a609ac1494c9f8b7e1b1a64ec5570c9a3172333c6670a6d26b62da89ac9937147c2594c9987aa0f4433e86fe8a830fbc2a0856a992f151c2a48710992b13bc649c4790bc132461168262991f0bf40438994991b021c4cf4c8b846e069a644c24306b62a2a643c7fd0f2d321617e812307a11db636686da8447088c10c83bc8eab1d543b64c8386e60a9a3f1c6c90fc5320627e86cb0db931fe37b89a498fb090c23e866098f7079c1a44c798e9e057263bc7970ffa27da63ac23b076501ee13382cb072e01ec15749fb85960e4c4fd4c7381fa025a638c5b70d8931be36186bf0b7a0c6a636c15714c931ae4d886da98d306942d54c678c022db422786d8817300bc05c4a5386c2294a1e1c2a507860a9a632c7830561318e35a87330fd5264e0c382db13261ad238ac6330a8a1c52630c241044e197a62fc197074a0af262ec1e70bc5316e0ab8a1994321ad262cc6fb1341315e2a085430e15315618c86c298a715042a1890c98a3090c3f04c4d82ae090c61187990779312639987fa988f04a407d8bbb09e1310e23884f4977704040944a4b82b2292a599c6130c22007256dc1870a8e0ac403c87108f530c441c0c06505450dfe1c083830039003635286a90d4e229435c837f001a1ea44118319189e233c437883b030e0fb413383ad1162123c59988c716a2235c2a286cf081e1e7c3e0858e8f531a9c371c4c911490eb61d681b78dca1b841ba837708be0072006c37f0d521a9c45286bb0d3a311c463800d0bd6160c0db8c4910460a2418d816302da12fc44d83fd07f61b7e00e83dd8016017425041b78d3a311c46386bb001a17ac2c1814b11c61aa4437826705121a94467869f05920c6418b883b0f56222c0c3835b051e1dc448482ad07220e4c43c83490682014610686e2801b311c46388e30d5221bc13386a5119e1a9c45286bb0d3e1a741648bbb11ba01443ad877d0f2e1f043eb83df06320c5c41d888b030e0d6c12182b1055a30143d481b30cbe06dc1e0807300f201ec1c8839510f2052c0a786310c72003408786290b062b6c58e88fb014e0814386801d07ba015602a800a87bf1a9c0aacc3f1149014647186a910de099c35388a50592014441181551892222a0aacc4d188501463b987fd1776237462388c711c60dfc1f686a910de099c35288cf0d4e229435d869d05920c6418b883b11160d6c1218c4d051e0a443d486df0db6226c0a58155029e012c028887909fa142434786910d92160c458872511ae117c388861308220f7c00e8429018613d25ddcc47118e238c354886f04ce0a2435288cf0d4e229435d869d0592103c624888b187e0c6441d818717761f046268c4f8976226a5ddc5910b1e18c42a288d70c0e2eea626c35b18971dcc53a4c498d4e229418b8c3e988f1aa435286a7114a0dfc1f68b33188b0c6461fc4c9104530f6023804f177d30ee247869a9667233c2b1883b02ae2ee43d9895d188d0dfe354886f04ce0a2435288cf0d761ae434f869d05920dfc4718c3d06320c5c41d888b030e30fc1ad828f0eee1dc438c87c512120ab41c8839310f22ccc463853d14e617ac2fc81b30b1a237411f86310d092cce2c28b5d02ce1eac1a083490dc703941c7437f8d5221bc35288cf0d4e229435d86b90d3a0b2461d883b187e311443c86e30dca17ac0c3826706960a3c5398771118e242431182ad06fe2cca371c83b187e233c43782670dc616041a5828f0eee1f14623c40f0b31311635c86e1187620ec354886f04ce1a9446782c90bd631141a5837714e6188c4634c458d721b9261dc6a7114a0c6461d4c3f8296055c61f4c3b9876208a621c4bf113531061a586e4924f249c3be4c3f8b0a231a61ec8230d4e229461dc4bf1873127c44d4c378d3e0d0c1a48203071d30d61a18203069130ce133853d145a) (ReplayFast.packedGroup 6 0x11c428a8cd31bdb37b44714d8f861e363a6f6c8dd1176235c4678aff184a29fa466c0091bda13ba0fcc8c5119a20e4436885304ce07e257ec83b118e233c42a8afd10dd37e62ad894c9bef1aa46fac1ab029123260048402917b232445f8545117937ce0a481ab05761a8a6f8c6c911ad37ae14180251bd615542be8df118860ff419e833101861a8c0a4801d0b3606846ef821304ae171a6f8cdeb0afa15541418df10a3a11c46fa86a31be613d26fac55505061a8c27a859b067a05226f9c6b1067a0aec0a44df1801213bc6f7c43707fd37ae0048deb1bdb10dc2004deb89de227628e8515169122463f687b515fd0db637386e106da1c1a268c6b10d4512e626884b91026131444844b9897212fc40c44d1913a223426888149bd3214441e884f109a212c472893a9bcf116c1ff4de58d5612d26f1c0c301d60d1a6f0c51f00512c3600e843f1619211666788449bbf08dc1d940978206010404b4ddd8bda14fc60b4ddb8032006c1c64dd9815e1d340094dd782ae0b7c0da4dd5899e12f445d85131149374e1cc839b11f537460b783070551373e13c828310aa0d5443c4dcd8a9e12d4259847519dd2fe637e8bf89b97116c29c4dc984a20e941ec4c8384ee320a6e3cc4314e213d26e2c27b054d370e47082d10696312e35a8c4b0fd9370637286e10c1e188c07280eb1b7f310c27a8a71094936f63448683045207fc2dd825e9b2b00744ab8d949b7709ec3514db98d420a9259cc54f0b62168a05ac0b5167136de04180448e4f03c43934c27949a17b46134db5820e09f41a483b9040607b255fc2810052068c6af473586aa342439a832a828f051c55f4db3882e002a6d8c3010026029a1d5c3a9075600a2478c54f11e136be1cf83428ebf11e43af4dad86b21c8a6d5c64d0c9600a26d4c74f0e49369e1218a8a9b4b09d417a8d449b4700741fe849e9b43081c1304d9f88d2106a6cec1690549366e0b88ccd0b0d358e28b8d629b330c4c09180a89b2f050409d81ca9b2b01841514d9389e213bc061843f00391e2e1de878b051d364635384ae85df0bbc40882d7101d0bbe17782dd10b1307629c8c1d0a61363e0b082a08c3f1b94370861f06fd26363f3853d13192d362d18b4d0b4d03de1c980f69b1b07940144d8b883616aa0d0c1a10326171a33dc67b0a6936261a381050199361e1b583690039361649086e68e5f1b9437083770c4510b6216872e9b071bc46604d8183ba0d026bfc64315cb1914014487595ca17842f382350c8600a23c2c4e110ea1e126bec341068607846bdc0c3003935e617186b498c709a41718c6299d314fc6744d77841a05e26bac011038d2d661808b589ae7083c1534c2d82de30b42c2845f1999025625580949ae325744848a050d2e0ac207bc2d701ee1ad25c6c211041e0aa2561c39301ed199e3328666935726d432e47618966119e01d809087730434561436593562ee20fcc2cd030e14f40ab856b0f661ef44ae89090ec225dc687858f055a0ac45c681b3051e0a4c23380f903f20ee406d872d06c935be11c81a49adb10042524d6b91c61b2c4584d698bce178411a81ea9acf17842f2855f046607aa1c1c3830dc131c63528c70993f0c5437c8c9e9acb11bc1f384469ac710fc00e80bf09e1358635285b70b45357e04682c69abb058c5894d4b8206352a6adc5350cea14ca6acc0e70249355e0868b20976f16b42d14b21820a13c2422c0c3068d1d7e11d84eb821a00a2273c851098e21120adc10d1aa504c60c3818902b503de3fa871d0fd624243f687870ffa1b341a7826f0ebe33e45eb8b2106560ca422880d50bde1c841118131176d02e627584e701ee02e2045c08b001501fe03f800a93d7065c4f54d558346168a48bc445087e030c064801d122e002a6a9c515005135460cf8148939b103c4e64d4f907e09bc41e4a0b8596282a624cc490db1353616582df104d352e02080ca9a93055c5194ab18a7a159a453cab1112213f44534d47871213ba6a2c197057d34b60f38628925303ac1c74927924e24a2626c5eb0bc22302619c2390051023e04784b2973b2ac436c4afd8bf230ca21ac55d08692b7e2d78b9c9497172c57e45f38be6292a328c28115bd16a6071801c8b4b16a42d2464f8c9e009c328490b85be31321a8c6cd06a110d621a890a98b70b9c62d4a7987ca29e2283c6cd0a0d2fee30d8bfa97af1b345eb4b678d9e2d9a585c47916151e9635587a49a131b346964cc78a7e331a65fc649197d2c462ad8b1095bf1abc56f4cd38abe334a646c6af1919317e17d8c5e826707d40994b9984622e6266dc46f1a1115d62ba8cda995f04e46574c0b8082302a6a1c6af0d4529f6002816914f935061ad8a33859628ca69fc34b195934f637786e09a771eac1a047d588fa18cc3ea89ca9a7309d4357808705ee0b0a69bc00500d133c613a8a7d19e200141604d35800e032a699c6cd06aa31aa628c34f18a134c60328d2f861a0a92696c3550db534ae18382a09a53128401d87949a4f05040d24c6598ca1f1a692c5af1a471a943624d21859a055c5b6896d14d9347e09c81749a3b0dcc3734d1b83d2178a4e2c7b9138934660c982be9a2f099c1584d1587ea140c4f947f98ff206323acc2b10eb206d2689cb2d134201a2688c00700d1343e29e858c8be317c429f8a030ad20d2c0a582a09a1b)) (q (ReplayFast.packedGroup 6 0x56c1da802714e208dc448857d07220b1434f84ef09ea0aec1e18b731c4e37f42d886b10a262d8a6fecdfd11c1389e3f687fd1c4721e447188551a163422708c51312c52dce2dd85ad16e50b160f788911c3a0b125cac2a9057613d25b9c87910de09bc707415b846e2b9c1d2815b0d521abc7118d4309dd056e11b83a5112215f40f78b730b5e16f41628b9502b638425cac2ff04ea0a8467883c516792dce11b8b7315ce2e541d28ae71c4700a46efc5150985350e22b83e307fd2dce44881ef058b15c4021423795ce22442b882c50762009c53882370dc21b9c27a80e50576032c1408d431c6a0ade2508e2e846f2b9c1d8802714e207bc1168233058a22442be8571046e0fec1fe800b1c462dcc15b84f51cae03046ef4e2380be01746efc387056b084c00e4237858a08dc35486af1c5d08de6ef8ae70762224415a85b90b7a08dc4b1c89b060312ec4524237846e0b142898e2312c6380215ace2f1c4e377c448851315ce0ec40138a71045a08dc162857d056a0c0404382c3050213d406582bb01c202a2180c011038e380215ac513058a0ad471c83011c0138e619185b1137a12d2713c8910ae229641624e1d9c1623826efcae71c720ec2685c8d70bde2372446c88d0992204a573c02514e22b9a5f9c269069a0caa021c6a309e213bc0218e5c912307bc4488d571c7e371c064833101860cec3738e5d09de342c1d0839f1722377c6a983ed0a4e002c23c847508d60fdc1f2801d18d238d45f98dec9bbf354c5a44d0b912238fc0f78dc70192397427783310dce0cec061833d064a355c1f68e27076631d46ef8027045a002c1f083f707ca00741098d0b1cb62e9c72585c302d63872725c5bf02ee1ea46b84d0b8a2632a42418d0b0e061a242e04e278752354c72586a91c4d39761f1800a9cb7229472cc4c711c1395e13a82a48077002c01d82c09cab21bc16888549ca7231c47188a5160e39464e688ce9c9f0bcc3f44e4d8076002a725cb911691392657d84ee9c8f1abc25984af00520234209800a9c8b1284721c05f00153906046800a9c7f22446ab8e3a9c7b0aec2504e3b89420aec6e34e39804e29c42774e2987c2106a6a3c0410125242e1ad890a8907116c241489191220e245738d47005214547124c698b6e1a946344def89ea3756064800a9a1b061c48948919c520e240f7823b046e0e8411683a909ea13bc06483310676002c373889091db23b443582cb110d23b647288ec91230f94575889107da37546f78d0d174e38de46b88dd15fe229446787b312ba272a6f7c5131c4937563448e351bde23846ea887b05ae216a6f7cdef15fd38d635b86a29c5f38bc44d4e2987122b9c7144e33918e226c46b88e311ba22ec29f8d149c6322740144e2f914a38b625e88e09c5703946a546d190f21b4446b4a01918e235c50088dc9c530e24404c80909e924ee470893b10a90aee01e82ba9c4f002c1f286a28913122438a48c191821b6a712cbc111352bfe57f88e29013100c203800710112bae22d8406919b116c34448c98032006c1c5489187c2100a0f7c1ef1aae00a44648aeb119a2242575c5550afa386a448c8c903de355c0148dc706621b9c141832507520e84116823b07da22446fc8aeb1c3b38540fc85bf11c6231c42a88dd11162bfc47b890283f307e4539c8c710aa21bc41d88cf11162c1c13382cd06b629ca575cdf900122bac70e8d8f0b85387e0b282129c3b1a2422d840095d71af435b8aea912323246e383310dce07bc53884ef1aae00a41d0822d0476002444885c111c2100422d86890e06144c7104891919207bc6ab80291b8e0cc437383a907420fb468685b5112123260f788c91aae00a4119823b1c3a15542f18e1e9c3b233470e4e23874a0ad438286c29277231c46b88dd10de0b4449d4e1f800a387a710c4c71149387e25082bb1b8d38760118009000a100400c80cb1b8d385e4608e17118923362af8e12919307bc00488cd119215542be8e1b0052031c08684f314e210fc1ff4e1b850608dc70cc1e30291385e46a85ed11b50bbe17786b49a1b238446388d71116237443782d71275224647088e31122343270acdf111c5343641d8d0d1115384e11d82330bc5383e41d88e110aa0b9c41d88cf11c2034c4374e0d95e2238a705cdd5113537be3dc87f30d6a2382466c00907fe006422b88cd15cf043408284f2919b001457342bb81c6032a0f7c025119a009c1da827f076237bc0028e0b0aaa15f41fe8e051c1a383c28e84710a2a11e42f08e1118860aec065801703dd38462de8e009c1f2b540128027076a1554706827f000a310c35180cb0d521abc00b81ef0575383613f8cd49c1700944668009000a100400c80cb188528464528a11119d380604d8878937f09a44df4d2186aa34826f7c0091bde3802704c6af095d16362a2858c9c0f25d43734e0592ae380e17982a09c0300944668009000a0ffc00c8ae69be71b9c1e286e0919b009c14188cd18860cf470085550afa16ec2d68df29c03002420084571c0135c641d88d711c6231c45288cf10de208c2078a4b030e01dc16c8d710f6538062778dff8a3a14545a04dfd96461ad26fdc309070137de12f8deb8e061a2215dc6a302920aec35848cd8506009c6f58c43067a37e446685550afa16f46fb86a2919b0a0c6f58df918860cc437383ed119a) (ReplayFast.packedGroup 6 0x13c42f186a3020205140f5825707ad325671588e09927110c64a4ac783b6093612682128fc32a1c1eb810109e104566c68d00811b0b14742857d0ae2010c3f085c70196023417d83fd19261bfc64c83d304a2095c00e8ac7022a359e62180289927171c7578ec51d8e002c13f81a11b1a05223f0ce850ae22bda046c7e11d0a15c402180cb07fa02324eec443192502362508e870886336c6b384f1169223944ee82b30119381642a82e31115359e75682ba8fc33a142b88af70e023a142b8804301960ff47578ec5090a1f8252dceb309da03b400e81db0496084a3f0c4a10a7235640528059013a0af40d0800a85eb09d417a82a0858b3a142b88a5b0fc20b142d88acf1ace139c1fe8ddb92ae38026b3cacf09ce12541fe89571bfa238c47087ed16461ff4578834b0dba29dc29484e10bfe037447444e79a861d2475d42c58fc2296c742857d0ae2010c2e380cb07fa255c27386ff058a2d2440f84a116e21474189805901d610746b3838d0d3e082425a809d07b123a65f88854858b13bc27884431d5a32cc16288e089cf255c757841d110e139a427c03f094117fe57886db0dba114455e85ff03fa21a4656884e89cf238453b834b0942011c47484e705a22fc2443c5131bb5032e6a183ff078a17842f38eb30032001406580250ca921de0728a5c906f15c435147e194b60d2c7428571070e38142d8827b0d46165c2f181d11c5621dc41b88df11b2221c43586cd04861f82715c8e310f23b2446e4e05870e232452d8e850afa15c41ff827b070e232435186b116e238147154ec9911603dc4374e2b9966310c6b34e0580be12826edc4f11c5612c25b8c0251d5a147c2784a5b9d0a15c452d8af78d5a2dc252dca5b1d0a15f42b880431d92171c17d8e051bb63b2c5c986a30d5e3b3422185e115ee13ba766cec71acd3b2e01280231d5a195427885e30216080c5cc82bc9d93296c742857d0ae2171c7028ddb1d5e3b147638b931acd3b1e17d8029032e317c12880811ae93b1675785171d5a13c2702c9571c0a115c7434eaf888614542774d679a0236340054d018bc630cc6b34a5b9d0a0e1c52d838704ea2324742857d0ae20ffc2e38e051d0e03ac02f84430716080c7578d009d870ca4760c0f501753afe196832b0442075a74dc6cd1d3521c61ad8870958f03945634ebd8182002a75dcd431d733acc0144b1180522c440054bf197e21ad275bcafb1d0d032e0658d8d08f213ca75aceb3087e3a5c2f181db1d213ace2f082350bcd3ac616882e9101d3abe0ed800b03220522756c0230caa3a3a755c0230ca93aa6062800a9d4f13cc29980fb01953a960b582a09d47144c2574ea19d12392274fc47314e13a7670e84ee9aa7145c6a94e9b86aa0cb274cce4d09693a5e2af8d8d0bc53a562af81df0bcd3a4e74384a09d1f02fc0628e8e9cbf147c72f8e009d23353c00e4e8f9d1e0072046c6af11ca1a8c0468ae29d0f13bc74384f49d1f2e0c0054d4f80ba002a53bca771a9d3a3615f800b033a00a2745c157104d3a266e384a11d0f041c15d4e859c923a0e5b185131cb5205626388149ca718c47294c7383460b1a4eec51d0a3e1abc328802913ba002a472c6af09691fc647288ed107902ae05787f118e602aa57fc8c711ae238c57f88f714d53a061d480289cff2e446c84e7d84fa1aa43514e6984ee39a273dc5970d4539e66818e5a9cef1aac2574cd584fa335273ac1e10bcd2f565ea88ba9ce716ec2004e718d5639be48e86a29cdb0e7c707c86f10aa099c7074e6b981612c2734c28302ed2dce13b8b729ccf07740054e6599a6002a731c109005139863548b709cbf1ac45274e4f85b6034a725c6ef13bd2f3641d8855179a208a71fc10d0d5614744d48029047616aa71cc6dd11c5389e4d485aa9c0b0bd472b4dd192ae37426f9c2751c09359e0a4800a99c70bdc72b4ad383be00a42af8ad2972b09d47274a4f949e148c0054b2186aa0d3c420433d808a002a198c6ef168507be3778b88808707bc0218331164215c4709833d07f6355c585c3c311210cf658583310086350c19e4b73999e0a9a590c3311616010c57d833c96170cc402181ef15cf33d4448c92d00151ebe16b86b4867b1d7c2f2833d09e90cc602183310ae2384c0f787af021a22423d7c043066215c47098b210f5d0f166a183c507fd224658580288f5f13bc221802886630cc40218d571c922244003802908f21eba448c1ef0086355c57d84f50196006400b8cdd1ad11ebe3d7889108010cc6021823b0f5e0cc2448c01b1acd0f1600d8d68866308ec58f8d668087010c1e286e70662371a1e2c1ef1122010c1e283fb091337546e343c583de22442be8043078a2b9c24485b90b5e00a411b85150e6912260f788910afa010c1e28ae71c6208da1e2c027046608b45388ce509ea002c19880c307f20ad21e1c00b076b00a42388ce4846f24b472e84ee808708dc6f98ae71c76010a162c8b700b212820adc8e11caa1ad2021c23715ce22442be857103de0e440ad83b5004e29c416285b90b5e16f4021869f078613d2021ce0d00860f14700851309110f1657383b5004e29c41858b95078a268239ac8d711c6226c46e88cf19c622ea1e1c0b105760f0c39a448990f2235c44d88dd1076215446788a510de09a424447359c1a21e447188551a1609a439a42c595ce)))) (q (q (ReplayFast.packedGroup 6 0x166e04685710afa195c6e383fd0192030c00e8c290d46166c0058a5b83ba052232bc08d0ae215f46a18ce50e9213bc614889d0cad293e1338869149a209a38ac8dd107621bc1338714837b06f411e467d8dfa14c20e2c35b1565040e0f48348812702340e2867d04ee128402f8a5d038a128402f8c8b011a19f4527827700862bec72484f50206024c00541038d4e147420e8103181612d2049c67d07da02340e28d1d149e296c645804309422bec6698ded0b7e017c049898f1ae1296e04681c50cfa09dc250805f14b629766fc800a94b7071433e84a100be019c0218c8b011a293c1f68afb080239243a4866d08b614540058d1d04ee334c01481e306820d9c60e86f71c6d293e13b85710afa0ff435186bb19a1292e13b83671bf519f65b181c50942017c0338c8b011a010c5278a5b14ba2bec2008e490e92116c0058515149600a433e825518392976021808d038a296c2508a4f00be2bec2e48e490e92145400582770ab605840ca84d094b71284527805f1916296c57d85c5002239243a48515001609dc0b0802903c6064412983410536071a52dc5c1149f017c033827707fa333c00e8e67068107160e28402949709dc2ad8029033e078c73d823c947f32740144a11949623dc501486d80521344589822b0d112196014819d09a10e26063851709e5071604680430712339413b85710afa07142dc85af0b7a2ddc00c87e106962b846728d1d1cca19a2081c98f05f2040c746470190ca21a44368913147e2aca334ce1511c6233c46e883b1116130e46b8d0b0c66369a0e2c57d011a010c1c48ce51a3a09dc26183ff0032116c4e08b630afa2df43808571011a339429881c50a2a195e351859b0016134670c8028898715f42b8808d00860e246728d1d04ee19a42dd83ff0032006c22d89c109a2293c26184ef0a3a284432b8b13001528463818dbd1bee1a24508800a949f339473244d1811a09dc021838919ca15f42b8866d09de145428b800b0052078c0a4819d09a1270613b8367138233da508c22b029119a60468d1d0b8e0ffc548845b16c619a44b148cb8bc23acc32a48838d922acc40087c30e2e244c46587af11050e2613b84570712333c2be834114762dcc06485a903ba3972049c1030125221e0138af48e0f2bec74940cb83460afa046c0cb0942023475b42b5918e21e447188dd1076215441f886e8197100c046c08d0ae216e42d785bd01961c1c6e086e71c6a34f41a584a1007e002c13f82b48e0f032c046857d0ae22ddc6a180190dc21c1c71a42b590f2233c46e883b11162cbc43740cb81960ff404685bd0b5e16e42b882b5110e2844451c8a309412846649841d14221a9c7518e009423380464984850df614e40918154910f02342de85af0b72221c42748a39d0e371c53880250575221e04685711cc10ad606583fd011a15f415a830b12ae09ec15042b5811a15c42dc85af056a16f4427c8e310f2233c46e883b111630bc43742b58d522962065c08d0b5e16e42be857116ee032c6a1857100321c1c70685bd0b5e1a8c35386a9056920fe2fc8d20902b09d417c8e570d4604f43f447e1854e0a84188806a8e0f13d43a48a5c878b061c53d4145964221c441f408d91c23a1404686e10dce05145ea83fd06fe25d438385bb1c0105160a2808d0dce0f1474484ef14e211bc40a43c59a860df63368e20828b1f8474285ad011a1b843738571078a1c1c703837d08ae35a42f085e7028a39ea1e2c6e7078a0ff41bf887910aa09a46e18af710dd0f165678d4307fe0f1475d801908b6001428b8ea68fc33a1404685710fc216ec06583fd11c21b8437389750e0e324c20e8815910e38823f0c6e10dce15c42e386f115e6115c1bf8e00856b21e446b88cf107621bc07d826f030e151415a872a8dff0afc04f82c6818b228c40a408d818a023471d8e5b16c6350c336c51309dd19a638085130a6117fe269889a8a6f010400544e7973621e215ac7c51421031604680c48207042c081412790f2238c4458d0b19f1040e08184f281f72e7c44d40c5804a29c43a4408d818a3a142b881270bfe0232062c5371d0a15c40938c9307fa02342d685bb0afa03ec24180c5056a3a3c72f84f0856b03ec3a4866d0cd2376c15a40c58b7616b401181ab01f61d2438184e70cda1774062866989e2147c5a440c5818a0ad4005838704f2052229bce850ae2049c04685370bff324c5728c930bfd14de7428571024e0ff40468b930d461abc07d8b4889cf36f42f140fb8a2e13c474780fb0cd219ac29b41279d0a02342b88d43078a17842f386430e923632046ce850ae2049c56784e7011a2b3c16285ff80523ad425042c58c9a00a2046ce850ae20b1404681270b622b3c02184e707fa32542ff86ff0fc2165c5278e008fc3008c74787e08bff125427085290a2e13c474780c50b2e002c3518a4f1bfa238c47087ed16461ff43b9887910aa17fc26c8a44856b3a3c05f85dd0569071628b84f301f614da093c08d058a3a142be85710086171c06583fd192a2dc442786ff038a38f427884a101ce0074093825706260f4a0e2cc99038a0f5a427cc9516e238f427885130d621a8c42785130d621a8c649827b050e3a5c014822f158e00740908a5b07a2011c16488e104ca23a46e788e28bff238c6e785fe96e3324c0118ec516e23ab432a86ff0d62) (q (ReplayFast.packedGroup 6 0x3834719466b8a3a3782127c3fb1d41092e23c8652832309dc3514043849602341f184f50186050c1f280930e02010c12781910c9e13462d78734849f0f8c3a4802908f213441f283e100120fb41fd8e7d049d193e70a8e3289a33854268827d0d5220dc71944d187ca0f840048c690e69093e6348dec849702341f187490a2a00a41f2809300861c0427a80c302860644708417b82f62ba4426419187ca0f841f683fb07ee007412785b70496193c2688190849f07642e186a50d460cd4734821303f308bc1158ba682f72ba45b68834828702341f1814302f63a4c712417b8e0205ec0d4c6eb0dc105ee0bd81431c4905ee04683e309ea030c1fb801d07ca1c0473e8749012616cc2df85b907c2001c02183ed094206a40bd88e31ae2322c53941a98d4e39fc351824f03b20cd4734821282f7007437c8d8704b6344c35d83d282871c0437b86e1011a1c040a183e30a2e16e474988088287023428b851500521c0437b83e309ea030c0a1804307ca3acc2d985b90a2616fc1f681a90a5a19fc203801b0cd607e413b817a83f30c941c7834104fa07e2335c6f704aa19aa33fc6f707da0fdc00e824f0cd7394c34441a987c613d406185170a2a00a437b85b903522bac29c41a98dee16cc2df83e500120fdc73e8539003a06a433f866b15891c0604683e31d0613ba33dc67b0a6519a63568a42895b095401443cf8d6a1fb43da8a008787210c0ab882a86ef1b9c1fb891e849b2f54470423d8456084a11bc36903b209320e1c66d0e6906f60cb823c832307640de8212828708a40a1417b89a20d020a1c1d9046a233400e4115897a226a049c74919263ae2046c17b011a04540c8809309de13c411b886b127e29c419b8df9041a009c72485710b7a0dda049c191022a05ec046804307da2c0467284f50e920cd419b80930dc21adc37586ed1c6a20dc29d800b1bf2050c32781c30a3a00a411e823f11ae233c45d88c711ba11f42f6863319be19820e1c3ed11ae233c45288c711ba103c6764093811a05ec0c88115160213d419a804301260d2c0e18df9066e1d241f683c3095a38541a585710afa16bc2de8e351cfa1a8c0a483770d4e1aec0be80270456149c46e885511c619a46c383d907fa048c44683cf0e022acc13388010eea2f321e7c8a1097e20721e1c11502f606441a583ed0b7216cc25643779cfa37d20c8c115011a010c0c8823710d60a0c6c0419196021d246f782830682078c6ff8028822b02340c88377125a13bc2788d93127e031c10684430016157c08a437783220234021893b07860ddc1ba889d00390f0e0c88043011a24ec6f78afb0086023449d80930ae21c0c6a1891b08ae13b44e38d87183630da0c8c08d008621d44488043011a21d44368dee82f706440468043079e24ec0bd88df078505ee021808d03220f3c49d88df0322324c0bd87f10086023443283ce8fe3010c0468191079e24ec46987f102f6171249dccd309da040a46fcdef11b31a842768a5e91a739cc44ec4571bdd21d61418a9490db13b448d834289af1c0c276810312360d240f081e7003a03ac00584d707691fc61e78191011a010c3f8886d10ea13b4441c91d068521d6672874910e921b60c887f10ae2324c1e7817b011a010c432c8cb09da0d0c081869f0b911fc62b883cf0322023402183c38e06115c27681030e0613b448d834907860784085800b003a03ac02243c38e0613b41a481e707851c0e27a83370bcd040e141810289af042c02243cf8322023402184ef09e2364c22181e1079e0784063892d127e08345718d0089132c4c01443cf923a0d020c8c3cf011a0644241cd8316c50646046848316021d242448283008606441a081e31c6106460c8817b07da13461a584ad918e235c50888e289070644724446b82861bfa1e7c17b0b82064604680930ae215f42448005032216ec00983cf0de6360c373837506ee2c544358bbb1a8601bc3a4846b0a3a2d22235c28310ca0c7405784d711c10f3e0bd85710afa12240c885bb011a0a0c351809300861fc458084f50e920f3c0ee834104120da424186b110ca11ac23c85151bd5120e141866d0a3a120c381886c879f030c58a801d08b60a0c25684d1153e0f3c47044ad8a3a377a1e7c0c300260e3c1e78d031c410f3e14186b1095a147443683cf079a02b426bc89b09ae208a3f8c28309de21ac5388a5b004e39e40d54191811a15c424482830d4615f40bd8093008606441b686e706ea21ac28a85130a2e219435841918ae20a0c351857d0b8e1fc44358b010e92064444e84d0832306840c88b910d6121ae27784f108ae35ea3f8c28303ba296c1a0817d03420d2c1b4886b0fe21ad446e87f30f8a3012435c86b11a6236444188de8913122404641c3960237ba0bdc08d008605ec5678c9d03860a0c0f480290caf031c1a441c38386023457d8dee8b93002c2cbc2850d45070e0bd8557011a010c0e18283163a165c4e3459b8a2e00a20e1c17b011a32745678043038637bc22b84ed0b361a7c1a1834904060074075802902160cf22cdc91b138d070e448808c82f7166c04681c31c922bec3a480930b6a33940058401003605ec141889d0cad070e2cd808d0126010c1f68dc7018e032400585c91c92070c5b145ab88ea11e42d541c38506145432b81c315ba24ea53dc2830caf156c268819f0051) (ReplayFast.packedGroup 6 0x77c70f44d78d5e323a210c0590015102e1bf86e6873715743e8424f88a2159a111c36319f9069e1f68a2b008505be1008d1e81e71ed43fe85f0806b055c6744021804200d44ef86f516c500d647080210906222c01a85510c1e069c2c38879029603cc42a8d79127223e201ac8e10042120c127803502de088c311814d0bfd088e47085870aa6155400585ff023b017c2524035849e06bc46788d70a8a047446e86331116238442a8e051af238843f687f30fd61fd43b987870f8a242438e8a351226102c206842110f21b4447c8c6304d20d340958bf1044600cc386875311f606341cd80348843238401081a70bd6188c10f80c308fa13c428988ba849f171c08ec8e1023a0082079c0f30a09047608e8b5e81e70834307855102d20dfc21f8d68806b09bc5f98a0b01e600d449a41d38a2e13c208ec619196100864708e2111c2008424181d280430084471811d10f223842418e2b09ae10842a884eb02de0c1c2c3824f0c2209ec6e884451d0d13ae47088551caa056c0ea87ec884338ac47188790d9a237446788d71a1618cc2a284eb02de0c1c28585cf0852163440088030f861f6c210458d95660d2c74382a88a1718cc3e587c90f861f5c210c421146913ae46b854511ba18cc4718d0b1c461ff445044d78042171a1ccc50b0a121c821c9c34f1b4d0a962a985551c81093e0b78551182a161a040c081001500ee13a8587054a1a742a98555007509262bd8c128437018415441d383a6144c24f8bd483ab1dcc3fe8d0912be17ac49941d39c12061666d84ee8043047424185bb0042154430388e110f220ec0c28587029605c40b48d69087e111400e827b00160534060805b11361a8c02281d3049e12f445241d380e62384467886f0d6209bc0c382db01061d640078822830b238c43c85bb0c0e1544241885504d20d542c388e110762154173814b1505053603384a4826b0d54134832881a7152456d407d830a086a010c1d5023a16ec32c88e110f2008471085bb09ae0bdc01bc4df1045008646788d70a8a20ec47188e11cb621bc254826f05b6061c06986b507360e641c987ed0fe61fac3f187190f8a24242c68a05056218f420580371ba60084398870d0ede1cf40e98135029a01f41248b7e89af09d43578a590aa615542b9803b1b71120e2bc804283ab04742dd84e1119e238443c8e0111c6235c41d885504d20d5429482e717e21ad43f687fd0ee61f8c5228d0916ea126c26c8451157904760d3811d0c2615e40ea4459842e30a20eac1d511c10c361d0802883ab364c0e1c49f1c1504760ea811d034e15ec2bc856f0b8e0c343168459093e070c72d430d84ee006c00b8d9b06de08145b9830d042e127c035444986d208141a041d591c2238c70a811d064a075442a411d834e15ec30385bb0c36187433886730186120c6c3844909ae047413b890507720e8471844d784fa36ba08ecd870186047408683a11acd04761e983d7023a0c82241c44909062dcc0338e1c890717ac70a88e1164a1ad43f688e3111621543fe89008897140c45d4449818613c21dac44919c90db61da892c834f069c021844b0906154c2aa800b06da24b4289849f12c5120e47081a70086161c0a58d1d10aa396c68186e71a7e21ba225c483034d085e1428cea834f010c0d382170aa2112c43289dd09ae384c275444b8aa20a0c66981e9089610fc22185e302ce007432a80c31c26040a432c8cd1121135e4ee88cb088a10fc26b8864919b11141f585e108ee232a225ccd303d2052422185e30472195210bc1a7064a385447088e303aa215413b844b042e154c2aa8573001623343f686b50592382c02f82a4919b233c46b85451a161f24582842919c9085e192821711c1112e22585530aaa2242225c325034e385447088e3042f075442a80430b0e05bc2e341d591ae233c46e86330a8a342c45087fd0f92291c55981c514a62c142e880df08961ca43b3876f03aa244c3e287c30fe61f6435a865f05ce085c12248a18f821f5c2c58421884219723f8c4f109de030c3f8489d89e213bc061843b0039223601480c709e1216e3d5885b02e521b61848d9490d7191462e467d9c262aa2321c4430c8617820d3ce83034e0936021849e834f069c12641dd94760d1c11981ec834f24b42dd804303ba21b433e848110d613c4061801d034e05c44e0486b9b0e21ac6bd84f090db0774436866d19b612bc27880c70cda336c49686af012212c2436c1230cf507764b1892d008619b427880c303ba09dc4368bd30d4521b634e858702e205a43f8c01d0876002a0eec4f1018619b466d85bb008612bc34e869f0d5e161c3d581dd06820e4470741dd841a0e3a0d3c1a7072239b20d3c25b0dfa361c3f883d704fa321408d8c350682351c0ee8201034e0b1a435c69d0d3e1ac42c3839f02e234ea42dc20d068908f601480c709ed069e11e81a6909b1adc29a4837888a002a404c82b030e216a3f8c6fd04b6361c1eb83d302460c8239ac53d13911c0e2d784068e03237435dc8cf1076235c445886f10f2343449b83c48cff0f5c35e83d089a308d41188ca8847b08c411e424f8d5e2962046c8f719d1010e046800707c60f943808143008613ba0a1c6e70dc213d43a48e35066a32ca021c043028602341f183e501261c0412786bb09a219fa35dc24f1c211a2618582a08cff))) (q (q (ReplayFast.packedGroup 6 0x36e2425c84b04ce218a64cc89b188f13544114aa59ae224b46048aa4947f340451f42398b4e168411c8652954b2a9464c841a954b35c43528db9113a335435184f1002e09dc62380c7012e2a940148dbd0026029c5814dbd8d4a16dc0cc85a69b7335c43528e6e9b6f0b142854db59b6235c2588c6a5174e2c4409f86569b6324b46044daf8b4e30cc2d04da79b6636426cec2771299366e1f3800a9b2b259c6b84d8f89de3606239846f0b4111de2d184770b4d256647689589afb35f40144af38dee2bca6bec303196535ee00d8d929ae338944b186a7030b144c0c247f198ea1fc41d94d5f86e61b922e8c5450ba13576471877b919e2374445886f10aa20ec1ad8243030e1dea22cc4590465351e13e89c6936f0a144db4d2d8d3e1a746964d4584be07fc10483409a7f083c0bc4d3d801a21523f8c22d0d15078e49681e303b21fc269dc3170246335a699c12101d934862a881e11666179a68fc6ed12451c5646b871510a934663098d929a27110c1d54d0784ce0b2c4d84d01847a031c4968103001508f60118025047933f618c874c99ef031c0e945318dda1b94370892108ba14c2676c5f9118d33ae18586c499c3013c14a4cdf970e002a220c44109dd318e3538087060a318c5d54cc98d4e085e2df896e812b09dc3518b870016032410b851f012a00a4022829b046708cc1a34b8785062e1a660c5bf12c632d45814cb986222a4a65ac319152510ae21588ba96f72dec44d442b885621e246dc8d510a6222446d8c27107132ce13e83a91a8932c616582d3104927f616589fc90d3218c43385ed10d1050e0a186e70876248264cc3e709dd32561088614991f1a9c62a440788be101a642c20d0cf9248e49186e098c726a41614c5d8c1e36124d8c9b10db9259637789649853110c27a4bfb960e238a4c5c57317f5251e44d8c291175085e0648217128e13da2e3c3730b8e262c0054947887e333a30ac9470c5d171e68e86150b8d30de467888b11c6237446b886f1076342c2b98d0d0f7e287a617c311185d30b62de830f185930be13b8ccf19a20a8c0b88061003930a628188e2925f24bc1d94c1f8b0e010c2c141ed986a07b260dce7d10dd3056133869a847b111411e4c13888a17a2602c6eb198124a614283b9186a24a402249e99c2a226c45d80fb11c621bc583850304ce31220e6c6ed13d106b60e781cd045606b25fdca1f0f7e289a5f9c8c70c1e235a579c5bf15e52f4e35f800d0d8d2566170880e8bf717ec0ac895897772f5c5dd48158d5220524b4c2ed12d12f363768c1e924f099c493403b8ae200ea5dac10d17690dd630b83749753105c5d4479d8d5a1e725a4c28116912eee3668cc88b8f171c00e477b85961dea1c9c6cd072500ee2a7803a838b1b240e241dd84ee07725dac0231b69245e2ec89169753156471f4abf8d5a2afa5cfcdb101512e6e1348d329417099c50540cb8d5a032a5c8c2691d3526fe36689be96ff09e46c74b718d3a37323cec55b0f392d8617d8dc896b315546ae4b4f8d5e2d625a4c6af1abd2c3e0d18b8e95d7157c58748ed876e2baa359c28911d9031635980c491e31ab44784b2f84f2367243bc54f17f50cd619a887696470f8c65a4b218c1e2e8a58ec63911f52c560178ebe95c71544307858115c6160a548c8bd118e233c46b88dd0ae62a42582c6eb16c12c0e44d8b7b1175249e02782cf124d2bde3548cfa95eb16042c18d4317892bce18c86c6921f1eac4874aeb958a0b544064ae58d5226e2571cd4315bb3acc65785e695b71bec5a7412581fa0492565c6f70d8d2b1616582cf10212ace18c8822955300f4071806a952b0b94411442b9136222c2738823085621524f4c6e513d20dfa548c5ed1136338445d4a8d8dd6187a541c2cd05ca203a3bdc77b197129f65d489c894e7009475544bf9136229425f882294e309a442a4a618616213a2b9c63311ad15be241849e807715cc2b7803a94bf189c1264a2f84f229f24d5c9ab0db102ae03283110155148e51787c085830be42918275102a1a8c160855d1c9902460038090830b06142574a5b97522812522c07705b20ac2120c2410c762a32127c44f049d0bd60b582f49487151458147b188861ec251ac91904060e2a515c0ff021202b212bc25707a124de1e28937140904d6366813494230b9c3fb476d96421db2049c55d088a024a10bc0c914c2085a500c0830015277e0f0898b121e002a4eec0ef0225270674384a49247248c372499d8942127c4d38dc69317078410b45c781862b2c2e3430d87460c32398c0c9050a1cc23e8c6af0fa125e616889fc92db157c0a4493b81ce03a4151493994de1b823acc7c50b31008601088e11266226c5b187591c4124d617488229267134c470491f9046246e26f88e0922709b438849058506296a47bce950015237e141834691a70fd457f48cd8ad625b4519423384660d0a450c6e51a0e1b844ce8a6f01ca36fa432cd8707420f5a1bac37503c239d43508346908b1abc17d87d18f96194400547cb84fe34623accbb50cd91cf66c38d7c8e6301646db436f86de05ac13b82a08ce7303c39046438abe190c01486451d2d19c637e897882bf057c0ef82128c7b0c4c09183da8c33157422287b08be310fc66945c784ee211400e458d81920a14496898b0692147c0f380288a17157c1418b1c89d7) (ReplayFast.packedGroup 6 0xdb2125cd7100e2050c0fc8c090192155c2ad86a103c608f44438d71028630242c986a5096a020c581423d876607b20fcc1e30a2a35c40a186a11812032401482331ae2050c2a78557069607e470a8e1711b507e6376892112823392038cd710286153c2ab855b0ab21a840f186a5047a07e423a800b0052149c06484ab04660114362834b008e0a6c07582c900e2318c18c88551176231c12587d911ba222c46b8a551075092e3db87750522293c19a41f99ae2050c2ab855b0ab2078c0fc8027161508f66b881430aae156c2ac81e30a26145420d81f983f226a41e485a483f307e401485a5001608c611889b683f3092c11a89b70015050e6b88143047a07e219bc02300160a140f6423d8df2269211cc9ed005108de324825513c62abc296886483f3078c0fc810d018e08dc0818d710d4a1a8c1428890846f078c0fc851f028635c411c80250012106c11b42399ae2050c0f181f912ca145c5ad81e303f235c4011810d018e07b448e80250d4a08e20fcc14303f22ca40f18d71047a0f9c2d78459066e2a9401443379ae2078c0a181f9165208f41f385af08b200a459485af08b216dc35285ab08e211e456787b1034a17a45438615073e09f417f833708dd0f9e35281771b5e149c20b8e70847b35c459486a50a2a08f42d78459005108f628a833b1b6e1454230859a83f3050c4b28d7103f216bc32781431ae2078c28981f90b6e004c54f827d1a7632620fccd711b7235c435281e302ee0cec01485c9136e050c4be858c8287078c6b886a5028616cc602817703f2002414189ed0052031c08683b9020635c46ce8ad7142d07e66b886a503c6050c2d98177180a36740fc8641047a2c34061889d0676118401441f99ae2050c6ce8c0503c607e4063883700160f9c6b881e3028607e401180c70a3e2ed460286a50b66367428b85a10b4e069427a8b010cc907e635285b302ee0cec0fc800b005217244db41f98d4a16cc0bb800700521634324822b0dee2234345417788ea11e42d041439ae236e46b886a502ee165c0fc8e7d0286008c063800b1332194c21d83e718d110ee0bb81f9028635c43528597001608e611c83e787ce1d2219ac79d1129050e6b881e30d4a165c35187ff001600a419a85271b662ea42988143068a10ec49041439ae21a942cb84ed02860fac22f8702866b1bb43728921066a10ee21d84f48fff1a94005858d1b5e1bb41f386e5066a13d20bbcd711b7235c46ce81f903c605dc2d787ff08b223040144459993a19340f385e909da111464a84588fff35c40bb85af1b3a21544718e150ffe385c480888a91b7238c3ff86da8a6308c411a8ba682ef05dc3828d950a6116362938db31b5d14c60bb81f903c635c4352853111b6149c6d7833b0b1a36ca46dc5311ae236740f188c1818e227641b8891801611143a4483782160434494453182ee07e40f18d710d4a08e42988023110e172419d89b71b6514c66b88d9d03f2078c014851f176a27a20f6c1ed069105de6b88d9d03f2078c35285130a2e36bc19d859b08c217240bb89b700160f845ae8cfd097d118632681e70bd226dc41b41779ae21a940fc81e30a2e0cec6d78d9d005217244db800b07c20f9c115853102ee189c70a81e31ae21a943ff88e311820d2c27a8213018600744468460845708bc11585a2911b14ac35f47ff90021edc44d88dd11ae331c46345c9846208d42d1453183c6144c6b886a50d8a0c6425f41f983c635c435280270b5611d423c85a10b6e1a8c73e8d2683c735c46d88d710d4a07e40f185b31b1d10de46d88c483c735c40fc81e315aa14c435285c90b5e189c02184371cdd17266b881f90d4a363a162c8dd143e20ea0fccd710d4a07e42d982c513da2232162cd7103f216cc162423d83c218342f142378506002400280230746194c58841f9846e078c2988d71047a24b400585c90b6e16bc6ce81770c4e1ffc54f84f1018e0cfc014889d09de084c1f381f88fff24fc54f45c99ae20b16352892d11fd08f611b8d710b9216bc0f185311af608f449682c5001611143ff423d847a22422e4c1e30a6235c43528d7b1b26172419d892d147e002c3098445005219343ff45c99ae21a9411e85c895af006456b46658cca27a642a88d7118e14fc4f446658b661a944f08581037619943604b5b8b5e193a552c4430c96254254fc94d1ae1234e403871d0c8f222c5ad883a867736bc4d489490b45078e6da81e3067635c21e4c23b0ca50cee35286a3067613c20f1cd7103c616cc49683c91812275c6dc8aa48793078c602892d1ae216cc3528c0919b2009c32384770b421054234800b0506142c0ca813f153e0d2406188d30df21a2c1e486c091a716cc6a28a850c3a226c45d88e3118e140c4694cd99ae216cc3528aa500120a0c4f68029018e0d2409f841b0b4d2a964968d710b661a9447fc4ef09e2031c6cd8dae8f3b133445a446f9c6a0f4a220c9650c9d10de20a88fe846f0a0c6fc8d7083c72a946b8892d1b6a078c220800b09de009c35284731b0210dc237879d0b6e361c66c8ba683c72a944968d7109de13c40638da70052078c48e8a5c83c7078c4b286a5113a0f9c1b482391b7a0d042d78e690c4e08da6d3caa5125a33d46c9836910ea002a552cd711b4e2a926dcc2831bf1369e4968c090d4a1a8c1418da6954b35c46d88aa50882)) (q (ReplayFast.packedGroup 6 0xd8424f83fd07f6128441087951bca11d44fd816d02c63a424fdc3fb0a9e2c842c18b010c461894514805d118214940058d970046098a410ce4d08ce058c410819500462c843298b3893db0d345c289fa91ef0a1c65a86a70d8a0c0c1ba48839242220a1bac49f13da285a143ca1d06c216f42db8a3319160a1c19ac087142e127a143c6ed0dde1a9c143849f09420fb40318059003a117c1fb800b06ea237445d88c7119e235c23e85730bda0cd45584375970e2a0437342878dda1a9c47b84b5095e020c042828711ba22ec4638a55119d0a1e00b8907049a005c4838b190a4a11c41ba828694ab11f446b85730bda19743ec87b716d62ba247bc01b17ca127a143c28711ed293e752801c946728743768af894532cc42504a178d4e285a50ec6a716ae1b0c62a85b70606127c4f68a1797fe1e524f6c9d1004a042c4de8d9093a3119c25043618b7e1bac5ab429390460b3c13382ab05121dd43ae87b710760c6c1908157076e28a414782931136011c02480db13a223741b086ef11c617e45048b6c86c329340ab8b3511c60d842fc8b6d0ad20fcc62949d18df2269400789d1119d1c5e15582890e2e056c13388e30eea27b4165835b14e927b615589ed0f86222c50b88dd17b2327c37c88cf0b322e2420788a4942f238c4f6895b118e1edc2fc849f07da2db4558883b18e2233a1cdc39b143a1862503c8b11ad630ea4f6c775118e0c6441d83171116055c182886f14660d6c47182c904ce0a4c023834b12b6282446387b7140e2db24adc89b12661edc4ad89ed149e238a4f6c89b09aa208c26688bb12c6231c3ba86ed147e2e244f6888a92b7226c26a8823099a22ec463895b142e222c46785b315b5293e44d84d510460fd446388dd14ae17e44678b6d097e20ea51fc6a70dda2cf45c48c5510de222c6a4883a93db226c26988e106960d6c47184cd11761bb4372495b93da226c46387750f6e311c579883b05be055c610895a942f226c3db853d12b6055c41d8af3188d27b61ad834d11c6360c43c43c7946e0f1c5d549e9919e21bc0c382cd04ce1b644d588010efe30c44db49e38aea00724ecc17d1a2d26de43788cf030e345a457c1371699229e0ab85f9184513e645388af117213e444c497185d209b402482928be71ed467481530be61ff429f8a6b1406093c14583630f3e1c942498abc92ab01945aa494580ce12824a0cc8b07bd0b4e1698187128a289a245c48b116124fe37686e0924f226c26984d5099a258c470882311761a9c1888970897f0c64638404f809e12ca215c00d18e235c2027c085005100361818315001a0114273888b061e2154437889b0632208c43c834d124e10ac452400d861e2154006889b060621bc133831910460c5444588b109162dec45d823711c635ac1ad89f5097e1dc402787328857215443782671116208c44d86a7008a21e41a689f50ee224245058073133e10aa027c6a712de0c0c4378319062a0b2435f868f10aa099c44d8823009e222c5bd88bb0dda238c1ad84fd136124a644d88a50d4e1d5624f84830d89086613b82a319a2019c4ec412b825608640fb818f0eaa091247fc6a50a9e16bc23b87be91cf0d6c1218c77077905060a0869f0d4211dc2d1864d0ba6236e3a480289183153c56440ef81e203bc15742dd9caa0b7444ecc8b10450fd644d83f5118d22460b88582865f2f0c197488d8bea17dc39248878a9e36ea432c69d183d0eb61d68a26864f09a41a6832687332f5c1cc8bba90a318ec0c58d0e906f066c59c48218ab6065423b413182620ab23ffc54f176d1fc656689548f7f153c6c5438d8aae16dc12540e987a60f646c38957042203a41c647b1984a284a296c6e50a5a1b82201c3e508051e9e12d86848f3b0f5c05283d28e070b845cd41bd84a606f2359c6b311ce2142332c03f001519263d386b48817102c1bf8d728b3708a4657459799ea13bc278843f017e2b0474745959d820cb22c6c0eb0a61073e12c816b039d15d62aa81670b0514c6311801d0dce08342c1452d875e2f9a293cb2517e111e623c85a48a470d6c5f844ed9b0e0d0223cc559083511be13f8df888c30b7c405445984fe24f2220c35b1a0d10ee3db899a825304a407384a087cf14f41338a0502ae148a143c00700120a1c57743b595f6179457d85750bd10dbe187836e875b1efc63e436d875a127a19bc7b508fa2f6a19acc250cb90b66207818705b201dc6328a048497193465e423d883636ba0b9c95316ba05cc00d83fe846f1bb435f42318d4a16dc0fcc3030d89078e32685e8828722e426d8820819324ec0944071936a29a2022cd7103c6050c2ac855b0aae0114063810d066d011603880451ae2050c2ad855903c6032428e8c0900520ea455f40c9910e2c2a038c0451ae201c42d981430ab2078c28985151aa6106c32481a30b4901166b880710b661a9402286f90d7d01160fc8071180a35c42d981430aae156c2ac86a103c61a9460480c9047a009c3248887046608dc02285a5135208c2022c4ab008a0a6c362423795ae0ed20fccd7100e216cc0f186f703f208dc6a941f99ae21a940f180710b66223437b85150fe207e401489b70452278a0fccd711812050a038c1f900e235c40a1854f0aae1102038cd710286078c03885951812092c19a851d1d022d2219acd71028607e460481e3110e) (ReplayFast.packedGroup 6 0x10640bb8d908ceb127c5d683fd1666278c005465392522c5a315cc7d1115189601280270761185e1a38341020a0eca306cda309422eb46a743c5919e222c437883b078a21e2305c1e911bd18262a38b648b8f156c0cf8b130b4516ae2ac84170a5739dc28c8de5154a39da269c0fd0a6512de2c1858102e2264223bc029034a16aa22bc20f02e911561d18340887b28ac4d444399b6632a41f589a88817168c23b865287d7043425b4115822a229216bc3071636255c52741cf8022073a129c0c511c1045e08283d0817b13d4458405d96c616d432088e100ba02f408b860b09021a1a08bc8e100ba0b5c2da80bd0aae32fc1f58ac10cea19042d08117171e388208bc1170a662f8412988a4817f02fc27a43eb8c821a1c295847f0052165c2ab8a5485af18944704253897a132c44d8baf104502f62da85570d0219dc12c8253017a14bc16b801d022e047c014882313ae132c45242d78c82155c16b86ab0bc2229422b83ea85af094c2da86410aae16842f0843d1b0200a420d80fd096502f612982590c82155c05e801d05ae10e401443eb897a30e216bc02504b219042ab80bd003a094c2da85e1087a18942d0853317c2106a05ec2590b6a19042ab801905ae02f42f042d784a616d42ab802913ae388202ec5b50c82155c470805d04b2094c1f5801d05ae00a44eb847f114a132c29c811f10450fae30584810d050b5e02e82590b6a2384320855705ae1784341845501790b5e5608679022e14e202ec5b50c8223843428aaf0d1611fc315802900ba183432085570bd202f62e3862516f101762da86410d1611fc34285eb1582181c46386090c5600a43068aaf081621bc2ab85d907d6017456a85a30d56367a02ec11711c605f40ca8b990c2e002c05e888b0f5e0b5c3f687eb0f6a1ff448486b913f2226c02e838901da35ac54743eb8c8216d434285d915821a2c23f85eb0c0e231c30488e30c5600a408b860d155e102c43785570012185c0f5888b017a1ebc16b87ed0fd61ed43fe87731212134c0be86b913f2159c2b4889b07da052c1f58389082e22c46b588a5091e2404264879f10aa208c1328d308d731a3c34b89010db60ab442a834b1451134e205886f11160b5c56a83e109a6226c252804700ce01a2315c557197e18963558e208c2f008c0f585d79b0e0e8c1eb45c79ac63592205c6ad033616d4205457788861474277440b8aae30020ffc1ff04c10ee614d86e881b7054c0008ca1051e036c59b43738d5620dc2d8819b11e2252408482c3082e2e4a0eec313132d051e23e84fb135501862478a7c80bf1bec36340578cb60f02020c37304ee018400280070082015c02f8cab003635b209ec0270765015e02b80610082051c0028aa903ba016c58c4041827a09dc03080050d4e1a8c4e381dd00822dc20eec27706e60d1c0ee82051a39051e030800504ee0dcc655801b081504f64528d5f0dda015c45d811d898a208a035c061000e0014022892d19ca04742e38b0080c3357c37586ef0dda015c13b83731a3a01842bb813d054601ac55483af068e08cc51d85d71cfa0ecc1dc81090f2a12e209ecd5f0aee01840228d1d0dd61bbc13b8373061e0be435c813d0fc2006400b81470d4504f613b8373041e05bc0ba88f5068e21c45858009027a041400c83af076617a401384468aef15dc68e86250c1e0dcc13b80611abe015c55481dd145e1ae449e457786e609dc68e8d5f0546320c35c85770d45018668e80610c46019c641836f8afe129a030c0611abe3474375861706de18aa30bc945120d0dbe22f849e8433127c250845f0b51018668e85eb1abe1bac13b83730036185c1b7821916220be435c86a30a76302443788dd1076262c467405786e61b9437586ed04ee0dcc18882a1198a0114151806100ae2c2c09c89550d4e002c3518553152205ba585c27706e62c2a548c6a716fe31c40058aef15212556376827706e60c444aa82a29633241c68e4b118dde222a585cd8911e9086e2bd821a961317e454e4af383c2364a56fc60f0aa22f1a131c20b04c52b562da8ca6931b09a44c64acd9b56304a564c6c30d8a16fc3824aa395461e4c0e34abf810a020c11c800a954b1aac255810b1b5d03fe35389d281930c4413a8a37175603fc0644a9f8d4a153c5a5884d9ade169a0a3c6a1199e2dcc2d483470466175c0a345b191e2105c0cd85b10d56153c23b88371692002c13f87a116b2279a178cadb0246213216dc2db05e221bc411827510d9260e35483030e991be64c186b487cf1be418b8b8917b21b1c64f88a5119e16e441d840f07ce231a543c0931bdd25d622f8974815b042c0564a5d9612149252bcbed15b61a942e1490b8bf2242a0ddcb4b082e153c2d78adf026e06ec0b94a5596f219046b285e094530e4451d4a1d962e238a4f6c05f14b923de2ab8d9c90e30d1c1a0810518e9208627e8afe8fbb146c259459d942e26f40128466881b099c4f64361830e103431c8590850f2e6c4388c6a80d3222c42a886f1a0a238a01fc821050e32d450e86a70d8a0c0c37688f7002225bc3778361093e128457d8a290fba28cc1f084190802006400d80691a5200fc292802304c6072c2ce86a2946712d4257810b13a11f760dd89fb080233743ee49fb8032006c034800502f120861438cb5143a1a9c36283030dda23dc008896f0dde))))) (q (q (q (ReplayFast.packedGroup 6 0xdb646b836d11b913ce36984f3093e01ac01288a507da385c46b88dd119e231c31989cc89e71a9c2898cb512de2f2223cc6a716ae1b1418a8704882b01ac47142d9976615b2046c8d7118e238c0468a02837f0b64407883d05c221620bbc823114a131445d4025804a1b4c37584bf0942127c4d38e9f09e900962db86d302ee0094013819908f235820bbc6eb097e2be42898bc8804b1b4c2db86a50d7e31c4181831500d61bac25f817b09e6238c38280251812127c57d8ce51d25009616485a30b4206540df8177004a38a424f4177805205dc20a800b150a24b42f58cb714ee128c023828710a913ce250849f134e2bec6a984f28e5f021464d46d39ae216dc21546d192020d6c4ac8a3c80d702ac0358d710d4a011436886d30dda259c36189d3062e14b2395c8d710f203ec437826f0de7237446383f51bb91bae3528cca8da701ac71246d180d63262367c8d710aa23744638bdd10751a66351813b12a519d611581ca8c3f105c576406b80d6127a1b6c7d5119d01ae45189651116235c05588dd06da1bb403588551176127c6e380c30cea231c30f86211075187e376869882f7187c70a86d112ca222c020836d0dda0114055849f09420fb46e38047018619d40bd8699807e2d020bdc8550d261a3c0bd88bf106a055c2b582df16dd05ee42a86931076237446382df0bda055c5b7817a8ceb0ff43118d8486db0db40224621848617b43d88a4c8c3f235c36788b08a431bb439744718d7e2d442e144618b5e233a217c2df12060d6c4538800885b046c28d853485d70bac408846110190bae17582e505c220a2175c84105d620921fcc53d1831051e365814687870f0c307855119b62b7c5fe85e0878712bc25a810b0a42149423885e086eb0acc3538b2106ea0f0c4e3813b078b199425043c38aa2183c2c08b2115c6350c0208bc486eb15443078b210b020fe41f1867485b323b45628840856700fc2de8cb516f61a9c2de8237117506d6217842c83532f3436140ab81561bac5a18c05160a06a42df85b305662a341ba40ab8de606d40d485bf160a004c05582d886eb228446f42d98dd6187c16c41b5836a226a16ccc05035216cc4678a77078a06d415988a1035216fc29e82d9111e20ac409884310e60f0c40482e5001e1b4c4a142d9878a14f453b82b3114206a42d985bf160a0dd416c885f10ae2174369840f0eb21caa16cc1a90b660dd42df82d9105a132440542d9835216cc1ba83c50a7a29dc41182d911490f160da81a90b662c14449881b06ea132444f41b5836a1bac31041b5892a249c24a86eb036a0c0459d8c988567228424582b3078a1bac5a142b38dd62c140d48c05078a1aa434c89a30b66127c3618a1705661b943518a8119b91a6645087e0878b06a42df8013160a1bcc1e280ab8d3202ac0da46998dd603fc0da43c5914206a42d985bf0d32229435381a90b662c142df8c050de6228434c88a5146610241e287590f011a6634c8695091e20bc40b885f05b222aa3f0c8a5091e22c20dacb05118e06a42d988cf036a06a42df85b3180a0f120dac855035216fc0da87e1180a29da0dac7810f8a1c643be87b50a7a20a442c8187140a055c16688f103691f863be87730f6a1bac58281a90b7e353447a88270fc228b41a58a3091eb06a42df883b0f021f1438c877d0f6a14f40c38a0502ae375c478c41f1771237e42a88c710f2222c41d88cf16562632450c1a90b661bac4508d7090e31b9449c84a0909b124c39241a983521bac42686e514de1284431c6a712c5213637586be8fcb29c443c40898112002a245c48b11350a8e18782a28fc320f443187e5104d0f1e6e58be484bf21342d040c981fe1a9c1888275146e021c1e380c90a5e12ca10dc21b1665081e103825e8ec3153c524405b80b6002a38bc3111a491b7e34e869f18591ae637d897a83231a9c0c8426187aa0f6c11682608ceb154462e8adc8b1b13c445842cf8dee2f4a0fcc5bf0d5207e202cc87904d2158c2e582cf107601642f58bf31666238c1aa8d0910021dd4250804700c62a5414840598aa216041fe805911c612842c6850480b31ae441184a100c6016433a46b990f20d542a8858302960b3c41d8bd304d20a24172828f0eee1c6404d86478dee1bec46e89cf11150b3e2a882cf0c2f16042c183fd07f605b40b186de859f260c437887904d2158c2e585eb17e62ccc47183551a1220043ba84a1008e018c14882cf1045166e1448d3d08a915de23e89e881cb222c1ad85eb0c0e2ccc46e8901100e1c74323839110ea03940814457851234f44638285970e271c1428bad001511562a88b87138e2d7414283fb00150fc6341868508fe2c8c2cd85e487d7358c3a442c18dda2cf20c7c53d0a86063a09ec02502790a9e38683f11229041638b895a81c7178c23985e6812b09dc04a80e30aae253204ac6a704ee079c1198341075208ec6058105054e0a8c0138277170e1a8c25a817508ae157404a801b088e2c7a082c27704661a9c01e8aef19bd038e13b82c105420a8c0b78341068e0414071802885831154353827705f2185c0b781e9054e1a8c2ae800b007a0d0c160802919de0faa160c0250765038e353803d01c6033428e82c10ec1115613b8ae106ce0c2c0b782a3068211541a383a1005200f4071857701991a0617d89948cf30ea463d46778d4e) (q (ReplayFast.packedGroup 6 0x8dc4bf884f030a11541ee85eb186e154457a445588aa30da06bc6a719fa004c06b86ed0df61af422e8073010e16bc3538471109e0a1461b44718b5e238c42a8d711ad6222c41d88b111360d6c6a684fd0dba2f3c4db445d93aa12ca06bc5af0d4e33f43618b89167a035c4cf84b3096a2dc428c8cdb137a1074004845d0a72047c05284a30d76161c492820d0dd211c442746bb8bd6188c1ee44719cea30da22ec48508ba006c49240d790aa2e2446e86a719fa16bc59e80730d8611c429082c90a52026443788e31116233c41d89b706b61dec121877d0f021dfc1cb83950ee61f143cc806906c20f0439680d719e511c6353884f08e21aea3dfc5010e491d3631d8b1c8e4f08ec73146e18bf233e22c7c9ef09090e063da8b6b0acd023e357851b011d08962c782250b150bde17b83808da3339c36e4691803212062408c1c8cf31a9c53146118a022aea1b7c6ab06dd181e20b84190d562afa1b7c419095d0bfe13382d106c62adc37c428b8a7a1ed43fe879f13360a2c36d41dd82461bf40ee405f85fe017a14ec29d06dd11be13a86a508de1a8c2ac8e42858f2c3c163460598b2127c4a28c1d0b93116c23445a98296273a2d2c5b912c1166e7208a168aff1bb41ecc49f0dca25d437042fd82460bf41ec457b9a722da40cb8be085c70b8c35a898112050a9e5d285690ace054c15345778ab2156c72645278b2633ba25cc4a100c62eb43118da30aea1082241c4a1175a1082234c48508d214642574471815611c2232c2890da1034e34b80d288c70a24293440d85be239a10dc2cb081901be13c821a807b09f433c400b807a002a015c02b0015001e003806e819b001c0664005800a033222bc14112c603942de8141001a2a4a10cc91d138d050607285bd0282184c599860d09420864075860b00b1053622b805881cb039430780e102822ccc06786070bd6118c44d88b111c613f442a8d6b1782238c36c88070e3a200c3ed88dd119e20ec294870f111605341ad8c8905be090c47384650c76135439383c088c7118c2bc849e88c71aa436288550b360162072c0e502822ccc30886070906380430386111666039424183b70282038430785eb08c5120e37d812117c5118e47183251ad6237442a883b143a15dc45d40e58c1e03846b581410c26181c2f583dd1aba139c42a88e31076222c16f80e50c190f766b588dd07ba238c6b588cf10aa22c441d886f1116122c44d84fd04ce11041cb8c89072a3124025863911f90f764718855116220ec437888b113613f465888e687ab2d1c413430b900e011c38e8dd9021e0f02130c9b51425094e03180a6843705a40a441418aa205043088c2f032205520a6ca691115050659989450282183c303814d04ea086c4278249861e1d3210dc61112ae0c2c0a086131666181c67585bd0af6086c15480e704c21bec581414d8282183c3038551185a053412486c4829b0c2c17c884e82831a7c3098b330c22183c3038141199a15fc0a6869f12761b7c353825312ae21b41ea86fb09710f561ed880907a9094e354884e82831b7c354860f0c0e2982070cb3301c205044a28e24847b1c144b34141856e0384700861308c6094c15b86110c1e1544302823d0282058c0ca81490bb23a4a11ec2b708c608f41ee8b3288c7118c07082b71c01118e23182530c22184c307860508562382231c0e117a9094e0708b3304a62f545d788b684a72ccc2318baf04a5118e07082b704a6127c2418059103d094e6b888e081c3118c0368b3301c22ebc129446381c2226c452806d1c59106e231859081c32ccc30886070a263abc07040c18c0e2ccc3088551018216a422185d90ba6172420d851301c313c424280e10a65106e014819f00121efc34f81490af6106c2d245c98b52184c6b145a9818215442d48eaf11b516a60f281e281830adc59980c107ba08f622283fb1381030603680c10016111474e40c1966601b406084f10a2638ba036c613166615440368005000e03042788eaf0c1a144c28b8d710d4a16bc11e406d8c261544036800b19ea11146a9860d1ae21a942d785c903c501b659985a900da1a444a28d708d2309e42a8894c8b53184c30885510b5212846b886a50b5e0504351406d8c262ccc27a84f11d5e358c2e9851300521a446b88baf00da1282348c009033e23fa036c2b700da15bc02cc05910a90ade15b869100890ade68c8b330186203428985170a2a00a40f384f5088a24746f182b6901f052c656480d91c21a445ea469582061d7c4a846919666030c27a84450bb224746f184a089331a5434886d90932159a404c22d1b411f5631889cc815b1a9c18b80ac85e30d2c28740ad824634ec05682f08f630194671475995f61d623d0c04314f232da3acca79196e17823aac2670a7a0b3459f4731830e0b344c444a780c6129a369c26702ae2e5a328c3170d4a1b140418d2512e61cbc3988db91ce236cc73f849f09a2010c56686268c6726cc14740839812164c0418de48873002420b8a9e85031a941828b6911e6106421c810d05021a8463144398ca218ca140c8f308322da40868c63129209fc140843887a30dec1e846339b6612ac3d0433b821a0cea23cc03f08f116863aa8d70823b047445244f3804a16fc37b86c70da60c64187899c804b1b4c0358627049a0094279806b08f201ac45288bb1c2e) (ReplayFast.packedGroup 6 0x20cc414882509f62a7429f8d1513e6200c41583ed0fb6136c260880b105a0a0425183d5008e1102130c261087a10dc27d88a90c42211a21ec87d09f62222130c26111022224420853f18d909861218261086f2314310885284c30984523414387ba16bc2db81431175109629f89f314d6200c3ed83f9884a29a20a1c17b028620e4419853f1a2a20ac64584db1015050e70b817b07f2133444c8c8b02850fe61fc84cd10f6322c26d881087f30fe426d881b102e01c6584847d00e10fe61218c8b04c22e721eec8dd05ef15cc467408d811a235c46e8573119e16bc463853f0b6e20ec471817b0c9e0fe458b8a6502ae0f72046c8dd0ae6233c2d788c70b6e05ec21b843902aa2cf437d819710aa09d44b182f70f620d2c0a5808c8873238c46b88dd0e1e051444d8cc709fa1ee44588803008a049a21bc8d711ba15cc46785af118e14fc2db883b11c617bc5358aff10020fd43db8569006a052c42a82f908de395a1fcc06b14bd0f761ee8854808701ac3138043093e08b6012883b00d605ec02283f50c9e21e4395822d0f9e035a1eec46f10290d66354827d15de0f72098c8e30d6a1fb43fe87b510f2383437085f902621b6c684886f0696215446782751336222c0a58e0282631ad43f589090fda1ff43da87ef17ae17e436d8d0906b2233c137899b0c7214f412789150e4a374c3a7813087ef21e44378e0d118e237435a87f30fb61f143f687fd0f6a238c4678ac30fde2f5c2fc853d10a2093c32f86db144e36b21eec6a91cfa2e845738dd5007a13d462180291aae23621c6c5af08710cee2d78b4485d70bac1198d6685d7031c4984087810e023c5b48c5f17bd05e636a8179175a330a0bcc6a7096612d423a849f07f60ff450b801116e216bc4b3833b0942353c332801d0e0a1f740148c7302f10ad632e866303ee087439141c180a6000458a41bf98fe02820bcc6a70b5e153c6928b8f04560c6c0cc816d0395051606582b50dda1bec06480110d4e127c2508047134e05141f084010032006c4fd8ad71a6e393450b87dd171e05e42db8231071a06640df8e17039632443c98345038221e20bcc49f028a0f8425080c90196100400c8d371c9a1a9c15a86ed133e35ac37d81c6828b032406584a1093e2bec15a86ed0df61a9c6c884b51d460f2c28c851b1ad6006400b80eb0052119c317840119ba00240bc81450d8a0c0c0e3c855032f238c44588c711ba10bc41d4145808e004435386bd028a32cc0cb81c710aa208c43c8aa3045e179470b88e30e06222a0a2c9a7008e0bac2e1866909a218c432683c9068a10dc70b814510f10ad606486a7056a364425a851b13a20ad46c8851b0e1e0f1a1e5cd111a6e3a621e3c0c90d4e127c2508d590a72372c23442b58192128415a870f011e35641e3849e856b1a9c3618b570196032424f83ed07c22f942ce8cb70032372c22d85b70b2630741e586e91ce20ad2116c8e3118e21bc42a883f11b90706471814597362152065c0c90d4e032c30240918d4e364425a851b08ce02446b640cb928a032400886a7028a364425a85190a36127c01484a108ce0be413a89b90382170c0d180cb0aee1c9c5d341c1832e369411681c702d6058400e83f71c810516064814515ca070424f859d094107060a285ab04f627b425040d781ae23720a2c49f01922f941f0845b04f6049428c85271c6904964a286a718b21e5409285328193029464580a50d4e274c3768455028a33f438b80130192213c1888087131e34e4312843c81931c5c3538cfd13a61bb406481c0857b222c41d84c3119d070661b82770d4e271a0a2c0a50d4e274c3768145008a070447b88e311360fd441088b08383051402280a50d4e274c37688dd113606166b588e3118e233c1fa88b10a7a13f44f94145814a32e435389d30dda237443c8e0d028a170c6b8889b0af621bc13788e3118e233c45885f907f1051643c86a7014a274c3768cb908aa23742db828101af238c44588c710de20ec3708c8718a1029635380a101ae1bb436180a50dda323c46388551076055c44d814517161ef44bb8c41147d05163768b26814b1bb435384a1014a14e42e4849e81af035c050845511ba0f742db8855028a0704437826711c6222c46388cf06b60b2c2fc81850b8e24020c2c6a7030a35aa0e0c6a7011e2da428c8d7c828b238c43c80a101ae11541ee85b710aa0c643538c55028a1a64437808f010e23cc5b4845d19b614640e089bd0a4e0af424f8949189a1db435dc95b10011a6643c8e0d11ba09a444588c7119e1b8416585f90b8f14f44008c6b0f6e256c0238a090acd115637d8b8887bb035c05085c3050223741ee84e711c6222c4638855121620ea1eec0a101ae170c04188e311ba1a9c44588c710aa20ec1ad8157085e02346b58e710a261cbc5798acc81af1a9c11b88e3014225fc35382370d8a2bdc46e8cb501ae231c192888b10aa20ec57e835b02ae02342d582878aae39c206bc2c911ba21e427388e3028a234c676876c81431a9c67e80d715ee0f742a7852b0832163c34c86a7046e1b142a785ab08aa35ac2958419059225fc25080a1008e018c210851b1b4600a42ba81670bd6171c53d826510aa0a1c471469981ae1a9c67e8af707ba153c2d5869902e511c609d86a281431a9c05084b288ab1a9c289899f0143028429943dd8d4e))) (q (q (ReplayFast.packedGroup 6 0x272c452403b80f6226c030894100c200ec0d488e311ae231c29f807b113606ec0218c59024e09dc0a8830f0dd6032c07988cf114a1f044e441518352238c44588dd0076235c55a835d02f6231c2f686d901be018409382770a7e06ec294807b008620ec16287d90fae1edc3e480f319d2093c4a582f902a21c8455e843109c621bc38582710d35018601d81a90c4e238c46b88c70a7e23742f6807b113606ec0bd8855038a222c38786fb17a6093403086c3062a0f5441d4061807606a4313807b113606ec42a88e311ba235c0e2888b0df62f4c12688b10e1e21bc13388c70a7e010c0bd86a50d4e233c03088a4835300ec03d889b037606a40dbc6ed0afe127c0db852c835306ec03d889b0dda127c372893f08be0dfa01dc1bb0076073403d889b037600ec376829d0d520b040d4429d80f6226c0dd803b0dda21545e985bd0a42259c2bf8700807701ec44d81bb11ae23740bd88e3007621540e2888b0e1e1bec4378bd312ce099c2b785bd119e20ec38a8d0d030e0b343f087c7093e1e0c129caad142d00ee46b88dd11c617bc03d889b0376010c4a2825318b2222c124883b0076287c2d7854f1a4a1c5c3ec87df096e2b9416488230eba1c7414e886f001e31444f08a2110f20fec1fe817d0c5a2dcc4828e42807706ec1298c59186e00ec572425380f6226c4a2869f0d4a1aa436f8da3186e0de40b8868880770be401d8a5883772be446b88dd00f6040447185ef1176226c02181bb107628543ec87b704a6231c5268c8b10a9094e0bd804311ba01ec08088e311ae17bc0dd883b055622ec692825306da1a9c45242ab862e0c444458c8910a9094e03d88d711ba040447188bb02f634942d082f7116106ee03d810111c622ec44d88d7097e233c2a288dd0bde0db453f88a50fae1a9c1c08cfd118d040645d889b02022be40dd883b007e2d4a0ddc8d71176010c5a988cf0a8a23740f7888b119e22ec1d6833510dd0476411885505ca233c44d88a5066221bc68687c70f0626dc24f8073142d040645d889b0d4a04043778b2d1779040645d88dd020216bc46385b71076235c445862110aa322c57c410180d6235c02181bb1176040423c84bf0239040645d81010d4a33ec5de4101917623745a0810119722ef2080c6a50d8a20ec44588550636309c46380130a9e127c33b8101013e1282080c3fd0f2a149408082530a6106ee35286ef0d7d0106467817b0e02010438a407b9782125403d841511c6122c0a1819f037614842d785bd0e020b0462341bb892a235c0bd81bb10aa135441182c110de099c37941bb892a249a0cfc49512c61a9c11b41438dda1254725896302f61a9c3e7870f0d8621544378315037503ee2a28a270e1e21ba03dc8d711ba17bc36a849502f61b6427e88b1008a049c71187cf12c5010e021889b02860c02021c3dd02f623740a188d70c6e18d41fc8419033e222c03d8855008609bc15c404382f618c402188dd07ba050c46b86370c6a0fe420c819f111601ec42a86a512de20ec15580fb0f32314415cc87904ee127c250894d07ca27b207dc6a50d8a0c44411896f10761dfc0df817d0b46156c2ac8e4480f722942f781c506b6099c165880118d61dfc023807b11f6128407d889b091a1a6a0cfc2b9033e0f7220cc14307ba010c43788a50d4a33ec61f43f98572238c1ee86a5008608da17bc5ef15350ae60a18b40847b1314452422d862e1b120dfc8a5148a21ba0ddc2670d9d067e02186a512f9066626a889a8287050c0218199062e2a4a0ccc043028625fc57c41438286010c69183dc8287050c1ee86a5008618c430f8823148206ec0a2854f1696168c33b858f03321e5425082b909a6119a0ccc51b17c212845878199033e390c18d41bb80860f7435286310c3e06fc2a785a3110e06ea0dfc8dd0086235c0df814310462904006883b02f6226c4718d0b1116231c21284fd087208b445841bf80860f740a186a5046e2be20a1c8d707ba1a9402186310c3e237414083190622050c035823711762154445883b0c42231c2a78b4b0b4610640df80231a4e1a8a0dfc52500521e540cf8a0082870c4418c83dd02f621540cb81bf0479023621080a680e30d343c540438086237417b86a5011a01c41608c9905821bb40d4408d91ba0bdc2d788c70b6e20ec0218071011a050c130c0c91931050e035848b10de235c29f88dd0bda05ec395804104c1023602186ed10de235c46e82f70b5e231c29f85ed0b6e20ec352806b02f6051436187e10da621546458bcc80e3235c46e82f70b5e231c2db80431176133444d8b53107601c442a8621111607bc5de407199162ef2021c3dd0b5e01c4046804280e3235c47183dd0b5e231c29f80711c2e16dc00986a502f62374046883b02862c5c32788bb15fe29941f6815710aa23bc5de41439162231c29f817b02861eec38d83d51136122c1fa84fd093a13540238823062e300a1eac6fb10de05144d087e104c31b4c42a414391ba293462c885480e3238c44588dd07ba16bc03888c70b6e235c70b817b011a20ec0cb88b101ae215443c82770286200440187b70fb60fe4574414394d6280c27e834b11361ea40a2815480e30f742d78e170b6e050c46888d5117e20d4456888500e222d20a1c3dd0b5e385c2db817b11ba050c13088b9106222cc43f842f109109861308839105e) (ReplayFast.packedGroup 6 0x306a07dc0450126108204bc0971ad61284022409786b60b7c121840d13ee0e44403871d0782043c05780a70d7a0c1404b885b0b05034647186fb111621541ad8e0d0fca03442c18c1f0d6e1af445880d713ee0c2c4d840d789fa226c1fd80d388421282068c14b0afa1e2c57b84e6800f196400188c7014a03244528099004a017c471802b0df6222c42a835b10760b7c1218551002614a45ae833b124a161c35b86bd119e005c10682010296103c06888790fca213c0ea878b0eb61e5c1c881b3078205f408782bf015e2e4c5d6800681a3233c42a888b11c620ec4ef85e31ad622c4533863110de1dec1698187072e03442c840a58cb2009400188c700be238c01586fb111621541ad883b05be090c2a88823014a24942c3820d0402052c323875b0e321dcc0ea879b051e21e41de8265122102964118659004a000c46380a503320fec1ef8218814b066401586fb0cb2009400188c700be0fec02c85af109e166c371402b814a22940158b3d187d00ae00188c70142259c46780a5114a103c32c802501ca017c47185511076004c294886f030e1b8c4118c8b10aa2f4c133856f1ad622c43f08a5b0a8e1524056888b109e090c3bd8391072e0e5406883610b2223ec318870d0bc2178c285802b03c20f8c49240d186b60b343e087c70ffa1e0c38e89f701a60f042808747022502b60568b2d187d029600188c70142259c32c802500be032406880a5085a127c4e88a1681a31a9c4b3849f07f62e842cd40a592ce1a9c32c80250aa231bc0c8884e80f303244b1405f8dda2d42001c659004a172c41d80130a52017c47186ed1a3e3294372838310f2222c1a588550486055c16f87e70eee1dc43b987b90e32242438f87970a82273c0d988230582032443784e7114a282c0bf8183077601cc03c810f014e1c2c00180eb0e8a1d9c1c289dd03e203440eb832680bf017c050c9630cb2098202fc05f10f2196441d85f9014a1b542b18025028a229424f83ed15f603cc050888b032e035c1a7839310aa0be413a82d90c62052c25082a100ce23241c58203199a1792079c3ed0ac6009434e86a50eb21f5446740a180be21e42b18659107631643878a5710aa2a0c4f2405f80be1b542b180a1093e226c0228184814319642fc80a501422294627805f093d02862b18659028a17e432c80251136011445884fd0db2200447b80a080bf196401286d50ac62bec02f889b008a061420184070d4a3acc2f0864b097600a464c88a5010a1f7202fc3ed0cb200942fc80a50daa158c0a288a5019603cc0f484a101f6233c2e18ab1139a103c3d9863112ba29e42cc8e4300be071a07dc02503d207fc0a286a50aae1d646ce8cd50d46192c42a886f034a0ce41998e29005201ec2d3811b0cfd03ce0128563028a22940658afb07da0ed431889cd119e155c32585e70052117c317820b1b3a335442a886f00f61bec08d85d681970fb42b181e7076a18c43268e50814b1b542b180250d1e2bc46b580451d5e127c0a283ed15f622942b383890f6600a44ae81e7076a18c43268735119d01ee44588dd11c620ec463819702ae17e434787a31a8101ae2f185e708e6111a021cb2b1ad6347c43c404187560d0201dc2670e650096012804110aa00ec40087c30f6e235c46e80cb10762934463807b008616bc035404391ae00ec40087b70082215446e80cb10762934463802510061f6c3e187750086233c4e58d0d114a21bc079888b0c5622ec3768521014a21e43f2808f10460d344fa83c7113503ce065883b11ba00ec40087c311ae233c686886f13962294020802503de1c3c5e0811c8197032c012804110aa00ec40087b711ae2374463895b198e06dc08040cb804a00ec40087c311ae23742de82b3114a272c46786a500d703cc11b802580d6032c452804110aa00ec40087c311ae23744e588cf0d4a009437d8bed0e1e1b0c4b3898710de0a4c46340258196229446e88d7007620043e189cb119e010442a88e30bde200c3ed804302a220ec118886f04ce03ec46380250a7e281a07dc83b119e1a944528cfd187d032e03588d711ba238c2f780410076200c3ed88010f86010c0658145014a004407d81270286054441d41438a9e16bc3538179032a058c33a840a824f0104065806b02f6235c01d8801014a208c42a80430f86051407d888b05c2238c1ad801111ba17bc40187cd0efe233c24f85d1142e2a2c15e81d100e608fc2de898302f221bc2aa81631b2e27640a440fb8d4e1bec4c28967107603ec46740cb80d6010401d88010143226c42a895b0142311a035c8d711ba238c2f7803b10061f6c02181a880c3305443740418076200c3ed88d711ba010c06580611076010446385ed02a231640d44041824e2f0409384950086235c01d88010f86200c3ed80cb00c220ec0dd806b09161d7446e86ed033e050c4e985af1116010441182f90b5233c20ddc8dd11c617bc0a881a90d7203ec23041a983522372093c8dd00c220ec065803b10061f6c46b8043024e238c2f7815118b206a650a88ba82a3237450f888a824f226c4a280cb0202188c37684a107721b0a030c0cb049200ec40087b711ae237402188c7004a17b44588061198e226c01f814511c6051c45d406191ae00ec46e88010f861bac03040f397820402065c03b10021f0c46b88dd00f71a943538061919e)) (q (ReplayFast.packedGroup 6 0x294c55a878704d21c4c39480c90e861d443b3879f02ba041401c8112823b04043fe8d090bf21b341aa86dd08a2294c55a87870ee609a411183990e521cfc3b18751020a034414882e702ba0004089c12d1d8503463fe86cd04460d5436e8d090f0e09a424d804b0f3e02ec07a80d082031ff436683550daa196436e8d0908a217ac5298ab50f0e1dcc1348289064a29b414a82c905ce0ba406e883b0e261ca439287430e761d9c0e0849b00961e7c06883911c4622c472a809317262a2464b88ce81a304d44df80d1026503963fe835501c903ee3fe86cd06aa1b742808d0908a21e1c13480fb0201043e5f78134820b1b341aa826906562e441108bee820303243cf40b58ffa1b341aa8d090dba140405a888c81ff152c3cf40b588a21e1c366835504d202d407d879e816b1b342a685f70f0e2d9c2e680b481f71394249812d172102d605a832c819307f46d480c080bf032402f87fd06aa1b5446380031a1201e42fc88dd0b7e0b3a072cc811135035e2df800d0d8d032600180d70b6e10ac00180d70b6e1a943b9835504d2032206bc05f064a35c4383849e80bf017c4c1800280bf1dcc3fe86cd06aa1b5413480d701ca2f4c36282c91a121b744af82910bd6052c02385830a9e15442508d7100be13e42f786f711b903962de800281af1dcc3fe86cd06aa1b54134869d000621bc2de8bd31a121b742f5858302960a546a080471116128437d894681a3007c05d40c98d8a12841648aa68183159409740bf8006238441d82c905da0f6c44540af8b7e322c0e740ad80060c3c69e40a5804a396a04fc00310760b9c4704097818e24aa04ac5b5004102463b28725016a0d4c75f408387423acc21f873c80f7150c139873280f335ac50e8e3880e303ac05f8445067901ae32285e303b62c32022cd6b008a383202fc8ad09fa225202ccb0908762002028cbaf0c3900ee0b3801c8057128424f8063120e0dda001c00311762d4c0158051113600ec1408334807721bc009802b00a2226c6458855000620ec02c88e3015607bc46e80251116090c2e5805f119e01ac4638bf306ea093401d406b830e0b340ab87551449017e41d81ef111602ac46e8243004a322c42a886f04ce0b3400180a102ae017c43c84e700e1017e2ab81ef0d4e248c7388b87082e364425a825f02161af40948477015e3274031890680b300ac028889b1916215441d886f059a1a9c00188bb0daa016402f888b062e08b41f38d250106237401288c70bf2279443c86511ce222c420b81471b2212d4318810b14f2297202fc02b00a2226c64580031c02016401580511136322c42a805f0a9e0e34738405f86b60edc36a886f118e01ec08285b310021e94501828711ad016601580511136322c42a883b10de0b3400188cf013601644638afd11ba055c29e875507ce1d6c3e0888b0e6216641ad841f1199016600186d50056014444d8c8b1c0220ec467818710aa0b3435384a900be01ac44580590ca6127c250809f142d01ae44d86a707ce0a14012405f82f635ac0a085510432243c60f405984ce11044fb80471002128c3bf825280a3000c5e0403b86ea16bc2a8860f01561a9c1e1402b95f2000e41d800311ba02ac37b88e3005631fc467803b134621bc64588230dc61a9c33c85a50d86222c4a288c70a7a120404884090942166449b829b0f8221e404a8b07070100ee41d800311ba31fc46780ab11c61bdc0098855059e16e446381570076229420786e310462cf443780ad0b32222c3e087731a8100ee41d88550006237401582cf0b72231c0ab80ab11c631fc46786f70d4e1b0c164803b1046127c00783ed06ca2ee40c387bd10de25dc38787f70d2221e466e8e7c807700ac353800311ba31fc46782cf0b72231c29e883b02ae02ac47186f7165a2cf4445886f06b61d54466875b0f821cc420f85988057000c46e86f7134a258c01588551ae2122c00188dd015635ac46786f710761a9c2d288c707ea32640ab853d17721ecc59e803b10dd00ae44d800311ba1bdc4b180ff188d001e27788b08007196400180791931000e32c80250006231c02f88e300561bec445809710aa0d6c41d82df000e090c2a880a101ca01ac0a587ab026e04ec02887e5109e01643c586a90d7a2942028c13b19a6178c2398655047619f402881028143215446385af029a3492035c007001219640128003118e154460f858707fa02840f4806a8143000c4638659004a15442c383fd0056160c35e86b70b5e307c00380090df6017c427827f00d6079409f82bf058604241d84097800e002401586fb0cb2009400188c700be154404b816904f2160c2c385af0d6e1af459782a101d602841fe80650432368c411884f03be01bc0ce84c9114a11a45f08124814315442c3800916ee350c66988c8800f19640128003118e15440038097014225146d181710942161c1fd8e42812f19640128003118e03945998717128a3262003c83b00561bec44582430cb2009400188c700be238c2a8885506b6001c2f580e50c26030435285af0c1a35ac0b98b5d15160f843188aec800f00ac37d888b1076215416f82430cb2009400188c700be238c2a880a5000e034404b80d71162011407d84a0812f19640128003118e154402f802b10761bec445824310aa0b7c052800701a203244718013012e011c07d8d6b0882) (ReplayFast.packedGroup 6 0x1a9425f85b7046231c43758557049625f411b8823002221bc16488551116098c471807704ce2404232880102961dfc4ec81ca8073231c01c80251666115c4a280a08073000c2de803f003d00ce00f80030066231c2de803900da009401fc5a5015a2b2a01cc003003e00e409288650b4a009201cc16302da1832019c01f093e000c2b184f315f63abc74987490cda00a445280cb0bd600be6698a86803f000c45d801f1c4a00bc25f85b7104611e411e402f9682233c712801f004a237445d800308f200fc2de88e3118e17e429e802f093e1e840d38631066d00be00f88dd1176000c712847908fa16f4463853d007e238c2fc86a7004a172c0d788b1143a35ac5848059028e27cc1c087fb0c7618e41f983ef0fae1d2c509802f076e136c5598ac8805f07dc15a82450ed21014396843301661444274401f803e3304001401f800616fc00f8cb51681007e017801f10aa2674001882303f221bc13380ab11c6327c445835b05c222ec088801f11ae385432c81af1162287401c803300f21b44319804d100a201c1ca83970e3a0f044ff84a3048e06d41f687690ed61cb448a847b0bea114a00fc01f094200e60558a1d1ad6000c64f888b11c6011c01980650632215456484410d5221ba019c0ab143a35ac0018c9f1116238c017885503f21104437402f800633240bb401f8006327c44588bb0942011c00f88791d2610fc222802f1046044401c885500ce00cc00e4039800607e410d886e80670c3c057402f993e02ac6458baf08420e1c560801d04b2057a00fc4a10006327c055801f10460c645d78ac915821a7434f8093192621ac210802903d2031c6ab8348803f0d6425088bb003e1a9c11e401f90de000c64f888b05aa026402380ab11c622ec10b8b8710aa269c573835b09ea01a422287731cde1e5c56c88d8802b13d41758445123900061aa82690ee6000404f8291008e00545c08bbe802b017c14488e10002026c294877306aa09a404f8291006620ec0a78b75142203043fe86cd1a121b742288713002a1eb405a850d00960222000c05f11c20a240d780bb000200bc70280b0800302ec0d780330f0e1ff4366835504d20c9445d87851a121b740fe84510e2603243a1879f0072007c000812d0b2900be06088dd04ba02ec02f88e100661e1c366826905121bf401782e91caa208c06883a70722012409a89bf012a04b40f988b1016e0352017c3550ee609a414880e50182237401788c70b760d54019814b0ee609a414880470dfa097407f402f86aa1b34019814b00be030446e877304d20a4407a802f008e1bf412e80bb02b2054c06a80fb104603fe091831303ba01240e489a9021202a207dc05f123503d61aa8269018223743c386cd06560e4407a40d5835e1ed404a85bb0b6a035445840f58ee60a440ee80e5987a208a06ac8c7119e1c243048a0d121902ee06088dd00be23843c387730ffa1b341aa826905121b7428380d509b222ec19582e91c0a39541c880d1104500e63fe86cd06aa1b740198787026a26fc09684e5003f00cc3fe8d0903fa1b341aa86dd08a21ca43b387250e9e1c4c3a1878704d205745018ebf007202ec00f80f5021d02c6366826900661ff41aa86dd1a121144064879f03fa14a43b9829109362af401987fd1a1207f436683550dba114407d87be8113142424d80ff0e490126091847f08da1a2c346866680671dcc1348355052a29b406087870ffa1b3468486dd08a2037402485630066022438980150e861cec08e82e90f3e1734194832d01ea00bc08080ba8113017c470877304d20d543fe86cd0dba1e1c1a8808919c2140c1c880e514da0b9c47c883b0162208c1c8844b01a2222a058c2e710760b4408240898ee609a41aa82950d9a1e1c3fe8d0903ea0cb401780b106a203d41c885f70066012436e80dd0bd603940238a6d0daa0c9408e82e711f20b44174879f1076014c29d87370e7e02ec270878501120416430885903ba3ac2044c089102621ec27c80d184ba1bf417e40898b760c942c1858102c60fec5c9833d0102022440c881d102235fc37e83f080671dcc1348355052a1ff436686dd01ba34240238a6d00be1e1c24d8033020a07d41a8832d01ea139405d87410e720342082c0330936037422880470e261cec068c05305d2225a024c77304d20d5414a87fd0d9a1b7406e8a6d00be012424d803301a2041402940d18ffa1b341aa86dd1a12114439d8713181e231a024c77304d20d5414a87fd0d9a1b7406e8d0908a229b402f879f01a20ba402488c318ae19ca068c2690ffa342458385cb0ee60d5414a80d1118d0406640805281a31ff436683550dba037468484510f0e09a46078c0d0e261ca43a1873b0ece070475f84fd01a1039646e80c180be1e1c3b987fd0d9a0d541348d090dba2ad4529845101ca12540808501018229b414a87130e521cec3b381c1020b0ba447040c182021e1c3fe8355156a1b3452986dd1a12114428087290ece0414272875101ca1dcc134879f018206bc04f8a748203039424a87fd0d9a0d5436e8d0908a2294c3b98289023a04040d782e7013613642948abc8203047408087fd1a1217e436683550dba294c55a8787022504962a88c1e823b017c47040e580be2384072811d1135044e08980d5172204140968c790ec9044e3fe8d090bf21b341aa86dd08a2)))) (q (q (ReplayFast.packedGroup 6 0x1365c183eb1b19012e2f0843f12ae178c0498583008a04e4024c01d00b63af4699403f9076007c43c800311c200fc0218854807f01242ab80150c82178421f85e3159e007c00188e10096005c0ed80290b2e145c335803f0229012e02485570c822c344a28024809320ec00a801f10f2000c470802100862154024804d087e3a1c025404d812609ec00188e110da00da025c09304f61d243218d7f1ad217942a881eb045205bc3f48685079a3712024c00311c2007c43c883b0086215400a825b00360092022c5511121010e00082e717e9006e00d809312ae13ac72184a5003637140b88400807f21e4001805d0aae190404d85e300d62e0c30c8957195e390c6e2403384f60b5a012c89b000624ca00ac0e1118e17ac00f8879002a000c4708025158200cc42a87e506aa000468487790fda20043fd883b0d6a1edc02e82e9119e208c29e8ab10e660fb424b84a7113500ce0128ac101c2231c00188e10bd6007c43c85cb09c200cc01f85d30886010c0148e0b0b2d010e44d837b0006238412a8043099e1ad445d82c90dfa2b42021c255042a226c1bd80cf002a1b543f687eb0f6a1ff43c3890909321b6436d807b0a12251c1ab87290e261bf409086710ece1d0c50783d7017e075c437839104de0cbc157403f804a00cc0018e9c80672514560402581c2000c36a8b63004a00cc01f8eaf09ea13c430a843f088a17642ea85170a26083c13d802912c635b43518e431aa21ac201fc01f0006238407086d516c600fc317843f08be19b44e08114807f007c0198025000623845b18017041e08141bc803f05920c1c18486b510461fac4848043008a34d46e24045820e33d46e24043907621e4437826f1d0e0aec14c84450baa008c3518ea9029205f40d586ab037d00fe1058379171a0aec08d81168067009400186d516c6007c13a82f31d5e00cc01f820f06f20a8201fc2f304ea038431783eb003233fc15d80291a96317c3f4403385e6038475784f509e218541d3843f06f2082c54c80e8804b000c4708b63003e21e442a80010fda1ad40ad82e910463234710401f802a0edc00188e1004a17ac07088c7003e1a8413e8277123a21bc72a8855088a00cc27784f501860cfc56085e911ba2d8c31886b51aa6087c3f687f3042a078c22687b50ee61f6c46785fb145a0bfc391865e8067000c51c88e0803f009400188e1003e079c1d08349122e0df45b1401f8006007c5738d5316c5007e00181e9003e00a47578b62805f0584695401f8746195a00ac6d515e237c46b58015003e024c48e8033005d007e36a8af11be200e46b5803f003e010c00188e1008a21d41d08eaf0051010e00188e10daa35ac6f88af1003e010c022cd871c1635ea021c6d5000635ac6f880e1118e2bc401c8015158217ac00f868f0086011413e827702b61fb43da83f50acd01160228d931aa6079c1d08340808b111430c84490ebe13ba021c91d1baa0d1c1028614802b00546b5403f8a2e0e8c680403980062d8a019c43f0066361c00e8083012e2b4c4ef401f8006007c5b1401581860dac00a401f807220ec00188e10daa35ac6f88af1004a33dc7578029074200fc35a84c7003e229469685d30cd900fe57886d51ad637c401280e1118e17ac34783810fd900e600188e10daa35ac6f88af1004a038446385eb0d1e316c42a8a4b006d0096012802f006715742af8dd50d42177c21f8d87068d00960128083005e10fc2218d87012e00a2012c91d05061114543401f800623841648cb305ba21ba006c00d0a0213fc394400d8dba1b641af86010e51000e00f8025000616f40068a9312c5007e0128003006616dc0068003006616dc01c8025003e0114021803f11b9011637686c08087009444d88e3008a231c2fc8c47000600cc2db8025003e2b6c375888b10aa1aec48040338072009401f88dd00661b0c012889b00060c64623403f803e000c37b80d6807300944314033804a35c444d801f0dda0612012c003007e009401c804900661a7435b8617009900ce00f80490df6222c37688e3006600fc012804311ba000c025896f0d8a215402c8903029a231a02cc003003e012c362830310de25bc42a80490df6222c37688e3007e009401c88010eea35040a58ba3003e012437688e30006012c3628319104625bc42a82c9060621bc13388010eea2ae437d888b06b6301c6a088030fb61dfc3db8033007e009402188dd035e231c0a285f902b20a9c45287e118c21d4c03b8061031e345a025c01f00921bec44586ed11c600cc01f80250086237400185bd0b6e231c0a288cf0a7a17e445287e10096215402f880100b21edc503882313360994032814b1a5d017e01f88dd0bf2009400186db0dc20d2c43c8b7f04ee2bbc72182a280b300fc00f80030b7a05143714049803e00fc00180590d861afc2de81450092229202cc003015a1b1c2de804d918e00fc46e86a7114a007c0128039127e238c2fc80f3093d00fe00f80030dee16fc35f80ad0d8d00e6019801f008600fc01988dd0072158c00f8145114a1f84026885509922272026c039119e14f42f5804900961b0c354886f04ce2dac60b404b8a7a103c00f8003035e1bb437d88e311160a2c480835b0f82200412089af0f6e281c608856704ce09b41f787f880933114001403f8072158c00f8145114a00cc02185eb0006) (q (ReplayFast.packedGroup 6 0x1782094c54f13ad049e07480f1000d04961b4836b1b45047606b8006822f0b9c41d411397c21074242802909a612c202cc059079216c2088cb690d5e12840478bad095e356420e847f0a65043e28c86af0942127c5d689bd021b116474c40d381a60552085c0fb0b1902de4a789ad016e00a423f82070d0d042606380f30b19041e2a983fb0b0104162a78cd481eb10a400340e581ea039401441038ab639c2054c31307b603ac054400d8d96003206dc26b01b501a60588068820314641b7400589c20012066c4e1019903fe270844681f7375445840c3818622c2063c0c7116103d628f88b081e7145c45840f18a2a22c2077c513116103a622188b081cb147445840e1888a22c206bc43f1161035636a800b0fdd034636a800b13ed033e36485f280bf002402f40cb88d2121a064c6f110e103062dd87f0817f2f8472340bb874a27aa024c2830091010613e8040816f1ab46aa40b58d56187a059ce55011102c67028088815f0f846f3400380061aca056c003123d0176001805c8157000c6f440a780060682051c00306450286001831e8127000c18e407f80060c82025c0030b8100be00185c480431ad400087ec801738546b58e0d0042031c017891d1baa07a42af800b0bd218a4018891708860c341d583b28017000c7068021018e238c017891d1baa002c5b180890abe030c0258eaf0ba600a42778b130476083c43a838f00fe382a025c55f0be2324c00e8029190a2c4a017c44509de000c0448e0d0042028446388e3088a157406180930bd62b0446e8b630016354c44581e703c617a4467863112d220ec02586b50f5e00bc702886f04220bd2025c5eb088a157434787f3014e1f1400e858b08be2f2a017c44509de000c70680210186238400e809308be070a010c9991c1a247417580ab1c1a238c005802f1c1a02ac471800b01120d2c42a8021015e21bc40780ac8043383405588e300162b5c058891d15ce30a4010803d00520434085804a8043000c6148ae710aa222c48e886f00420074075833d00e6042c01481e706920e444fe87830fea056a010c00310de30a442a888b0112247434981e1186a082410682110bc60e446ab89a90aae00844678e4f1076148c0e481cb008e0c7c051833c8163238c04480b100163812058c0ab1c1a0d9c017cccf06e210fc0178dee815f25446898102815b3834081855f1c3624ba055ce0d123a02ac2ee83490ebe13c2055c4f71c1a1a546f740a78d1e1fb43f987b50f8a159c1f6839a8143031c06184450aba0adc6908eb3003a10d4014409b83ce0ea40de409791c6025c46e8d830071025e41188e30112026c4378c8b10aa099c72a8097118e1284023806317e2188c50d409b800609f45b488f30d5e340c1f48b6309422f8421083a908d5025e42a85630cb2208c47182670112128424f804700c60fb45f882f1079d02560d8812a8113000c47040318abe346a016c0310059020e1218b6d02ae109c534407f853e128203dcbe116d10186210806080f3062c1ca82ac80ef1fd438e87eb12120e5c07783be80e3196c3a683bd01e20f02037c25d0c7900b601682ae80db344465b404983260122035c2e702ae1922033c35b052e30840238a090ad500be2af802e80cb2aac3914061823201fc053405f8a9e22bc2c1405b975e241a02cc6ad106d009e01382fb074e270a026c0df1579012e0638023186a0d0c0f68071071d01260f4896c808b2804259403f85f60dca019c51916d100be48c81e91469007e2c283e112a5006e25080631b45005623a83a68017000c47080150126002c34e855f0036208c00f84dd099622ec25088a51c9a267a00fcc990037002c2af80150126034c012400b803e21e400d885500021fb400188e1005e0054649801f10f2006c42a80010fda002c0498003006622940ad8b93074e2d3a019c0031cb100be49a86b48037002c00a8093003e000c470801b005e05ac56e843f0066007475e8060805f005400d8c9300160c1c049800316c601640148eb3087e255c1548ac700b6007200dc00b002a0584049827b00062d8c0178eaf003500be049827b005e0de41f5401b89123a5a005c0150126007c43c86d50006238441d803f11ba2d8c0218855009a008400d800b0bc2178c21f844300922e0c09c804b05b637cc02288c68093255c02f400b812609ec00186d511ba23842a8855f118e01240058e4300c3382c27840498fd22e54164804582620fda00dc04d119e000c470801f10f220ec02188550c62006c29d85510abe176c4c98e87172a21ba00dc04d007e007c00a800316c6238443c883b008621547578655045e08d4049827b119610fc4ab801b04262c4c024401b8006238400f8879107600fc46e804310aa013400a8b6314e63abc465843f12ae19541178235047630cc01088cf0126052c030801b118e0114024401b809a00fc00f801500062d8c47088791076010c42a8eaf0caa08bc2b18175003617fa030c9570006238403784eb118e007429e85f902420f441648a18809b0054049800311c2007c43c883b0086215413d8b630aae2b3c026864d005201841f5805902ca05242cf86a280c3000c5b18015159e013432680290a2e1774277404d802a2b3c2ab800311c2007c43c883b008621545b180930bc2178c21f8957009a017e02c802903b6012202ccea903a5) (ReplayFast.packedGroup 6 0xbc2948025092a00ac021853d0d6a1fb43da87fd0ee6027442a888b0002014c48080d110f218040068011157a04242c682ff1afe03c4437809b0051003600586b50fda1ff44808601000221e41ad853d0f6a02743b981af0c220034392875700662294033815309261e7c133828d10de012404780bf1afe026a019c00b0d6a1fcc3e287ed0a7a123c606879f04ce00cc208896b044a0632015c00f0dfa00ac01a8e208057002c42a80430a7a01742e5802f04ba1bf405280ad0efa131c45284df1046021c0378123025e0774032886f14ee0d2c1c8887912f20ab403981891b3202a4023801d052207c43bb87710f721c7c3998a0d092200aa056c00110f2019401b409d8016180c36d81fb0ad1019637e8064812b1dcc3f18ab9109900c6357827d017600c2032c06f025e361a02ec0a50a52009424a86b50fda215406788d68087003c467403581de01b4077804b17d21abc03d402f90aa010c052800f004a1ad43f687b50ee620ec0ab802f00ce222a017c00b0d6a1fb43da88cf1076055c4cd88dd145a17ac5dc87fd18ce000443c8c0f0fe61f1438c83b700ca184401a8915114a1dac0dc802f00ba107c047859880cb0424017805c806b002c3da8157177214f43fe8c67181e123c308879f006a1c9202ec6fd1afe1a0c342847f0959010e052800f0a52009424a8855160e22f435a8c5b0fda033c41a400f8012002c2c4802510aa003c47188c705c617e406a86b511161fb43f987eb0f6a1ff400087db1212294c36d887906c6010c226844f18ce093c5f586630ada20ec34b821d012a328c122886f0ed20ab468b878d01f20e72021c00b0012238c35a87ed000221e43fe8a530fd624243f987db0f6a125401c8529019e0b8c44585f90b12010c41d8ca310de099c02e80650cbd017639487d3044e1c8c550863e80872db40218c5a807b002c2fe84ff147100c65f084ae801f2d7c004800b118e2374471800f10aa009424a85290d6a1fb43da87fd0002033c607887911ae00c402e85eb10761b6c01e8a3880d7027433d403d98ce0132010c02110f100c632080bd02563274018803d0215003e463800f11ba2d7c004885500ba235c4718025092a14a435a80cf0fd9003e4638855004a20ec0ab800f18b604c4021c69707da2f44035400f80160024471883b0d6a1fb43fe8c0f0f6a319c30887250ee6055c007888b06b632ec147856b006b0fbc019400f80160024471883b0d6a1fb43da803511ae155c46e86410bd6178421487fd18ce303c30887290ede1fcc38c8157092a0edc0dc800b0d6a1fb43da87fd18ce303c30887130e861c943c487730086055c2a0800f0066036c035828f09261b5c05c40978242025a055c11705d2021c41140a780160d8c37c80dd17e100460618ac10021029600488e2814703bc259409786d6025a005c0090015028608b8854813f15140c089f10b9d025e18683d6801302240048b5e81230394041c0e90b1a031c014407b800e163466d8e6a80db336c00340098bfe002437a83d880b7027c174882302462d8403d40598d5e03bc68182a50965012e07784ae807b03cc0144009811200242ff403384d6244a015c2690926024200cc6ab1cee12cc20b81031401004607d80c71afd002601c80c9001200443578019093e23cc1f08b93011e00cc01484a10842067437f83a90055006600884a1093e002404786af015a356400c8bad01962e4c29989c717c2146401e841d021900f6357854f0346016405182c3057e12ac0964019815a002400884a1011e356400c802b808e01b404440198942269c24f808f0d5e09f468180cb07ca3374299801917c234dc5fb83cb075200f4163856080230224008800902aa2eb425084b9093e2e4c21080630af215f42b880a71b46052410186e68023031405684a1093e018c1f680110056241c2878a81070a080c025402b81620f3a008c0c5093e2bec25080a500b600ac008406d815a215444580b10fca044a004c0090111012e57d8cdd0bcd00262508047015a02cc0048a77026900260048e2101321b5404b401199a61082004c0c9011204cc03681550942127c00485050aa2183c5d683fd01d6007410185e701c603fa004c49f008e004405680a101660bbc3f687f30f6a1dcc3ed871900120d2c0758d111a6e10046bb8a81050e012c0d6885508c60a5c1338e8b10950026056849f0022028405986e70bd632dc00483e11a7e28cc355804b035a215444588c711ba020c41d406d815a02cc03684a1008e127c1fe80ab0696248453b88e8815701b40aa80ad0942269c05580ad14ee128402380b3026b21544458113826a21e2055c49f07fa2eb4441891d027a2304119811280db02b405982ef0fda1ed42508047093e01b41f680ab0dce0d2c5f882671096219c4348ae8826b0d345f8406d875e01b2099c0ad02aa128407789a70b1902b664580ac826327142b640cb88b6032a097c12317f1014e5fd890111c50126144808917e20a5c51187e504ce052c41d804910dd00b60168052825b0f24713401596d22ec400a88f281d303a400340fb818604ac57580fa825703842ae85e0808b2f842d586ab008903b62a88123024e0c34076836904ad03b609180ed01ae361c02a801c81db3acc01480f3000d02f62ab864b0255013e5f0804e80ab030c30580ed00aa038405e412b81d2))) (q (q (ReplayFast.packedGroup 5 0x1ff43e280330062001c026803d1076208c00580358d5e351a005c7c900120f7468588d70302002c1368094800f00e401280690d6a1fb43e4800901de001c21480411a1600d446b404181de16340618091023a049c020404580b201ca01dc313024603b4599836b00a9009600488dc803f1ca4392875102ba25c4388401d83122a5c15880750e99005621186608013022442a801500120ba408b8e0510461bf400480b303ba048c1d3847f0a71005604488eb0112215400480151c0a02cc37e805a802b022442a8009126a2f540048e0501660b2400a40098012007c4b14009803e01740048039004a011401d809302aa004c00e403b80ba007c033401d807621dc2d68cd7023e187400e857509050116012805d001200e400f81550b5a1ab42a78051020e2df402f8081016e108408c8b9e804b017401c8009004a011400f8154808b21dc2a7803b175e030201dc5ad0026014400d81070aea0182012c03900ba002400f8155129e1bf42d6801b00a21e9a00fc05d00720024012803b1932146c01185ad0d56153c08c8085008a12c400f81370ffe014c29a403b80ba16b409486ab0a9e253c0148daf047202d465f822b0076186c1ff8b5c807716b434380af0ec100962d686ab0a9e16ac012851b096603f404584711ab62df2012c8c10b5a1aac09482390b560f12004c0891c42012c012803900ba029442a888b06b61ad402187ed09fa1dcc44d803b0942011c004404b9c4200e4035805d0072012c2ff806300c901ae28d811b0dfa14d2032c1250dfa276c5d684a100520c3420e82550f3a0f4c04b8bf711ca01fa031c1250dfa01944ed8bad09420c3448e89a70685012e04488550042029201dc10f02210096044802500ba012c45284cb097a208c01d889a8097017401285ad0a9e00e40258036807721dc02884a116fa120c031803a80971aac2958607014500ae3e480f500550096012808900720174710804b094203bc03d806d000e01bc00d8cdb0aea01ac258407b809601ce077807a80df18740738d5a80db03bc241807a80d3008442a40419b0e00740ec804080cf16ec0aa8067175a368c028857501a5019e5d7815480bb003404440538cde14ca025c6af01de01b4025403180620e7c02984131089014e13e86af0d0202ec4f3400b8016027a026c00b0c21012600586088087002c37c4009801201a201ac00b148500ce0058a52805f002c480402b8016173a008c0070106038406b81e70021003646380390a52003c0128495014a003442a88cf11ba002c29e86b50fda1ff460787b50bf20354145899b0db6093c0a980df109a0132008c91d09d90036004800b014a) (ReplayFast.packedGroup 4 0xcc01780790bfa001c3928915152e1d3c47d815d030e106c6154001800a02c4004888b10aa02946bc87ed0ffa00bc685800110f2003401a8e20800f015c03880d91229001604480a51c42001416480b30142001c3558039007e021c0cd8101011e0e9c01487d10f96094420b8d75095e35dc013852f07a5001601b8855000e00e400780130d6a1fb400088790bfe0404002830d0015004e42a8039000e1ad43f68001002a21e2002c1230d56040400d812500260c34027801703b2008c1a28005019a14dc046401581de0062008cc9d0121002e0928010800f029442a8007016600e40558e20800f215471088cf007201a40058007064a00941db86b5007a1fb43f987eb0ffa1f6c38c87c5121200cc026801d107626dc4378187122a099c156878f01f20e743c88aab00fa00542c8401d8d6a1fb43fe804d00661fac48487f30f8a1dcc01e800d0ac606bc43782670092007441185ff024a00aa00ec267122a007400f402b892a06bc2b1809900220e4443787290e26099c3a8873b055a00b40c4815d13750046091831304ae006a005c8cf007203bc03480070d6a1fb4015883b10de002c1338e4f07220042015c6b50fda00e40778069001a002c01d8044801700241ee8d0b11ae15140154007919e01a426b8039001a009435a87ed0fe6)) (q (ReplayFast.packedGroup 2 0x1ff401785eb0002002444d800b1a1613f4008400d800a3814003800306b621bc1338c4a8017237443780f710f1001e00080051c0a00340828020800700144454001811200240028001000600342b180a510aa233c46e888b10de35e41ad82670fda1fcc3f587f500ee010c65680a70ffa1f6c3e289090e3a) (ReplayFast.packedGroup 1 0x4484df1046000464585fe8003022442a80a50002003408a4001801a001c001835b000a381435a80430fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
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
  intro h44 h52 h58 h59 h63 h64 h100 h105 h110 h122 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R (R Z1742 u66 66) u100 100),Z2770⟩,⟨⟨Z503,Z4095,Z503,Z503⟩,(R u121 Z1258 121),Z2051,Z2905⟩,⟨(R u71 Z721 71),Z1409,Z2339,(R Z3312 u127 127)⟩,⟨Z902,Z1525,(R Z2588 u122 122),Z3577⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4030,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1124 7),(R u44 (R u36 Z1804 36) 44),Z2794⟩,⟨⟨Z559,Z4127,Z559,Z559⟩,(R Z1317 u122 122),(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u121 Z2943 121)⟩,⟨Z781,Z1425,(R Z2429 u127 127),Z3372⟩,⟨Z939,Z1562,Z2641,Z3623⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4050,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,Z1889,Z2833⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,Z1371,(R u44 (R u36 Z2228 36) 44),(R Z3100 u122 122)⟩,⟨(R u65 Z832 65),(R Z1476 u125 125),(R u57 Z2496 57),Z3445⟩,⟨Z987,(R Z1613 u64 64),(R Z2694 u100 100),Z3786⟩⟩,⟨⟨⟨Z459,Z4069,Z459,Z459⟩,(R Z1212 u72 72),(R Z1952 u110 110),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),(R (R Z4166 u63 63) u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,Z2276,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z873,Z1499,Z2537,Z3515⟩,⟨Z1039,(R u65 Z1670 65),(R Z2747 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),Z1746,Z2781⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,Z1269,(R u57 Z2067 57),Z2909⟩,⟨(R u71 Z729 71),Z1413,Z2346,Z3317⟩,⟨Z913,Z1530,Z2594,Z3596⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4035,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1139 71),Z1852,Z2801⟩,⟨⟨(R Z576 u108 108),Z4133,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1321 u122 122),Z2170,(R u121 Z3029 121)⟩,⟨(R Z789 u72 72),Z1450,Z2435,Z3378⟩,⟨(R Z948 u67 67),Z1571,Z2645,Z3733⟩⟩,⟨⟨⟨Z424,Z4055,Z424,Z424⟩,(R Z1187 u8 8),(R Z1901 u69 69),Z2839⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,Z1375,(R u44 (R u36 Z2232 36) 44),(R u57 Z3110 57)⟩,⟨Z840,(R Z1480 u125 125),(R u57 Z2503 57),Z3472⟩,⟨Z999,Z1624,(R Z2699 u100 100),Z3803⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4073,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1223 57),(R u71 Z1991 71),Z2890⟩,⟨(R u70 Z673 70),Z1391,Z2300,(R (R Z3210 u110 110) u122 122)⟩,⟨Z880,Z1509,(R (R Z2563 u52 52) u58 58),Z3545⟩,⟨Z1048,(R u65 Z1682 65),(R Z2752 u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4019,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u70 Z1103 70),Z1760,Z2785⟩,⟨⟨(R Z521 u67 67),Z4115,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R u57 Z2924 57)⟩,⟨Z758,Z1417,Z2386,Z3321⟩,⟨Z925,Z1534,(R (R Z2619 u52 52) u59 59),Z3610⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4040,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z1869,Z2806⟩,⟨⟨Z580,(R (R Z4139 u63 63) u127 127),Z580,Z580⟩,(R Z1346 u59 59),(R (R Z2218 u105 105) u108 108),(R Z3050 u127 127)⟩,⟨(R u1 Z804 1),Z1457,(R (R Z2482 u108 108) u110 110),Z3385⟩,⟨Z952,(R Z1584 u127 127),Z2677,Z3763⟩⟩,⟨⟨⟨Z440,Z4060,Z440,Z440⟩,Z1194,(R u6 Z1925 6),(R Z2854 u127 127)⟩,⟨⟨(R u6 Z635 6),Z4158,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,(R u44 Z2236 44),(R u57 Z3123 57)⟩,⟨Z849,Z1486,(R u121 Z2519 121),Z3495⟩,⟨Z1004,Z1634,Z2722,Z3823⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4077,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2896⟩,⟨(R u7 Z694 7),Z1395,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3304⟩,⟨Z889,Z1513,Z2570,Z3563⟩,⟨Z1057,Z1699,Z2758,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4024,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),Z1789,Z2790⟩,⟨⟨Z527,Z4121,Z527,Z527⟩,Z1298,Z2122,(R u57 Z2928 57)⟩,⟨Z772,Z1421,Z2413,Z3335⟩,⟨Z931,Z1545,Z2626,Z3616⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4046,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),Z1881,Z2812⟩,⟨⟨(R Z601 u5 5),Z4145,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u44 Z2224 44),Z3085⟩,⟨(R u65 Z824 65),Z1465,(R (R Z2487 u108 108) u110 110),Z3415⟩,⟨(R Z977 u52 52),Z1589,Z2684,Z3780⟩⟩,⟨⟨⟨Z451,Z4064,Z451,Z451⟩,Z1202,(R u70 Z1941 70),Z2859⟩,⟨⟨(R u6 Z648 6),Z4162,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R u44 (R u36 Z2240 36) 44),(R (R Z3179 u58 58) u64 64)⟩,⟨Z863,Z1491,(R u121 Z2528 121),Z3508⟩,⟨Z1032,Z1638,Z2736,Z3828⟩⟩,⟨⟨⟨Z490,(R (R Z4089 u63 63) u127 127),Z490,Z490⟩,(R u121 Z1251 121),(R u71 Z2004 71),Z2901⟩,⟨(R u7 Z703 7),Z1405,Z2330,Z3308⟩,⟨(R Z896 u66 66),Z1518,Z2579,Z3570⟩,⟨(R u6 Z1071 6),Z1725,Z2764,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3877,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),(R (R Z1743 u66 66) u100 100),Z2771⟩,⟨⟨Z504,Z4096,Z504,Z504⟩,(R u121 Z1260 121),(R (R Z2059 u72 72) u100 100),Z2906⟩,⟨(R u71 Z723 71),Z1410,Z2341,(R Z3313 u127 127)⟩,⟨Z903,Z1526,(R Z2589 u122 122),Z3579⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4031 u63 63) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u36 Z1806 36),Z2796⟩,⟨⟨Z561,Z4129,Z561,Z561⟩,(R Z1318 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z784,Z1427,(R Z2431 u127 127),Z3373⟩,⟨Z942,Z1563,Z2642,Z3661⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4052,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1181,Z1892,Z2835⟩,⟨⟨Z616,Z4150,Z616,Z616⟩,Z1372,(R u44 Z2229 44),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u65 Z834 65),(R Z1477 u125 125),(R u57 Z2497 57),Z3446⟩,⟨Z992,Z1614,(R Z2696 u100 100),Z3787⟩⟩,⟨⟨⟨Z460,Z4070,Z460,Z460⟩,(R Z1213 u72 72),(R u7 Z1965 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),(R (R Z4167 u63 63) u127 127),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,Z2281,(R (R Z3206 u122 122) u125 125)⟩,⟨Z875,Z1500,Z2541,Z3517⟩,⟨Z1041,(R u65 Z1673 65),(R Z2748 u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4015,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1099 70),(R u36 Z1749 36),Z2782⟩,⟨⟨Z513,(R (R Z4101 u63 63) u127 127),Z513,Z513⟩,Z1274,(R u57 Z2070 57),Z2910⟩,⟨(R u71 Z730 71),Z1414,Z2348,Z3318⟩,⟨Z916,Z1531,(R (R Z2615 u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨Z368,Z4037,Z368,Z368⟩,(R u71 Z1142 71),Z1857,Z2802⟩,⟨⟨(R Z577 u108 108),Z4134,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1322,Z2214,(R u121 Z3039 121)⟩,⟨(R u1 Z795 1),Z1451,Z2469,Z3380⟩,⟨(R Z949 u67 67),Z1572,Z2646,Z3735⟩⟩,⟨⟨⟨Z431,Z4056,Z431,Z431⟩,Z1190,(R u6 Z1914 6),Z2844⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,(R u44 Z2233 44),(R u57 Z3111 57)⟩,⟨Z845,Z1481,(R u57 Z2505 57),Z3477⟩,⟨Z1000,Z1625,Z2700,Z3805⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4074,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1225 57),(R u71 Z1993 71),Z2891⟩,⟨(R u70 Z676 70),Z1392,Z2301,Z3301⟩,⟨Z882,Z1510,(R (R Z2565 u52 52) u58 58),Z3546⟩,⟨(R Z1051 u69 69),(R Z1687 u105 105),Z2753,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4021,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1105,Z1783,Z2786⟩,⟨⟨(R Z522 u67 67),Z4116,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨(R Z761 u8 8),Z1418,Z2409,Z3325⟩,⟨Z926,Z1535,Z2623,Z3613⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4041,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2807⟩,⟨⟨Z584,Z4140,Z584,Z584⟩,Z1351,(R (R Z2219 u105 105) u108 108),Z3052⟩,⟨(R u1 Z811 1),Z1459,(R (R Z2483 u108 108) u110 110),Z3386⟩,⟨(R Z973 u52 52),(R Z1585 u127 127),Z2678,Z3775⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4061,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1196,Z1926,(R Z2856 u127 127)⟩,⟨⟨(R u6 Z638 6),Z4159,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,(R u44 (R u36 Z2237 36) 44),(R u57 Z3124 57)⟩,⟨Z854,Z1487,(R u121 Z2522 121),Z3500⟩,⟨Z1022,Z1635,Z2729,Z3824⟩⟩,⟨⟨⟨Z474,Z4079,Z474,Z474⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2898⟩,⟨(R u7 Z697 7),Z1402,(R (R Z2326 u110 110) u125 125),Z3305⟩,⟨(R Z892 u66 66),Z1514,Z2571,Z3564⟩,⟨(R u6 Z1063 6),(R u36 Z1705 36),Z2760,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4025,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R (R Z1794 u67 67) u100 100),Z2791⟩,⟨⟨(R u44 Z531 44),(R (R Z4122 u63 63) u127 127),(R u44 Z531 44),(R u44 Z531 44)⟩,Z1307,Z2124,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z775,Z1422,Z2415,Z3337⟩,⟨Z933,Z1546,Z2629,Z3617⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4047 u63 63) u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),Z1883,Z2813⟩,⟨⟨(R Z602 u5 5),(R (R Z4146 u63 63) u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1366,(R u44 (R u36 Z2225 36) 44),Z3087⟩,⟨(R u65 Z826 65),Z1466,Z2488,Z3417⟩,⟨Z979,Z1608,Z2686,Z3782⟩⟩,⟨⟨⟨Z453,Z4066,Z453,Z453⟩,Z1204,(R u70 Z1944 70),Z2863⟩,⟨⟨(R u6 Z650 6),Z4163,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u44 (R u36 Z2241 36) 44),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z866 u2 2),Z1494,(R u121 Z2529 121),Z3509⟩,⟨Z1034,Z1639,Z2738,Z3829⟩⟩,⟨⟨⟨Z493,Z4091,Z493,Z493⟩,(R u121 Z1252 121),Z2013,Z2902⟩,⟨(R u71 Z714 71),Z1406,Z2332,Z3309⟩,⟨(R Z897 u66 66),Z1519,Z2580,Z3572⟩,⟨(R u6 Z1074 6),Z1727,Z2766,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),(R Z1744 u66 66),Z2776⟩,⟨⟨Z507,Z4097,Z507,Z507⟩,(R u121 Z1261 121),(R (R Z2060 u72 72) u100 100),Z2907⟩,⟨(R u71 Z726 71),Z1411,Z2343,(R Z3314 u127 127)⟩,⟨Z905,Z1528,(R Z2591 u122 122),Z3589⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u44 (R u36 Z1810 36) 44),Z2797⟩,⟨⟨Z565,(R (R Z4131 u63 63) u127 127),Z565,Z565⟩,(R Z1319 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u121 Z3027 121)⟩,⟨(R Z786 u72 72),Z1428,(R Z2432 u127 127),Z3375⟩,⟨(R Z945 u67 67),Z1565,Z2643,Z3677⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4053,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1184 u8 8),Z1895,Z2836⟩,⟨⟨Z619,Z4151,Z619,Z619⟩,Z1373,(R u44 Z2230 44),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u65 Z835 65),(R Z1478 u125 125),(R u57 Z2499 57),Z3469⟩,⟨Z995,Z1617,(R Z2697 u100 100),Z3789⟩⟩,⟨⟨⟨Z463,Z4071,Z463,Z463⟩,Z1216,(R u7 Z1968 7),Z2887⟩,⟨(R u70 Z667 70),Z1389,Z2283,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z876,Z1505,Z2548,Z3521⟩,⟨Z1043,(R u65 Z1676 65),(R Z2750 u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u70 Z1100 70),(R u36 Z1752 36),Z2783⟩,⟨⟨Z516,Z4113,Z516,Z516⟩,Z1277,(R u57 Z2072 57),Z2911⟩,⟨(R u71 Z732 71),Z1415,Z2351,Z3319⟩,⟨(R Z919 u3 3),Z1532,(R (R Z2616 u52 52) u59 59),Z3606⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4038,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),Z1860,Z2803⟩,⟨⟨(R Z578 u108 108),Z4135,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1344 u59 59),Z2215,(R u121 Z3040 121)⟩,⟨(R u1 Z798 1),Z1453,Z2470,Z3382⟩,⟨(R Z950 u67 67),(R Z1582 u127 127),Z2674,Z3746⟩⟩,⟨⟨⟨Z433,Z4058,Z433,Z433⟩,Z1191,(R u6 Z1920 6),Z2845⟩,⟨⟨(R Z628 u69 69),Z4156,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u44 (R u36 Z2234 36) 44),(R u57 Z3112 57)⟩,⟨Z846,Z1482,(R u57 Z2506 57),Z3488⟩,⟨Z1001,Z1626,Z2707,Z3806⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4075,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z2892⟩,⟨(R Z682 u110 110),Z1393,Z2317,Z3302⟩,⟨Z884,Z1511,(R (R Z2567 u52 52) u58 58),Z3547⟩,⟨(R Z1053 u69 69),Z1693,Z2754,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4022,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,Z1784,Z2787⟩,⟨⟨(R Z525 u67 67),Z4118,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1294 u58 58),Z2117,(R u57 Z2926 57)⟩,⟨Z768,Z1419,Z2410,Z3331⟩,⟨Z928,Z1539,Z2624,Z3614⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4043,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z1879,Z2809⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,Z1354,(R (R Z2220 u105 105) u108 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z814,Z1460,(R (R Z2484 u108 108) u110 110),Z3388⟩,⟨(R Z975 u52 52),(R Z1586 u127 127),Z2680,Z3776⟩⟩,⟨⟨⟨Z448,(R (R Z4062 u63 63) u127 127),Z448,Z448⟩,Z1198,(R u70 Z1935 70),(R Z2857 u127 127)⟩,⟨⟨(R u6 Z642 6),Z4160,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u44 (R u36 Z2238 36) 44),Z3158⟩,⟨Z856,Z1488,(R u121 Z2523 121),Z3501⟩,⟨(R Z1025 u5 5),Z1636,Z2732,Z3826⟩⟩,⟨⟨⟨Z480,Z4081,Z480,Z480⟩,(R u121 Z1246 121),(R u71 Z2002 71),Z2899⟩,⟨(R u7 Z700 7),Z1403,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3306⟩,⟨(R Z894 u66 66),Z1516,Z2573,Z3566⟩,⟨(R u6 Z1067 6),(R u36 Z1707 36),Z2761,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4027,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1120 7),(R (R Z1795 u67 67) u100 100),Z2792⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1309,(R Z2142 u58 58),(R u121 Z2936 121)⟩,⟨Z777,Z1423,Z2419,Z3339⟩,⟨Z935,(R Z1558 u63 63),Z2636,Z3619⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4048,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,Z1884,Z2818⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,Z1369,(R u44 Z2226 44),Z3096⟩,⟨(R u65 Z828 65),Z1468,(R u57 Z2490 57),Z3425⟩,⟨Z981,(R Z1609 u64 64),Z2688,Z3783⟩⟩,⟨⟨⟨Z454,Z4067,Z454,Z454⟩,Z1207,(R u70 Z1947 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z651 6),(R (R Z4164 u63 63) u127 127),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,(R u44 Z2242 44),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z868 u2 2),Z1496,(R u121 Z2531 121),Z3510⟩,⟨Z1035,Z1640,Z2742,Z3830⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4093,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u121 Z1255 121),(R u36 Z2028 36),Z2903⟩,⟨(R u71 Z717 71),Z1407,Z2335,Z3310⟩,⟨Z898,Z1522,Z2583,Z3574⟩,⟨(R u6 Z1076 6),Z1736,Z2767,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R (R Z1745 u66 66) u100 100),Z2780⟩,⟨⟨Z510,Z4099,Z510,Z510⟩,Z1263,(R (R Z2063 u72 72) u100 100),Z2908⟩,⟨(R u71 Z727 71),Z1412,Z2345,(R Z3315 u127 127)⟩,⟨Z907,Z1529,(R Z2592 u122 122),Z3591⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4033,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u36 Z1812 36),Z2800⟩,⟨⟨(R Z575 u108 108),Z4132,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1320 u122 122),(R (R (R Z2169 u108 108) u110 110) u122 122),(R u121 Z3028 121)⟩,⟨(R Z787 u72 72),Z1449,(R Z2433 u127 127),Z3376⟩,⟨(R Z947 u67 67),Z1566,Z2644,Z3713⟩⟩,⟨⟨⟨Z421,Z4054,Z421,Z421⟩,(R Z1186 u8 8),(R Z1900 u69 69),Z2838⟩,⟨⟨Z622,(R (R Z4152 u63 63) u127 127),Z622,Z622⟩,Z1374,(R u44 (R u36 Z2231 36) 44),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z837 65),(R Z1479 u125 125),(R u57 Z2502 57),Z3471⟩,⟨Z998,Z1623,(R Z2698 u100 100),Z3792⟩⟩,⟨⟨⟨Z466,Z4072,Z466,Z466⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z2888⟩,⟨(R u70 Z670 70),Z1390,Z2297,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z878,Z1508,(R (R Z2562 u52 52) u58 58),Z3524⟩,⟨Z1045,(R u65 Z1679 65),(R Z2751 u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4017,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1102 70),(R u36 Z1754 36),Z2784⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R Z1291 u58 58),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨Z739,Z1416,Z2383,Z3320⟩,⟨(R Z921 u3 3),Z1533,(R (R Z2618 u52 52) u59 59),Z3608⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4039,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),Z1866,Z2805⟩,⟨⟨(R Z579 u108 108),Z4138,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1345 u59 59),(R (R Z2217 u105 105) u108 108),(R u121 Z3041 121)⟩,⟨(R u1 Z802 1),Z1454,Z2471,Z3384⟩,⟨Z951,(R Z1583 u127 127),Z2675,Z3756⟩⟩,⟨⟨⟨Z437,Z4059,Z437,Z437⟩,Z1193,(R u6 Z1923 6),(R Z2853 u127 127)⟩,⟨⟨Z633,(R (R Z4157 u63 63) u127 127),Z633,Z633⟩,Z1378,(R u44 Z2235 44),(R u57 Z3122 57)⟩,⟨Z847,Z1485,(R u121 Z2516 121),Z3491⟩,⟨Z1003,Z1629,Z2721,Z3817⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4076 u63 63) u127 127),(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1229 57),(R u71 Z1997 71),Z2893⟩,⟨(R u7 Z691 7),Z1394,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3303⟩,⟨Z886,Z1512,Z2568,Z3550⟩,⟨(R Z1054 u69 69),(R u36 Z1696 36),Z2755,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z1786,Z2788⟩,⟨⟨(R Z526 u67 67),Z4120,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1295 u58 58),(R u44 Z2119 44),(R u57 Z2927 57)⟩,⟨Z769,Z1420,Z2412,Z3333⟩,⟨Z929,Z1540,Z2625,Z3615⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4045,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),Z1880,Z2810⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,Z1355,(R Z2222 u105 105),Z3083⟩,⟨(R u65 Z821 65),Z1462,(R Z2485 u110 110),Z3412⟩,⟨(R Z976 u52 52),Z1587,Z2682,Z3778⟩⟩,⟨⟨⟨Z450,Z4063,Z450,Z450⟩,Z1200,(R u70 Z1938 70),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z644 6),(R (R Z4161 u63 63) u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R u44 Z2239 44),Z3178⟩,⟨Z860,Z1490,(R u121 Z2525 121),Z3505⟩,⟨(R Z1027 u5 5),Z1637,Z2733,Z3827⟩⟩,⟨⟨⟨Z484,Z4087,Z484,Z484⟩,(R u121 Z1249 121),(R u71 Z2003 71),Z2900⟩,⟨(R u7 Z701 7),Z1404,(R (R Z2328 u105 105) u125 125),Z3307⟩,⟨(R Z895 u66 66),Z1517,Z2574,Z3568⟩,⟨(R u6 Z1069 6),Z1724,Z2762,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4029,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u36 Z1803 36),Z2793⟩,⟨⟨Z556,Z4125,Z556,Z556⟩,Z1312,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),(R u121 Z2938 121)⟩,⟨Z778,Z1424,Z2421,Z3341⟩,⟨Z937,Z1561,Z2638,Z3620⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4049,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1163,Z1886,(R Z2832 u63 63)⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1370,(R u44 Z2227 44),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u65 Z830 65),Z1471,(R u57 Z2493 57),Z3441⟩,⟨Z982,(R Z1610 u64 64),Z2691,Z3784⟩⟩,⟨⟨⟨Z457,Z4068,Z457,Z457⟩,(R Z1210 u72 72),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4165,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u44 (R u36 Z2243 36) 44),(R (R Z3184 u58 58) u64 64)⟩,⟨Z872,Z1497,(R u121 Z2532 121),Z3512⟩,⟨Z1037,Z1661,Z2745,Z3832⟩⟩,⟨⟨⟨Z501,Z4094,Z501,Z501⟩,(R u121 Z1257 121),Z2045,Z2904⟩,⟨(R u71 Z720 71),Z1408,Z2337,(R Z3311 u127 127)⟩,⟨Z900,Z1523,Z2586,Z3575⟩,⟨(R u70 Z1086 70),(R (R Z1741 u66 66) u100 100),Z2768,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
