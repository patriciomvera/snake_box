import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2472487 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 62129856929895) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 3277139) (lf 11745435815) (lf 11745435815)) (node (lf 106115557138589) (lf 128657491050586) (lf 106115557138589) (lf 106115557138589)) (lf 1126021967399051466)) (node (node (lf 1433745) (lf 811059) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 3416479) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 6510338129)) (node (node (lf 50031738707987) (lf 1157563659344150720) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497320592) (lf 14227767303) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622761) (lf 105564391079976) (lf 12416622761) (lf 12416622761)) (lf 1080987069898670224) (lf 61030076801099))) (node (node (node (lf 1597603) (lf 132507192090855) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 3490145) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4362592303) (lf 131956831289446) (lf 4362592303) (lf 4362592303)) (lf 53332555767885)) (node (node (lf 1450129) (lf 16980599003) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 1089553) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 1153045214564941984)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466515) (lf 16912449543) (lf 1466515) (lf 1466515)) (lf 100344827939109294114947140) (lf 1071984270166999238)) (node (node (lf 6644129827) (lf 3506485) (lf 6644129827) (lf 6644129827)) (node (lf 11584834534455804051498) (lf 123157382692916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544200348022960848916) (lf 9224444023324234498250))) (node (node (node (lf 1368199) (lf 62129856946225) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 3359083) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 139103053766861)) (node (node (lf 1220629) (lf 139105067180253) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 14630469637) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 14832345243) (lf 3522835) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 14630469649) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449747535) (lf 66528037642341)) (node (node (lf 55528894275619) (lf 3440961) (lf 55528894275619) (lf 55528894275619)) (node (lf 9224227824150620029082) (lf 136351925076026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510256153) (lf 68727060930661))) (node (node (node (lf 1679505) (lf 132507191877809) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 106115288670369) (lf 6510338127)) (node (node (lf 954848892909928580) (lf 25636356158) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62126769446953) (lf 139271) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3277089) (lf 10805829787) (lf 10805829787)) (node (lf 101167016493206) (lf 11274616856) (lf 101167016493206) (lf 101167016493206)) (lf 16040714439) (lf 136905372803301)) (node (node (lf 125906229469349) (lf 3457353) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311917) (lf 15435874376) (lf 68723839311917) (lf 68723839311917)) (lf 52233044189211) (lf 139104127639757)))) (node (node (node (node (lf 286739) (lf 62129856897103) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3277145) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100905971885) (lf 125359358771296) (lf 139100905971885) (lf 139100905971885)) (lf 1126020867820175514)) (node (node (lf 1695879) (lf 2056371) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 3539325) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 53332555735073)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 15033171975) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 123708011454623) (lf 3522861) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711622825) (lf 123156577386536) (lf 16711622825) (lf 16711622825)) (lf 5704933395) (lf 13355938164705535475754))) (node (node (node (lf 172037) (lf 132507192058031) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 3260771) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11732417495893935505438) (lf 136355146301546) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 68725987057693)) (node (node (lf 3422724115) (lf 16846119099) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 11274616837) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 1859683)) (node (node (lf 4093878299) (lf 3195149) (lf 4093878299) (lf 4093878299)) (node (lf 31339638579237) (lf 11274616849) (lf 31339638579237) (lf 31339638579237)) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 12013838499) (lf 3391803) (lf 12013838499) (lf 12013838499)) (node (lf 11584834533905444192282) (lf 131953475846196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14295793812) (lf 9224435015574619766954))) (node (node (node (lf 79174032212100) (lf 13577312605488510992464) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438613270563) (lf 3309933) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238511067168) (lf 123709890928797)) (node (node (lf 46731190509587) (lf 141304224653501) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 15301640197) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 12684861589) (lf 3277077) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 15301640209) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 66527500738601)) (node (node (lf 55528894341157) (lf 3424579) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 119859653066816) (lf 1548349) (lf 1548349)) (lf 8120967241) (lf 68727060930605))) (node (node (node (lf 1679533) (lf 141303419347153) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 3252619) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 12913153249393756454942)) (node (node (lf 10671546515) (lf 141304224751857) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645356941328) (lf 196615) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 50033081278531) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3309861) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542185) (lf 589848) (lf 35737953542185) (lf 35737953542185)) (lf 62127843434569) (lf 1117024664621465828)) (node (node (lf 8412526037914533249156) (lf 3244363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95507501207548606221221916) (lf 16912449608) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52232909905947) (lf 132507057823917)))) (node (node (node (node (lf 1204357) (lf 7449960551) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 3391835) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401697948) (lf 136354475212896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332555817037)) (node (node (lf 927837191354318982) (lf 206716307046456) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 3441023) (lf 11611234469) (lf 11611234469)) (lf 1017924579749298371) (lf 123710025212065)) (node (node (lf 120409073885339) (lf 3260675) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840787) (lf 15435874311) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 128108608643239)) (node (node (lf 1335331) (lf 3309873) (lf 1335331) (lf 1335331)) (node (lf 136902151184553) (lf 131952670539816) (lf 136902151184553) (lf 136902151184553)) (lf 1744981) (lf 138004750246123))) (node (node (node (lf 1220741) (lf 1080995317913796782) (lf 1220741) (lf 1220741)) (node (lf 128104984289447) (lf 3457381) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575599) (lf 138555109113976) (lf 12953575599) (lf 12953575599)) (lf 105181121531399715324264476)) (node (node (lf 82814444134824463330082835) (lf 208915598770268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 12482723845) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 6778806307)) (node (node (lf 6241394717) (lf 3326221) (lf 6241394717) (lf 6241394717)) (node (lf 11363446580124630417428) (lf 12482723857) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 15235080355) (lf 3309885) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648923) (lf 12482838586) (lf 103916399648923) (lf 103916399648923)) (lf 1818822) (lf 68727060930667))) (node (node (node (lf 368645) (lf 13577312605488242360368) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 3309935) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 1153060609606910140) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 15704342533) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 8634112179769926238370)) (node (node (lf 1302559) (lf 3162395) (lf 1302559) (lf 1302559)) (node (lf 12819308711) (lf 15704342545) (lf 12819308711) (lf 12819308711)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 95119098552483) (lf 3227973) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504365) (lf 128655746220096) (lf 33539064504365) (lf 33539064504365)) (lf 1549304248956256328) (lf 110016824881924623630434348))) (node (node (node (lf 647185) (lf 132506789224625) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 15101321423)) (node (node (lf 1677893641) (lf 141304224686273) (lf 1677893641) (lf 1677893641)) (node (lf 132503030849705) (lf 12080021511) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3309863) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 15301640216) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192777) (lf 1117024664621465768)) (node (node (lf 56627600613411) (lf 3490125) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187741) (lf 126458065109076) (lf 106115557187741) (lf 106115557187741)) (lf 12765561280206010400794) (lf 139104127590573)))) (node (node (node (node (lf 1335431) (lf 7449960495) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 3342685) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (lf 68725718605909)) (node (node (lf 401425) (lf 17181909176) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 57349) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 141302345474257)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148170915) (lf 16107044871) (lf 12148170915) (lf 12148170915)) (lf 7315529805) (lf 131407143526599)) (node (node (lf 2886000675) (lf 3375413) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399003) (lf 105565196386356) (lf 34638710399003) (lf 34638710399003)) (lf 6241820741) (lf 138004616011947))) (node (node (node (lf 319495) (lf 1076488969238724782) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 3408231) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299262110) (lf 123709890977949)) (node (node (lf 10403111059) (lf 1711436585126035516) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 589829) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 7181459523)) (node (node (lf 85837127663781805736280084) (lf 3260687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99517816152213) (lf 589841) (lf 99517816152213) (lf 99517816152213)) (lf 1695823) (lf 62129454243881)) (node (node (lf 1351717) (lf 3309887) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (lf 14899789974) (lf 59930565189709))) (node (node (node (lf 630829) (lf 141303419363561) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 3441009) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 9298167940976408625308)) (node (node (lf 117108525670547) (lf 1153060608667254972) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 16643981317) (lf 62126769446959) (lf 62126769446959)) (lf 5436416069) (lf 57731139018789)) (node (node (lf 4228112411) (lf 3490077) (lf 4228112411) (lf 4228112411)) (node (lf 12013854871) (lf 16643981329) (lf 12013854871) (lf 12013854871)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 125905692565667) (lf 3227975) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 14227767368) (lf 68723570860061) (lf 68723570860061)) (lf 12691900407449651839000) (lf 132507057873069))) (node (node (node (lf 647199) (lf 9445818464107209818288) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 3187075) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 32437673631771) (lf 141303956119745) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 12885426183) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023577) (lf 16643981336) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353743) (lf 61030211084363)) (node (node (lf 10847144907794593103878) (lf 3211601) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139100906021045) (lf 138552693194836) (lf 139100906021045) (lf 139100906021045)) (lf 122610379350171) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548869) (lf 7584211051) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 3391829) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472885) (lf 131956025983066) (lf 139101174472885) (lf 139101174472885)) (lf 999920078253801626)) (node (node (lf 1695889) (lf 679987) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 3441021) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 6510338081)) (node (node (lf 10404224882845128286226) (lf 1157563658807279808) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497287824) (lf 14228185172) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314800843) (lf 1892455)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622837) (lf 11274879016) (lf 16711622837) (lf 16711622837)) (lf 1080987069898653840) (lf 61030076801067))) (node (node (node (lf 873787397950718084) (lf 132507192090831) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 3514795) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4362592287) (lf 136354877866086) (lf 4362592287) (lf 4362592287)) (lf 68725987057749)) (node (node (lf 1712273) (lf 16980598971) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 1187973) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 12550824099) (lf 16912539772) (lf 12550824099) (lf 12550824099)) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 87650737709102135901454371) (lf 3522869) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455804051482) (lf 125356405981236) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510330671253) (lf 9224444023324234498218))) (node (node (node (lf 1630343) (lf 62129856913489) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 3391851) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96716463925156082222497824) (lf 139103053766813)) (node (node (lf 29138736029715) (lf 139105067180221) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 14630821978) (lf 11745452199) (lf 11745452199)) (lf 56630151012419) (lf 15369789635)) (node (node (lf 10805813397) (lf 3178773) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 14630920282) (lf 846777897163571348) (lf 846777897163571348)) (lf 5302214727) (lf 62129454227529)) (node (node (lf 29140078370853) (lf 3473729) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150619963546) (lf 138550948364346) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8120868937) (lf 62129722662989))) (node (node (node (lf 1417349) (lf 141303419347177) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695649) (lf 6510338079)) (node (node (lf 954862087049461892) (lf 210014103650366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 91880723694654925561987088) (lf 1187847) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 50032947060803) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3359011) (lf 10805829783) (lf 10805829783)) (node (lf 104465954029718) (lf 12080021528) (lf 104465954029718) (lf 104465954029718)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 125906229502117) (lf 3490121) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311901) (lf 15704342600) (lf 68723839311901) (lf 68723839311901)) (lf 51133398278219) (lf 139104127639725)))) (node (node (node (node (lf 548883) (lf 62129856897071) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 3293529) (lf 15503515811) (lf 15503515811)) (node (lf 139100905971869) (lf 126458870415456) (lf 139100905971869) (lf 139100905971869)) (lf 1126021967331803290)) (node (node (lf 1433759) (lf 1859763) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 3359103) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3195139) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 15033491552) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 13208364209916567142438)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288703145) (lf 125355600674856) (lf 106115288703145) (lf 106115288703145)) (lf 6107586627) (lf 13355938164705535279146))) (node (node (node (lf 303109) (lf 131407411994831) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 3375461) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953575611) (lf 138554169589866) (lf 12953575611) (lf 12953575611)) (lf 68725718556749)) (node (node (lf 5570207763) (lf 1135045110511911098) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 11275378728) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 33538661834789) (lf 11275477032) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 1908841)) (node (node (lf 15235063971) (lf 3440955) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559979) (lf 136351522422836) (lf 105016045559979) (lf 105016045559979)) (lf 120960574849172) (lf 9224444022773874507946))) (node (node (node (lf 237585) (lf 13577312605488510992432) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 3342701) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 139103322218701)) (node (node (lf 46732801122323) (lf 141304224522429) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 15301910628) (lf 16040452263) (lf 16040452263)) (lf 15503777987) (lf 15504007331)) (node (node (lf 14832345237) (lf 3293461) (lf 14832345237) (lf 14832345237)) (node (lf 12819308723) (lf 15302008932) (lf 12819308723) (lf 12819308723)) (lf 7449731143) (lf 57731139051561)) (node (node (lf 88253503491431971867082756) (lf 3490115) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026805) (lf 123158187999296) (lf 35738222026805) (lf 35738222026805)) (lf 6510157849) (lf 68726792429645))) (node (node (node (lf 918828892453732484) (lf 132507057660081) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 3375481) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 15101321435)) (node (node (lf 1237139) (lf 141304224751841) (lf 1237139) (lf 1237139)) (node (lf 106114751783085) (lf 1105944) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3162407) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542169) (lf 14227767320) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192783) (lf 9150666052579048063144)) (node (node (lf 8412526040113556504708) (lf 3293515) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95509714830349899919622172) (lf 119860995244116) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12765570287955625001034) (lf 139104396091597)))) (node (node (node (node (lf 1335429) (lf 61030076833871) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 3440987) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808194401632412) (lf 138553498501216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 68725987057755)) (node (node (lf 1187857) (lf 141303956185273) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 3473791) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3293443) (lf 102815008776339) (lf 102815008776339)) (node (lf 11289668610479358230546) (lf 15436144742) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241755211) (lf 131407277777095)) (node (node (lf 2617548835) (lf 3326257) (lf 2617548835) (lf 2617548835)) (node (lf 1116998273120764072) (lf 136350717116456) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5704933397) (lf 131407546245323))) (node (node (node (lf 1351813) (lf 8855513644349823500462) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 3506533) (lf 128105521160359) (lf 128105521160359)) (lf 12953575583) (lf 123709890978005)) (node (node (lf 10134659219) (lf 208915598770236) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 12483338298) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 7181492323)) (node (node (lf 4093878293) (lf 3162383) (lf 4093878293) (lf 4093878293)) (node (lf 11363464594523139899412) (lf 12483436602) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 12013887651) (lf 3162431) (lf 12013887651) (lf 12013887651)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 14899789974) (lf 62129722712141))) (node (node (node (lf 630789) (lf 13577312604388730732592) (lf 630789) (lf 630789)) (node (lf 10994736874783114616866) (lf 3342703) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 8265136760400524181660)) (node (node (lf 46732801187861) (lf 1153060609606779068) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 15704563818) (lf 26941189365801) (lf 26941189365801)) (lf 4899528773) (lf 1876069)) (node (node (lf 2214846491) (lf 3195163) (lf 2214846491) (lf 2214846491)) (node (lf 12819308695) (lf 15704662122) (lf 12819308695) (lf 12819308695)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 99517145063587) (lf 3342661) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 131954281152576) (lf 33539064504349) (lf 33539064504349)) (lf 1549291054011318296) (lf 132507057873125))) (node (node (node (lf 253959) (lf 9445818464107210014928) (lf 253959) (lf 253959)) (node (lf 1053944578930204834) (lf 3473785) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 15101321375)) (node (node (lf 3825410069) (lf 141304224555201) (lf 3825410069) (lf 3825410069)) (node (lf 132504104607919) (lf 12080701492) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3375401) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119897) (lf 15435874328) (lf 66524279119897) (lf 66524279119897)) (lf 101553310987325458780586000) (lf 1117024664621449384)) (node (node (lf 56628003282983) (lf 3359055) (lf 56628003282983) (lf 56628003282983)) (node (lf 139101174472891) (lf 128657088397396) (lf 139101174472891) (lf 139101174472891)) (lf 12765570287405265141786) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597575) (lf 7449927759) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 3318163) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244527) (lf 136354743648356) (lf 35738356244527) (lf 35738356244527)) (lf 51133398294557)) (node (node (lf 663569) (lf 16712007864) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 1105925) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 123709890896033)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148170899) (lf 16107233392) (lf 12148170899) (lf 12148170899)) (lf 6241755205) (lf 131407143526567)) (node (node (lf 3422871587) (lf 3391797) (lf 3422871587) (lf 3422871587)) (node (lf 33539064487979) (lf 12080185396) (lf 33539064487979) (lf 33539064487979)) (lf 6241820693) (lf 130307900137643))) (node (node (node (lf 581639) (lf 1974385) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 3424615) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 121510733455565)) (node (node (lf 12013723795) (lf 141304224768237) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1089608) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 7181459491)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 1187912) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 66527500755017)) (node (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (node (lf 102816351084699) (lf 126456320278586) (lf 102816351084699) (lf 102816351084699)) (lf 14899789974) (lf 59930565189677))) (node (node (node (lf 9887797121271134814212) (lf 132507192074449) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 3457393) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 1826911)) (node (node (lf 117110136283283) (lf 7449862207) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 16644087928) (lf 35737416605737) (lf 35737416605737)) (lf 44535120437257) (lf 13134568226422340206660)) (node (node (lf 6375596059) (lf 3522845) (lf 6375596059) (lf 6375596059)) (node (lf 12819161239) (lf 16644186232) (lf 12819161239) (lf 12819161239)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 125906229436579) (lf 3342663) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221977645) (lf 14630469704) (lf 35738221977645) (lf 35738221977645)) (lf 1794139) (lf 139104127639781))) (node (node (node (lf 647215) (lf 9445818464106941382832) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 1843297)) (node (node (lf 50031738724379) (lf 141303419248833) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607913) (lf 12886007872) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 53330676293663) (lf 3506473) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279021593) (lf 16912449560) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 61030211084331)) (node (node (lf 96218610196643) (lf 3342673) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100906021037) (lf 123159932829786) (lf 139100906021037) (lf 139100906021037)) (lf 138003542139083) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 286727) (lf 62129856929839) (lf 286727) (lf 286727)) (node (lf 15503532199) (lf 3424597) (lf 15503532199) (lf 15503532199)) (node (lf 139101174472877) (lf 136354072559706) (lf 139101174472877) (lf 139101174472877)) (lf 1126021967399051418)) (node (node (lf 1302663) (lf 203416228479026) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 3473789) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 6510321745)) (node (node (lf 10404368998033204142098) (lf 1157561459784024256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827363070096) (lf 14630469639) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 87045020344130017658339344) (lf 3260715) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953526441) (lf 116559507521576) (lf 12953526441) (lf 12953526441)) (lf 6107603027) (lf 58830516477995))) (node (node (node (lf 1089541) (lf 132507192090799) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 3162467) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4228341807) (lf 138553901154406) (lf 4228341807) (lf 4228341807)) (lf 53332555767837)) (node (node (lf 1204243) (lf 16846250203) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 196613) (lf 1433647) (lf 1433647)) (lf 97926681079912863791333380) (lf 1153045214564843680)) (node (node (lf 2214830107) (lf 3227913) (lf 2214830107) (lf 2214830107)) (node (lf 12550824083) (lf 196625) (lf 12550824083) (lf 12550824083)) (lf 13758980293) (lf 1044962122311188646)) (node (node (lf 11208532131) (lf 3211577) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455803985946) (lf 126455917625396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14765695172) (lf 8781713157805590528170))) (node (node (node (lf 40134926082057) (lf 62129722695761) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 3441003) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 123709890928845)) (node (node (lf 46730922074131) (lf 139105067049149) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 15033171973) (lf 12819226795) (lf 12819226795)) (lf 12027628456416746422278) (lf 15369789603)) (node (node (lf 12684894365) (lf 3195157) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 15033171985) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989323) (lf 62129454227497)) (node (node (lf 55528357437477) (lf 3522881) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224218816401005428890) (lf 12885491776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 5704851481) (lf 62129722662957))) (node (node (node (lf 1417373) (lf 132507057856721) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 6376087631)) (node (node (lf 954862087519248516) (lf 210014103650366) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494582086001678942224) (lf 1105937) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829040083011) (lf 130307766132963)) (node (node (lf 12819112095) (lf 3457315) (lf 12819112095) (lf 12819112095)) (node (lf 104465551376534) (lf 12482723864) (lf 104465551376534) (lf 104465551376534)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 6641602578041397330052) (lf 3162443) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 16107044936) (lf 68723570810925) (lf 68723570810925)) (lf 51133398278171) (lf 139104396091621)))) (node (node (node (node (lf 548899) (lf 7584211023) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 3342681) (lf 15503581351) (lf 15503581351)) (node (lf 7084401006900703232156) (lf 128657893703776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1810525)) (node (node (lf 1695903) (lf 16779067570) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 3383707) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235342531) (lf 123710025212113)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 15301640199) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 864779649745649808) (lf 3211569) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136902151184565) (lf 126455112319016) (lf 136902151184565) (lf 136902151184565)) (lf 6107586579) (lf 13355929156955920744490))) (node (node (node (lf 565253) (lf 131407411994799) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 3391845) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405487) (lf 136355548954736) (lf 106115691405487) (lf 106115691405487)) (lf 68725718556701)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 12080021509) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 2214830101) (lf 3260685) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608782372) (lf 12080021521) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 62129454243941)) (node (node (lf 11476983971) (lf 3522875) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 138550545711156) (lf 105016045559963) (lf 105016045559963)) (lf 120960574849172) (lf 1941613))) (node (node (node (lf 368657) (lf 111225344864161882050265136) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 3162479) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 29139004497941) (lf 139104127525053) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 15435874309) (lf 16040583343) (lf 16040583343)) (lf 15503843527) (lf 15772442819)) (node (node (lf 14832607389) (lf 3424537) (lf 14832607389) (lf 14832607389)) (node (lf 12416606375) (lf 15435874321) (lf 12416606375) (lf 12416606375)) (lf 7449862223) (lf 66528037642313)) (node (node (lf 88255274378863047984037892) (lf 3178821) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026781) (lf 125357211287616) (lf 35738222026781) (lf 35738222026781)) (lf 8120967193) (lf 68726792429613))) (node (node (node (lf 253969) (lf 141303419314385) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 3408249) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 1302679) (lf 141304224751809) (lf 1302679) (lf 1302679)) (node (lf 132503030849709) (lf 11274616839) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 130307497681061)) (node (node (lf 14966579355) (lf 3211559) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 14630469656) (lf 66524816023605) (lf 66524816023605)) (lf 62127843418185) (lf 1080992019110461608)) (node (node (lf 8412526040113757855876) (lf 3342667) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187765) (lf 123159530176596) (lf 106115557187765) (lf 106115557187765)) (lf 12765570287955625000986) (lf 139104396091565)))) (node (node (node (node (lf 1597573) (lf 61030076833839) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 3178845) (lf 31338833174565) (lf 31338833174565)) (node (lf 9298010295745849426076) (lf 126459138850916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332555816989)) (node (node (lf 139273) (lf 17181909224) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 3506559) (lf 15906218155) (lf 15906218155)) (lf 42336097181763) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3326211) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482931) (lf 15704342535) (lf 1482931) (lf 1482931)) (lf 7315497035) (lf 131407277777063)) (node (node (lf 2885984291) (lf 3227955) (lf 2885984291) (lf 2885984291)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (lf 51132995624981) (lf 131407546245291))) (node (node (node (lf 1613957) (lf 1080995317913600174) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 3539301) (lf 128104984289445) (lf 128104984289445)) (lf 12819325103) (lf 123709890977997)) (node (node (lf 10403094675) (lf 208915598639164) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 12885426181) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 6913024067)) (node (node (lf 6241361941) (lf 3211535) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608667668) (lf 12885426193) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 66528037642343)) (node (node (lf 15235113123) (lf 3211583) (lf 15235113123) (lf 15235113123)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (lf 1818774) (lf 62129722712109))) (node (node (node (lf 368669) (lf 141303419363565) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 3375473) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171377) (lf 9298167940976811278492)) (node (node (lf 83418980732527781374738436) (lf 9445872513899808129212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 16107044869) (lf 35737416622121) (lf 35737416622121)) (lf 5436416071) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 12416508055) (lf 16107044881) (lf 12416508055) (lf 12416508055)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 125905424130211) (lf 3162439) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860085) (lf 136352327729216) (lf 68723570860085) (lf 68723570860085)) (lf 1549304248150851608) (lf 139104396091627))) (node (node (node (lf 647175) (lf 9445818464107210014896) (lf 647175) (lf 647175)) (node (lf 1053944579064422562) (lf 3506553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 14967070927)) (node (node (lf 84626873552489231146975240) (lf 141303956250849) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 12482723847) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 1318945) (lf 3408169) (lf 1318945) (lf 1318945)) (node (lf 35737953443865) (lf 15704342552) (lf 35737953443865) (lf 35737953443865)) (lf 101553901283135817486237712) (lf 1925227)) (node (node (lf 56628003266595) (lf 3457359) (lf 56628003266595) (lf 56628003266595)) (node (lf 103916399665325) (lf 131955623329876) (lf 103916399665325) (lf 103916399665325)) (lf 122610379350219) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335443) (lf 7449927727) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 3342687) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244511) (lf 138553766936676) (lf 35738356244511) (lf 35738356244511)) (lf 68725718605901)) (node (node (lf 1187977) (lf 140754200363192) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 1089543) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 1153045214564942032)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532083) (lf 16643981319) (lf 1532083) (lf 1532083)) (lf 7315497029) (lf 127008828350631)) (node (node (lf 6644097059) (lf 3424565) (lf 6644097059) (lf 6644097059)) (node (lf 33539064487963) (lf 116560312827956) (lf 33539064487963) (lf 33539064487963)) (lf 5704818709) (lf 131407411765419))) (node (node (node (lf 1122439) (lf 62129856946281) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 139103053766869)) (node (node (lf 12013756563) (lf 141304224768221) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 14227767301) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 106993846205060452603936802)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 14227767313) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 66527500754985)) (node (node (lf 55528088969251) (lf 3375425) (lf 55528088969251) (lf 55528088969251)) (node (lf 7010609527555859234970) (lf 128655343566906) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6510256201) (lf 68726792478797))) (node (node (node (lf 1286289) (lf 132507192074417) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 117110136348821) (lf 25636487262) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 16912449541) (lf 62125695672361) (lf 62125695672361)) (lf 4899512329) (lf 13134568226422340206628)) (node (node (lf 4228112407) (lf 3178785) (lf 4228112407) (lf 4228112407)) (node (lf 104465954128038) (lf 16912449553) (lf 104465954128038) (lf 104465954128038)) (lf 16040714443) (lf 132506789404841)) (node (node (lf 99517413531813) (lf 3375433) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 15033172040) (lf 35738221977629) (lf 35738221977629)) (lf 52233044189267) (lf 130307900350669))) (node (node (node (lf 9961593105864873607174) (lf 9445818463007429755056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 3375485) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 6510338141)) (node (node (lf 32437673615379) (lf 1157563659344281824) (lf 32437673615379) (lf 32437673615379)) (node (lf 7084346957107568115856) (lf 589831) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 35736342732825) (lf 3522857) (lf 35736342732825) (lf 35736342732825)) (node (lf 11511308769138242289688) (lf 98967321215016) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1008921229322190992) (lf 59930565173323)) (node (node (lf 11342766243) (lf 3162451) (lf 11342766243) (lf 11342766243)) (node (lf 139100906021021) (lf 125358956118106) (lf 139100906021021) (lf 139100906021021)) (lf 138003676356811) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 548871) (lf 7584211047) (lf 548871) (lf 548871)) (node (lf 11745419427) (lf 3178841) (lf 11745419427) (lf 11745419427)) (node (lf 139101174472861) (lf 138553095848026) (lf 139101174472861) (lf 139101174472861)) (lf 9224371956933029609626)) (node (node (lf 1433735) (lf 2056419) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 3506557) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 6510321697)) (node (node (lf 87421711769747) (lf 3162371) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466419) (lf 14630838362) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 87046200935750735069642768) (lf 3309867) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 16711688377) (lf 119858042454056) (lf 16711688377) (lf 16711688377)) (lf 5704933443) (lf 13355938164705535475786))) (node (node (node (lf 73733) (lf 132507192058063) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 3228003) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228341791) (lf 131957099724906) (lf 4228341791) (lf 4228341791)) (lf 68725987057741)) (node (node (lf 1812111379) (lf 16846250171) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1089560) (lf 3288719403) (lf 3288719403)) (lf 97926681115943859833552900) (lf 1153045214430625952)) (node (node (lf 1946378261) (lf 3178765) (lf 1946378261) (lf 1946378261)) (node (lf 1482805) (lf 1187864) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 11476967587) (lf 3359035) (lf 11476967587) (lf 11476967587)) (node (lf 11584825526706189451290) (lf 128654940913716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14765695124) (lf 9224444023324234301610))) (node (node (node (lf 79791760533807327459983364) (lf 62129722499121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 3457387) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 139103322218709)) (node (node (lf 29139004465171) (lf 141304224653533) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 15033475168) (lf 16040452267) (lf 16040452267)) (lf 13893165251) (lf 15772475619)) (node (node (lf 14832378013) (lf 3227925) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 15033573472) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731147) (lf 66527500738633)) (node (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227823600260169882) (lf 116561118134336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8120868889) (lf 68727060930637))) (node (node (node (lf 1679517) (lf 132507057856689) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 6376087583)) (node (node (lf 1237015) (lf 210014103650366) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 1187975) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3227941) (lf 14966595743) (lf 14966595743)) (node (lf 1515577) (lf 12885426200) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 136905372803241)) (node (node (lf 8412490009117514285188) (lf 3195211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 16643981384) (lf 68723570810909) (lf 68723570810909)) (lf 52232909905995) (lf 132507057823949)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584210991) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 3359067) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401697964) (lf 131956428636256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332555817045)) (node (node (lf 1695919) (lf 2039929) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 3408255) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 141302345490653)) (node (node (lf 120407060603027) (lf 3227907) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 15301927012) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 128108608643271)) (node (node (lf 1008894837821505680) (lf 3244337) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 136901614280873) (lf 128654135607336) (lf 136901614280873) (lf 136901614280873)) (lf 12470404363979179180050) (lf 13355938164155175485482))) (node (node (node (lf 1122437) (lf 1080995317913796814) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 3424613) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405471) (lf 138554572243056) (lf 106115691405471) (lf 106115691405471)) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 68726792364093) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 12080685108) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 4093911069) (lf 3293453) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782356) (lf 12080783412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 66527500755045)) (node (node (lf 12013854883) (lf 3277117) (lf 12013854883) (lf 12013854883)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (lf 14966907031) (lf 62129722712165))) (node (node (node (lf 630801) (lf 13577312605488510795824) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 3285391) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 1153060609606910172) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 15436128358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035941177349128326) (lf 15772442787)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416606359) (lf 15436226662) (lf 12416606359) (lf 12416606359)) (lf 100949364644900102929465414) (lf 66528037642281)) (node (node (lf 88255274414894044026257412) (lf 3195205) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311931) (lf 126456722931776) (lf 68723839311931) (lf 68723839311931)) (lf 8120770585) (lf 110016382146554406048989228))) (node (node (node (lf 385041) (lf 141303419314353) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 3424633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 2214797333) (lf 141304224686305) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 11275395112) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 12819095703) (lf 3227943) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 15033171992) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192781) (lf 1117020816129425576)) (node (node (lf 1368103) (lf 3457357) (lf 1368103) (lf 1368103)) (node (lf 106115557187757) (lf 125358553464916) (lf 106115557187757) (lf 106115557187757)) (lf 12765570287955624935450) (lf 139104127590605)))) (node (node (node (node (lf 1204359) (lf 7449960527) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 3277149) (lf 31339370061863) (lf 31339370061863)) (node (lf 9298023808193998979228) (lf 128658162139236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 51133398294605)) (node (node (lf 270353) (lf 140754200363192) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 3539327) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550840499) (lf 15704580202) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 6644080675) (lf 3277107) (lf 6644080675) (lf 6644080675)) (node (lf 34638710399019) (lf 102266661453876) (lf 34638710399019) (lf 34638710399019)) (lf 46734814781461) (lf 130307900334251))) (node (node (node (lf 73735) (lf 1080995317645164718) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 3359079) (lf 128105521160357) (lf 128105521160357)) (lf 12819325087) (lf 139103322218715)) (node (node (lf 12013707411) (lf 1711436585126035516) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 12885991488) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740197) (lf 12886089792) (lf 101716973740197) (lf 101716973740197)) (lf 8707854109071898132676) (lf 62129454243913)) (node (node (lf 8338730055520019054755) (lf 3277119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (lf 1622166) (lf 68726792478821))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 10994736881380318601250) (lf 3408241) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 106115557171361) (lf 9298154428528259072156)) (node (node (lf 99516339626131) (lf 1139548160517701820) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688745) (lf 16107217008) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453641) (lf 55531981545509)) (node (node (lf 6375612447) (lf 3277083) (lf 6375612447) (lf 6375612447)) (node (lf 12819259543) (lf 16107315312) (lf 12819259543) (lf 12819259543)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 99517413499043) (lf 3211591) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 138551351017536) (lf 68723570860077) (lf 68723570860077)) (lf 1549304248956157976) (lf 132507057873101))) (node (node (node (lf 385055) (lf 8892402629997261095088) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 3539321) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 14967070879)) (node (node (lf 1269787) (lf 141303956250817) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 12483354682) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 35736342749209) (lf 3424553) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023593) (lf 16107044888) (lf 66524816023593) (lf 66524816023593)) (lf 123709085573325) (lf 61030211084387)) (node (node (lf 10846892702916925472774) (lf 3178833) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 103916399665309) (lf 136353669906516) (lf 103916399665309) (lf 103916399665309)) (lf 138003676373211) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597587) (lf 110620845065368920025317422) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 3375457) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592315) (lf 128658296356966) (lf 4362592315) (lf 4362592315)) (lf 68725718605853)) (node (node (lf 1319057) (lf 16980599019) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 1187845) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 1013431976714698912)) (node (node (lf 981886983952629915) (lf 3514795) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466531) (lf 16644104312) (lf 1466531) (lf 1466531)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 3422904355) (lf 3473717) (lf 3422904355) (lf 3422904355)) (node (lf 34638576115739) (lf 119858847760436) (lf 34638576115739) (lf 34638576115739)) (lf 51132995510293) (lf 129207851638955))) (node (node (node (lf 1237127) (lf 62129856946257) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 3539303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738222010417) (lf 121510733455517)) (node (node (lf 801725406134829203) (lf 141304224768189) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 14228168788) (lf 12819243183) (lf 12819243183)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 12684861595) (lf 3490067) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 14228267092) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 57731273269289)) (node (node (lf 29140078338083) (lf 3408193) (lf 29140078338083) (lf 29140078338083)) (node (lf 9224227824150620029098) (lf 131953878499386) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8120967253) (lf 68726792478765))) (node (node (node (lf 1417361) (lf 141303419363505) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 3539313) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 810733704834072708) (lf 25636487230) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446957) (lf 16912523388) (lf 62126769446957) (lf 62126769446957)) (lf 99135754491495030974873608) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3211553) (lf 6375858207) (lf 6375858207)) (node (lf 104465954128022) (lf 16912621692) (lf 104465954128022) (lf 104465954128022)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 125905692598437) (lf 3424585) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 15301640264) (lf 68723839311925) (lf 68723839311925)) (lf 52233044189259) (lf 130307900350637))) (node (node (node (lf 1302673) (lf 811091) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 3391869) (lf 7315234859) (lf 7315234859)) (lf 6644359235) (lf 53332690051153)) (node (node (lf 50031738740763) (lf 1157563659344281792) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 1105992) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526453) (lf 102265856147496) (lf 12953526453) (lf 12953526453)) (lf 1080978823360118928) (lf 59930565173291)) (node (node (lf 127004935774371) (lf 3227987) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557138605) (lf 126458467762266) (lf 106115557138605) (lf 106115557138605)) (lf 122610245001371) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2472487 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cea703c6ad0f5e1d0436d490b94f6242a702c57110062122638c18308952436486849b18e13196632807c9c071e3c3c4851509dd3806066832e9bff20445a94dfd90221c1a6fdc36d06120f2c1964df98cb618126fbc92700b537d620c88de988b31145374909893e1b6a483c909120d37ce1ef88b49be303441974def893e37b636d8deb988a28ba690c8a51a4137a6125824f0bda17ac07d810109da139c62c4de799d21b724f2c41f11c512de53c89e48823121c29284b6881f1044032840e9a2723c46f28cf50fd6344a6f2c8d311a219446a24d678af6359a6f1c205048533d62038cf49bc314bc29586f89bbf20a410487229bbb0e141ae4dd79bae376e32587ef119d375e68e8dd69bb3062c32686a09baf233c468864d19e9375664285069ba71d445f34dad899a36b26e8c5310961373e26587210b7620a441380ed0121373629884b69b7736ec6e5cdcb17061d145ef4dcb8ea21d0c5c54dbb9b7630626e0cdbd0fde1fc46e04dc99b8e1cac6e180a101462cec43e874b0fca2d2a6e3c72b006600d455d873f0e962b3c5658dc58d7e1bf26e1cdbd0fda1fac6e0cc6d00d636fe20388d29b7b233c468840518d936ee5f2874b172136e66db8be10e962e326dbc7310e662e0a6dac8a10cba30126d9c16302de11aa636c64318d9366e2638490948322e453e8923148229843c385e71109266e6cd899a9b6319c434e4daf94e622426c5c7ff11b9268e4d18d8b1121278652e89e09b5b209c3904dab84160d826d4cad10f6e2b226d3c29d00d536961b388989b47367c4584da186ce226a6cfcce114f936764038cb89b372a044ba4d998056009c39c8d9785c208aa6caccab1455364e5668cd5159126de03e84291272293c4db4d9183c21d8c37d4d8f8d8222326c6c1e10ec61b043e986fa9a9b14fc6a64d8b924229da6c4c2ef08c924f618b83ed0681245e03e89171279361e1ea83a29b0b35bc46e4d8391161e8a6c0c1190c1535fe24284ce9afb22944464d7b8706226a6bcc119078d35de3f3806a9aeb100c469497d924225f26b9c81b11b925de53889769ae323846b7cce1145535b616484389ad7359445a4cd5805a00ac66a4d698fd61fb40a1806a9acf1f9c43e4d458fd635126b2cc431339358e6218a049ac3201c6afc6ab0e09357635587089ab71aac403872d0e0d25e621589789ab308143914d57945a25d250fc8dd19c2287a6aac2c90121354e3ad88949aa30e0c44c4d4f9a9226fa6a6c54111b9352e1c688989a932a044cd4d399a7223726a3c66b0b6928b65408a2c9a8b1fb4035494f9446253a6a1cc3f100e32ea6a0ccc111bd34fe408870c9a7b30fc69dc91b14dd34e66718c3e9a6f262c4a8ca7912a134d6470854d11bd34ce03e8105126a254e53d89529a631f043968ca6996f32dc4cc4d2f91ba0ae42144979863a0d7a48ec979088a24744e14d2d8af221e2695c4af00d534a618a838306bd349e1e788b49a4b24744bc4d23910a26645468a609a4319d4281860a9a3f12a42d24d1d8fe201aa68dc75f1a330e4444b4d1792462a2c46e4d15834e09ba689c64f119d344645a8d0f94da34365408a7e9a1723e444a4d098ce616d2683c8a10c09341632e88e09a070c541bf835e99a7334c4bc4d018cb6238267fc7ff0e4533f6282860a99f718cc3024cf99242268a67bc39105f6090a67ac40500d533ce5368a8113360cc2678c31507020d82677c8ed1131280e5408a0299db0e3c44d4ceb8dbe33a6518899e99cf1acc672c8110e09338e5358ce1951a2a2a66fc7c1159133766558a6a99b729bc5388a5899b3184c45a4cd789821c1266ac6ab0dbd334e52e8a7299a315e43514ccf883e1112666ca6912dd332e1c3889699930e844d3c923134d331e18489e3805600a4198497b870e226248fc97b123e278a662c7db1987227c4684cc194e22a424ecca6913b132fe3598884997b12ec3824cbb94d632e64918a8b11bd31ee63d899a996f248c54588e0996b0c541c1836099671d6c658c8f5112932be4ab8985949e2612656c30907aa0cb2655ca8d146d32a624f86de994f1aac36e4ca587fe01aa651c585110932162938c8499430a9c1284c9f93ca29e44e64c9d8dfa1bec29987e900d5326e37e86fb0a6612c2645c5611915326613587aa992f1ab43d78788992b20843d54c938d5a1edc3c34c918d5a1edc6268787191f29f4646ca8d1481322e166809099131b2c0114c87946e2a344b94c858a52233a641c3b10c09320612d83c298ff1b144464c7d945a31ee5408a6c947b297451e4c499892003a63cc1b90dfd31de0a683c098eb04643024a31923a28c2639c6c7111931c6485800e98df1bfc37c876503c931b6320806a98d70ff46294c6986460c940114c678f461eac150852900d5319649a8c6380b63186486892898bf20043834c5d9212032c483c907001d316e36685050f513166007805b120e29e44934c578e821b7262ac9e514f227da629c7e30fc201aa628c31707da0f02627c7c1189b0f7c4594c4b893e2f72624c07d121629ec49a4c47926a01f2622c8b11887246c5414c418912121c3d04c3f8e6a224261ec2050e4930ee3a088909873076c18d8339004612b42d44c37974a1cd45d44c35986a306c611872d185930d661a8c150e6a306261ac72f0e823082619c031016a04f408d807f00d5) (ReplayFast.packedGroup 6 0x8c44688a716a61ab44018c970dba212c12381b905c206dc1028b2a924f246402e80610caa24dc5a58b5f0c1a028c04f86a516862b8c0498a9f112231145368a6f16ae2a0453888fb14fe2a4459b8df3116222d46938b2f0f9a1f2c3db83c907c62ccc02d8b53062e249c4538a791d2224cc46f88e10a9a199c03e881d18e62d3a728cd0f112124de728805d00c219545a18b5f1232183449b8b5b1d8f2cec761c5cf164d24de051809f0d4a23d447c85b5166e16c425d893692df10641ae493796ae3b0c59989371be63aa45978b53062e3b3249bca7d151a2a2c5ab8ae301260c747638b4f100e237c46e815f0842199403e893714d225bc7648b531d9b1b04765c8a711193b264038a8514ba291c5418a7114761ec43598d3f0f121c140cc873903ed3b1e18e808101061afc3ab888d1136229c1aa88350e453b163ab87229d87107c6938a7d151a2a2c46f87ff1006201c5a98b4f0d821d5c391835511353b0653f88b09ca3394459d4eb799c62242728c83316b639445a386470b862cfa748c41900fe017420f8b33063a0f0408e8e8b817216d2728c5c916b530e64018e911c8920ce4198b431232028c04f8eb716ae3a2c5a98c390e561d5c3b28b3b169e2cac4008eb9168e15c4760889916ae2cec2b8876516561cac32e88dd1526297452d885105c23942760c8ed166e197446e82e11d7f2a4c4288ebb94ba296a75cc8eb0d4930e6419891900be01745518ae700c2226c44a88bd118e23ac3298eb91d761afc39186fb111a08b40d78c3903c93aee57380831afe16c275ccae701061be435f86c3099e16c2745c08100be2a8c0418061113e1f6c36087a30f42141c010848704da31bc72dc317111920ce040805f00ba2a8c573808300c23ae44198e5b16b63a2c75f889f106e1d5c37c86fb112a3aec4758653095a141c44687a918d209b275fc081010620d2745c08101061f6c41a48338102020c36086bf1065396e72d86471d153af618d888c9d77020c0308021034e141c3d44eb99232028c04f8eb716b63a2c47786a49d6f1f9405180a111d21d8443e4eb5883e237a759c7af1d631ab436e4eaf926e01f2756c7550df13aae3ff88789443288c5104e979d2e2242754c7b111613a9e00f81191c5d323e64787889d4b29b461f4ea38a0a316c1dd860a9d431be438984909d3f06e436e4e9d8f5a1bea74dc38708d93a661ea88b4988b30ec3e08c449d2f1d3459d4e9591ba39843854e93995629f2748c8491d1f2a2c741ca8d14a9248e41b87a092370c5c1e049199d062d7c32d860d12362d6c48c83671cf22cdc49180a1013e11b423784190792238469ecd9f1169246648c8d3d16ae3a0c5af891b16b6196c30680a301422244395892310fa21ec3d687ff1d1b22c4739cd9f11b9248e48d8b5b0d1e3a2a48ccd3d16ae3a0c5af891b0cb6183405180a1013e020c03f8a6b14da248c48c8a8b14fe237447088b511621ffc20c83c90f5a21e434789010cf211942fc85f706fe2cbc1ea8e7316653a1e62288909a7b3a0c5af891b16b6196c3068ae715463a343478e8f06ce3a1c18a831d063e0c841a78b2f1666008c2db83d5099622d45a78d3d15053a1e1b38e91166e0dfc1c28b2f16561d3c4488a6b14da248c48c8a8b14fe237445a8e8707aa2cca748ce9112462a2c46e88e11d0e107c5994e9186ce29ac53e88911be61d3c597838116553a3e050809f1d1e22247488a8b124629f445a88b107921ec42378b53166e229c1e78b329d23028404f88dd11c23a1c20c8b3308da107c59b4e8f8142027c7478a7d14fe248c48c8a8b14da238420c846d166e2cec73c874d11213a3e050809f116a22c41e487c10f6211bc5a58b53166e1b046f9888d062a2cba746c91b16b63a2e5a385c91675246e593891b11321a3c5a38e898b962cea48dce8316be196c306808300fe017c02e838707060e2459b8417165e2cac1ef88b514fa2a0c491891b151628bc46e88e10ffe106420f8b33063a3a1c5ab8e8911ea19e42fc85f707813a2605180a1112a1cac3ad88790ec22d3c3d68e7516953a1e722880716a62d3c742c8a718e53a0e731808300fe18f432386789d03200435987049cff0c741df4e4d8976393273ec0c11ced39ee06d83469cf30de45934e77892616a273ac1c7194d399e7338b469ce70c741e04e7181460284474875b10f538267048b4a9cdf28ec48d8a9111b939b67338b3e9cd71d5c41b4e698f5a1b6a733c5bd1675399606883309cc72cfc59385c5167539865488e5f94e228ea72ec1c7065a33a46544e5b967e39662e18b3a9caf007400f86d099132b9c55186c9191139560e383349ca70b841144e51870e2cda727c2e1109539363ff87049c97028404e8e498712378a723cb571c8b200c46e4e438c7a1802720c6ad0f5e200c6c286dc9c7f0f2446b4e0d9c1a2d5a71ec38f112d38ee02d84ef096e249a71ccc7d0db938de4438e3584161ca2719c20b0e4938c6450863711a538be284860a9c5b107c68249c5952e111c490c921138938ae6218e109c53084c4254c43988628ba713c383062a0d02712c5711091388e2b888529c43028404e82050475387e1bf846e9c3b18342d54e1b893a1b6a70cc7b71171385e31188b09c2b23bc46c4e138306107c2234e118f6e22ca707c3c9068138363a18b3a9c172a4446f4e098e8e)) (q (ReplayFast.packedGroup 6 0x3a488c911001d243e487800e9f4b1cd439d8be499331b3c4538c989da31cb47684a678d5a299a78fc8a71e3d39763a58e5c9b2b1aac6ca4ea18d923a826e7c01b1b9d37264788dc89cb31cdc72c4dc391e2370a6c1c8a71b053c063558f009d4722947514d3f8d6634fa7d1c8a311a53c2e0218f0a9a331d9468c4f15863e3c5273ac7331ce9377e3658dde9bb323cc6ec42e781320b9a64ac6c719290b9604c82e485d302641744185812e06120c3c097030d035601480d485c7026417141cf8056073a0e5c02b0395073601581cc83ef00e40fb41f9807207e2262c03b0989129601684a4894700b425144a7805a129a2b9c09b0ae5011e01380468aeb026c2ba4c839112320a7a5c2911e953d3e4768f4e9e770e3449e4e4b87163cea6bfc0431afd374601a8dd09b9b1d7c7254583806a37322c0c0a30b01133e02184ce896b00d425a457f8146160a2bec0a30af90c16051857e81bf00c406f40e38062038a070c03101c10bfe05082fe85fb028417e430381420c0a0c6c0a10609012604f818c807b00f40244ca184f232820c7c09f031d322e0218c8a896300d425840e580620392180c0a1060107b601981ec841f01041074c5b914a316a259c035096512e601a84b883d700cc0f541e78066079a0f4c03303d1079601981e49e6f027c79b4ee78a4a3b9a208c03508213e8618e8f189f3f060c1b584469f3b053432c8f9b80d2105a7ccc5030c013e5e28187a89f2b23dc7984f93899a1ca265fce8f11bd298e5408a63197d3e463ea88d09f1f21d42ab887c89a313444244f4f91463d3a7c6c5030d8e20ac3d04f8b8ebe226a796c42b1e593e26395889a948f29745234f878cb61a7a7c2c67d11b93e0e3ca86fa9f031e6c3044f7f865a2676538899c94872a045214f7d827611a27b8cb6b1ed3173c5ec49359ee22fb2494cf6d102e01f449a8a7b12523da43df87bd00b53dee0b683c09ef31f5c3ec806a9eef314c4684f7584c60efa7b9cbf71ee317245ec4933926601f27b7c29504dd3db63148f6b87ce22d27b4c8b311620f9c1f2862700b53d9e33188e09ecb03341f3832e9ec704d4197492f80b6286c4974f619a7622427afc7b111653d763098bea9eb712ec2d84f239e4621227acce451b3e3aa27abc76511353d5679c88dc9ea719ac2d8490b9216003a630c2e300b631844c64d839b060efa4e8ca6913a13d46060832e939f29ec4e74f4f87e623427a6c7af17e53d2e0d381ea835f06bc0d683be9e933a3c4254f478c2622c27a2cd9f116529fe5408a7f11653d0e14883be9e83197479fc81111b93cf613583be9e77078449e4f398cb616c279bc1610276063a79ac247192d3cce3068ea89e5b0c741c28f2d12f13cc63b388969e5f1d9444b4e838f823c9251bce83146d3cb61c2835d03fa08045818b3f157e03b40758b6b0122008c26385b10ce22fb4795c5cb17b13ca626385b09e4f14042484f2590963c8e4598f219a1a295a78fc3c7077e04fc6334d778f5a214a3fac7e91aed1fce3f980690fe9275653c89d49e3b1b7437186af09453c6e45287a29e3308141ae4f178e8a393a78ac20b06c93c4e03380650fed3c4631e88d31c67181430082a1027e32140354d418d9638ca51dcd4114753c3e5c48c0f176e333e1708cce9e1b22a44464f0b886e322a784c6510c9e01aa22cc64b0c9a01aa228c45908a20d72783c06700d21032782c17308713c0e2b888010e6e1ec44244f018e5e224466e87089dff0d141a0814901c13bf65de83cf17a1326e64d8efb806a1bf277cc7671c793bde53188849deb075437d4d55808235526f2cde51de700c401a85a89de32ecc777cbb10b7a2eda651c7610e01299e24f8ca30db628c45334ee9838e3ba473a4eed8d561ab460f4eeb827e1822499ca7912653ba6674832c9dcf121c2844d958e0a365436d4ee5806205246a24ee3806200d42d54a4d94f22932770c30906593b7e3db88b09dbb0b844294a0594e228121ddc3bb11193b6e4248e0914ad3b664548e0c945f29c4517494d94e22532767cecf15253b5e47b8d529dab23dc6a5479f8f3e182a731c927151618cc7314ed38ec2226a768c7c11ac23a4c45849df94e2277a767ca3d0e0938be00f80b91c5d3b263cf83c69d8f201c4018b4f0d8e2d4a760c0bd02353a4645087db1d453a2635f8e71862a223272cc6ab0f822422706c31d111938265408ec0924f2464051809f00ba01844938b3f0ca6195c75c8e5916b537fe0e383309983338c46e4c899d6e2382493c9270c8e2a2e5a38e89164d29be050809f08323a6a52dc0a301421ffc43c8e710faa37fc5a74937910a23746608a64924f24dc5a589190146027c02e80610c1a2d7c32a86a5124e0d9c52d8b570f8222c45418a7114763b1c5ad88f914de2cdc2d8889b097635845a7875f16560dd45934a5b91f623d459b8e7916b5249e48c80a3013e017403086550d4a24dc4938a6f14b62d6a537cb4b11ea383252dc927126e3822493c9190146027c02e80610caa1a945af893716962a8c573860d124e2d6c47a88f90b6a2d5c59b85b10f8212ec4588a83150a29f453f8a7114ba2a345408a2f1476296c5238a8b137e35845a784cb14de12cc59985a9083e0f3c05988df088a322401187ff05c22cac3af8c6983fe1c8a537cb4b15462b9c03084cb096631a42d480b31912) (ReplayFast.packedGroup 6 0x172c5b0505f97c641762e58b74a0b71d5c81c90598b962dca82bc367072a0e1c5e583cb1e1d41561c38bc4a0a7309c2b88be2a0a31fc4360889f11a20a7414986ff0f461ea4256855d1ba9413e25b8df6a09b1d5c3b090390ae23082825c89906ce2254824c5a70b4a0304378832f07922362815c8e111ba107c8158e4510223082823c6bf178e2fd43f288750e461bec17c820b03c941165f98e4517e94106360889f0fb61e8446788d1190a410280ac8e1202a107c5e450438d82227c3ed88cf11a21be42989041829a194a81fc921152d40f63b086faa0770b841b48444a0731d5c5f0503795222a3c54b899d1352248481ac32f07463e7c2238125014e054c819c10501aa251c4aa49378d66204449b5031951e2372817c38717a540b65e28be315762cec801502ba056201c6138bd316ae2b5c801502b959e2d3c5e79003183d40a635f87570e41409e3a68b82a04b12b424850238d7e1be2810c5530af9407e5658b4b11c2237420f8bcd070e400c44b8c171c8a204460c875b1829407636e8c470f72318a80dc8e111ba205c3dc87bb07a64066213842518c9405e56d8b5b200630a280ac8dd1c8a2044601838717fe404e3ad8896a02322641c38b66a01f23747228811175240363ad8ba4a017040462c50099c8a2e42803c947125540163ad8c0aa007227c7fe86510c9e40066298cf511a127c65a1801b002e00644f84fff8612272a7fec89f119e234c2038c529ff7272c5474ff58d5e3fd27fcc41f196e2b9a7fbc953188d3fd63588c489fe7279c2784ff19fe20ddc1b68b7c9fe32e041b88b9895cf0f2c5734db59b6a30427f7c25d0f4d3fb62d484850b6d3fae608861318093fa65c0874517a53f9e1358f1e8ad715bc2b58c6498e32e245c08c7116c13f9606e840106853f8e5c485c917053f861bd804504553f7e0b3818e9fbb1fd40358fdb895e1bfa7ecc2c7059606da7ebc2090e513f561358f790f453f4e7bc87a09fa3023c2ad87ab154609b27e7c55f0ab612427e6c043007e16da7e5c1830d153f265bb8edd16c137f63598dfc9f8f20043c34fc582da046a7e1ceed1f831edc36d4fbf942227f47dec6ad0db53e9e7d38c270f6e306277dc0331df53eee5db8fb99762172c5b247138ac619e40458171106e1c4c2db4fb78d9e3ed618c888c9f671b344464faf9f5e3ec67d885c90b9e2dba7d8cbdd0b9a2da27d7cc1116f2172c5f34fad8d921c827d5c7450e9e306a7d4c319111a06ac1a04fa78f621f0460b4f4b95b62d6c0354ef78d8212b428285ab0f422a8c30487dd18653ba65c98bc117562c7c60d4ea79812370e2e68b7095032a046e188b09baf373c32a85a49b9f16a40a585a49b9303ac1af4dc391660f545d08613173d358614787a296473a6445887c117452c7e1ea87c115f62c6e6b288b2962f00fc0208362962718245838b0f80ce046a585c04300821ca2583c7a115461ff2581ca1b035a0d72546c1a715192bfe3a7889083671b043d186fb03662a3257dc1c719592bde3968b8c95e70d141a1829d03cd2bbe28284fd0bea2bae25985a495032a044584ae786120da40e3832c95cb0c7c1908a0e956714142484aa38f420a543d54a9b83060dd42254a8d85220792540cbb70c262ed253dc1c5194d29e63998ee894e31b246e74a6991423722532c8f31bad29864548ea694bb22846e14a4f8e5a3582011cad7004528a655f8a5c944f2adc5274a2595be28a2511cac7144d286e56d8a2494232b4c5114a0f9576286a505caaf142128065538a0e93ff2b3c50549fd959628024facaab13fd27ce55989fc93e32b0c4fa49bb954627ca048caa113e1009601289ba807b00cc7a5402f805e00f2023c095006e011a00dc01b0121006600c8090802f005c04840239636008a52ecb030045293e57d802294532c8c0114a279616008a512cb1f0045288e58b802294372bfc0114a1195e6008a507caeb0045282e589802294032c3c01149ff95de008a4fecaf7004527d6583802293e72b9c01149f195ca008a043c0870045021604280228087010c01140418082008a4ddca9b004502260448022807f00fc011405b9376016a007c9bb001d264e4dd899280fb286c03e49139436244a4f7ca1b141527ae50d89ea9297286c4a54995949e2652496ca4f1259245652789149223293c488498994d226224b1ca6912c524fe534893e921f29a4487496794d2259a4a3ca69128d2496534892493cf29ec4f3498194f626024a2ca7b12891af653c86bc92cb29e44b249b394f226ca4bfca7912fd25ae53c896a910b29c4442448394e2120a4e5ca811ded27265408a1093532a044d44997951a265a4adca8d12b524ee546893a938f2a34507428d938e0a3209cc9c7027102c64e380b0935b271c4d64959944625624a0ca23128124e651189389263288c498454f94ba153a290ca5d0a41068e52e81a2910b2994442499794c2221235eca250d79265651486bc9313289c35e458f9402163a4b2c9fd0b1d258e4ff858e8a9f27d42a7495b93e6153a290c9ef0a4125664f885208907272424149419396120a189c997062524fe4ca8312851b262414641a392ca068a49dc963034504e64ad81389273256409c40b1928202c2498c93f016101f649d807c925b24e403e405b9262016a495c92b00b52456496805a801f245400749139226))) (q (q (ReplayFast.packedGroup 6 0x2a444ce8309083e0f2c1b48f9f07463b841978447074211144f180fb020206ec0e1809705c20b5412989871306252c49780d50c2216142f588850902243c5868b1516321d84821500fa01e0c2444a88992036161449b85c116e21d5c5b95057979a1d5c5e7501b870e2f1a807ca9712422a4472f899d083e0f2c1b48f9f088a3b8410e82e1042637f444a8b710eae1d8461050059b4a071c548899d06120cc45a180d10b7a2da2795c5bd17892d0e7958b6a955f2e14555c5c116c125960688b60906720cc4b28c13158e2d1c5c48bfb18122e840e38309155630441b88749112229b46a48ae71796400c60686ad21212aae1848b89168e2b1c1ca8899112a0d9c5558c0d113e400c5e5841f15ce0f2c7fc89991a92269c67089bf07460e8446f8f0f0bd2091c3ff87d5132e1aa43d14aab8e560d9c1848b89038e1ab484889bf151e415c1ca841f0796237c787881120092596419896516fa2e8c5578b2f175a2e7c32e8b43174e227c8018b99083e238454b892115562eac3a48c8895572aac44c8367165e112422382e1079237945d44b4396fa2d0c83e500da11e272c661c58d121d322620f837719112d0e32e8899112a403c5488a2f1cbe330c5a1904a9987225439586ad1c821b7c5d4875b174a2e6c2698ce496871974807841f152e24845488e5f0e560d9c5b1818308920b841098ba91bfa4032555c18316c52596419830912ca2aac80d8371168630745a58acb17fa305c32e9003179a107c1e588e115222a5c4ce8d3b12420cb483b889096870dc43a4889114da35245738cc30cba2b0c5a18c071802400c5e44cc3838e0dc41848749112229b46a4832d14d6338447083991986301c84acd49066203044e485a72122183443f85ec9987071c1b88d49065a0f243a48cc2a0db2adc59b8bd1113e2344469865118a5330e6a483310182272451685a90b4e4244249860d10fe1b8c2f687ad1986300280fc7d100b6292a80dd01b183a2d2c5658bfd1836305c32e901f20062a5c5e68921083e0f2c7cf8b70a037406c32e8ac31686301c60090031792107c57383cb1a9226fc7cf8b6ca037406c831cbe9205f172c5bd501b9ff241b47fc9063205931c64bd8bd6955725945ca8b2b15562e1c5c7865d200630e65c0841f0796238454b89211f3e2d824b2c83312ca2e2c5c38c390e5622545c98747170530e632e8fe3172622646388b8d1aa62e0c5c887af0ae230e2638c3670d5a2bb45548309102224dc46e858d0b162a445478a971cbe42444908dfd0382242c4b6836703ee0e1c1548b81079631c24b2c83312ca301c60e865d20361cac3a488951861406e7fc8bd715ba2d74590901512f630c280ac1c70d5a0dc44488a6d14d628b46a48ce10dba406c77049658612259480a865b0cba2ff460286ad038e22542d888990e5612ec1b390911472295c6728bff1aa62f6c60187af1c0940564b290150e56225460d874b17cd40564b29095038e390484b8975151e3fe446e88112136205c4708425084e071c356909f133e266451889c70dba1b7c3dc87bb0ef200b4249909d0b4a2264306902f202a17bc6a980fb21432d345888c64a13f426c46e87ff11c2109421383091dc20cc41e880c1213a169c77985a9113219443278e631e1212cc2428fed0b6205c433c8555205e354c6a2887905f22f3a84ecb1d16b22f9c5bc807d008a2644173822aa12f259484a909721370d9c84cc36f11322de284bc1c70d5a0c24848509597be370e2e58b7092cb0c242c883711b8619745fe8ac116821ab40e38749112229b45168d4913961b7436f832d066202ac3dc87bb08ee0f4c4b28df69b87370c3a490938ea62f7a6e1c371061216444488a6d14d628b46a48ce111c223742138425102e370c5fe8b0516822f6c35681c7125a265c36f83310156125c2c74dc386e222445368d49139228b46e1837106121ab40e386dd065a1eb43bc83c90732236430685eea12328b46a486df1cfa0cc20d1ca6d034629ca847c6b9211b162c4e541a3947a0c2435989cb0b1a162c8458707102a3abc487824f0376068a845c1f303e23122844c3cb065d421e3a98890a10b2044660ccc11121420e69d908191221d4c5ee483390663eba83fcc310b922fa283ecbab20f717245cd50798e7a1cec5c15077843a111283ac6fd0df241ce14f81e4a0e32e4c81d8c2ca0df0b84222506da02e2f52835c5a511b212bc67a506987a241960e1832ca0b708ac114819303f120ce44a88990ec21d5c4198c0718262eb45ca8c2f184a197440388dd070e2a5c5eb8b7b12420f2c828c2e1153520ce44a87570ec21cac44c8ef31066196c2d884bb20a219745a38c0f181640ac4038c0d0d661c1451e8a9311be107c82bc387179541465a18c0317fe201c8158c010d661c1451e8a9311be107c1c38bc8a057227c3ed90511e12233a419c8950eae1d84395889910662df45d08ba9174a2e6c81588070ae22a4c75d885105c2412e1c38b98906722543ab8761113220cc82b903f205520ce184889906ce22543ab87610e563bcc8158a91151e2a5c4ce8e5f1352248482589e310663c24828905b20be204449b86b31bfa1c1401c84bb0b6216dc0b886790a72419420f83cb065e3b841d083a3088a064c1538447013202ac23e81531891419e2c6858b01fe3122832c89920aa418e2e59010a0c3) (ReplayFast.packedGroup 6 0xcc487590e894d31b4c5348dbaa1d31eb45488a2f21d216762ce86e2a1db2a444ce8ff70612278c0e390e921d71cac66550e995263aec87290e78b7a2aea872c7ad114235146e08b0d16923064871c84b10920b5c2b550e18f5a190c55b8c6d18a635143f88bd117a62f3435681c70e8a1b7286fc99d1fee0c244f1841f07963e7c2228ee1065e0e8c1d082d505b606ec065810512aa255c4c2825321ba2ba448750dd8b0e436e35c8884a1b303447cf90d79a9e0cba86ac6cf04c23c6a83fc3cb02f6111a7fbc30907a6034c1974833952e248454789a915222674184841f07960e8c1d0832f088a029c08282a71fed0b4e007883305a641fa869c01b002e0102868c32f024e0e8a867c7890a2a1e3a839c6fd0df2069483950cd92a6260412983a7014e0412865c981188d43260f7822298671afc3e98c32a1631ffc56f8e45102242c46178c2501b21afc3aa87230dfa082c2568040a1831b043ef86fea1632d7c56f8e45102230bc61290338fea407635f8c338eaa1bea169cc3305a62fda804c7c30ade21227d5c6ad0f721e22788c6ad103240726fcc1850d150b4e5c2837116022cf455f8b3f114237e432d86630cc20b4c7198a6d14ee31b45168d49135224847888bc7080a37044688bef0f5a1f8c0e3874920653c46184841f079642c2619c8a10c7a3b8c8048c3306e20da45ad8bd5202e38cc6e08a5d0cb6306c61681c71f563902619d009114218f446988cf05420f2477183952182391c32d8f110c0a1804030808316b630cc4d185ab1696431e3ed8ee69c8f4024450863d11a60f244678ee3072a431c86489a3219637043ed87e51c8e2d4a865c63d1dc62d2c8018a5d182e391460c49a3838e1d244d18ee0a19318f47718b5b202e29747228c2ca18f228431e88d3119e0a8420690c58292169a861c1c70dc54306450863d11a60f2418490bfa17a2a42804c8a10c7a234c1e488cf1dc60c241ca8b2b172638cc8048a91217a3fc47e2c40719ea321429986091f8a16aa804c63d1dc62cac719865b11c2107c5c0900314ba40245c750bd933a42ee19790b98182169a419c00f0bb620cc5ca90b7112a226485d90bd183a1d843ab8c2f184a201c46f841f217142f644c90b9083e2b9c1e58d49137e3e7c5bd50bba06a42e61c38bd6a16f0da485750b3985e201c6125035952e248454789a915222674184841f079640d2857c36f202140de2e58be89067228418485db10662cfc55f8b85167a2c046fc865b0cc61984719864118da369481b8bef1b821fc45e3841f079642cc85788df138226fc4ce89a9065e0e8c1d080a7024e42d61598d32a1670f2c1848a91151e2a5c4ce89a9124242c619783a3088a3e7c22380a7024a0b5406a89471d5d40de59f8abf1bf2196c7198c6d0c86190445090371382296454890af0f5a0a846298d4505362fcc5fa880311be3c5c20c8bc7070e119a857cabf167e23441e48cf505322f1c20f844511be0b843ff8bf510f240842d84e339142234c71988cea06f071c55f8b3f114228bc4ce8ee115ce0f245e388d111a629743d6864317ea314c3a290339d622fca6fccabf167e228418485db1bf22fbc6e08bc7083e0f2c1b4903711c1400605390329bf32afc59f88a1038e3fe45e38a5d17ea1d147208bf31ffa190432190009067228418483950c7a234c46782a1215201842d38833186637e2854c8a10c7a234c46782a11dc63c4485487db0fde01ac09f81490c1216ac856c55b1dcd42a6450863d11a6233c1508ee31e2242a40a4806b190a18247e2c0b51f8942a6150863d1dc622842d58533096601ac2438eea90670a841e48ee30b4e169444c80c1029214cc1b3840d00d60cbc5378cb6801f20cc00790a8a1570a740f250a997422e74853c5bd1735428e8518c10a14b33e453b9080a1472fb484fc5c317b942764108720801f20cc007909ba0862fb284bc8df20fb26b454b5077838e36941849069866241160688b6ea0872dbc2e28bdca0831d5c3b08c719816201c607400f90662abc0078c710cba16fc5f546258c4a1884631501586e24016184906898e316fc638459790fe165c36f4c71955e0dc45f58bf905a629b45358a2d1a92272467088e111ba107c8028c7117dd40163ff904117e64114722881117e21d548234c71883e2f1c5808b3d157a2afc59f8371038e1d24770901507920e645f9889f1ffa234430687ad0bda21fc36e42d391221d4c5ec400f85a62fe46038c310cba003c4708611883e31c2007c65d0c1e161456e8b2106122a445478a95152e22144e48a21124217042f585ed01f6040407f800f183a225444c90110ec20d9c20f83cb088a0b8461742d385a64014308495f88f21292308c61117ee1df62e08b788c23238420f901b11c2107c4a542d3952a288454789c915220c241ca861117ee2b6458e8b59180a1614307865d110a17042f685eb0d5203ec08080ff09c2003c60d82d31852227c82087db11a2233c3d4814d05260b1c329826d0a62069c37f42d389022a3c4e48a971bd21aec27384eb0efa242c4838df7188e0f440e182d30519003e2408ff90d5a1ac4485800f12be27b40c2868b0a1e14ec27846118c22401632e90048c231844802d00517d5403e2c38589120d40162e08b6c8c23401480786111296406e2e090109297406c44c4611952e248454789c91352)) (q (ReplayFast.packedGroup 6 0x42045c4406386120f543118e9914fa269c67083a30742237c47086630efa16f42e08b831506176c1ea8063056626741848ee1200a0cbc83481bb0b26255c44289850f06094a889c0d3066541a61848ff7065e032c0824a6f883e41a4537897b1795444620f9010a1db188c74c8a83133a107c18483d521d941a63be9068a14f0dc418483d514da29ac6868d4913523a6445990151dc23fdc197851f0376032c2ca8df71256243c4cb895112fe1ae4082805d84a60e9a007c395001e01745978bad214e42a45ce4fc5914218f446788d31f8a38ca853d0a71741443e5d48807174944365d388031751442e7c7857ca213228446988d10fe231b2883c6bf0df5441620f910392f62e62880c27f074d243656389970dbe0c3c4864ac78d621abc485405d801e0e5402e8c13168e2b1c8548bec958f2e245a28b090612176c5638bcb07960da450e9045a08a0cba87fc6bf0d8241de6058811181928761e5841f061226644d38ce107460e8446f88e102b60acc2a68669922e28743345069a13e3042563c8a1168e2b1c6e08c09038e41a452e86211b7e303c3d68c0d0e8a1ab436e8a3519f241da834cb47158e22846e08c09038e0c2460883710e9222445368d4920d10b4e607880318190176169805d21fb17045bd45878b0e162448550fb8d821bea87cc6bf2052132c64d50f7835a09b202ec2d300ba003a6dfcdbf18a6188286cc3cb21b143be872820b0b7619d486950e584161334869405d80ba1df62df877ca1c3025404c822a9fd30ab415b82229b7b228487288d49557124c37f4a7992aa255c487898514b74374129405d955642dc02e4621914236f2031c369202101764bd8aab00c618844508309072a017452d865b11b63fa487089ab138229e446990e587920e8c567c0f70c091a0e341844694f343943d683090c8643a41e58a7921de35146a98ace9fd30e5445087ff0612234446783c91e0e190c770840d1332352414c8293134e26fc1d180f71fd21ffc8778bd31006201c5e88bcf21e31b1c78d50ef9f3e439e22282e116ed3fa643c857d0aa2182a52dc39511420174555862114b6438454888e1083e43a43218fe921ce2f327f4c8a111a60f24770899f14622aac8708a9111c2107c3d6830914f23fa45e750eb893e1b8a7f4c7ad1aa63fa4371849f178943a655b8d4518a61672870c8a1145e267477083c9079643844694a5b914223441e48ee11332338453788e08c4322840dc81c70c42296c46888cf080a398c636803515961c04651875715ae201c56746218c42071c450839521d6196c02e866321ca43ba02ec05d00be398c20688d2a1cb43a487287f118da38ca872d0e91c66190c6a290e4a1df071c0dc87ff11420e5446888cf0c86103414c90f1179a20cc87786fb17a61afc87ac807179d43c645088d105320f2446d81c70ffe43c46a489bf1f3e11145b882e121de2dda878c8a111a20a641e481c30376071c3ff83090bb63fdc19780cb01a22dc48778b7705c2200c4078445137e26a41d183a1195f04146578252a1df1d8443a50eb91c2107c79550e78fb61f9480dcbd11c8a2f4a419cbcd20ae1d844038bd28c43071c18488332036109c3318620906720cc52dd0e921ce2d2c52d87db16ae200c5a950e995961f6c3f28ad310062b5a873cdbf1142370452e90e598a6437e60c8803182d20ce548899d1065406e45085db152e248454789a91522071c86f8bcd21e21f6c3f2859d97a2200c5e940639556439c3318063203622841848a91152628bc4ce8ebb13c63fdc8028ee107920f2c46988d11cc6190c870859d21d243922cec8a11522267477083c911a21eb41e588d31cc628bc87083090b3a0cc2031c0632037237c537c41f2035018e55581c3038e00ac87386610cc6196c450830915222a3c549899d13523aec7fb8063106643a46df90e51cc6234c1e4860501ee29bc1d14dbf9142190c6df50e98f5a2a745508acb0fca2b5c6e390e2a1cb22846e08a5d1b764392419c8a111a2233c1e484051cc60cbc63680d1154d018e548899d1fee2a3c4d48a2f038606ec01588a10612176c0318425083e2adc59b8b3515f23abc6238e3321c223441e4832f0196433486e890e80c72a444ce8ff7145e071c2ed806310662adc59b90e11c6520ce54b89210796111c222809705c220cc58687e51631018e548899d1fee2a3c4d481c30376071c45083090bb60e5446888cf0792398c321832f07460e8420680cb01a20414031895712a626148088a9712422a4472f81b9088e111404b82e105aa084c10e8c4704a637f45868b1116321afc3ab8c9ca1cf2aac18488dd15222a5c4ce8921200a43a4213907f21ce29a687583308b3b29a42ce50e7884e237454b892120fe2a444ce83091142188487390ef11a5439e0e38e63114243d48738dc0a1eb16f45ef46218376071c54b892120fe01cc0368a91133a40147fb830913c62a545108a8f135228bc4508b37179a43d487087db0fca234c5e88bd30792437419783a30196054c487892b0c4215bc34550f5952e248483f90f1861243c2879c849043a213a878ca91133a43bc46850e98bb62aac46e8a91151e26a454b892121be267418490e921df0f24876c32f21d7034480850e98bb62aac46e8a91151e26a454b892121be26747fb830913c628bc45088d311a2398c32190e121da) (ReplayFast.packedGroup 6 0x18e1d382471e35003e031800f174241ec881904b152d45261eb88b304fe0e82825c92120962d8a882c427084a311a881c063001e41ec5d091030cfa4412881cba116c6440c54489212095441688288e0a2771f3453d504b91320d9c8259111883e428a881cd27220541ee031907aa14b0e841d28311020941ee5d5907b17413fd65418a7d138e17b42f58101073e151c7fa8884a1470f3c0c18446a1072cbc00b801b0032282a0d9c1b31119411627185ea80c7018c1b3914900c60d9c44c913500c53dce1b78b789ebb188c7ae406380c6003c7b98b89170e43b420f913a9ee7018c184800f07aa3dcc5fd90a5208a266467c89a719c22a241d188e10bc23a62822d0a5210641145f6830907aa0cbc57d80c11812457453e8ce111be410444a504597f60c241ea86191d324114541508397f60c241ea8c112146420c74c91611332269c888516187aa0c248afc32f0182457674c915b8c1a169a8acca6d14d626a4888cce10746178447050a5883e2f2c4bd8c11214a304484183d51dc206ec0dc8309065e401460889a318122fec2128427168a2b14584839515023a643d6851f0c3e318c4978c47130e292433291111296448484787cf0e9e2034660511194da2a3c44888dd0e5643fe87f86fa929726a44a54f7380c6003c88890ed16822c1456090d11ee62db489e915791c22a3c68690bea2ab1cac37d4f7386120f547b990ed15822c145a08beb0c463a6453e89a719c20e8446f88e11a6a0acc3319114a1db184c32e8e991b3e23827b9c41f1ee643b45f58bc70c26197474c8a8314fa26746708afb11ba2fbc66587570ec22fc44038bf49ee73dcc212842706120f543118e990b7e2a0c53e8c0515b22c745ac899d138e338432e85851dc20cbc46e85eb110a06ec0658547090231228a5c6ab0e661b7a699c15914dd252e05380ab074e272c158912c80c7018c2ed800f12962e248a5911f142b2d145628b0906120f5450a8c1122a62a0c53e899d134e338419783a311be238469a8127014e448c0ad8d32a2a70c241ea8e991166147c6649099025604d41d19151865e453e4ce89aa942b2fb45a28ac506120f5450a914f14fa269c67083a302b623828a7c30907aa3a64459860d0a3e332485e9099135604ac1d1514ba23e107c5e58427142a25ec60850998c5e245450b499b83864014142899b0455285650a9083a1062a0a50acbed07aa268c5a28ac506123a64459860d217a26ac4ca8135214a0cba4cac51f06120f543178a151432285c4a8805b200a09fc3df899919f20e9c53b81051122002400580af0e7a26544cb494b80c6176c00791111296452c84c514d803227d28a5c3672293451c44c8b92a28f0dcc5b0509995522ca418483d521a242644708a91151e267468689a91dc20cbc74c83a3074209ec0ca80a70c4e24ac497891512ce261c4ab81cd020a38448a2c07704a542668688aed16520c241ea86630cc242dc5418a7d133a269c670832f07460e8446f80a72169252e4a5836706e242628a1c333014e03524b1c0191435252e4a585db06120f548688faf217e2a0c53e899d134e33844f18ee1200a0cbc57d83a30742237c47081bb014e0acc331810512aa255c4a3898501aa094c4088783110a258c003913d16922d348a0c757112942fe18483d51d32183485b90bf11c1434618483d521a142de33e8e9892973dcc85b894aa1a33db45418a7d133a269c868494b96022cf455e85db0612252c4708b6b227e44f24a5d035129544fe7b68d651ec944f6330866306120f5489e8a8314fa26744d38ce1065e0e8c1d088df018642d289ec6610cc60c241ea8e991166189c6648c63125e311c524913d11be2a44547899d135229bc1d1513d86120f5440c82b3101e0e843e789ab133a2bea664c3091991401e80380d4a2772e047f1897b172544e662188b2a26f1d84665513586de44ce1b88b78a25324b4894894900120352898c811184544be0e18332a22344447d7498987aa267477081bb15f60c24197900513c610942138e991eda22cc3138a6f122a24ac6fb894912fe24cc06a800b0156221489683a7135a2a5c46e8d7312522622888d1110b96107c82a889889cb1094213830907aa198446d8eaf188e243c63190cd09ca1ef435c8786a25b1dfc129512b8a4615f2894c92d188e252486680d50156029c4428783074d449e2d38bf6a24b172459c51219dc2401488bc1bb18b1420625685a494df0c24802832f122a029c4ab81048b1f0024006858e80c7003c53780631712420488f830907aa445c4708a91151e2674686832f0b363a6288bc30907aa056c1d189ab208b26748225081a1022e242ed9121223e2d14562830907aa448c88b88dea2470c241ea880f103220741598c0f181a302c1d086c70eb626ac4d6899d15123b8457d88b303723a74604512197122d145628b090bb6446488fc36f16dd44761848a8314fa267444289a707460e840d0878304a601540e181052237032c199511986120f5488a8d35222f2a44547899d1a1a26a47fb90051d320e8c315906912a237da88ac30907aa24b44998957222a3a64459862b0c5a37dc664d00504fe33244cc511586122a0c53e899d134e41a41d1508197120c241ea8c1106e2268c604908114da29ac68689a919c222cc1d088df0f5a1dec12387ff21fe3c6c60650819822)))) (q (q (q (ReplayFast.packedGroup 6 0x184c5b64a81872a3a647b68a810c4e184c3e48ac11682406254cc00f1f5e29e425388f716ed129e47b83d506120dbc55784a720720dbc58f88dd100e2b7a253c43b0b964152003cfaf001e23dc2c88a7907aa37e48ad8a91151e2a4c4ce89df1a1a26a475d8e991eda22cc3138b770f921f041c3904b00762a645708007006e24ac4e88afd094e15c43a884dea0970f5445987c10f921ec43d68e990c4e18347b68309209642fc1d085a701820ccc10f8219209a201c3428850a09b18342d380c1066606ec015889b21e2413442850f1848e1ffc4078253130e24bc5a890f11699412e1ea88b30f923a643068f6d0612109c2128aa50b4e15ac060832f0666087c10c8851101a201c825456b813615aa8adcae9070e2384212842711ba23dc21d888f16ee3914406880720962a0c53e8a87133a269c5108b25084a109c2c883d5220a24cc4c08a0722b618a487c91ad80aa0c240968125066645ae1d381bb04a5456e4998a070b22061483490f98d1615c42ea50698c1a189c2d38aa5018244bc631504d8ae241345ef504b91360f5474c8f6d1166189c3e487c1154a42843ab8b709bf329e41ea830906de37e481cca91151e2674686915e9def03048ad4df99f5e29e400788f711ba2abc403836f163e0e1c56f4caf8eae226a56fc5cb113640e45ef4aaf8b962f9253cca7915be2aba61cc36b20952b7e53c8b9515be196c32e91ad170d2b7e53c800f1f5e2e544768c3894f33ebc0078adf14f243f45fc4a79861223b44748a79195e3cac20f83cb06d20b8422289c1137e26f44ce89a919c20cbc77090050746238446f8d35024e06ec0ad865d101e200c5828b41219a311a657c30917ea300c58c8ad516aa2f4c8b5865d0b0a183c20f83cb151e3fe44e589a91392306435483a11bd217ac1238c2709c2227c3ed87a894f3176c77b8caf15222a3c54b89a9124229e48da8f2a8c4b311c496862512c237e253cc99d06122fd458c8ad517a6107c1e5836920fe11141978ee107460e8480282d5014e06ec53c9068995f176c1848b7721f2198c795841f07960da417088df088a203c40189c1137e26744d49005065e3b841d183a1014e049c0dd8caea1f3238420f8f2b9e562f1a77bc36f1dee43e454b8921237143e61b791b311be1ffc40391bb133a46c41e5904b15ce3b845f88bef03721d5c87c51bb938246e68cb91b0a36f0c8418f8a26a367107c8d8c5c1178d3bde5fa8bd3083e412a56fcadf1dee418a8d4c36f1c0240146314ef78b223ebc00788ed11d23bdc8d88a91151e2a5c4ce8921236646a48dac41f20770f2c81d51b393520c246018b1915aa2f4c20f83cb06d2111c222832f1dc20e8c1d0900503020b5405381bb01aa250c4bf8907211e094a8d8cef72362107c470865d16d946c60078faf11da3bdc5b3516b980638b45e95167883e238277bc00f1f5e23b477b8a971242465c8d750c78d5232f277bc36f11d223b477b830911c2237c69a865d0cc62c145a08bc918060f2c8cb916b101e2704496899d12ae380419780c302093bde4768ee3883e46ba56fd06315be176c7d78591001e23b477b88df152246444ce8b6706120e541b7863d1142169c2d28ee3018245b4198832f0c12071c1e4855b179a431c46b4ef7801e3ebc47488ed0bb616448b391911ded459e31e88a111c2196c8b351af8b962f1277bcef717a52b7e7d7800f15be0dbc5bd836f083e46a64768b66a25f0c241e8912e95bf003c7d78adf15263aec548899d20c6107c21388ed11d22f4c5b3863d23522be459a88a1200a0c244f18e011dee438c3d688d7079242ea8d4c75117893bde31e88a110063bda56fc41f15be2d9c4768b7a95bf107c1ca8adf0cb646a45eb91ad8c7a46ae2da85b1234f03ac8d351a991da40da8d3c5a70b4a45b406f84850c0a180c03388a5162715642844adf91ba1ffc589863b1cc618fc31e8adf17ae01ac47b8c2f1c8a201c6158c25114a1b1c4468aa306420c7c2828a24962723745898bd711d222845e98e451def201c5e88bcf0d8e2234190831f144e14148c3860896271ffc47b88ed185e39144038c2b184a2294363888d06420c7c5128ef70a0a2c4c8bbd1770c011df65fb877d182146963e986f8a347343c74c51a18dfe467e54687a8a33b0c8444651838eaa1afc3f286fa8c2b18548c1519b98c637dc6238907101a13a42a7519998521ab460d4dff818237fa8cbc41f232b0f2c7cf51938abe19e28c8c3692069463e67c875314ee22428c6c56d0f6621228c5c31f23131b3c4465187a2da169a8c2c31f18fd460e07d85eca30317b428985f2a2ff0c246a489c906660354005810122fb13c42f9517b82da02fa788c8171e2142c606083310372071c8588c1ca2f345b4304517782da18226fcc56b1bf106160c29175925a25828b9c321063e14145135171841a1ca28b7c20706b945b609e80b501bd45ae18483cb1f3e0e8c8b4c9a9137d459e30285b522ce169a880c30907a20b74802899f13323aec4d391011095459e075813d01bd3b8e450863d1dc616942d386050c02030409e80b50236121c292832f011a01fc1e4850918a6235a7b1c3091ec53c460e387491e2142d6184832f07460e84065815b216945963ed88d69ec70f4c7b151638a3e318a881cc4721b32604129507b83760cc2700c30907a63802825c30921b1) (ReplayFast.packedGroup 6 0x26746868e9911661f1c3e48bdd16de109421383d506120dbc8d48f65195a0cbc8829099125606ec0618569121e12f48cd462587aa2e2418488dd17ba1d4444d90411812071c3e088b3150628bc4ce8a81218513965c48b4516120c241ca88ed11d22f2c607841f07960da478789c1137e26f44ce89a919c2401477083a307422384240cd3511be06ec0ad82b3008f311c40190d8800f001c5b080070b962e0a003ca7907aa3ebc184800f000e011c87684e511ee120431286231d3229f44d38ce10746238469a88df02b62492312cb6b09030f54184862506de43b45e38481206a2382272d0ed07aa13943c086630cc2210c3118e9914fa338446f892595d22c941848a7d134e0e8415983a315062674825807d125a311c4c38957223a16242c381050376444a421c4e516d51e061ea830911c22a445478a95133a34344d48a2120963a647b688b307460e848a48ae10c4e188c7ae87ad048e24ac5fa89470f621f045f98bef114a1b0462d87a909fa1a040dc91428d0312c437f44e5a1da0f5418484e511c21204312c6230492164e6b28e9889030dbc2408309227e43b455e8b01227913961b78481061244fc1ea8a91151e267468689a92096092465690051d3222cc1d183a117ea06ec31387b1125e29bc4c39144808f107c0238f2a84930dbc6f8404791ee011c1248ab716d62c945748b7706120f5474c8a83133a29f44d38a85148e3aec46d86250f0213943e482dd0d02213a272c3091d3229f44d383d5084e034c330910512a619740658105074e2a0c4ce904b150a291c27281a10b2622123c0c333043e086434085bd10a22f92312c30907aa412c32e8cad065e40147fb81bb01961392124c3d506120dbc24082491602188c0688e990bab359419744818b822cf2124c30906de44fc32e83d504923a645418a8514fa267452389a7209632b4197900515310926184836f227e236c33086270c4619fc55e8df917e9011e1ea85d5070e26245438a2115c2011c3098ecf14fa338446e8309150626748258a871442271c4d3841f084a109c44782490b0a16f430a88850bd6189469984810f0201647f99104849323744ce841f084a109c5fa8e45101a2822023cecf13122a1c5108ae114fa338446e89a7150626744bb841f084a109c1ea830912be015402c81c3225e2adc5b580cb0b7a34cc88289171d5e06144a989fb124a33343458105008e15d41d3880705ba210c12481f904492ade3118b6a92bf26245438a2115c229f467088dd06120f54541899d20962adc5b58ee300ae034c19981bb038e16f44af8d332209257e50289cf0b0e22144af85a09dc7237418483d5133a412c20f8425084e16f4312cd330c4a2f9255bc629156d3b3e58085bd15f92b8659e862315c134ce4068be4956f189c3119019101a2fd24c4c425084e0f5474c8f6d1166189c3118613157a2cf45808bf50f921f042b5901917de203446e8a911526397c4c48ebb1f12226c428875717b2085c5f884c10e1517561ea830906de17545418a7d133a338457d832f11ba03445fa8bef070e201c6578bf08bab0c241b7913f084a0f5474c88b30c4e188c3098abd167a2c045fa87b10f924064497880d130e23745488a8f133a26a4253ccad1a6645aa003ca7907aa22b47d78309001e164400389030baa196c32e8663094e2adc76790d1217e2a0c53e899d134e0cbc80083a29d9f0da45b34ab786de42fc184836f227e19741ea8a8315122674490904b21462cd457c913c894f107c55b8b37179216c42da8b67094e03ac1b7860d0c7e3a6406f8a830b5226742428afb195a289c5e681b90d8a1d8464e45d58b220f5418485d51cfa43b44708a91151e46444ce8d0d1d32183485f85a706ce030419981c711361d845e64e7d883e2d9a540ce7d0665261640d84c11d9e35ca2eac36f1dc6455a003cfaf14f2003c47b80070cba17546018b6d0cba2d045828ac10cc2198c184836f227e44f446d8a81220a2a0c5428387133a3aec7c491a9200a1f1c87145d591ee26142ea8b770cc2198c32e83d506122c94574867d1d322a0c53e899d134e33841d183a111be203c401807d125a261c4ab8adf020a0154093825303760cca56fc009014e44bc12945d58cc2198c32d859107aa223c184839511b60e1c5bb8b2515d22b7c74c8a83150a267475d8f89209641a42ea8123216e1ec43e0889b0b6a16c407680eb16ea2dc408d80df0eae348487ccd7f0b5142de7c488490ae22da2834c2dd0f92212a825c02900560cca2eac425122e28342b590190f8e17543a8884895bf2a9433f86290c4e2c9446d8661220a406456f9068930b198c32e88f707aa0c241b7913f155e412c85b8a8314fa26744d3832f195a40141d183a1018606ec0828957130a338446f880f1006094a825c36f061244fc1ea83870cfa3a645418a8514fa267475d8a47134e278c1978cad200a030c0dd904b209b172c57e504b91b61094331865d0ad6139404c8f8910a137e6882901923522b7e16e87c9133e3aec4274a99818606ec27244a7a34e16d2003ca791f5e003c00384a715322a3c6868adf1d312a660078faf14f2129c5748a9911ba20344708425084e39147d78a79000e003c253843b0b220f544478a81150629f4543899d134e288456f8ae1141324b48828a09130243e48d6818495c3026c04b868a95bf)) (q (ReplayFast.packedGroup 6 0x475604d809910a1474e332837115fe29ac670911d14da352418489e30b862c0462391a916d547462e18beaa39b2f642e38b68a38b16448e0865b235a405a569c65b15a600cc8bacbe30b862fca569c64715a6027c05186a295a700cc5699016a23b1094835c80f11bd405e8358dd91a3b1fbc68e4e41a1c2071c5a448d58f5a23523c2cff3223a2f9c3a887851836071c7208ff3223a405c8b7cbf722af2f9c7a5c5c516f11e163a88b5b15b6455c6148e45152e45bc5ad8adb22ae30a44018e4515263aec8c69191180a0c24547908f139226a45488b59163a2b648e68f4b17ee161444286bb238a45d46fb90190f0a241c08083a89e972d6c56d8647234e41ac3d687ef0fe221247a58567239f050c35351cd96b62b6c8c88c0522ae30a45ac8b1d15b215a427588490f5a41ac5fb858522ea1aec442506b8c8e41aa8e5ca2f0db9471618483d301f60e9c3c285f2a23b0dc457f8a6d14e629ac5168d491a4a338447088dd101a471448c8033223a16448e09002a23b40541b8830913c61d3c8e38ff72392071c88e915b21c22ba480c51c98b862f7a8e3cbef223a2daa019d1570d821f6c01980350dfd47161b88aff14d6338472291c397c6173c5ba4919923246b28e0c031006a2afc32385ac9233027c05189190d4d46fe2e18bf498bb1abc3588c5ca37b30b48ddcbe50b9e2dda8dcca57109146ce31b8e32a3633ff47bb840508b124c62c283090196040449851ad813e028c3524f77913e3dda8d3c6470b4d466e40188dea32322846e0517f8456089c15482e6a2eb17cc2f5810101f6185c62c516f87a2070c16e824b0f6a0a32889c30907a6444a62ec309200a3fdc1988c5d1bed456e25087c32185455e44f8cc5080e29928a1c7af0db544761b78e010612278c80281c721c20cc40688b01220a447480c5071982e2b2c5a590029cfb0c247f99157228a3226644915b20e239f458e8b5917aa107c8a14e7d95fe29dc4908e7d227e2d9a838d15b228a0c248b78b1d16b22f545f3841f07960b843a8804520e227044df89bd12ee26744d48ce1045608a480283a3074234d446f81bb056e056c023516f95fe29dc490916f227e45928b7c41f22c9456e8a28309185a2c6456a8b5517a62f9420f83cb0ea622445368a6b1a9226a467090051bf60cbc1d183a11a6a237c0dd815b014e049c159807d125a311c485898712ae094c8478104991345148ad916b17aa32245b3516b883e44fc81f88e099131d3c64491658b9e2f128adcc2d17a62f943a98c88a2af23cc8a8cbe91862173c5bd514586e20da45ea5143a0e20f2c240c9c1137e26f44ce89a919c2401477083a309020e8289fc3cb20dd44f65e38ae717dd44be5e4912d95ce2ff2891c19904a541c65ea83cb20e144760e387c306621b740618ac6a2371d6c44d46878d0e111a880c37522213afe40782d71d7d43fe31387c7116143b631490e387b222d2868c31f22dd42fe1eb90b78f9222ca714cd5b0f8238a4653503985ce0a141eb88b2a06b08a4113828105cd40062128427122e406452983d7103e1efc4594ff3800e2e84795cf2b17353afe75f88de9e57172c5b14e3f8c1a38fa787c7570df53b8e1ba8183089139de35b81f10e0d37e62d28ae1890e2ade29284b2955745b42d54a9994421a2a50ec1b91555285607b83a6924b03042d544e5855608a225ec63d0b4d003e44f9164800f0c240078faf000e2c245628b451712139460983d5097a23dc5e5841f06d224945f68a1511c234d446f9123153228745418a7d151226744d389211fee0e8c223815b150345d40c34a1d883e2b145a28a1511be0da41ea8b091d3222cc30c87ad143a2b9c6568c0903721d8487f4a1586d20f541848a91151e2a5c4ce8d0d135224847fb8e990746111c30c862b02a629ba492c369083e0f541848591124a28544c48e9915062a244ce8921065e111c0778b6e924b0da420f83d5061240e447044bd800e003c7d784e518262e245a28ac51612240c60784bd124a2fb454088e11a6a237c4078b6f15330f54184836f0492266467c89a715120e8c74c815b0c324452540cbed07aa2d14562830915222a3c4ce8d0d13523a6445983a30742452430c862b0c5a1eb43d887c1048e2fec48a892f181a302453cc957130e1b044528c5b0f5213f434081b90666032c2ca8105110a01dc504c1a12259249688f89250b220f5458f8a151812262474c8a7d19c2237c82089df870e226a4c4c3090c1a17842d383a3018245424afc99d065d24962c883d5168a2b14584830911c22a44547899d1a1a26a474c88b322920e8c1d087ad0f8e1ec43e0812b213224ac497805b181a30246fb81010bca251c4c389ed0d8222140d08253120e01ec35a8c0b0eae1bec0dc8cad06de45fa25ec007097a426a3c0c1c722362b1a253c92f130e0f5418484a68c4b0f544cc8cf919c22a2446e8e9911662034315862d0f92406225ec00f1f5e001c2728c0f18262e2425e86251d322a0c542899d13be3aec5b788db07aa2d145628b0906120dbc7b2832f200a03045ee8751008a1e0480c856d10871f1c42447818a9214fc73b84de8c4b2dbc46d8b45158a2c241b78bdd0ea2189433285e10c3e1874882910118c51896306865b23562fea25ecfaf0b22003c00384e512060e1c6078c1307aa2e245a28ac5161218945488a8f1526) (ReplayFast.packedGroup 6 0xe841d187ad0f8e1ec489a812b06120f548258395195a0cbc57f81b903762d647748c2918c637dc48a86c113f225fc4a486fb04a61cac03b807b05ae3afc1578a6f0ae608a430c80451261018e89a842507aa0c2403189e3065e4014060849515222a3c69d8d0d13522bfc74c88b316b218347b187c70f62129c30c9126892b0c241ea8063065e0304212842711ba3914403849516b234cc57f8eb314da34348ae4495901a0c241ea832f018232b40dd89e321962c748828be716f2034406191a917ee242c3e3856d092a471445985a7180a2a1c30684e312b1432e4068807200a0c244f1842507aa1d3c57f8a6d14e634346928e9911663d8c3e3884112564064800cccd006e416a7fcc62d0c5640627b0c61d0c3e4062759cb59167a2bfc30c91a29b3b29f44e385ea9a6732b40dd900516b234cc57f81f914da36744b64df1935a2a226cec30907aa0cbc68689a91d323d8c866406387aa0c241ca899919f2269c6708a8914ee238446e8e451d3222cc85f8aff0ffe203461487ad0f8e2b6458e8b591dd21b0480c861f0256018c6024d33812a02645ac8a698e9e2bfc66982289263040407d80d4923f247c26f4785985a2c6456a8b5506e21e145fa8931133233e46708a8914ee238446e8e99112218b431587530e7a34cc800493187aa0c248ef478586e20f541848785065e03042d3860d1d322f9454187531ec11e161b88cf914ee22442dcc75317c912067f9878509022e545c889310cb623ac5768b2906120e542dc8b8123ba107c1e58da5170e19943338a69170a16146ce89991a92269c6708997137e0e8488e88df03421114623880305be43626cec3cb0612259419749a186d637c2498c5b917020f2c20f830911c22a444ce88eb1b4a0cbc06091a712ca2e12419c8eb0c8e16b43c1c6a70d42155429583048b7323ac4bd44818f0a0c247f988331cfa16e45908b5d185e2f5c20f83cb06d212022dcd1e111d6196c184839523ba36943c1899f133226846a48a31138e33844df911d1bfe2ad459a8af9179236743328667179a311c0e387451d66279c5e8889f14d22f1c2c2915b121a265c005893102021aac27880e7179e17c42dc84cd0c1a1a7446787e1060937fe20f913e9b3b23ac8a0865b1b4a40445e28a690b8a44ba534c8eb0c8e469c2da86a10166050c06f478391d60c246ce87831bfe44f453483cb15ce09245b84a6986122f340e38a689bff0c246ff83cb065e03048d34dff979a37fc8d347838cce199480288eb061245047fc912f0b0a478c20f83cb227e3b844e089bf137a06ec44289a919c20e8488e88df0f06201c1298b11169a432a8f1cbc50b8a4042897cbc717e2107c89f8807197226f27fcc30911d63fe444a4d9d979244bc20f913f228226f46ce8bfea3c32f4c1b483cb083e2d5458c88eb0cb60c241ca91dd1806199433391e1133235244d38ce1137e0e841d188df088a17a415982db132e311c3c181a121b14786475889506d20f2c1848ae718323fe45fa91df84922dda8eec63711421a8446788d3028a476e150840ca3af169c2d4864523a7121425951c7988e441475f51c58c66169a8d8c7451d652b5e56b8e3118012b5e44f8c8911a618dc56148338f0a3fcc8d88833185e41245eb483395ae41244758833202143a632688d290672b5c8248833179a1d140e388eb06120e541b790e9152228bc4ce8eb31dc20cc41e480d120da2f1a874c36f0e8a071c47588dd1c8a2f1402290e9178e034424f8331133e28c469290c3108208aa874cbd1113e2464323906d119e3c1c874814522d71a843538555060941261b4916a906723ac369883315222674184889511320d9c8b5901120aa3fe4815c5c5178d3fe632390489067238446e841f1066225256bc8eb06120e545e9841f07960da47fc88e118322a4454b899d1cbe2484770832f088a08741098ad716ae22545bb875701a230845fa8dfd215240ac61351b18f0a39f47f94eb3838e3aca80bc8f922813ff644f80330fb6398c4674f4b91ba39144038c1e9cfb23e44bd47858f0a2e4c5c185cf16c132267fe864d23612b2e339867121a523567038d6f1c891e163c2914506123222240c481227d1e1673e91bd22a23fcc3c2865b11aa2b6c5ad8be715963d2c5fb4acb8c8e405c6ec869d234e169406f852b003e12ca46ac65b06e22bfc5358ce1238a235440188df1596471c5ef85c317dd471e6ec91a7235b16d462ec0eb01bd2b2e1b88aff14da290c4d18397192d23561b8874f15fe29cc69291c51c8229ac6708a6d1a9228b48e98c5d1596237c2e191c70cca0dc457f8a6b19c2237c5368d4923a629cc6928ebb145a1d3c5f78bf3238e2fac4d1889f1a9a18dc1e488d510912b2e1b88aff14da35248e9874f14d6338488e89a9145a236c2a68acb0cce170c8eb4acba3a6196c18491ad15962afc561849f0c6e36f43d690c2a3b300dc01c8b0d038e089a8ebc3710e9e2bfc5398d251c8229b46a490150612278c5168bef1602268c62383d318c61f0c24e90c2a35b474c32d85c3235a46cc5f54c5d861235244f18a2d15fa2f7c5ec81c722b60cc42cb8c5d1395474e1b883090c8e41c48e8c1c721720cc28e2c65b235a0dc457f8a6b19c229b46a48a731d761d3c1848ad31006237c21391c523aa47348c691d323a218dc450919111a62afc1e48249154d))) (q (q (ReplayFast.packedGroup 6 0x2a0c542899d1d7632b419781bb0182471416e854f0cca44144998a07043246a43e38478843308645b344798186242c271858b110a174423c856d0a41153e73e8bc885bb401465688db1ec6018c3e3851721e5087e20f821508fe3dcc800865b07aa19ec74c88b3217e18343e38063018f048c063421991f2404210ace7d178d031e8d685a680c74264332901880bb002c0318b5515aa2c64063805d07aa0c2410a8a8314fa26744d38ce1195a0cbc80283a10746237c69a81bb0196056c1598eaf00fa243c4c38a5a842b0f541848e99116618ac3168cc9125e318c52482150f9e2bec4cc89a719c20e841d188df1a6a056c1598c46842b0c24080899d21ba0cbc0659120820326ac5488d32818f01745fa8b5515aa2c641ea83090cf6031c5418a7d133a269c6708cad065e40141d083a311be34d40dd80c1014e056c1598eaf00fa243c8e289871806094c2f490da818f2fd45aa8ad507aa3a644c4915280170f54184867b1ba6412406388e115222a3c549899d1cbe34344d48ebb20963a6445990bf07420e8c3d687c70f821ec4095847f122a24bc6318df7042a255c4c389f91ee6040430c8219043e094c8078077101e0abc442810500161af439c870b238e13542b9421f933a06ec0d083330b2a221210cc07900f62b7c0824101a0923dcc095847f1bee397c184867b0a9e426439c88071cee040210ac99d06120f541978cad037606e4095904b12ee19ec48a892f18c625244c389f904a601dc03d880f05ae0abc53786190bca24c444286a9042a1cac4288229008a15ca10ac6fb112a23e45e640c79ba6412423f80c681e31f0442940c79ba641247b98215018e29f467088dd101a0c241ea8a83133a412c5178425084e311c07881c70e8a1f043c086dc81e3085453e8ce111ba201c07890490a9d031e53e8ce111ba20344038e45150a3aec078836f084a109c82483d50a9e1d143e08ae9018e026c04c8852818f2a0c5178745038e1b74357887f218626741848333209629f44e389a7150a3aec62380c7128a279c7fa89310a3645f2063ca2f0e8a071c36e86af0d62430c4ce83090666412c4bb8c471d5e273c5638ccd018e07e4894805905ba128c42984db044908560788367084a41241ea83091d3222cc85f87c70f821ec47b9900108fe085430f8f61125e37dc406898711ba3e242a78a91151e397c4d48e7704a60e9c080c1010bca241c35a8884842b41241ea88b30f8211fc8008f730f621f1c85f8e9901e21094213821f0c5a3fe43128915125e255c4c3880d11ba2a4c75d8a8f13522a4472f836720920c247c4854f1cee094c1d3810501960ccc10a82190e1614f4428421fa09211fc8008f7306ce0c2433d9099026a04ac7c4854f100e23745488a8f133a397c4d483331cee0e9c10f91028a9f0dbc1b3854f2021087e10c81bb043e0dbc44783090cf6203446e8a8f152626a475d83a710a2094c2b4898713de17622a7c89b11f2415a078c425084e41241ea83091ee6400423f80f1150629f44ce89a7138e3384656832f200a237472281bb101a311c4c08253074e049c0538c63219a242c30e9067208911fe73e8b3481e30f5445987b10f8e3a6485f904920023dcc21283091d66406448a892b125e20344a48ccd130e23745488a8f152625dc4ce89a9195a0cbc25381bb1296186448780d50b1613a4442847f0d6a153c0fc8845108e03c411450019cfa2ad27b9ce7d15f13ace212842706123d8c095899f133234944d38ce1074e2374403880d108220f47598253130e260c800807c9d6706ec0cc82229ba70f54184867b16322b545aa806311c22a445478d0d13523a64459914907420e8c6e9805d86d201726e9c12b0a3e24bc524892b133a0f541848afb195a0cbc3e781bb014e1dfc487900d21ba4262031c41f00bb39f45e9404789023fcc03191bd00ba3dcc6e991bd00ba2d6458e8ad907aa0c2475986650cce429c5418a7d133a269c6708cad200a0e8488e88df0376011a853c6670cca0f541848e99217e178430e861f0746318c4d68c47152e4472759d1bd00ba2d6458e8ad907aa0c246028eb3150629f44ce8ee9065e2fdc06091c49d6746f402e8b59163a2b641ea83090cf6454c77489991d653ba61ea8309134e33841d1911d1a6a056c88a4dd3a37a01747b98dd29d7f1f044244dd3a37a01745ac8b1d15b20f541848dd3133233e44d38a891d3222cc85f87c70f623afc60286651ec13afe614860d084a2d6456d8ad90cb6229475f862d1bee25fc6a385b10c021814075848b01ee00fc1d3819104a53afe452912722da18126e9c05d11b62d6458e83d50cf63afc5428ebb1dd219948828b5915b2374c5bc91a90f8e2f9c2b688489dd30c2419780c1180a47147598bf69d7f40145ac8b1d15b20f541848e9911663d8c3e389152032285c332862f1d6709245bc405d87aa0c241b8874f15fe29b45398a6b1a1a35244d48ebb19c23a6445990bf20960cb488e8f630f5a1f1c3d881bb00ba0e841d188df22b2056c4038a6f21e22d0202ecf6306120f5482588db23aa37dc253897f0bc20172699c3a10ef6237a4acca6d1a1a3a641ea88b30a3e35241b88f631352268c21384252032199485389948f0b0c241ea84958b360cba031c48107aa0c247f9867b0f0a018c4708a91151e25dc4ce8d3b1a1a26a474c88b3217e) (ReplayFast.packedGroup 6 0x17644d18b490ba21f9446c45d986e20c241e4839911b21f945a481c70e924254253ca6d1121011e1b8841f0832002c7f980471346129c5fc8b3f157e2f1c5f788ef0fca00cc2eb8405080e33d422c8a650af62224353869d08ae116c1ae8d6710f21c5416585631071175e47788d908b20be4235869b10f221f43ff872b1981129e1b889a3083e002c1848ff3094e174424ac49516f517464778647238224642e888c3217a169c54880c10292237419787ff19f229dc448872b10ea21cc14c857b00d517464678d130fca2f32253c3711346129c5bd86470ba1129e1b889a30b9e129a24ac5cf17d1120617c8878808f0dc420f841906120f242408495008e34ec44887530e92129c5ec45d191de23643f28b708a43139c80c44a797d223bc32388d90fca2f7a24ac37115ba2af44f188ef0c8e33e446c8a770fca22443a48ac889032a745718b2116022be4477864711b235142d382dd828609ee235886b0d4d011e54888dd06e2107c21284270cf612545b5804711221d4c2e88917141a174a023c41f079212545b58a9111ba284c1cc83d107a60dc41848a6d1a92011c13d9105203225148c0858d0b16035483d890a84f70dc440b85470bde18348e88b7b11de41b446c87e520e1011e5368d49145a0f2424a8b6b152223741e883d306e2109c184804705ba3c4413d84a721610b761e4841f09020b745bd4495952223743ff8a4514260e5c1cc83d107a60f241b8841f084a109c41d84951122173c395873d0e9214842eb85d12032245c8c08a5310fe17622e8c8170ba1175e41d8bf917e22fbc47790468a4312040238520892b2a4446e8a4514260e5c1cc83d107a61094213883b061229ac24a85d7220a406448b8a53230221fc2c6858b121606ec49d908b0bb3207c273878d0a3e17ba2ebca9111ba107c40b85cf17b217465f488ef2059125624084950902011c5368d4907920dc41848331038e173c290cbe9094f23bc46c8e470fca2ff224ac0c104f512065fc8b3f157e2fac477866b236511e60fc82e704450b76477891915ae41b213dc0470b4d068647788d2808f191c3198c0680173fcc24080051722002c023405d83660e82023caed15522ca41ea8309008e01745c9827b11c2447446f8d350ffe200c4038b8f171a06845418a7d133a269c1d083a302b624b403e8c4712ae261c0d98cad0666444c1b380cb020a16144428ac7195e2e2a13dc59115522ca41ea830915222a3c4ce8d0d13523a6445990bf07420e8c30c862b0c5a1eb43e087b1048e2e1c48a892f171629e45c7405d808e2bb459483d50612017413d8a8314fa267469d89a719c20e841d1911d1a6a11e213dcaed15522ca41ea83091d3242fc315862d18c609ec4ce9147092909ee4d58a910746447469a815b188d087e63d832e80bb011c5548b2907aa0c244708a91151e267469d8d0d13523a6485f83a10c5618b44978969043d011e5768aa916520f54184867b008e2e4c02e82dd151e447446f8d350ffe200c4038b8f171a06845418a7d133a269c1d083a302b624b403e8949130e06cc656833306ce029c09380d511320dac47c8b808367065413d825283431b1c5768aa916520f5445990a70f5a1f045c38b8b114a1d5c0d9405d95522ca41ea830911c22a44547899d1a1a26a474c88b3217e0e841d1812b0f8e1f0484c8915125e17944a48969110a06840e68cad066603cc498404795da2aa459483d5061219ec02388e1223a237c69a82dd14da01745418a7d133a269c1d083a308f3056c7578967043f451c61d832d032a09ec0e6405d87aa22cc41e91471121011e1ea830915222a3c4ce8d0d13523a6445990bf07420e8c3e387c1025624544979099129225a42f2888503420734196833306e624c2005c41f170239f45c9800b1722451c02385c716c1011e02e8aed15522ca41ea867b1d3222cc85f87c700c63d8c67c8a77008d065e0cb81cc80172e4c5c89147001601765418d3b008f409c448400b95da2aa459483d506123a6445990bf0f5a1f043d88b8b171e1b0400588dd1522267469d832d112206e48aa400b8f8e203441e9019112231ec7b1400589023fcc023800b00ba087c0024219997229f2002c00506d2086216ec3d5061234344d48e99116642fc85383a30f8e04ac84c400588f20b7429083d50612174425382dd0a4200144cc85d6800b3a6431690bf0c5624bc4c383d511661ec430c8309134e338477483a1223a001412945d785ba1e1474c45d180f201d403d866522310b76290847905b9148618489e31a9240044df8dfe88f32c7c1ea8b4908f22d348a0875711f22cd46ff89c1137e1afc4ce8d0d195a22cc0dc8e9c88f31ce44038cbf23a90b761ea83090cf60b7423c84a7950629f4544899d134e33844908cad200a0e841d1911d11be37fc0dd815b1006094c4c38f7300f911e61ea8e9922a6429c4c48b0085bb199469a8d9f22a5087e005805d043e0b7446d841f084a223c1ea83090cf62c7c8008f7308fe11e45418a8514fa267475d89a719c209247fb8cad200a148487987c70f62406433284a68a4310942138d4d12664064503856d0bad11e632d83d51d3222cc30686190f6239f420f8bcd17a22f2445286c1111a45cc300421f843e0b7620f821986de086210fc00b083e1094213805d111e0f54184867b20023dcc23f8215043e)) (q (ReplayFast.packedGroup 6 0x2fda3c2c36f00163fcc1ca8215115a00c420788fb12320f5418485cf15762f643bb8a83133a34ec85e8cad0f0a19240dc90328eef0f5445683951d3222cc30687ad0b4e16940a480df082a02cc14e85b50b6e40743388d7e806300c43bb8b79121b170c5b44777806218462e385c517cd11e61b889a280c720843914031842a0f5420f8427001620ec7f9867b0062451459a8af917aa2ad44d18bcd178a421c3a98a6d14d634346a489a919c23a644598cad200a3d8c4ca8f610f5a018c0dc8959130a11e2018c21507aa00c42eec5dd16e244cc4d18b788bbb002c10a841f084a20ec2ee836f07aa0c244cf899919f234944d38a8914ee3a64459851f0c222b645ac8be7183601140e38e110e961f34113822b2072262c4c6897f18c604ac89183a68c230f544d1908717bd17761b78afb1836068e2e78bde806308540188b6b16d244cc5bc908714da00d66868d4922c100c610a836f034600c401a8adb157e16b43068dc71ca23a620d1c6111fe6002c47d8215034633e45448e990c1a0f5445987ad14ee2664670836f0da620ec184867b072a17744cb86a9121a01142d385a522da12b4257894b0eee1cac448899b15b22c745ac8c050c3e018a3bbc0450d520f5467c8a8911661eb474c899919c20dbc369883b0df62a342e78ad9163a2d64602861f00c61efc4cd8c290eee1cfc61147779b5a141c4c440638a3e24bc0318a4911ba1ddc3e7490d8f0a176480e8755151a1be425685a722da27ba2eec21519f22a2474c860d07aa22cc53b899919c20dbc0058ff30b4e16948b684ad095e2434395875511221e146118ad9163a2d64022899b129630142ee8d731ec1252e335894b0af21a72486d16d042a0f5467c8a8911661eb474c860d14ee266467089a706de002c1848ff3072a243454686ef13de173c5068a5b8af236c2506c7ad0c1a252c2838c050bba179446e83a70ffe1dec3d28c28929719ac4a5860493df22b45728785111a36b44a585071156262641087a4929719ac498c8a51dce180a486d01d0df61b147e680b3108f16d42db855f1afd1e165f38be10d7b1cf444841a39fe6002c47d891906de08541ea8419061232b419781b9018218440d1901d0b4e16a4324864500d60be423586910d3621e42d886258ac235fa0d1c8fb12321fd432481a28c233da45fb421580163fcc019821511ea184210ac6bd0c4a107c1cc83c911ea47046a982150f0a2f3c808889506de1d845e681c71dc2267c518914b108b124c2d2478591ea246467a857b0d4e115c44c4625883e189435ec8f5083e0c246a986bd179e404444a836f01a21d845e68bc5038e127c198878199d2452a35ec8f512f5189647a8919238208548d3864711b2351444a81430bd3219435345d9895e3ab22ebc66511b90e66323864b0c6e249c55f8cf5178d011e24989248067002c7f9803322ae011c2e38b7b06e20f242e389a307322dc2290c57b0d4d0e66477891906120dc41e485c7083e0e543f283990c9618dc0a688c50bae2f24206858505260a7480e8bcf0e7a2244536852113962f4435490c10f521e8c2ae84871ba9175e5538cf487330c241b8841f0ba223bc3f288cf110e24641cc88910e563bec67a857b1ace116c353439991de1f94467888712320f245368a6b1a92338419681b90dfe00d467a857b0d3a1a9c32d845b1d562372023c371008e268c2e38b7b16e20c241b8841f08320e642e8c5c3178914866a489cb065a1acc0dc8479a03a2f3a1ccc8ef0fca234444388d9123216442e8872b112229b46a4832d03721bfc01a8dd10bae121479c4047808e09ee2e38b7a834723ec13d87f4808f20ec212841f07a2068c023427b831609ea0d1c37106121b4c0e38749112229b45398a6b145a352469289e3066247640658597121a272c4b6898d0d621aac23c404791de246402391c906e2107c20c81a314da22442e1872b0ba22f120d1c8ef0fca23643068cc507320f441e9841f061235244e489e30b8e068c2c286650be2272c2ec8b3515f214845e845d98cca0c244f188ef07a20f4c2128427083217443aa8ad309ce1acc85045d191de1f94468888711b23bec22c82f908d61a6c43e41a38c6e2db2023c371008e22442e1872b17be23bc20f84190fca23444438efb0bae2f12023c8ef07320f441e9841f08320c245368a6b1a92272467089e311ba011c306863705ba2ff43f281a285bb16142f641a397922b0c2eb404791a62364450889f0fca2ff460b8b0d1692161440b9181203100ce20f841900163fcc0198adb16b630c45fb8bd511de191c68988890b4e011c67a84070af61a9c22b8c5d06bd011e47788d905ba3512019c41f00163fcc1b880470cb617445fc8b3f157e2f1c4778dd91a8a068c4d18bef14ca00cc4628cf50af61a720d1cbf906e20f241e983d1072e00cc5f78749112229b452188ef083e2f1c55f8b3f157a2c0459e88db14ba32245f58bf30cca3eac80c403391de107c5e38abf167e2af45808b3d06e2109c20c803323222fcc5f588d90cca116417c846b0d3621f439587551122068c5f845d18cb6107c18485d90ba212541b888ef0c8e470448c869d0af6169c67a80c1178a463c19745d98792174632d849511de191c8e091a712321a846b488d8808f0dc420f800b06123fcc1ca80471542024c5ae8b3d166a23bc3238fc51682) (ReplayFast.packedGroup 6 0x4431050e580224392869c01121a543be00890ee9fbb00447ee4fd580223f527f3c0111fcd021e00880869fa700447e940858022021201fc011007d2c5e0088b1681130044044404180220102021c01100852c2e0088b0a9e13004478447f580221fd222cc01108b13c7e0088f1ea32300448c84f7980223de277fc0111dfd35160088d449a2700446894dc180223702532c01114c933d60088cf494bb004452e4c6d802231b264ec011193931be0088c6e80d700440354c678022319a629c01118a531ae0088c6aa3fb05340a083c2a3f714cc25951f9896616aa8fbc5250a0d47d614c8300a3e704fc08d51f191de233a7b7cf6f144547be148826ca3c300448f051ed828611928f5c14308d547a60a3818ea3cf050408e49958a7e26528f2c36706c5478e3638728a3c31ffc4038b0b13fd477e1a18347071e079a8eec011007e010465a4fcd80223f32644c0111911474640e8706991323cc6444fa1870a10ac7d051c983820c2c19851c7870a0d8a8e0c0ed06bd3cc61c48f30a37b1d9c65845938b2632b28d9c8a70d8e20b478851ad8f9a0f84459485790ae1a8a8d4c3db03920cd28d1c2db038a088a8c7c80710a146060be80cf027145f633388e0a2e703b41b2516187ce033419a515b8aa6133a8abc1ef06ba10648aac81111bd454e24b86af0dbd45162bc8872a27f1ffc78d513d884631924c4c75f131144d61028f19226a08ea89bc6010ac61e820abc15502ae238289ac2bf060144ce164820ea25f0e1c67751298596083a891c2e107be3c92890c445223322cc88bcd0d137d44561078364a1e70ad487951038336064c19650f385521112878c3f9068d436e30c88b4a1b30b84866c57110a141961ed9064a1970f6c19690bb8502111285bc6231d3142d613483c6a163259c0e650a98a921c12853c9bf1a1a37ca84ec60d0d4142561ef8444a0ff070c88b507b87be0344311832f133a2a0c6f950719006325a836c60d1169412e40b8932a08f1f2c86190458a3622c281cc0a7020540ce31985aaa05b0f9485b50278cba23842f6841901ee0f024d7c3eb122a26ba806c62b1161401685a9098a00311d427743e9922a26bc1f44ff9899e16ea7fbc84909aa1c127fac3ed077d3f1620e907e9ecf109c7b34fab889204bc2224f89901a198446e45878382161a7b9c20108620d8a7b7c5c9141d3da60e483db06593c4613487a29df7167c1984e398e92071c71c88909de705cc0b683c29dd31abc3588906957f3aec4254abb85c2088a00ac3df05c2004e4038f2480232aec7798abf002a004c00885c514012c6e58d832e9da323e46a54eb389a2008a758c7c100453ab60698c598942126c62c4eab932e29f274ec55b0c1139660e48eb09ca31f7c3ee806a9c8f1024205806a9b4f234446786fb029a369a714c3fb07fa3c240358533119d3756854863d11a6233c1fd83fd0a6601aa6d8c29d1b61374e08886089b8f2a0c4594db1827e105a6b4c3c105260f1a6b3c84919b62242699c2af03320942695c91b078a0b147b74cc983c21bea65cc2e10e9e2142652c3df06d2071c56d4c7b8e8a1ab440186db18bf3c5c572ca2d14ad2b7e1f1817d08952b6e517899d15af1b74569c88106592b0e45291c50c6645b43028aef0c1120ce32388cf11a60a84419806b0a5e1a74353845702cf059c0244833828a05244194aa78a22128a54ec1e10fbe1f741a08345029201aa51bcb470032005c511496f91be07bc4b749db8d8e42724ebc3e5139f1f3445945998d620c2c4e544d18f821aac3968807146e237426887051b2a3b4451c8e5f005a146c5168d0d14b2329c45991d5109204dc143805b1a9a19fc4fd84d90ae513464038a3711ba1cb435587c109a215244ed8a5914ae28bc68686db116211cc2cc89d70989166628d89cf0b32128a4f7c38306b9266e01d899a93b7201c51b88dd0a92134401d88df13de057c39686ab0f8247544248933122e27dc4ed8a9d0db628c454288b11543145c33f8572953b1524537c473098928de403872d0d561f045488a8f152628bc72f8d0d1d76329c36d8cd51ab638a445888b323aa212c14381930a360aa409b8c63125e26344b482e3189a072a268c8070e5a1aac3e08a3711ba2a445498a2f1d76134436d4a37900e28dc403872d0f8229bc53cc4d5109129be01d88070e5a1aac3e08a5914ae29545178d0d19c2329c36d8cd5116222cc46f8287093a04dc4f7899b98c6266a51bc72d0d561f048ea8a5914ae28bc68686db1cb222c42498b3d141b18342d249ef900e1cb43e082b50556356c51b884a93471b243658a10933715244cac15f188d2626102838904812566061830d065d1e161ef836b133a28bc19a832d019a030c440830b0dba1b7c3e587cd092e31623bbc8f7226d18462d385a9029a34aa2eecfe51949138e3598c5e89071d2444842158032006c01f4031806208541ea85dc806300c45bc8031121a0dc4018821516d6120c5418d3b09c5120e1b8848319f229dc271d08716d1120e74c83d50c1a0dc418490ba806318440058ff3072a08544568031081e23ec48c836f07aa0c243c28ad915b62c745ac8bf717ce1ddc5418a7d133a33847008cad200a0cbc0dc81bb0182030c8e28c050b4e16a432484930fea4074611894b220a4064485858b09c612fc35a8482929719946b947778eee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bfa761c49f0c4626ea731c6b103261b726e6c81d11be0ad459b49cf87ae273a65fc01f01bd2d7e69e88de96b71d9c44d4b5792da07e2545cd490669017e02f8a8a96a70a14145844a969f0a0c1724b4b81d602fa5a3c6631677108c4704b378d561c1a599c31513dd2cbe1c1911a96571edc3568e110dba0f240dc8340964f0ddc2414a9f8f8a37da493c803197e3c5a48cc48b099d028e3ea88ce813f1d9c676409d901e214202fcb3b00be2d1a030c131088d017e0308b33166e246420f809f1cc6028c34f865b11ea2d5c02f8b5f079e2a7c5938b2b013a0b844934a9f923223d45ab8dcd07122d3c7ab8a9e80c3027c73180a31d862d6c34f865b24ce2cdc46e8a8f1526343475d891911ea2d5c02f8b5f00c238344538b530f623134597838311361cac42582e1165637343b29268953f2a7c5a552679232499c4538b5310062d5c47a8b46966f246459b88f9168d4a0630f861d18c549fe41b8f1aa4fb0f8c93dc62d116949e6453891a9bab0b646ea52778f920b7c42552758df21bfc11b877081431d5c44b409d814202741b3837506d62cac5978dcd169e13445a581e10eca0912939c0d1066949c63e488b30506212a937c3851e3149b608c88a90c0949ae210881d11bd49a65a58a9f169d49963a88d97808a0dd46cb4f87879e22ca040c53f0a9a212202fc0a3013e020448c88eb11de2d6c7c3805e9d2f06e46534e798a0a180261ec75918793886170844a924f4914470405f91e62cdc030805f083e2ccc041c8a31c19020631b892680bf39e45a588f3166e2d5c03080a1013a020402f808311c22a4472f8d3b1d2e0d9c1bb836d16562cbc0f082451c420c541a0823b0e562d3c41b88bf11920fe40f790f71bfa1e8c5a94e7996ae23cc59b926516a6227c3a08e79112229ac67088e1083e2ccc933c31d00c22232932c7411c8a2a4469d8e791121498e1a280b31dfd498624684cea4bf0a142224f558f5a210446b83c908893b1e1b2823306bd39b60bb84469ccf04641e24e0f8f6e1b726f6c7cb1161339630e88b080c32cec0308b479d862d6a59fc9f90ae926ee3e08dec80ff186445840619cc6018403f8b3f0b4a12242598e6300fe2cfc2d284890b4e020c35f86c5099e26ec4f8c0b30b6d024e88b844680ff39b403f8b5711ea399a03fc09316961aa403f8b3b0e8627c45a38ec724b527c60498b4b00fe2cec3548743093e1b6c5158ce11cc6028c04f869f0cb627c254fc8eb09a22d7a484c743121127c676388dc80ff024c5a58e6d1cc6020403f80830f821ebc5af8b5311da23ac36386cf0d9a2cdc5a38b4f13763b1c54f8a4f147a2a4c75a8b3311ba196c32e89f10232341a54fc4bb01d616da049c6c116a61afc5a786c31cda028c05080810106024c5ab88e90ec223d45af883910ee2d1c40887ad0c4622c42678a7d19c23d52049c6c50d8626ec03080830d8214245a98e6d1cc6221c051809f010201fc0498b5f0f622a7c5a3869f11f2196c59b8e45151e343445888b30c320f3c4f88b3315c704643044a9f8d822d4c0498b5f0d7e2d3c92e8b3a812739b4707889b11da23ac59b8b4707122cac59d85710d7e2d3c39b86c116a6200436286c3137602943548ae301262a7c170885114b2295472f8ce119ca1c1c72284bf0982198c8454e0f8d7e2d3c3608b531002398c443872b0dca1d9459d8b2b1c1e2d7c47688eb11ae2cdc5a383c905c215c44288a5f12422a6c5934e0f8eca2cac59d86e911261cac35f8b4f0d822d4c400888b0f6249745a388f9166e0b848918f251c1e2cba736ce63110e225448c8b471cda1afc36087610dca1b9c5a78b5316ae233c59d85a516be2cfc92ecf030c46295c6868ea8a4b715c424f884915ca1b6a736c919168e398c03092570b4a39b292cc6231bdd495e24484b2a4ab12248fd525392220c4a928c6df11020cc2927c48b0f4134563ee84ab0f4215842484c5188560dfc032924d027a050c62883bd08ca229c15d8d15068149361bf8342a4970bec43a520d8eb248326f3c74b038e379c573524987f20c5c1df52478f5e1e1a55bcc41156d491654b924392421112899c36122660d7a920c14b1ba248fe00f80e0a2d345a41d0523d914e09ac3d45235868a0d040a49234a4770c5c1a0923987ea0fdc035523786321b141a283410df61bf40a48533246b0a840355233984248c63a68be0a0d70aac835522f8ebe33b2916c8b1116a1f1c1ec8df692131ebc484522b8d8a1bfa914c535029a01aa661c58b1985489e30086031152058409d811aa44b4884451864d08b23514911c3fb11a1488645188d3119e0ff46a2521f913e314c20588d2a43b234c46c88890b561bdc1a3521b945e267456986dea4331d7490bc2030e45386e3e58e1aa42b0f541f28429136637da341c6830cfa22d2341ca8912421a0a909c31924230c6c7e6520f91be34d40ab82ad188d48363ae87fca41700b401586e2a413016c52587cea40f1b545695205987631f47034e9d9d3a1812901cb270032006c00b8a00a403052406f51ff90022e9a6eac2df18c900460088dd49c53004471445dd80221772723c0111c8d2b2e0088aca842b004410a4d1d80223472728c0111ca13dde0088f76a00700448014a9d80222a726d3c0111b4d18460088610906700444194e33802238ca884c011221136fe0088dbe8c43) (ReplayFast.packedGroup 6 0x400a9bfcd0d19b14df61708ee2a6f7074c1a0537991a6233c9bbc7eb1c8d4dd657386ab1a454a060ed86fe87372a445478a43110a0e6c3c44f6194da29ac6868ce1223a4a047b0880d0bad3d8621390bf1ec224cc916528194d6338488e8a6d1a1a42fc4708d350cce24cc623928124594dce30f8c64a6e3099c00c536f841607f43b8486d8d3e21b4350536d878a05ac08e536b8af21a7a9b4c3f107de01aa9b3c3fd07f601aa9b2c8d3119e0ff468e536389ce3192912c8ef24494d863568e110f6e323a9afc42b06b9497e145925ea1770a1c85d535d823a01ac0b583fb26b7097c1df53599046209400b5357a6ae1b3436789f4a6af229499f87a9058e208c8a65355a6aa2e2c39e8c14a6ab1cbc3a48b8ca45330743a48b9480bf017c914523580be48d291dc05f2475489602f9224a443017c910523780be48da644c05f1911004602f80109c53017c71445dd80be1772723c05f1c8d2b2e02f8aca9a3b017c68e4e5180be39427bbc05f1eed400e02f9002953b017c54e4da780be369a308c05f0c2120ce02f88329c67017c719510980be4422310c05f0c41439602f90e4a1df017c8774fdd80be3f727eac05f1fa93f9e02f8fe69fa7017c7e9401980be006200bc05f002d006e02f801a9e13017c78447f580be1fd2785c05f1e15116602f84589e3f017c78f519180be46427bcc05f1ef13b9602f8ee494e3017c5384de580be37926a2c05f1a89344e02f8d129b83017c6e04a6580be299267ac05f19e9297602f8a5c98db017c6364c9d80be3272017c05f005d322e02f8c8a80d7017c0354c6780be319a629c05f18a531ae02f8c6aa3cf0f141df816b23cd4d4e39781c9194e0a2c196535180be434c00b801b0032010c393534f8d561cbc36d534d80be18fc31d806a81f324ac07c8eae9c1f1ab4707534b853a07aa9a4c05f005e08ea9a3c36b12b14d1636186c514354d0e02f8e4711a24d0614f834692c7017c00d89629c6f157c2b18e36a67f22943d050659216318c18590649bdf1edc6f7533d80be3c243fc533b80be078466486fd0a6648d299cc6a10d4a14b4182523980be48e299bc2a1053e0d2299ad111222e3e1a999c6231dbd4cc636486cb13e94cbe02f8c530f454cb602f806b18da13e4300485790aa215a8a6c05f00364532959c05f06c21c949598722a65705049624f7b82e63dea994c05f0c8a192403553278642007465a838301662bca992c8e51cc22cda991c7a90f420b1c136532180be006400b801b13e54c7e3d087a70d9e4c76162826ca43f017c90f88ce9b7f017c4768dbea6070e447c58ba51f2a2ea444c8f5711da4c0a7cac3911f294c6e2ac848b0a0d4c66010850104dd4c5e0758364a62b07547ec52c582d24b12434c6a110d21a7a989c14300914c463d88ba6a61f1d54391530d8d5a38443db8edf10321b7470d8137050e24546318a17188e198c333862ea61704441e2530982861a7a983c2bf10ed4c162e78b9aa6072e8c2688baca60323ec92552ff87c20b7c22252fd92fe37da81cc5f10bd6056c81c52fb81d2021297cc16f017d44ae2a8912aa5ef3fcc5cb52f589a22ea2979c28f05f94bc602f869503163de443c52ef84023772976c0ad02054bae1238788a5d33ad46cf8f86a5a3127c96852e7841a1c8a972c9cb25c72a3c47352e19ce63b7a96fc55f1aa94b7647c8ba0a5b720445d352d9833e094a96bcf8725ab367c8b352d3841a0e1c1ae4fc18d5a3f02968c7311b294b3e2938508a59b3aac45852cb9772071c5bf52c980ca1962963cbbf0f822ee2962c0b90235085602f801704294b0635592c0a587302c2e08b72a3ff2ea48ff8ba4a5831c14399872d17213d767ae8bed0c322fea95fc4110c1618040a085310cb14af6100835ca577052420b52b987120f1c0d6820ea56f017c00c801b002e289295ac9211f3d4ace0b78c8aa5630b2c869525b81da16d2869c05f21a500ce1938032a42b0f7c90a4031864e00c26f7c7311bdd00161088004a4b31cc492c4c7b8f5e31ea003c327000d34563668d149f871dd47e14e598f7639626e4c3211b9120c602f813d00d520be417808f106148561f39214806308440184def8d5637ba92ac74324b53b0e3a18ec280170c9c005508b8072422a68ac4f31a2938e61b88e38830b025c0c250a1959a4282923c6ad248d41ee1b5907aa0cb0da483245d98fce176253dc73314f53f462b18fd09fc31d4c7f0513b8e6644ea484c6ad121148664149218932b026c4ca4fd78d963f5a924c8a3249148f6367923c9f1b22947c64f73870a3dca553c475154d282613f8a08a04b1b0c81250f7858643da48cc55912311bae3759254a3df069c8f749a38d8e268a957c05f0032005c00d89fea55b017c00c80170036289a955c05f002e006c00c8b0aa5532e4c1028c229aab017c6aa50d38032434a7d1c3f31f454a9e450888ca54b00740ed8efea54722fc48152a18646223294fd0ed20314a761968335061a035204ed06b01394a6e022837504554a6600e80dea52f0c5477f9263003a44ca94ac01f023538163a88e04a5270f5458d52918cc235ca947ca0d11614a361ea88b299ff07bc67f52598d564962945c1a703cd4a261fc88d6a50f09ac3d1528587be32946e34daf946236ba941c1fd06b92b5e5168d4915ad49a6223844b05560b92933c01d034a)) (q (ReplayFast.packedGroup 6 0x221ca1682c9059a1ca415f808b28f61064249872b10f250e4a3e946328fe196c4708a91145e5204a3c9174a9032fe42df8c12a8f33f0ca3c547f88222c3c301547d914210444808b0f0cd6180a587c4b50972007c587547b8a5612e2a3ccbef0b7e3022a3bc06700d2104aa16c48509694c0e981942d126251c621a8018a8b73e9c4708a91151e28bc68686db116650a65e683df17454c0ea1694291262006416282cd1aaa4c0c36286f51e36516a498c17302d624c43025303a6061b3c4529468a8df0b845e6546b88620d4ca30c9031131516e00e946f28b3221ca2d5303a8d650b4773808b0042007424984b300ce14ac08d94030c06221ca2c9471057e0b3420c81b90cb62284776872b0cd651843b381d3046e2264481930311c22a445478a2f1a1a1b7c5dc8c19182e4f7c60e546183722284395876d10f223dc8179461177230545e68c1718122e2c5b89475a2aa51ce81f9100a05f2fa48178c12a8c33bb4a30547191420afc166876910f219ac2188900a8df169ca179402a8d71b2ca168ee705920b340458021003a12cc033806928b2046c3018fd70cd616bc7d7875f196a07b2a2fcfa728d63072a14d42d0042517ca1486c50dea51bc00c811702e6180c77384fd096151be19182c928db09940db546b98561ebc617545fa85a517aa34c2cd058a1e8aa33cb93178200145d554659352361aa31c8fb10f151866b886dea8bf008425a84b10d8a1bd4033852528b35164a2ec17302d6180aa2cc0191aaa5164162945b911206daa2cc01d02361822a2bd3c91fe650fe5dc8bbb09a22efaa17c13d023550b6046942d011e0c7c21c942f287e1bd425794490cea515a9b7c02f26dd4f267f98bc2a6df0c7c3b8936f070a06dc9e4823aa8af461c30194558ab216c271bcce122a909c618f808f011a00747c6820b111a06dc71b827100ca046c30185590aba38d2a1fc08d285a008400e84b300ce1494a1f54418612361aa17c021285e5102a29c6b30e0d51465df8bd31752303c61c8b76a89f2fcc3598bf0a89b39bc5f8544b914233d446b5449a726511e1bf8340a8870c7c01084b126de510aa22c021003a180c08d80670961510e0db806904e15106a1680210962023400e8067287f046c33a8602a84b50945f7543d9dda1b7c7e18ba7038e2e3aa1dcc2918363f0461854399852306c6118c3122aa35bc7e15131a26230a2a1bcc1710223052a1ac38f068150ce365888ca863305c7378c149ddb3bb460b86b3182950b619188a918fe50b2a17c4f5096150b6010942d09ea12caa16c8a90cea1802a15cd6f0db550a601084b4a84f134460554258c463022a11cc2f186230ac46a8c1ca8432fbc5f98bf511aa2fdaa0fc3fd00d547868f088071006268c4ff541d862e45b2a0dc84b109222cc458856d026e0a0c84c54198a2e4262a0bc11102920f12759ceb313f9505603584fd1fa5504e18b88a90f461f5c7bc930ba4724c2aa08c63f0b4d1e9e612861917fd1e963d388870f493f564538fd4a1d3071c1b4822699bb1cbc59b8cdd112139e64528e7894cb23cc8748a64a81f1afc2db85b50abe498240ac1f3102a1c1a290c8fb0a41503629585310d4d502e1779409886211b2a03c2fb0eba090aa02c4090fda2342878c31721e1500e74e8ee70c11500631e9109119e1f6c68e813f02924ffe74e86091dce16aa9fec87910e60aec147876305f928362498a0ca7f71ec43c353f991160d129fbc0e90b754fd635f875903aa326a9f9c7290e4e1afc3b953f18d7e1d64391500b81f6402a9f7c32127db0c7c7e653eb8f62448a9f4d1b10f5e317a7bdc16d063a0f1c7bd829304dd4f9e1908017041a4c5a9f2c3d5251a37c41d153e3863e02129f0c4890b494f7e1ea8f5ea7bb16a46e780dea7b71a3c2d253d9a652169c9cf80dea7af141499f53d58996010a486c5c712194f4e1ef8446987b1afc61e53c5899a10cc21893c4a7a3132c39453cf88560f029bbc2bf10f10686467937703414f3662f86dc85b742ec16d822aa79703ac2dd53c985ea09c29e3c4331aaa0c541bf8431042a0d829e2c01927694f0e416882b04294f064b3892aa77f349411453bd8fea21da9ddc50526454bae97583bea487490c54453b9862a0e0478c53b785c23c929dac4cb099a005c02153b3828a01229cbc31507024e5a55fc7b1157d4ec610690e50b752b3e69383a30c1a2b3a9bfc3cf21464dfc4df53af829603829d6c7ad21f54eae1218241052e0c029d4c31507024af29d3d3a702964ca407053a7a73e03849d2c06b274712bc2d2539f80ce050c9cf53a18826019c0a2814d273f0c1434f4eff9dfe038403281e6a73b0a5c17f539ba652169a9ccc1e3246a1bfa50fca1f0d1547f615e82fe918314d446088ed23fa11ac0a3806b052a0f0c1df8f3702c20c9431b811ca3fb14d4460829b00d605048fe83c105760c8c17f87d504dd412e40c904aa72f08141b0539590de218c151539388020ffc03553918b4e16940a4853300d5458e3028601022213f4035509d87be27045418a91212a111c6268df3050a483c098916282eb0f7c4e08a83088e37cc0ba909ca71f11149c6cd4f06593dd645383fb1ee94e2e1c4889aa7130e0418a9234a70f2dd41bc8bd082cf1a9c0b3869ca70b07f4020538391a2233c3278e46a703228c4464e6f902239bc6fe500391da) (ReplayFast.packedGroup 6 0x54143ab8675111a133c4985505859253c4a74550397d2172460955018cea0062a6bd4a129ad53fe1c19296a9fb3a64a7dcba91d522e9aa7ccd550e5153de3ff8728a9eb03841a354f3829605341a354d79cd60b24298860d29d218cc31e94d729e21bd4a7994eb8eca1d5c7f98bbd17862edc5dd8bbf176253ac75454f38bba5352a78c6331f5d53be1c09498a9af0b24a748e6b0dea1d8c3aa8761083218cca7785310bba535aa77cff3177a2eec5e08b7f172e2ec4408837111be338e6719086a9af18cc31e85b1099e02342a994d6a9db30a46188c1117ce308c61693df29d73c8478154e99ba20b22a24c3152891539e0db8086a9cb2ecc0058b9ca9c70c541a354e1972630b45d593eb17a9537e452918b29b93e5e452826100321b3c7cb5491862a5242a6ec16f02d6021419080bea9b70f541e78b98a9b32ee46938bcca9a74e4c1a44e6ba9a60b2429891d30b6e17dc92b8e6aa9af10e44809377859a4ddaa6ac9031aa1534e164853129a3474c2d854cf8eda5336481945aa98b0b24a17c53109654c7618f832101110edea2f83b6876b0ed43055303983630c44dd8c2c9f3316dc735c35711192ade17c942e92630d5c2db43b7945a34344589142876b05040b5811a85934c0c16488a5156e531437394691cd612b449883b7297a022450790970ec21d5c41b8f1b076a3b321dbc8a50c0a0edc76643ab801e0fec1fe83ab00d614943d44e6b9f3205cc55b82c9114a53143739469297a4c0ca5a931d0ac6006c5078e6b212d3e6616494b51f31532e91c8346a98b2adca6294cb05924c0c49894bd15c24c742b1801b1f99532e55b82c9059a2b8498e54c585922294a63531d914a1e941dc86089f3322943004ab7956e5314256930312620b2445286e728d21bd42578f991fa2005c50793210872177484190970eca39f40035097802e10427ccc8a528d2106430286011f3203dc08d850313e6019409f931d11ae3c6c51287ff0872177484190972881532654788de9cd71d8473554c58592229455b86e728d24c0ca6281731fa2006c98f54c58592229455b86e7260639e498f4f99914a3e6400b54c382d6181298fd4b5298a12c255bd4c3059224c445294c7263e007c00b8563156d4c7e98182c91262229457086090236019c032925726452ade55b931f0965531e5708600a9870b2445282cd156e530aa3ccc1b28f230c298fc069263d53160349322a9870b347f7931e8823022450d85c90cd628da164c411059253063738ed8a97f39848aa5175915231d48ba8600a97b005c2ad8ae391522b8a4f8c9f10b4d4f7e5e08c29186230b49ef8baa9cf70c6c73d45dd862a0dfc2ee8340a97745545dd830907aa040494654b98cd6527aa57c8b50c462fcc7af8bf4a95b0c249f2549397ee30a4a568c30a8bb35fc2d842c9859251749819493295d52de41a92aaa95f51741649303086252bca3d94b0a96b149424384b0a8f716d4a3d85b0a9672eec4038bbea96308546bf85baa95f51749da85b08593517420886e70872023c77382c91142235c304813f233a046aa55cff111213a2e5e08bab06120e8a164d45d08724c0c15f82c508221bd416484ad095e021c2d380db01b2103c151806a85933a2ca2e8439082252ac3b087570eca0b22a35cbc300162eb2164c2c90cd651ac65a949ea95b2f9c6088c2324ba30b2a55ce8b295319ac7d754a7862a498c1b04e8ba8ba3a2aa51ce6119cd51760468ee728b93a2e9818439011e3b9c3018e8b2945529618483cb0745528e21c8087294312142d84ffb8d663fec8aa549fa79252740058bb3177a2ec45dd8bbf24ba2edaa4ecba9174a2e6c5d08ba724ba2e72663ccc71561526e5e89155179d104620888a92606500c08c83b7115222342448fcca2eb3b9c24380888823104449891751142500ca1684bca9330c541a25497a5962e5aa4acbdf182e2e2c6048e051831524e218948ea5b74b6c5d2549186fe2bcaa43c5c9181145d68ba841112624c0c2189487291f19d4a46c01b002e3f32a45c8f712f5521e49885a7285a2b8430154858b6a16c410a947b81d6131c0215175882224c420c8439059a0b24a42948b0cd6240c8ba87690eda516e1c48898a2eb240c32d84930e5645d46a8875f28b630746158bd7172a31ec617545ba90e516c7f986ad177945d6395917528f6500a8bac65b0926221c44487290b5e0d841b39174a91724c421c9485057e0b3404784190cd6522632d84930e562c3c43c89010ece1d6c8178d71a90e35c47e1905d97c64174606548797722f345c58c0916e251cea3991669263023449854858822023c0458ee72907180ca3dd42d0b4d50ee6158811184948165de8bb9178248145df4b0f8a5615f2208cb0f28761044a2e947b11521044300543b961e22a420893030c1204641db8087091222328bacd7111c22a4469d889128752c3e8ba816b161d45d68ba84110c0605cca3dc675003612d2a17c8f110f145d6045841122ea2c3c304542d816a50ba8bad17528f650b28a1cc1d1856450c617547f9f4e22caa16c8a1110e50b416482cd0e52222404584110eda2c3c1c4860306c219aca35547ba2ea22841668889057e51ec981876710f212e447b88f5112601a4a3b81e706823bc67f98ef0a8fb17045b25175910e50b416482cd0e5245d43b454799846134461651759142))) (q (q (ReplayFast.packedGroup 6 0x374437380671d822232ad7cc15171a2f3c5738ba48f03071c3c08ae6ab5b310c36d55ab862a0e0ca4c888d03562bcaad4d57517e1569e6178623181d55d6aba8c249d8318248bb8ec0a5ab4b5469355a58b6212ec67355a3923216c2ad0cd271b3e3ad2138c27129e23742acfc8071d6956761b88cc0aaf722d4a6d8b971be62ebaa93d4db2af62e5a77ec8b511623bf43d88bbf1a4e2f4aa22d03f1d694c76335860084e3549c13886e71142382e9f7888c961f459c87a88dc84e32c3ca9382710eaa1d8c16486f51c164c74a22559b977a30ac6068bd1171e44045ba54458e5612c4a22865b0cd619d4267959b1fe62f045de8b7f17762e5c1b89084ab37019c18a929706fe51dc2db80eb29e951162588067296a511430192c51d8216ec1b284cf011e083aaccc81119ce37f446e803b056a15240af8668ab2f2ec420f8bc4ab2b04c4225556b91c25156a2a9528aa6f434c10a8362a8ab204484b54438b6a4dbe2af84cea63b3ebc957c66b290651547734b0b8f62212a138ce0b161e549c37a86e7059209c43b88b0b255e0e146e4957721a24dba957c8ff1f5e471433590efa6261a82585c771296a12c42958b0b070a3724abb90d128852c2e03395371f5d09c637a86e7059243bc075803f063e09c477394b71fb22c2c2d79483288943be95790ef296e4c741b255378cd654dc301554baa363302a90cbbf00162ea2a37cbbd00162e9a98fc0b9007d4c469888ba8a55f3c54106808706420d928a6cff3176d42f65e18bb70c462eca84bcbbb083e2f3a671c17119c5382e587808d1dce19dc30181690b69338e0b48602961f549c373931f226e12bcab58763114a1bd41649597212e2c3c67194491fe6382c9909553233a021a671cce31202565284bd137114a425c47d94491c163c6caa9946f0c0a4abc240829305f21a542354e0b8ffe20949ac801926424adc8a6908314360c241b883d5006242f47055097a26e22946718f1b2aa651bc30285a72a96005c84b8a0ea8df51bc7ee825d2a41338e3ff882526b24ab400c9321229a258c5078eb506ee338aacbd5270dce22949f1888cab2b4ff478d4115914a19bc302811502c2216442d86a2a63f549cab588a50dce52d498f87a10f52208c8bb9370a26f22942819136ab270bac1515591a6e2539aab5d56b114a549c37387591d125622ab5d5270dce0b2430384af2ad552c6a5893cb111a0c7c043556b914a169caa38503123255ac30285b72a720d3caa450f5a1ea2f4aab5d56b2859563e18a8381068154d67f9953528cd563601c870a8c0f2294a5a84b1263e1e843d4957300ce0074303808d106d562e452808d2ad619dc3025589911a0c7c19089f30016282aac3c8a50a0619b430054e79e364ac4a738836ab0b0e840ac8104ab0721441428848ab032dac5c29051178d55fe5e78e21171955f61d383a30562094aabdc3df175d55e61909577870a2c5a7bec13f1ef9138e60684e3181547ae0a491eaa8df0194087808704d94aae9e081ca9faf51bc5c54b0ba5563f5c585421f843e2242abac6231815181e452811b26e2158c303555f97de557c5fc554b914a55cc27e95531e360974aa555738f420b1c3d452afaa96169a759c017256e4abc00c8eb2aae307ec0db556f802e4adc957801913fa008c3e0934eaadb07440db556b811620dc08a5569811620da9f1c32127c5559e3e0928caacb07741a05385896614ac9c2553791fe1a8c0b08048a70b2b8433595309bbb2224a9b8ddd01664e12ab1c4d117a555869468ba0aabf2fd42688bf0a84f3024a138c0ea98f531ca0195410b4d5576444888703ae06dc1498346aab7551c25e555987aa0e9aaabc5b72aab02cc7e655538d9e4dc478d50d5aa8e169a08ac10b022a4354035555187260d72aa7ce611d69553663e914aaa9701ac13680d9010d55262db888d01d61b3c01f55478c02550430450d5a1aa0212aa2c35f06ba00fc1038214aa872284a0184bd2a8305b4a16553f9142531aa93d4a92a4d54f641482f328c554ee1068364aa7319d433b85b71b9208548688fccaa6f22247635535976217245db553397722ef4a4b86ad0dbd54c6301869f02c2520aa97cbb9083e2f32a96cae1096614c4300552b9786107c5eb5529977a107c5e8552795c212cc03385312a4b180c96285b4aa47071c5d645838c7a160aa90c0170235547e3198582aa3b536445a8edf1df9546ea8d88071006307aa8dcc211022309aa8cc6e71c19543e2d8950f0b6d523e18b948eaa2f1d8425955058f622f4aa62d5050b614c0e60d8c290d5a4c0a164c2c9298a545645484891c19544e13187a8aa231d8c259550f8cea0852a74c88d29bf0c941918fcca99745543de88192141531616494c12989523e19181e89fa30064a474f97862e532a1dcc3b90c1539ae0b7821492631ec41dac80122450b261648e6b0dce24c445294691f2e229401083b51fa205cc00d4f97859224c44528e6b0dce51a4a74934d29be05cc7cb948eaa1b17d499f8563106d537e4988e6b0dce0b246e885a3269a2294a3494df1f2e5212a6bcff326413e665e08e9917550ed6452801f0a0a0ed2498ce6b0dce0b24a6b8931090a3e626e0c8ed1b813e662fb8f98aa17172c5b54eef9fe63bbaa84c5bd1821541e31c806aaa0b05cc33a8d5500360b343944931a9ae0b242fb8e6b0dce) (ReplayFast.packedGroup 6 0x544403380690a4a2b8c50d8041007e47944488a6b19c2362e6c5888b06c9362e6c594149e7b0c8c79e44118ed637fc46a827105921cac37386f5226e10443b191e118fb421429288a9210a17fc7a191370cb60ebc1e3826304d201ac0a4927f18fa52f293fca1b13fe008c8f2880719810ebe19283af010e49fa8f0c8a926ae431632d88a913e217fc1e083251436008c8f295c488231bd4373876b1bfe09c44548ce305921cac86291e108224d5e191826b035e06da208c65b11524d5c2ff83c107860c9413480850822283a9abc8a915c645dc99f93571436282c3ff959ca3c337fc37391370ed6196c46a82711152338c164872b13e217fc7a191e0a18b1b9c3b58dff04e20b248428525296a0c7484285ff11520f1c13190c500d54216454860907661ea27a1c3231e8531f60b880be8ed737fc46a827111520b242498c750c0218148b195d10a4a140c08b8263210a1daca88948f077e0c8c50d808713fe008c8f28c7ca91f098c08b88a918ea320c14e94e70d9e562263ed56f18fa30fa3b5d08519c637fc13888a922c6098c30281170c02140c46a82c909261cac3b594b1077e360ca47885d054552c64548c7519060fbc14e94b10d9e3f9c7ec8018a963286c50589fd13fe27d4a5581c72a9942161388dff1152458c13186e71e361bd4300850311aa4214151885d058220da842cdff04e222a430085030c0a045c8b182630dce3c6c95886f518ea235464195c700861b9c13888a9296138a617e88789bff57748428dff04e222a416495df215a18248bb95e32bc212d446b8e290766216443795012bcf07ec16755e384e222a4aef90ad22ee421419182c92bc657961df82652a01578eaee95e12a2201a46ff8ce304e222a4aef90ad0c1204448bb865b11aa421416484930e560f241d9841705f6575c98e8675003207ec16787ff10b233041b3818f08d957866ff88d50edd577e1388dff115254b2aeec8d51bfe1da2aedc1fd06ba08dc0db55d9aa362372aebcc29186238ac60d54cf8646533aaeaced904e1574e45486010c0a1494088806aa10b235413882c90e5645d432d90ad15c6286c4ff8a11210a479601f804123c9574613888a922c60fec46b51e1a3c2573e192888ca3c3286c505802313ea4784ace48d591aa09c445486c71c1957168f08cc091ab571413888a911aa54b457091770e56338c3ae8ae32b9e12cc03481ed064619d4ae455cf8926286c50589fd142227d435681c706e236bc36f48d5ab8a09c445494030232573446a4f499c8a200c7a455cd8d964a8246ac49311a9572e19195c98d964e141048018ab8b09c445486e70eaa500c08c95c4ab8f097c0db55c5911a0c8ca5b55c3aa3639ca647c7b1191e3d7aae0c7570969548ea918b94a96f021c0448085296d0a0e5368a731a1a290c75d82829c77200c61742839ebe3aa43d8813710961e243c582830d7238eaad3d5a717e956e65218788ab630f7c7af4e21984e2f447108b8e9e8709ac1e34ce384e222a416483172b62338c29885a3269a48e47a18f9699c756c42d380db04e222a4adc95c1062e0b24570952d0cea338aae0c3172b6d56fe5e687b717a156f62578f96ab733ebcadc827091ab284450d89fd22ea008c32d88d4ab7356e44548ae1263956ee18b81d3003209940fd82f1077e0cec11d55b9862e22a4adbc6e7111956c66ff84b4aab7188c5f94e2b9c563f0aa67c019040e4e12671cd290706338caa2546d9d263d7a9c2d46d003137fea60827093e34cfc2c1d573106d09c6138860713e222842c188cf11ae23b46ff8f07096537fe4f888a10c0e160c46b8e470a4a556c6ff49f18c0e09c41648dff270a27c43ad875f15c212cc0338531299e3b042d395b1070e0d7c1ae820b2aa956c62d39547114a54967f9946f2a422ee45bf8b97175e200c9f454cf95c212cc03385310eb63b042d380db2a8e221c45295250cee19d47e694b7041227ba6eec803177927c61388dff0c0e0b246ee951715c2019c29894cf0b4e549433a84cf13e2037aa67d5170a62019c57095250cea133c1c195389bbb4e141388dff0c0e0b2457084b30a62533c3b685a71bba551a760c8891d8156260438089010a3acaa8fc4d1177153ae0058ba2a9a708341ae53859bfe181ca8f9384a123424454754b9aaaa44ca6ffc4b50c0f1b9c30388a11bfe18f444685a7016e4fb26ffc60711421bd437386811ba252d40338ec1254d181e13887610dea1b9c30384af1bfe168ca5c86330ec218343b29589114a53aaa5cd4b9071a534aa5cc63329a937fe30382710eca1d8437382c92b6237fcadb85a7255e22243ab838706be3724a5c80ed22da180c33a9544a55f551ca018ee7011a50b26ffc2710dce1d843ab87650c0e56c4ac495b70e56169c8b692af120622641b394b90c06196cadc8bc3185e2e545eb8bad1e9640fc6ff55b99fe624c65bf8bbb177e2e5c5d7893117794abe6a380ed255d56de4529588ab63181c25782710dea56c41c6939324260d02ad8c60704e21d5c3b086e7059256c2a41c305011a1554a414923914a55cc89b8922ab6334a418a888d114a354448194b919c64abaa5cc5fd2b45181e13887570ec21bd437386811ba252d403386072b621d843b2875729725492adac89302cd56c6ad888890eca1d5c37a95b5071a4a5aadad4772b670e0c1a055b1a96a)) (q (ReplayFast.packedGroup 6 0x12e2303cbd507be2eaa119d4c10c0e08cca504b439a9a214246acbc12b422f52258c27b17f10ec645a88b129f60d341ef9504869b2e9c6f98bd085930094119853129a21b9c25695d484e3010c01f85b2846709c433b86750cd608cc63e80250bf217d42fb8531059212e425886e70eae1d94adb801b13e20ec4636834d1ce23bba1dbcb4317d90ec618e8e7129c509c6012863d269a18fc119866b18fa17e42fa85f70a62183416484930e5609c48e99257296216dc44691e107621d7c4ff83b71126240c842890305d6196c7ef83c9272645c43ff8ff328de23745dc86ad11a946fe5c88c2f18322efc5d48b77038e0dbc2c94fdf9fbe1192842d36907850ede1a7889887631cac776865b076d09c6012934d0cea08cc2fc85f705921d5cadb84ad1afe09c4a5883b1064a021a77ecb8517e62fbc5e393e91739188647686209ddf3bbca724ce388d6224c23243b7abb20edc5474c7d846600942fa85f70cb614c4249872b0ec21d9c3ad951723a6495c25c85a30c6619dca878fed111a478470695ab069e226447b8c7c9903304c5db92d5179508ce01282330c6e3eba4ffc2c719c510468df8be4869b0fec6404233a3e627fc20880250bee196c298860d0592124c395866b0cb201940a3814d069a52f4119942128be4c0ca1188b114fa33842df82d311b908ce24480211db209cc11987591d1254d2119c82f29261dc4aec8233151e343477e9480869b009429891f3097219ac4ff8411297a009429891f30cb205340a3814b00ca122401085f70cb60b2439586f50ec61d5476c8273069a4212969cbe10b862fc28f9d4f1004945d65d58c3117820f54aeb49ff8822122401285f523c252f2208c025059209c429884b10bf217dc9a683b113fe35a21d8c32304be0f1a012c025003e121c2428489076210442d8486f823650b48f9806523bd0ec645088d70c1245dc44683b123e51046208886f004a121c244927f22ea008400f82c9297a531c33594e70972019c760941b00d2019c3b681e725a651dca7a95249c0b517c7028c2ea9cf1bd43ab876529fe538e3ab8765293d531ea5e865b0912121424984ad0cd6531c44494e328b6431448154e38e561db410694d30e5227bc1c387ff26ae2372a5ec6750cee006aa58c6772a1d523e2b18834a9132fe487e8c12a8370e2495e4e0598562fa45fc8c1d1c0a304aa0ad55b18194d6e5f28bf50b7a303a9abd45f15222a3c5178d0d1ae230749ab8c189ae335c47de8ba6a6af305c5d195b1179935c67de90c3171d35be1df82bb08cd21be8ba886f11424d5a437c025090e122493f84110cd645d43b3875b0ec2196c010801f09261caca45886f0972019c03494771d82079ca7a8c7d9f7e3fcc5488a2f2a6521be8ba82c9004a0084243848924fe19ac208948b0eb61d9c3b0865b09261caca6388891ade35444f7885910de083c047948918fa54aa6b7d3c918fb35c47df95291ade31f29abc8e9119d49fe4528090a3cb2f7c5f785c516e147864529572a2eb0094a5494a09f830bec1c2846498fb54bc7e0952a926b31f449a50c591124bba84fcce11f7d08ce177846504660b3a842d085178230c45fb8bd51822188c96a50859f7e2a4469d94e329553efeab588dc869b0bcc235846510b20b3c1a695b69c0b1ab440192549bff2e740e38b849b170fbc12d959299c70b0c3944c8384020b3a63ec5bf213d27d65ef85bd181120de0e38b928823545401243af8aaa158c43c4091a2ee44dcab9801a804b09c445480252a3254b2012c091075e104413888a9059242b45718609076200944678893111a3f340d8835c804b09c4454841101220ebc856860907620f2401294330cb6124c39588372b6e3bb4a8d88dd11ab2a445478a2f1a1a51fc8a14837875e09c46718411115242b4304811115c61d8425a85ff81be169a012c5ff004902461d7841104e222a416488d7012245d4ae9832326b5024645490ad22ee235441b8025a15a2b8c249872b0bb628440128091144a008c40187b1298256247df875f2b8228c45168a0f13ea16445428a571c0a506a46ac8a9215a45dc2ff8837864657923b5cf3f171d17fe3ad87610da23b621d7c41104e222a42ff83af18ea180430291632ba2320c08b83b3053a1494a8b850304e21dac36795c92b211dae29295170a06021c41b8f1b0dce31f21d7c5ff04e20b248f283af07fa0fec035852515c63f321d7c2c904e247943b585ff059209c48f283af11aa2b8c8428c7d8d8e562246acae1075f0b2413891e508221b9c3ab9137075e3b322ffc41104e222a41648f3d11aa235c2ff8c750c02458c043808904c6360c41bc8370eae2b822ffc8d5059209c44548f3d0bfe2b8457186092b121b1c1ddc3bb0f5117fe46a82c904e222a479e84110dce1d5c49185ff078227fe1928fcc91ab0b2413888a91e7a1dae208876104e22b8457189fd0ece27d43ad89ff0926338c50581c7229628ac670803f008222a4a96865b2a2e01a403382c91b1510466ff88d504e222a4164872b0ed647948f0841118fa3b245718609010e02241d988370f49104646a841123c20b241388dff0ed6479445490c51d92235c5719588a18b37fc89b88d523c20b24138876b23ca1cac86251e1859209c46ff876b23ca196c454872b23c14796454923d0bfe3d0a764c88b115217fc76451e1abc2) (ReplayFast.packedGroup 6 0x51a48688dc9162d2c0e8db90c70d8208d46118033185a201ca548bc11c12237c75a88dd08322f5432d8dc928da2aac58195db2aed51b63608505267e39e49efc60b02823942863c235184600cc6168807186252a439585db185246dca8b911d03c20c541c08341079251b4863511d97ce308c616880717822d6458e93df29da2a0c53e867b1cbe338463e95d911be447426084270cd14ede1e793b6846b08d4abcce712a33503ca88c6c30d8a53f60758fcca93b07843608a9d0dfd49d618a86ff068a1b0c36294b8a18f39c48639494a36f00cc3b8513f8de61f7491a4ff98102152452c8e5f19cd31e63358a24846b08d401994a91c121b04512888d0cd60c7c1908fcd126a4cfc6e78e5095570c7cabc91b685073524686928d195a1eb463c4235a95200cc41787710e560a0c11a8aab175a0dcc5bd4aaba95200cc3958e090506289432d866b2bb224d454785a51a1a1834a7e4a258b6216d448c8faf0c02182c31c92c484e713046734235aa361cac4488a6b19c2237c20c8a6d148635246868cc10cb62aac11a87ad04e628945f44aab911654640758ec6846b382437f823503be57049a68aaa944b22445358ce111be109c2128a731d7629b45218d0d1982196c2ed827316422d746178d67010215c43344273a51a22cc5d48ba7072e544211ac88d06420c7c70486ff24ea06e40ef822f046a2c5c1398363059e03b45128ff929fa32b427f860d263a5272141d51b0bb62ac457a8b3117862ec45df8bbd172e0a0c65dc37316c90a0e3d888911982359c65d85710ada15a40af8283056219a2019d13f006654d63608e70a2a30374a9a513fa95200cc3e987631c1245446188bc11fe62eac5e0830907aa2e4c3608031227e40ce4ce8b7906de09241978bf7018240ca89fc9ab15220e8446f8247227d4546a5480330fa61b04a6387630e564542aeec3d506120e828a8c4950d8242147f9866b2bba45443ff87a10a0a24649e585bb01da554c01f55dd96fa2d841ea830906e6087c2e380c1238a2e128a8d3f9112229ac67088df006245445cd53f986e257728a8c0310b9e2d8a842cbb10b9e2d92272c1f309c928460be8c648067454401994a90ec628445f390851781433e1eb83d9072e433c80c5085984630a44088b9316b22b6439591f31ce20d9c1bf934517aa2de40528eb5079e107c5488a971cbe248463e8dfd088e130425f8177211528463b1872b142222441b391f294231cacaef8a77124229ac6708a6d1a1a1d8c5088c1f210a47ce18a8e710d861b1437494b927f142161b3837f179e425c5b98eb5079e3e1c223817d24be34d48424a1194d633845398a3d23e639c436186c5142203aca0755e193ce4412aefca6b19c229cc51e8bbb177a47ce4088ce711ba12ec32d94951ce13826378802480671caca5487630bb600cc5ae8c25186230ac5ca8bad27920dc433d91f3112100ce0198e09184630a45c98bab178200c47f983d522aa19ac5478605135203dc7454e098bb638245968b97174e2e945be8ff30cf647cc44895dd86f62d8a8f9ca7314d628f467091f29c133824448900586e2451a704c5db14da29cc5358d3b1a1a35244d48a3d19c257747f98e99251a19ec28f8e09200a2ca48f98b8ea00b0f541848031202a0dc48aa88df11c234d44f18f6316a22c5480255dd94e628f45dd8b7f177a0dc440894bb99ce3ce66608e3789763ce2704cb8d2976307a019ce09184a30c45e18c2b172a2eb401983711d6e4552704c60d1c12308c6148f9917262eac5e08a7d006238da704c60d0bb6577c53695dd1c11577e44895df06e22e0c7f185c30c662e12aefcb9717363fcc2e18633173957765368a7314d634ec6868a3d19c222d4aee8b8d183e2e945dd94bb806252eaaeed5dd165a2e5c5d38ff30cf647caaeec3d515622cc45bf8bbd06e220448f986b30f7a20548aa8cc10cc64852aebd369279d5756a8d88deaba30fbc14a83beaa2f196c6168c291c8a2a4c75d95169e073aec78155c989c257165218786a79f0c749e755c1a69a1812acecbe92b332f643118bdcab271b043b18859151a3c6aac8c3fb18d951c621b94709a0f19ac683556f864631faab5c63d1269399e1928e66aab74a240f18c6caa9b1b0476c533f8a0a124499f856113e1368e6d188deaa6b4d342d555338232568c30555198d8a1b0c77780430b75545e6118be7185a30c46148f030cd63042a8ac66b12694ade3028601022213e40354d9b98563a046174a25a56e289427f8d9aaa231ec4754878b2a0f18342708600aa0b046463a8d690782182c9a694cb029a149c32c55019a1a3d7a22fc69d08be1a7a4b1c01712c5539e26785b0a9c720941348f1aa99718d4a834ff9803608547fc54c78a06208c99f54a9a9523602a60c435002d52c61f288b4a9432074499549b97c217246054d819db21b0c3628d81292b4f2c98154939ad24d32a40c93313160b9aa11c025284318cc2d2541b903a1c1249dc1bb061607c449d52c980d24b22981ceef0b75246e48d83c5058a09ba8f9d59922a94786a4d88df25b647848aa8b4d16222b3484e8c24a3c32d4458a8ad1213a30aa842c1572995360648c8d8100853f7e305811904be096c02184c704653bbe36186c5007d31f66118ce718510b265418a85145e3aec6b894948467006c08b860a804b0b2401285310466)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3428284911c9a3f4a512c65b18ea22945124cfb9f5e045603488a50c6633ec73c8115285a47e2a82cb9b29e3170c5ce4c79914a31e29acc6cd0a0a2a8a945cbbb1a4e2f3a91ecbb11a4e2f1263ac65b18ea1f648b18935114a577a7b7c4fd247931d60199501121a31d432d916304c6578c32d916305ee098c03495e5114a3dbc08c83252a0a399c30583ef0a0624042be8879086e4d628b1c8a529e131d632d95e5114a18cc67d8c7522c6044431993d7004a4a2c06f91f8abd310641e352f9864a541497c8016abcb22943668505298e538c119530b862e4c2c03555e38d9e074419181fd036d4a2e2bd928aa7af0fd417b93d6abbf532c8b153d784c607741514a5d94ba2f520bdc9f902f539866118c2910222d6456c904f11ba398463e43b9863a22941dc957927ae208c4128963022e35a4ae053d79fce286c36693d68773229421b843512c6140c41183b90f49576e4528119064a541469083c72b9319dc13480169fcf1b3c1918fe6ab27055c3455579864a541289ec421227955ae81f9166aa2f07bc1ae5507886e10d44b1417b988e15d40bd868aa35b44ec62191aca5b30e9496c83a2aa0300cc3b754f1a69a458a8a8d15100d553b618b9239260552a604b809908910e6e1cd86dea83f14f43824f75a6063dd4a0f546d9c8e235a981c8a5260551a64fb8574a1c718b4871544b904a0bcc21692f108d54c0e1e083bf02224c0aa00cfe911be0aac15a822295671b3455953898cc2198c6238c630c520f8c45a534583e6207459b532d8a3e1b6a981c26300d54a2e3eb84fd0c6a14da030ca77124229b468683e300c222d2822cd0d145a1f2c822934ea4f700ec01c8708a44f13f429b51f187ce49ea6f6c6271bd939a639584931cd200928c8c291251544f693e913ca23b12843e586da8343228431b88ef0341433e2a29000a09f23745478a431a1a2a4451792e11c1e3f0c7088c930a360a1c09b8543209e4002819cb2b111225ba595ca2d1a1a2caa763c3f311b1341e0b0813b00912afe0e38e0e92df290c6868edf2a0e324a1cdc59f06690b6e4088889150629f472f8ce112de514a07eca8f07365402058ceb505c22afc5494033806622848f888a5016222a444488871c121cac2ed8771223a545c0f086ff0702563ca778a792712431c200805f0a52180c962942d08663b1a058c033115247c45e088a1114a22244438e090e561d8c5c9903305b60dfc86380b11fca4d3407c806b1fba076c8998a1b258a13e481285af0c0502c63958e090066229445091f111522f043b1903317260b6c1bf8be7184630a440886b318622d6458e8ad911122fdc8c88c110c46341c5488a8f152e397c6868e77102a31f4a2988b51c2e43b425f84c103de0f241eb87bd12560d841a18c631bee243c07380c1188e403c18880fd0161341e40886b311ba237c33084191a0e28e46868a43219e22d28c8d1f100662284704888711121cac45288a917821d8c8198b9305b60dfc86388fb2322532c1bf866b254a1a8c899818b01d601ac50d84f9244d0b6e5f38c23114a30a440886b311522f044508c3116b22c7456c8bd5079e107c75a8a91151e2a5c4bb8e5f1a1a248440a8c7d09822de4022837505b6111c0bb817d188e318c3de88b2a0672e4c6118c29102230c45d58ff307aa0c2401888df20662a428f8ce09121a3dc6a7885a4921b24347b8519191f60dfc2bd88710af24e4c9e38466a2134f1c1af50c780d24e62683c88906ba07bc32d8aab9eb61c2a53cd38928ee563a4b5c37706f22d823c7d34d0b490abe5dd881117790a0e2e88bc6849729e467340f981b616aa019ce09006603e43ed86c10dfe0a0ca5490c703aa077c9918c6d09fa003c467944b120a13f4035813f18da341a07cd4a9050600cc704872b0bb6546c8848c23185a2f0461486b301f210ec8c888f31822092c1088be70ae20abc5488a8f1526397c5218ebb18fa37f48c688512b0612fc26082a905c6262c4b584b703ee13bc127878e855f0e148c8843b1852308c3598c2d2a36576446f865b083237249a292a715560abc3d688c710921804ae48a56855f1bfc0ef8c6d265a019ca25424ba21200cc07c91f1050652a4a3340f9a21230a4a548bc1050630b4611951b0e562f5420f8eb515222a3c5498a971cbe26a475d892118fa37f40f780f917560c543b881e129de39c463f8cf10d86555207ccb59163a2b643958309294a0f2c81d83a1055e066412581f717ce33348c684c101f147c618a837f08060d0437981e318da235a8dbcbb31d6a2f1a884c0331c1244248c888f3126a44de31e85a4a0a7309c60690531091442614194a9006631e448294011269431e1418770962f18dcab54b03948e2a4a141d57900660a0c3f294a914ba1d8c704872b16063fcc5588af516622f045dd8b9716fe2ec45de8bb71fe252ac40886b314da29cc5358cc11a9228f432d86630cc2339c73b8815188e12ec25f93cb2606242c37f830d0372265c055833096071f9436086ff2b26233c884829d18d90a0e3f2863723e108d6316862b1bed00ce70490c7236e00cc18a8381293900ce11a91b7218e1b046118033185a201ca548bc1186238245d58b0306ce0e145ea8eb505062a3a581c2351756431c36094a9178230c40198e0916062a3c686928d1f321eb4306933f124644dc27e958b12c6) (ReplayFast.packedGroup 6 0x1d84af88eed0ece1cac2d88d51097622641b395f302ea2f0c5f48c1d172a2f5c5d68309079639720baceed23c205d4a1e95f482eb305c5e68ba32a5e339c72f8174a3c328ac5178ce119564784a2a8704abe72fe45e38bb317e62fbcaf395f2abeb2f8c5e28bb12bd657ce3db92e8abe325ec019543d893e50f2af7cd472bdb16c448c932aabd720445f155e790222fcaaf2c297053a11aa995c6012656182aaf1c7f103b21bfaaf0c1e30dfd574e5df8b7f1c9e2ebaae3c55d0a1156ee0f094ee8237023400f84ff0236182a996c51b2659567e5d186ab1749567663695439196099aa9fc5610aba12440444e2f817238bc30585270c09545673c92c927bd54261488c5aa7bf141473c93df277554061c5949c9f8f1acc7e354d9a9b222c445a92c70f820f3c5e94eb1802e006475889fca9b7149c3054fc387ea3f0aa68c37115f5528e3dd8a7aa92717e4a495415a82a30aa85ed51d217a5094a0a87b71f0e2f1c9998bcaa943062c3515487a9b622ca69bc1051a6e0b92048c6cd0a0a0242a32cc1d19522fe23cfc1190f3e399a91ecbe92b3a48f2a1ccbcb1a4e2eda59bca3d1d76202c59b82a910954ffeaa385aa938b27148aa53f798a6190c4508c6b11a538067008c62997732ec5cb53d784c6399a9cacc6d118e0bd42334e978f5e57647378f49152207bc1688a2f1d2e08ea818cfff20614c3614e829904754c2e62988d69f0304447c0930a822b09ac0db4033822a00cc3b453038d9e06da978c36d16c54ade6178bd72b3e2f0a94fc143028a0d0a941cb6516ce349c5bd51c397ea13445fc4ee59dca233a7f7c0ab01a93dbe3eb8f6e9f87097c0eb93949caf0c8cae34e3386460f126dec2bb10f133ee16283c098fb0c244cb4c7985e620949784b17914218f46f280a3119e3514772813f27fd10163f6840511b128de00d8a368ff73de44128fee8b0f4da4216846a834300740704115822a31e40d0863d0b0e1fecaa185a494bb395cae74587822a0684450863d00661804570913683432c5c5f38bf723861cac019811518f22c5c67d8be718362fdc7768e33178254245f38bf7093e30a46118b59163a2b6447781a117560c2452e8a91151e28bc72f89a90b0e3ef463e87ad098244146de4a5d90223ad452e4e33962e2f9c5fb9509244a045267dcbf71f862f9a58bc03318f2045458b8cfb17be19aca434cfb8cb63bb44508e332a2a18f46898cfb1f7d38cea8a87fb8c7a488443187fa962f045458b8e330066045458b953f0b4938ce49a88ef1c65470e3359508a2df228463685f50bf20fec131951311160f127e1c6372a11161e51689cb0b0e1b7a730c38522a23724abb4c7587960db422244b1976e0c245d0411580661cac2ed811518f212c460d8e61186112c663c811500661cac2588c15286e2f7c60b88dd1522397c67384bb0b923d4c60444b18066045463c8eed1f8650ec258950318ea23727e1cfc3209f2f842e78b729f87176c395811518f2413c2e7916f152228bc72f91c31f8645d62698ce6a2df23744088b74a2c704c4934504f95722ce45f1881111ba413ca515151863e4a0a63aca91145e31d2726c8a522a131e67d78e4d18f14546319931d15c25082726cfaf077200cc31985a5114a00945708dd31ef133ee5488a2f1cd2169263ace692841258e18e842b26d24c0a3fdc0250b490ee6486916e8433273c94f41158066540439585db0ff62c745ac8c2318362f9c61886ab022a30a43db881104322fdc1dc8bab12c62f048ba928d093a125c5418a8514fa397c5238ce118fa1e1c46f85492bc213ba4b1cc291436308c40886ab17ce2d6458e8ad9072a22a49868a39151e31f46fe88df0a920ad40af807d1266261c4b14a1b9cb2310c4eb49638f6e34cc9b0878907ce29146fb8a2f1c350ee6611881118621edc32d83b917824ba45ea838b127340cc51c8a8f1bfa237c0f7841910630c541ae43b998462044618865b11524c3454788df083255e41dc934d2b824adcae986010b56045c50d8831005e13d4add43b987ea099e0ee958e8433308c6148811183630c43db8b59163a127c92c92d128723f0c2a4815f145619a465582b51bf904563fd8c310cb6540445294a119f62eac1dc8bc1061204549a695c11cf2180407b84fd0a0601ac085810f12c6286c41282f104ce579c72684190f5a4f9208acbc1175622940198c1b18461aaca808be716b22c7456c865b0e5609dc03287d905ee04540128c110cc2198c8a88a83145e397c70d8c75127218a410c4939950626745438c110cc6198413b830907aa22946118b59163a2b6432d821916f23d94066817f005e0d9c1998939037203dc11d860b1a4208040fe90d312324fdc50d51518cc22eac5e0830916b22c7456c865b1f3218343138605253e289407b9465151d0ee632d91630fb20ee267dd4a1114a196c0198cfb269a39e4300952d09fa454267dd5010cb652849eb80330fb233ea10ccdf7203224cc40e8218a7af4f5c8b154a18ff645ba9ebc7d927ad2896330866321da4a7c6fb94a111bd1fee4868a25006653449a685a5004a14cc3fd54d18066196c03494d11ee1577e1fa81dd062e0d02986cd0d145a164432d87b712de482c4088817169a2c449868be0aaa7170c5f154c793ae37da726c6cf298e393400c53bb914a008436693ba9c9b2094aa94c75914a)) (q (ReplayFast.packedGroup 6 0x26b45e18bf917ae54ac1c18bad190330e45bd49adaa5a51ec6408383135a188ca414a2586d603444afc95f213926b65d98abd167a2c045f78bc72be62e74184841f114a181407b8d8727ca26a44d687cb0f9a2a3c5448a2522cd54b61eb889aa8f70e1c47b947aaa3f02d409e80e0990351bc47b860d07ae176c961951f18262c245a28bb717963204a1c83cf083e56842a68a7d103a269ca968d7b096154b61d1815b0cd1547ea3788f70c1a0f5c44d8383290554563998e0ea907520ca3e83891fe5520ea418bb2a9ff2f142e28b66a5172eec6128c0b179e425c5b9928b222e428aa41cbf916d62f1c5ce957b222e465aa3dc3d7113951be1eb8894a8a31cfc5c5543d97722dfc5cb8baf27d22ef2a02d45117e94e6607591328bbb382445085dca72b2f345dc8ba317de30245b8841f18714cde81f919685eb31b432186410712188467a82f5272a11bc219818e87af0f5c947c8a1251d27ce14f933713e60d029bcc2e10f5e3d228dccc0d124f1ebc4934b4d914223a4a028c6d26f117763b283830dca39c21ebc03307ae17745dd8b4d1c121d94a1091b9000e2e928dccb4d00660f5c70487650b4a0e0c18a86e50c764e649a64b4d82ea177461283d718422eec3958c150f8246e46058b4d174a4a345428be11d7615c4424943d2a3546e6319942115c200942999033a90654c25a6c5dd184a05d46108c150f8200cc395951f071e50f45f08c1f2a3615c481991b893eb0b849c749f3816e03821ebc5dd184a2fc45dd817500660f5c5d289f32bde229460f89f518420f547af8a83145e24245f049f5a9d630521ebc1750bba30945dd8c2100661cac4fa8c1f2a361ec4a3783d70eca2e349db8ed1179d0f5e01985dd177605d46108c2513ea307ca8d87b117e22d345888acd0e563054776951f071e2f84819849f14ae2a3c71589bb231a212409b83d70ad2406446f546f984a1ec43958c0b2b523b6c2b88be093eb27cc45295ee93e74b0c2eec9f51c1217744f9947b0b6927ce01989f50eca17740ba946b0bba00cc4fa876502ea1cac4f995ef114a39f449895212a3651bc00587b116fa4edc5cc49f3a5ee001ca4f88a50d825454446831f064227caa75c765001527d64fa85b50bba05d494788a50fe60094a3dc5a901664f729d3c4d117ea2f94a8d92d093eb4e9c01985dd02ea1caca1e8eed28be16c425d8e7d13ea30745fc8be924ea4b424fad51d290e2a0c53e8a2f19c227d426886db17ea4f2e24f8be4a74f05d4a1e8f039e06569c70284d128494e86ad18600a6b739e4300888d12321b3c952c5bb279600fa8e1d52128d6547426894ea9e07517c70288b123862a1460c8bdf18123c0c60b5275900e30ba8f9c80718313ed604695689cbb14d43fe478f8d8a3ed22eece5d00660e0c18a85dd1c121d9437290c70f1d1b9637486e524e917760198e5d02ea17724f7c315011610cc10789ee8bbb47cc3f9802528421db42d28d510c764d3448181dd0bb947ce18a8383114a3edc49c8fb32a5a562407c80db269a0774a4c4e5d9cba47865f48bf90b8a2dea72ec0331cba1d940ba8383062a53fc95281e3226603ac8f0831507063b44a3d93a1274e0d0a8f0c175287a00cc72e8765070647cc395935b23c22f8cacc95ed85b63aa28f0c72b02ea00cc72e8765287a0e0c8f9935b062a4a9489980eb23c21ec416d88b311620f24306834301c204f4ad18602a3c347845f955a586324a9272ec1752bda30bc60e8bf9100e547c5f495a528be3972af6c03302ea5474af68c1917de201c5ef943d28be305c974925d179a3b4460455ed82ea00cca8e943d28be470c76884d117a6309c92cc81125d1470e26891c317ca496460755a5806622947db8175062a22343669589279603ac48c84cf196a182c046822f285a53baaa2c8a509fa18d4300551f82ea1db2a8ed51f177d4b0e9618bf0a8ab0c549e3954482eb05d4a1ec8a5251d4cce3c28a82a51f57b42da493987063edc18a95ab111a44cc366955482eb00cc3b3876102ea23dc47a893917762e3460a8c0b183e30945e787b71f0e2a24490910116e524e6019817511ee1cac49c8bc3185650ec5eb8eb515223d6e72f95a4927305d44318025006623d447b87610ece1cac7ad85a50c1a16c425d951d15062a2472f892119ce566a0bac0330ec21d9c395817512722eec5c68c151816307c61287b711320d9c9478ba507aa071c9468adb15054a3e1b3838d179e4cd45b9493982ea00cc3b3893926662f0a49cc72b00661d843b38175127250f42d884bb251e4ccc5de528f8f6e20446738d951472124c686928ea87b2ee4999cd511fe524e60ba80330ec21cac49c8c151816307c5f88be1184a1edc24f933318863ef249cc0330ec205d477687670e5624e4af98f5b18562fa460e952b279245541c18a91145e32a40dc92969eb700cc3b095f3217a29f467089f51eb62f8cacb915493eb305ca979154927305d4a4480330ec205d43b3872b127227d439580330ec21d9c0ba8939087650f45f18bdd17621edc70b8ff31506415451792970372383aa1ec72b00661d843b3817512723d6e7ad91e18b7a30327adc7b7102239767ad92d092732ecc5f98bef2bce3fcc1c6893882eb05d4319869d0b4a21940124175abe200cc3b0872b02ea2eec60a8c1f17e22f846128bcf093e0f3c71541758066) (ReplayFast.packedGroup 6 0x399e5e992551799160604186c50d86222caad84b511523f3408c85810cea19dc00b8e2f823222a40758435017e0f04072c14901c916062d885b51c5e156430544b5915212d418b8fb71d9a3ecc7c0916e896b55342c084b52abd1606aa68581115a399c36686cf22df5624aed81191a4243f621a84371d653a8e14e81ec9ccf1604aa688ad1152399c95088a92b9e5622733c8ad115214144918e5d1cf21824a5e811104d21eac1668e7f0542105a2c0d54d1cce020c6e988a911163a8c08c85811a420f14ae4879e9d471b3c3668fcc9ccf43f49f244b5896a374e9fb95908b03232c9b384fd15c512d6aa68dd30d9e1b3425a8fcd023234842c092611d4616dc2d88e6702e209a410a4ea391964d9c46492269ba7374c9c0403f807e01041b04dd391520c8c1928fcd0a0a3a8c62988c71ba53a8e93f916f1d4558162368467028a063a2eac5d51169543647b8ccaa8270784a1a5405982a2f345c58c1d182e1ce417088011e49497692e8c18a7af22a41d98609280a223292ecc15181230745ef925d182d4afe19f83c49edf0c5c45486cf04d64afca0988230032045c1e28f6f24714afe4128269282547768c881e7053a399a7c0c3f91f024f5c8ee4f8198da4a243f08f8092471414491933f2ae6543495f560380ca078c64e555bac060fe418b88a90706177491b83412ab634740888d2aac0722a436087db2ab6580637f80250df5433639b90ccabff35a413755fd863a0d72afdc3891ead57e63b091a498bf317c73a42d985b2212aac8c8a9119e564446852f5974a2e8c97a8baca59332945c642338a0a08ca72ed2c91cb94ae618e835f25720d92afbc8e111ba10643ff8fe6abeb3de4a3155f3aac62f328d2c6c1234957c60f78b32abdf2f344d08b70abc72a3c8b355b5802e006c00c8a28ab530f2c18489a115ce2d82ad1c29910f156668b38bcaaa732a3c75a55138f8a07246534929903224a207ec7b101f948b685f922c9f0322947c040b1900602c297cc8a925f10bd631b82f4a98b54e42d843ab8fb60eaa090c01d024120ce4758832a73300749cc46e58dce1b929c8c67b000d3dee0b98f7a918323047a753178996531293fc50524fd487e02f93909bb7227c90f432186424c5a628c3f718a129964798a651bb633d2164cdbb05913e067c0806aa5f3046497c54818e924a12907c099241d3c769058f1c88bb0dfc22e42f591da0bd21ddc8a707754d761c395b48757229c1d549f1914a27c2090d35d02414e6619093988dcb1afc372545586fe515259bc72d166d4e7e04c94809adf10b46b7491b862e246a759c01b1d653dee0458f7a919b052c9cf48c1919a23029a1c0692685524e3978dcc9a570c5c6954005864e00120fac6b703e931e634b8c788bef17dca4953458e664d12119c8a904654abe2d192aea98705cca6154c58d9253129c2c32327094fd601093f4902b1acc40a529386124a4a008c8a100211fee03287faa7af229c9eb527f8d9a49fa55bc8a72a2524ee35b893a8fdb1fb455b5559861255629c8c2a12721028e44f80a2a82f22a4a0b4e358d9638d2a05c38528154cf629a933ca62b1b1498a532f913e4cba628c31518a1439610690e49fab1b3c7ea440591e21012ac5c6c52bc5431621890c4a19f14448674e679152399a6e0c8a11b813cf64538f3c9e87229c7a15319811e4c62944c8a3251140062889000a483168c92045d98d7e17627fec8f31ff947de24391f680bf0a8402f556998c637dc62381f5120d553e04b80990895202e3ed90fa83eb202c0fa8706aa8b202c8798706aa6b029cabe552dab2e2f745e28b9b18722da2a41cbdd178a2e6c8cb8b68a51f1b043ed86f925161bea8ffd1ff177d24c69478930a8df30545f8943f9816308460f910b17c141f620f8eb520fa5292a02c48f0da14bde29487f6a4ab2f2c5e8910b178947fe5e9841f2809444620f89c4a2171ebc92a4c81a21621f24d6c32f18fa2662498c3d711360e0c4d683d71902226c44a88f50b6a342c1c4834f01d63bbc44688a528d654848888bbb16fe1ce44985111801647fc5cc4c81aa5a0e1c6404d879a4e445c8884c81aa5a0e0c640890328dd32064d683d7287e361c5e18bf918262f5c5d6952b1901361ea968d8707124bdc0038bb3176e188c2e0948316c911760f0958f08ba0912a98d5310e7e1cdc5c8553197ca1ce45c1548396ce2dd440895a0a8f70784ac75457914a54d291bc1db246d50fea1f9456a3ff2ea48ff8ba70f624ba2a2bc8a50d821f4c37c86fb296a467a512c41f144950fe45286c10fa61be437d94b503be075499152d992fa297a945d4b5238755cc8f787a89d631b0c37c49ad87ae26b47588d0b0b6212ec60e8c2517860f5c6588bd7185e49d4aa78a4e9d6326b41eb8d0b135a4a2ca1f91c31592305460c8b4917de2f341e791f32a5e56849748eb50c1a18b431587ad1f4e1ec43e48a8f1cf2561c4529545125e26a4ac58eb10c0a261c15280f725b1470e4d6928b07ae57bc452889b238630845f88bcf17c2307c1e78743093e38aa512c3cf06122892945d28b1359509e0b18048a51723d4a3749ad935a54b49458d8723870e0c1c491c2a7cb509c609528b871a0e44a2b49ada8f654b46c389ad18262b145848b4517da2edc5e5841f079e0e0c5d084b1144a2dba6c3c3672b524a2a4d6d52d28f6))) (q (q (ReplayFast.packedGroup 6 0x3cbc1e4951b05ea317c85e88b115064e9c9645203a876480a913c31d1db20e248a8848d007d370604f866b126214bc6c08dc0a4072fa461292d118393606454866b1b01444672e8b7a9af322a46bc50fd8d661e22869c7391c9d0ec6aea8a8f1a1a0ec285ed563179d317e6128c1d185e2f5c5d68c5f17290ecea658509076535e61928d78a08736e48218bde876722a41d98608a107062c3535043a8a230527d1c2fd051e0a641df4f9d853e07aa777cbb917762efc2688bc28b0f1ec47a442eb85d6161a759c6c104c639443d44e93805e091272ecb7316ee13445b84e31abe62f3a6e0c8a9063a3ecc8c49589023255e4305850321f933ee67d8ea894bb055c223482f8dfa0a7c37c42338116023411945fd83c60d1a297c8eb0c6e38c4ac893670a5e1a7217ad45f280a306204fc2f5013e3974417809f0bfa44bc52e45fd813e370441782f5126219dc33a83870cb24e64a4f94550bba1b0c2d78e71113617f470484909cbb3e5476a8ef0946f0e3444d492381a20cca417c09f1b7e0bd449886770cea0e1c417892311ee28dc17984312c0928de51b95b50b82480a491c8a51d6610c46e490d12b123ecc3668505124639747608e2f80ce01943fe482f813e0e1c45282f5126219dc33a94570d8222348ce831f105e3a4c70494d7010e10c42828ab30b5e38ba749c9df013d38be1b182c305961eaa6f7d5c31161374eaf38bf09b6f1d8444a4cfb9d26339a5a6cad1162a2d4463249f195922c345a48c6491834bac514482f813e19661c88f5685eb027c21582f50aca0c741c395fd1b9225e44548e0d1dde06c401f820f1f660af416183c71e6e11b447b8a5c8acb23b44608fa285eb027c1c3897901da10ac6e495fd1152495495e915121a655dc27f84c70c16180408882f50cb214b429885350aca2acc41788f705f61d9c43e41ab887254da0c6c2f10402090a04fc18d13e22d340d589310cb60e0c04f8cfb1b6e3bb494b81b911361cac7df8a91151e28bc68690bd28ca48f26dbc3831da533ee0c6809f14172294a2b893893e306348a681ab13e1280667d83c48f3f21f443982c105f90eee1dd8e970b8a2dba1ddce9717b906ae91383bb11520c5c446838327324a5c0d5803f0d8656ac8c8951f257d0eee1dd818d0f3e489c454831d1db228045f88bed178e2fcc5b58b8517b22fe45ce837503061cfc1ef89c5083236dc505811901d638bc95c4db797f20f7c5808b3d157a2fbc92e81c72665282e36186c5145128064548a01179e2f2c5eb8bc517a2188c6f78bcd0d861b1451390832a65280691388a9291228045d28ba117362e9c3118def17461b0c3628a0b1f3a54ca500d0430d52188c2e08df316e62da45b08b7515064444408873f1cbe1b0c3628705140212eca4a479f91d2564491086431a890eee913818d0776374ca4488a923120c747d9879f17e22af459e8b01178e2fbc5b58b8517b22e746ff8a291b6e0dd43c295db083242723cfc8a9063a3ecc8c4879f0cea19dc50085c1146e38bc51150838cee19d418e92ad1c5e289a7cec6770cea0c748418e2f1415280633b8675063a480c7178a008f3f22a418e8fb31db246249ad8f9d0f3e4bae50085c11445374e4748dd2a59f1edc5d3421581da085292ec8b5116650543db9424a3130c8c8c4525587124af47e85227831a45361c48b5aa2232da45ba8def16e13a5e74b8bd90b822da274bc5bd2a150eee45486c12bf21f4ca5a94e30776182c30494bd1ba123265db8bed17962dbc5d083cb134121bea968bb086af30246078bdd121230320c6c86f06ae240c0c68d5113e121be1ab94cc8beb060c1e591108bbb232465a435790de0d5c0c689310cb617d41c185dd0eda226a2eec3830bba226a2fac5f5229a47fca8d8f2f2bb22a4c75d8ff31cd32ec486c8b7e91933554694486f871206341ab88a1126219dc32d8fd11eae226c44c82011dda1caca8d88c92bb22a4472f8705097616dc0758e692b3a0c54a53888d03a61b44437848f0c1139a6017951b11924e548ff8e9724aa2fca2facff3175d0d5e450818d0bea0d5c49c89f19fe63eea1abc389031a17d445089310cb63f4444d820106ae3edc18a8cf11f6603ac01f4357a72a47fc734922713e20d5c605522786ae2fc2734c357179d27c61ab909716e62e9461c8bba86af1cac40386ab11ba2a445178e5f1cd21c1425d8ab30b6e55241ab94c48beb2284498867528ae1b043ed928f254e27c4704831f0bea1bfc637829d001d3cbea988c21171a1d445f0458187123cba25ac60b259e18120c6c4b5031a160452e4f0398562eb45eb8c2f27d22e5252ed55f1dda4974781951b287d1606a8c8ed8831b12d4454858114ba0632464ceed28dd06362c084b5105e489c0c693f68bf32f3c7378bd0831b546c7e884350cea196c041831d1dda22a43b69261112a226c2db85f906aa417446e8a8f1486232446b83fb031a0b3c0da93d691931eb446492eaa7ef020c2d8848d1f9a06d42da831d11521db49d088951136232c1a983bea44f020c2c084b50712226c39592bd1fa216c425d848d1f9a454420c922717e24a845f94fd18cea19dc7e852bd863a10d495e5227aa363bb42d884bb091a3f348a88419244e4954a1f92a1a97e339a92acc0d0b7a2f8a913cc15182e28ec673516f8f5e3c5a2fcc8a918da17e4465825b0789) (ReplayFast.packedGroup 6 0x304c3078bf887f7228c46888cf07f61162b18c90707ba37da4afc3df12bd4e0e02f9382ac5f1d7c44b562d9a0e1422508c445088e0b54508562b8d7e356461e8433191558a60e981fd04813c6644488871e320814959562786e60c3406183309cb328b470781c11cb234343568edf1c224cb419583e7139624ac6619098ac4b03741c18d7b29320d0c37a814d0b59588e1c68fe4ac430bf415d82bf077d587e47588d1119e58763258e46ac370a7c03550a787be0b848538444ac3322242d28ae121a9585e5e09293175558563608e510dfe078c0ed93230a4e01aaa84c8a1255d4eeea8493baac2700cc70485a50761584635f888cac1f500c2d2560d981e17245f2560bab862fdaa15c6ad0f5e50ac72253b79f0e4edc5418b8f17162e0c51789089ac31f646b088749993078c37d4a818eb23322092c153024a2a02b04c7bd0f7e24aab03cb8106f62d9a806c7c7201958162b982e3132627ea71ec75f1c7935061058d4111260d72a7ad4f329e957fe08b84b4abf31fa443b55f38d7e1d54390522d820a06541d34235a17e08d491655eb820a0e9aaedc6cb15e5573e0f08700a2d30a44137441b87960c2420d824d22d240ea9f8c20527e157263a6874f1705527ea448c2d18321d1c5f25489a93e52245f355c397ce127c60d4c4b97da312c6044acf879e2b3a987c6bf261d527e3a0949e882b32740ef806a828b119c236936927260a840a28414ab6b188cabd559da98a2f84ac8c747182956261e58478aaf330346048ba123622e228edc8d323b6233a919cfa524650d5e1ab8becaaef4d54448555baab6182a641cb2d1c822ca2178c2f11905558e60c8c0916e22e2c7eb8a9b17994d0602f93409abf30746af8c24816f02dc7e65561985630bc7e38c24aab7156424584b4a457076c9154cf399e62242aa6cc2f17520f545df4c9f954e327c8005537a8da391c9a0553398561ab460e40878d921b2c0435531857647baa96c1e32181542e3d687a4a9c7531439d873d0d821f4c6648b82a9b742fc88b92fea9af0bdc0ee8244a99b1b140ec86faa98b1cbc39d8bdea4631cd491854c19a3a01ac46b829d0df5476e78991daa97f4ed439054bd983a2eb471c8b94a93f1d345ef54898e86306aa37cc2f0e823072042c6c90d960212a32cc2f172a393c5eb5455aac22eda192c6bf095a55bc446832500814fde6148c1b0f6e30c29f3c7470e922e0a9ebd369077d4f2e9958509096a019c96240119126009400887f2a6f30c5c7cb83f505220f12998c48b1f594b26364888ca42f0c7ca195203840a4eaa8eecbd7172a30745e18bad05c2071c1e58309271d442e18e85f6a17b0da45b042f5a8520bd277fc8011e453b663a289ba9d872b843d28ae10dd61eaa702d5af177535e637580249aab004489b4a27895a41d2507c82d242d27f6102838925663c624d1c8eb112923065d78bbf16fe2ef45e193eb172d1c465d88bbf0ea22dfa1d9cd0709163602164c75f271509c677f8af281cb1ab4885402391520ec41388ed90d921b2c3638023022e05cca2a402380460ec476c82710cea039400b843527cd039636586c91181008e1d88cb327ae008c1d88ed90d7e1b1c365888b0d5209c432d88a901ca1d7c33a92030232005c8ee842d14023cec85e83c928be381492e8a7d0592338446e93cb05a6437c5118c271d862f8a011c3b11db21afc13880e50e22008c507867529820c82011c3b11db20394388875f0e561afc36386c9111609c432d88a90cda008c08c8017140222a408c8017264e268c21a8f9b1af235a41d949a3915223ac31b9367190a2b8a011c6bf0d961b244d19331004627f49bc8a2681cb0ec476c86cb0d92222c13888a91aaa1c642af804326a204642d78a01017e226c19d80e49aab0ec476c86c70d961b2444582711152355404785630112046496493f69aab51946aa923d0e4d5196a3293510e4e021c1618d78a8cb523c1638d79010d51560458085064a4fdaa28cddf003134f669e88dca87f0a3c13753cb91ba391486f93cb144550962af85630e4150564818894a80b22c445a87c128514fdeaff83c6a7af19ac13842c185820af439153a785860b1c3914a618d1e2252138c3b11db21b1c9d38a6104e14e9e91383b09e073c0c60e535b97ea4cce5bb85c517c94be60e38b82a5d7098c3ec87a29ccf383c73352d197ca200c5f14a6191520464530926c9f37019c7cd52c98e4e0d4444d52bf8aba156471a52b984be0f12530d4db14c14ab66c08d5519161c8a92aca0125f148f6166883496071e1c58188de808301040218724a44f13342d852038d7e283a85ec5651fbf23b468d42718d921b2c1384e67a1d62f8a514c7250e420b2c41a4a2397ea200c5f94a0f8d961b2435489a30046288c51489fd141e200c8854dc1978e2f345e886ad1ccd360639292b10e41341e2ae85590e41317e39185610e4924c6af58be08a5f0e2495e43b1813e39f404f866b126222a42d8852f07620c5c446848d013e19ac4988317115216c49d089190c6a18e4a65860b24720464a7a81d7008514be454866b0b62246430588f51db2498468385790d490ec604f866b126214bc6c0955f0b6212ec45493a10c1a3704a2f8c5f08320ec49014c5f813e19ac498852f0b6212ec6c088a9274218346e0831d28be2464305811929963f7c97a9227077e)) (q (ReplayFast.packedGroup 6 0x54dcb2e87a4acc31f5c2bd8872acbf4da4217846aacbb43dc0315657840a1d7403155ef97ee186460248299052209ca4655b3959616eaad4c5171db9018e3638062aa6f1b1c4538fd2a9eb2ff43a28b86a83b551ca0e8608a7bb133c6bf801f27b9473e8e78166a7ff222494f8048a7c716149665007838200248e4832d0266401a9b6c3812bbe3c2494452c3a5862f2a9a1d3f10082081461e8c8b02de0d8426593e2a58717245e252b9a69a4ffa8efc8dd05722382896c75b0ebe002a326c5710c263b6a1fdc8a307f6347432683fd11a543c636087db113e233c37c8da78a62369a7c0c389171d3ae6420844a91a3227c469864d1eed1e5e19383cb065a1e5cad48dfe8ca72f248968b868147227c47580a30faa192c32684590c6e234414c8293091e2094411948d0ce6342432981631d713ac65d98e7b96ca2b8e2e28bb08f2f57bc5f7465391d6216c44a448f8f4a319c43c848f0af2141a148c38d19dd02e61fc83170522007400f80b90ca6036c8ef8069096616a2329c8a307f24d0c475829101f22b8c05c8e7b01660074a8f8653062e1c0c1c18cb512720d041178cec81730c5c3cb80f9052200749a188eb27023b3432980b9281d194e18b83f911460f1448d80650ca52b8e9a188eb062e4e0457187970d7e4b0a571c31705224e0407c801d268623ac1fc88a315c639eca8f80d7078a194c48d86c72585194e03482950ca64a2273dc0f9052200749a188eb062e0fe445191df00d20194329953695c70a4445180db008656aa463c38306851e5e14883f901b639ec0f186ed9e12169a07cc291003e0074011965724da2b8c07c8f8121590a469a188e9062e0fe445182912512231c376838306860384a8f8f13078a1e5c70646ed8dda0a4494487f10fb60fe446393431146547c48d80210d8a56940ed889319351bb618b82912512228c87886ed1119231e1489289118e347406e90f10dee16b2463c8c705224d0c94488e91d621fdc8f3c5330b493ac695c8c52918f0a44944831700d2019414a87f126da44dc92b938085234d0c18b83f91146231cb2b91e71d623c2414895b29d6353d40d382911f9a3ac4b2e965b8d862232758cfcd01c201ac1a191df0a62224c758534387f2228c46993432cb6595e31e8022a6870fe445188d111a614d4b2b8317003a59747bb806b1a5602d49a1565d80ca052c8ef565b87f2228c46888d30a6a595c18b91e7052a3c2403594f50296069c8ef536d862e0fe4451936d249159668d78b66a04f33844e39026acaf0c5c1fc88a311a2234c6628d1d0fe20504a7981db123559565e29653a0562d9ab28c7c11e8d593e36793710f4559365ef87af17c53d367a68bee935f1d2455f428b86620cb4099828b135d592e6b9881b0a921c2a8e8c88106160c34487908b23a23abab24c80121a546863ed86c1234131ae63583faac6f0db484e537582fa49a2147c28f047d33de3ff87a498d731acb1b41ab91be40fc84a403f86124dd200dc76719ed006632380a2802f006c00c8017007e0c740d556478f5a4d3aa46c01929194cbe0328263265d3e464788f90ac8b226444d87671205590e29885a6a06f2dec658903718250f0e1e18889077959066a2963f81ba469ab1ec315267558ee2d781711b014c5620c95f0808330f426582050eb21afc62f93f10642010418f8f15262a08520a3c69d0d4a051c02452018c8e469c90088d8902713ac40987869a233444448465780be053436686ff0df614c4243802500d6195c149889f0f5158e625685ab00be1bfaab4cebd0f1e396c7e684ad2c2a4202aa1c6770b61520e7049420988722c462190c29b8f2b6c6e3543180ca1952a17c5cb17b54d462e58be2a64b197496a40898cba301a042c6cb010a021c044935095e72bcc0598270a5772ff460387b718011e7e2bd879ea57303742d351959b9e01aa8bdcbd70c322f1a844d42f0b5103a6074917b0b693c1693a88dc91c735a495d83c08087010c9c545ff91464d9ca6f83c086030c8c95c40438ebe516c02185a5153e550c78440df8b962f82021d45b1126037c18a80431e12232cab24043a8b623b43b288930ebe211c07580ed008616c418a88eb0b4e03741808e470bf355940354301862a14cc2548025251200fc33c9151011e3c12021d1d3090a35fc021864f0a66023c8a892890871037e3af88470eca03ac06f85b123a6019c32785fe81bf1d9457091790ebe211c076849328b6224c39588eb11da58e432d87130cf2023c29c80df0b4e193c78488bd118e12cc92b8277111a31042388083060e4c941808b7116ee50ac5ba4301aa363bb4180803911c642247df8a9115262a5c72f8ebb124217e4a41919500520dac8cb83cb20fa030c066954f17f6303c60680ff231a55a2992cbd1179a50ac5e950899f7e2a4454b899d124217e4a419089232b172c5d0508986d642222fccbb70b962ec2180d4310bf2465447140df81d600bc06f806700ca12cc92b83010042020c0f5823b03de0d64446889f2862546c2fc919511c62dca8cace6f2a524c92471d09718162e945dd88e3207e46528bcc4bd0c7a22848bc56398ece4dbe4748894953f16a49ee80b3003e16d49b785b68f871f0c54f563791a61f8c22c563583c601aab19c1c70e8a1f0456d4f5d897e13046244281994e212c731828104264aaa307cf5d180e) (ReplayFast.packedGroup 6 0x16145f75091970e16145c24fbf96d616145b64e2991d225ec474936f0eb6354454f884701d603b471485e98c8e469c90093130bd138a6474940d26de1d9c3ad8d51153e37a444c8847069e37943f585b10cb6227c1b3872b110621fc7f98fbf172e2ee496590908fd74f748e9808f0ac2154c03487eb1c5137966f2888d1e0e495ab55cbe12d53416460556a797be2e6c5d88b83178a00fc5f056a597de2ecc5c28bf1173a00fc5e34b17a6de1d6c4748b1707613b966f286471dca469a6f4c8e9114637a46f256a397b62db42e28beaad432e7c2c28b9cad3f2f2420f8bb4ad3b26740e38ee115b65a6e5bf874b176102fe05f8fcc94cf30345fd8bdd14ce2fb2b4cc5c51789369e6d388cea81b1d849b753cd85960af443a4a9b8e8a1ebc7278a571486325c1238a591a762c9c52f8921145e4fa43698bab172e249c20c93cd173e2a6c2498c7aa79b4fa4493842108462bc459687450f5e393c52b8a43192e491c2758c4713024f340e281bd04a12a6e18e877505c2084401188a928420efcabc83c915362d8a4f5c54504a2261c4f5807d0cce433a9e6c6ad0f5e4f328e5d1cb14b138062db87731b761db45ef8e01183a23ac68491e5234e191c989905b8b4a50348e94e0196e22f341ba804518325a645e68375008a0b845a48ac90e0616d468485b70abe1c5ca4682a52d361eb43e487c723662ee4a9783cf088a27044bb899d20b632d44b68e0117455a6e5e68375008a0b8465a8ba3224631344068a83150a2a244bb8ebb124208ac4298adf212a070c2b6842313e15a664568bcd18320b84a2f8c1721be2c2c8918a59174625dc11481ef19695a5e68689c9116a17b41e480f707855a565c787b717155a4e25686fead233fcc5bf5147a28e2df2a04c2f3281158c68e491a92c620cd270ac6471c294c2e44f930a9dc7107c716903f1dc5331618c8cc4ad1f100cb0fc8f311b11f866ed88d100be587a32bc7e10cad363e44f8d8ead171d44b45568d895601aa059d3af003e02cca21955681af035c7e64cc98fe2332286cc75121b140f64768d18923b1d441ba82e1079e107c48e8d96998b222418b831b2646121c7e646818d821f4c81e42ff88d211bc15f82fe8caf227c36087db198a233c0a6806b053a195c340568ba1b23a3c75a47e1913e1f844678c850a62468288bd11708955a2636086f90df6470c5469687a3ee15743d14325864a41d2a98c87310ea15e48fb95310f4958764118825291931668d4833123920cd418683dd18b1507e47588ce9b3b367445848098e5a2024a0f88488933242c24c8c629f2720ac7c9527387be49ca955c38512f142d64538435216948861708745044537a69b388e90c9e48824f4c4cd284a16c230bc08d011e10e2194c6ab093612840168e5f0b0a356c4038a4f110a49ec46e819b151e2a4c4e48a431d760b742f591d5015a150c487898313d213c43d78f49192e37a4650428183361cb435586170c360a044958c59199a1b7c955832b06510a0639695130f8a0a02aa2c30d06222e8405c8bb68653066c95583292a8a07da9cccddb2c3a2342951cbe517d22f7c2688be0a537149c98d526d87760eda820cbed0cba2faa746c65d1d193f6e31f83b09e0b3dc42d3908101b303647e64e79a6d20f026a5ce7924da3f32559cfb31f9927be7828c2489c70c541c19133011605bc1078b32831f4a7c0c7445184221d4472f929b071a352c18a86e509c607bc1b0835d08a24f1c1a0834303b61bd4aaa84c71f9e16c2271c757071a4e64372831518164104271870b227e12ec7ed81db0dea27bc7e68491156616c428086789fb74a5c7ed9448a5371d444bb883b17960b845e58211062a35441c186e516de4a6c0dc834125462232719c8a704d638cab1dc81d084a237aa50c8fb294155b678d931b0f49423635a908c851f113c9d941d183a20a3cab648d591aa30c2104d48d04124dc441682ceaa7f1b2c1048fd90e454e9636484cb169716c433886f2877b01a412f923907791bce2db963b0b6103a61dc86bf01d217643aa960300d65a0c7d740e98d7e0ee47d78e892d0622247b881e30de6229445390c1095a4e9406d80e9023e2d2a9d2cfcd04c25a1a7b8d32927491bce37983b92a7e3a247d787590d7e01a40f186ff004a12b47b891a71f2e22aa7b8c06911120ee47d780db0b463f34b4381ad04b23dc42668305291a4cf633985b502c61a7a7b8c5b1291e4fca379c3b92a7e3a2444486bf0de21bcc9a085a51ee2036c99e8535052a5a1c7e693d5092216c42ad850aad0f082c0db553f8d7e0ee47d78e8911125a0cb428e512682036ca9f53418b4e4d0499e56858df61be40f184af00d55a0e06e86490b4d54fe1dc8e8911121afca9f8fcd03b65a041058722ad033f64a4788352cff15842d8553f8d7e0084256953eacfb200c5ba4d81a84a360299dc75926751e4e363852926361e4ab3dc65d17b959e6604865d17f959de3ff8d3caceb482c5644d639ac61682b39c42f077d59c6415966f905a5232b36c42f291954fe9ea87212a7e28a2b35c72318be20d299dc6bf267552de4458319063652dab34c8031859598e18a85f90a6714ccb3156678eba0bec11e5665a78e4ee22fcc38b1fca4e4c2fc56638a6a1692b2ec1730b611e4e3c98720aa6f208403380690fae21dc2919536821722940858608aa6f)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec23f8d3d50b5e3c5232fc1732559190e021831a8c2b27344e9897f1266241c02d8ca10cbe163430a446f8762226c7048a9f0762226c70485a5269a021444c846f0ec2240c1ff81e31c4d1906043876c88df0ec4a41827111ea1db2138d1bd010f0b2404380850fe611bc3958025010a50849f2945f04e2169430688b115062a1453e8e5f1d763384a2f951b2546414c7128c210c433cfc25ace3719cd11be2378085063509c604293e528be3bb4138446f810e18cc3358ced23550c6e44a889b05370e444814271983a02142c885db053630bc612872d287630ac7a5942b15222a3c5498e5f14863aec4048270853702146178c250e5a50ec61585910bb6196c7fc85b10976293c6ca8a391cbe290c52c8271aac221242b88c9e848720a4393411b9f3a07ac0348c80817b1d7c1c480bc81f322a4aff40878762021c072c75f07123c6490b802f017b26246f1829703d5021e91783b0810b03e40428c6d017a021c20480e503ba0e3ca1a834906364eba072c0e501f202f4043829b0762008c4508383062a56ac90b82711b92547c00f86170969039607c80bd010e0ec445086770cea52341c1820d264e0c5490b8270817b0214320864318da00fc07c83b1004622843ab86bf0fe21be4a66888d017a509451484851ba102f605e8485023628a205ed62d1f9a02f43054087853603e41d880870ebe039418389fd040a1b2412140e58536021431b803f01f2008c9ca91ff08de2ef40728bb288df188414d80850c6e00fc07c8023272a47fc2378835076e0396401886f01ca242467488c8906b30345ba8bf318722e9a310c03f01f20a6c04286370b3a3702237d529083e200c6e040878536021431b808685370214320863718da18844768cf5053603841c680850c6e23b407c83b11a36008c77840e188de119c0b291e8810b228407c803f0762021407089f3106a007ca5b801d00460e0c642922f15e532166948cb5298635b241ac9f3106a23ac070803f01f20ec401182c92a4927ce04280f9076222844f94835810a03e41d888a1106a27ce35f919c906b00fc07c83b101c2008c45091db1c7a233c46982a125ee551cad540e181f20ec401188a111da346c4698d7519ea321498e8ef0810b03e41d8808501c227cc01088350eae4a9c0d48c9a93e71d5c41a88a11f9a45dc30084cb1b01038601f8085114203847898eeb11ad20d636486cb1f991fde0338f1328d9038604280f90762008c4508ec101c24b247e640e1810a03e41d880231d821b2c9534085807e03e41d880e1010a13e47e686cb11421fdc46b80230c423c1ca5b92a681c322843fb88cf112600fc07c83b10eae1d7c46b941f0c42021ca36840b09f20384a5b95db254d1fde01f80f90762228429480850ebe1d5c3fb8f130542234c475889313e623b4043c03f01f2008ca924085810e4cc4042962c8767132c7d640878aba20d4ae3808b010e0eca206c149053a0cfc20640f981f244dca8484bc81f3228431e80f90b4a12f48b694029aab355401145f58bea3c243f89222a40323ac1fd51dd8cf63fcca3e94e49bbb3774a1e4c438ea2127c62151a186d2313c1ef96331505310e3e08c42a33f17145ba50d18b8a2dda85ece3117ad3b8e8ee8c2e9c532e9c5cc8ba9124e2e8a6f4c165267137964df91b49b6317149514d858b8a2e6a58bc7c907c2004a571c3df13420c2457148e991d22d9c85e8b6291d323a41b7836b170123a65cc837516f920ce6d883c68fd72d8c0058b648caf133c2a9808d028d18961dd803f113e1b043ed83370eae1fac1d888330cae23ac47487db0d82227c48c91a10c4a1e82474c5b10b6e05c438986790ab61e82419c6c1113e39c23f5c3370eae227c6c787eb0b4a2a7c6e780b92c291fae3ab84ad108e02ec9f643378fb6227c1dd89a310161fac419889b1b1e0cdc0d480b729be12f4b4448338d821f6c37c880b113e4a3ca5a80b9233d1fae36087db0df212b493643bb80861d944d183b700861d944d183ba848700fc1c4802f04864eac15f90d106430c847e645f591464d922f4cbd7178e56d45e540eb89d64d8a051c03f1066226201fc8e912f623a46a888e91c524dbc3ad8767281a37a401f8bf116e62f3c5dd95af174a352454f89bf108e465c07580ed0bd2302a01fcde911d238a40518b1726de1d6c3b3872b281a5a9444c8a9f06ce124c42380eb01da0d3c6f2889f0fd616c42f485f50cb65a4401f8eed1b0900fe5e48b9f007e2ed22facc1717462ee45b88bcd0bea30226c2d6911b0a525c0e38b6317322e9c5d08e6f04263b8a6c2cff3055e361436f4de99c5248946f483b69ccb39945c14fbf8b220eea714d6af0b220eec9b787671c521d6ca0680a311d248946a896a69c5338a44748d509c531644a0691e526de1d6c71485c516e538a69b787671c5239962e28b609c53028c2c896531c5217145b14e298b8a00fc5b29225195316f45b740a3962e38a447480a31aa25a82051cb171c523efc9b792cb281a48043b39091110621fc395836f038e028c6548ce91cc9028e9b78767162e38a48488fbf06de5abc3ad96ad25965034900888310fe1cac55e8b3d16022fac5e3858b1d2e2fb49128bb30f2e107c6f380a3133e26645f995e7146228f44d394a30f7239dc80594a4ad5f23a44bd56ad97fe16145f852cb97b616145ec520197fa) (ReplayFast.packedGroup 6 0x31925dac9f32706376a3fdce69007e2f0c5dd8bb915622cc457a87fb176a522c5d78fbb11ea35447988bb120862e5ca4b8b6511d22dfc3c29285235a2a0c548909d0f9637cc4a5842308424dca65ec3892c891fee734914d1d622ee4734803f17862eec3558b7f0e661fec5de82af0f6e32f42d284930db636545158ce1097616c432d8f3e997b1edc355860d11624b84541865b1cbe32f42d847fb9d6239a445290ef0d9a141486a8fdb269a3f4c3fd961d1fa2496a877c8a523163e94a7e85b50cea133a734cbbb2a3a2f0c7dd8eb11cfa23ac44c80a3113e2efc7588bbb00862ef440083832879027e3b286fa812310ec048809f176e23ac3238899112a16948d386f1095e23640a4935d0aab0c14046855521dd027e5da8bbb177e2dfc39c880708764b745498ebb1cd1024644788a1010a027c31e809127de363a96ec65d1c2d4b26452928aa57315341568932a54f484c1a350eb8e861f140e290eaa51f4114a498c6498af1f141ed81c915a6315a939c80f24ab108446f522386da30ec6878c4ea4234b1c458520daca22efa8ffc65b0b5e53dc46e51e98eb258ac93751dd8d921b2caaa51db9ca25a128b5c8870df65a140f180dd0b4e19449a688aaa0f74ca42d24df1a51a20d66f895dc8f3306243514561985a2f9ca4f8799185a2f9c3a88b930e6e308ca4f872b110e35648b580410ac248f23ccc72b0e6e308c3a88b930f32221c50788350b6e16d49da817320f520d64438835278652fa41ac887011a20d497d47999112221c0ea81ff0df61e640db519d82e24f0a083d2fb020e02fa8b5cc23110e1cac3a892a90e4942d63d888030c99429e18285530ce216c2740cfc70bbe22c271bca5914aa397c6708e811c6e3912175c64526521a3c34882eaa0f71cdc3a88c2300822e4a508c37514211e5e21d87969f9b4fbcaa84d979e5e365a7d8c2112d390bd645682f49f4b4fbcaa44f8b86d2429a7bbc88f0061350618f8d40876b1ce41da46418c8200ca7a2c36b24e5204e35988129de3538c7d24e918e5a544a6dfce9129bd35ae18c8d6a877b0c8c1de411d863a42d208ccdbf0109036e06d8fcc821b04347e64107820e3f32089c1131f99038e08c8fcc817702ec7e640b5816a3f32052c0a51f99007e00f811c803b00740714eeb803a04726cbcb8d16e62f846108d97179d2aee5c1837515753b2e5b58b6d21b62dea75ecb870c322e12747d17b17913a365bb8b6716c240ec5b24e3d83aa4d2268ace8f1c492c6e32485a7028645aa4f7c08913dd153ea6f8ecc802b57ec2a787d30fb61eb43608f2f190a00546129275256e3a3ca3240158fa6394400a8d1516361f7c6ba8e3d1d193ab65cf800b17693a3600e86490b4e16c49ec81430aa61a7a71ec6c10fa632142a78b1b0f5a196ca938f451c2f237458794b29a2b153c3e987db1ca2345400a454f9ca200541c38dcf0de2226a00ac7db16361f4c3608015190a51aa00ac7db00be2c6c3ee87d30f5a00545d48b9f174a443c5be8b9d0c3201fc6d18739150a29f420c8ebb19c2434c42588dd17320b4432e838725ba051200ac05f16361f7c72887dd0fa61eb4797801517ea2fc4a728beb170a2f6440391230c9a2f1c5f6838711f2062c9b482fe802b1f4c797805f0f5a1b0493680150a9e186403f8a83150a29f472f8ebb19c22dcc0058b771c2e32145bf4e17900e448c8ea884b05ae385c73e8bce9c2f252c0058da311ba057c21489b900fa00ecac6454f98062e1c5ff88072246153a00ac7ad0fa649b479785c51cfa2f945f08b83002a2f12654cca916d137260c5916a9b832f242c28bc69b0338947278bc49aeb19247824d6b83b606da559cebd1565345648188950de2373a58dc315163533f61c78f5696370e0c89f889a8f4f300c5c38b6d176a2f2448e8bda8f1f1e9c5f8405fa8ae017a0a5c8a51ce104ee45286c11afa1e3c908405f8d8204ec3ef805f02960a6e452919d23163f3209dccfd0fb604ec02f87df0fba1eb468a829b18622f046088bab17ee2de41ea830920f6034458d8bd506de2e4c906962b00810a6e3d687d30fb6017c09d8cfd1ad60a6c8ee4d6da51a385c5ce429b8fb604ec3e98cfd1f160a6c8a04d6b976e2e846098b6f17da03449498367195d345609d893499fb04ec7d8809e99d317345b2409f8fa604ec02f8ce9185a2efc5d4809f000e1d943214ce980be22943ef8e5119fa4d340a590d5123233a267ec7db0fa604ec02f88a50fbe1eb41d88bf718622f046118c1128ce2eac5bc88070c4603441ea8d3d16be585c32d841906ce4f7c676cdc922a23f32674c8a52822462caab410f821e3f3209dc7df2996229472887dd0fa619acac3813a8f370754ab8413b8c0a0c1409d869e8297229428284ad2571017e02f814b0045017e02f866b02961df449a814b9ca2044445287df269a1824282879b29be0f14a0b861080bf394408888a500be38cc0a6860480bf2294728811119fa537c3ef87db1a9633a47e6805f02964952674cd4b1152140c3058141023201ac68a8fcc8b7316e45c84ca1862e3b2a64fc6131be532164538e0c9903184c7464c3981fe3192514cead066927ce46986511eed273603b8079103d24266b5832c919342741ef8f7e90df0cdc042483589961bca3f8cdc90fe11fce9568c5f284a1fca404d3c508661c946c087f386b6)) (q (ReplayFast.packedGroup 6 0xf8c3148d108caf19cc92d4073915a01cc38e44b98a62495a1a9c42314b9024e04988b480e74c1cadf93ab246a0f7c96393d926de4d947768da927623e9c456921106d6172c96788f5280e12cc92b84b9108e225432b88991e62039c1a780ed06a61cac32d867106aa5a54446948d008a22ac4c282a5281a048c32493210b4e01b4039842302ee030484e894d01e950360358cbf05da096c2d382cf0c1a59daa03c0670af614c40b346578b62121432b52c7a7564d949088a9f258d4eae7d38d5111ea4eaa9ecd3651f4e1eb41d893d927554fb61c18a9ea7bf35ec54f53d9a84632c2983c8ad260e4fdca458fa693371efc79f91551336339a9eac38525793dae30f8f6aa6df4d949b753b18f961ef460b53af8abe156430053aba422172c9675365915a4acc7d39365259e32cc38ec71d27ed0d6e71a94fd06b61b2439453998ce219cca465307a5661c762e792108e374d9496747199f4e1eb444586cb0d921c7443b88290e321c6c97d965d06c91c767d3885f0d921b2c4458fa70f5a53f49cc871d06ca342498353998e4e0834ad9539582260f0a983c829260e52329c1c02f280d45ce4449172a6e75314ac8536f982a1edc60f5365a566172c90853639fe6005a9aec2f92651451647d8829228a20a4a4682f310e94cc626680ed28a253f2963c5c5258d4c9e0e99666a59f4b3c6045321a62e305c3e68b4ca62f1efc3db89f0a59f1edc60652c797e61edc5f752b397c61edc5ef524b886210cca465109862a442291ad2cf174548465ba87b716e142a647d939308d2119c0c582f900d53fb61f6831718a20dfc215897906ba3ee41e182c3035a45a449e4fb99f7205a47754fb9a63e05a400f4d739ae6206c854401991de006277dd2b306b937763ac803299af206c66b4d7580c6358487b4cf78eba0bec925887711f644aa59dc667167527ce3558a2d1a1a272c698832b116523061ef90da8daf1b5c77d4017802e3ac2388c389268517ee475939881231d7c4fe831f062a00bc05e4017802e02446598fba812333dc5bf8091175e2efc170801713e61d5c7dc8bb713462d942fd8b9706d62f0ca938ddd1be62a24490844b150626744bb8f8b08321afc5d88711008a394c07781ef065e317c18393a511820d9267bc2c9002d27ce00b82c913e50a6e363829a93e717eca4b8b7f172e2ee45b28091175e2ac45988af513e63fb467b8bc31aea2a0c5d8969b0f093fb600b81ef0bf6525c5bf8b9717722d940488baf06d628d45448d75007e2efc8d89221177a25d4363889f1a92382c446830706b20cc40608fec93e717ec5cb89f3146a2a246ba803f177e46c45de889f1f763ec647580a29aeb02445d785fb172e37746f98bc293e717ec5cb8b6501222ebc1b58ddd002e33dc5e189f32a4e2efc3ad8063177a1edc45c8fb1150533de4be8b6501222ebc01f8bbf24ca2ec24f9d1a1178522f644f89f2867b0cf40f186f7265216b245bc6fb2d0a078c0ed8d748bf7377400b83150706446c5df85fb092622f406e8fd9245e35446578b7f0e222ee457092111c4e0f2445f8bc3258e3b6445b86ad150a2ef475d8fbb1cfa51dc20995d3246a0a4c67b5211802e0e0c6578d51223648bc5bf8b6503723eec5d88bbf1bba39f44758baf178649944ba8d0d242122f600b85fb0706526418a8343053a48bc65781e70042590c25945fb802e35442d285a91fb222f42fd80db04163eec389d421265222ac0eb826128b117ee00b8383195e35442d28d7b0b523f6445e8bc31bba446c96388b1150625dc4438dcf16ca2ec49178b7f008a1c445df871303de1c5c24885fb0a4e195473e8baf06ea394a389c8871aa235ec1c1911b062a0d7426593170b621ca434787129fb30c5473dd217111a1b2406d4ddd9f7639ec5d98ddd002e35ec3ab8bb905922dfc73e8baf19662efc30685a5092631ec5de86c71fb212142d885b70ce219cc9e1917126413f6618a8d7b0eae169457085a7070639f406d84b323f6082c295835d196a4cf421c82c527861e926eec0171cf62ecc7dd82c916fe39f45d78cb3177e18345cb8ddd178646845dc85a50eae1afc84084af13d22d2c9f790a711824cf49568fd3a1ca0d926eec0171cf62ecc7dd82c91cfa32cc5df88eb0146450444f8ddc9c6f3edc06d48c1802e4fbca7e80ed0d96082ca2889fd0e461c443ff93c3118135f60c592c4951723ac6a847fb8372499200bcbb1002e2ecc2e28b64802f005c048ce7d1f75005e5d88fd316fe2ebc9938b9706d23eec04888eb1786549c20787fb1c6e1b0400a931d177e2d9454f84af095a211c85392dd01da005c37d94cd03724ca493285a712ea030454540178d8212b49f7888d1afa4c7444986f506064ca47b885a702861a7c338801723ee4dc47ec87a4860709841519459057a0c0a993c7fb1c6e1b047dd931d07060c54b1295691ee201a40f190c7214e389ca4c84ad108e0a4c2d180db01da51649ff82070d3e19c49904e3797761fec7dd931d177e024440388eb17862ebc7e98b7f05c21ce45de8e37161502467dd87fb112a22646a88bbb1fa62dfc98e8bbf0e722ebc403809111821b0454f84af095a1bd44238b1b00d64b741aa826127de06da98ec76119614bde25692dda9fa211a86ad4fd281d3f4eafd87fa9cd358f4add92371bb71b0c06d4b5386d631349e98b530842) (ReplayFast.packedGroup 6 0x376c7b784191a02352a5a9c8a5190a462c6a580e3023a182474e948d29863b2238dc89f11d631aa36cc7572045052e363814a8baf20843d141fb811e07ec9c242d59006491a0d5c36905aa108440c81aa89332cec499904b0bad021e6138e7d064e306435686d9185e12646018011010e548236cce7d17a6268c32388eb0e56028c44c88a30712169400b8b9109262b9c0e38cea8933176c6138c190d5a2ddc73e8bd306d601cc7088a83145e267438d84930b5203049498335002e071c36c849917220e2416482db18411c6e37086db038e2d4a24cc31d17a62ddc1b583df064e300c4568b5515aa2c64060916d11c6106421b8435213a257ca468a2f133a0c341858539066a342430693291be62d7c13b8e0d14fa2a2438d8ce11242309ca8d8b3b088e206435f8c4702fa306424c8c6e9a1316945e98b7706d603041ef8ad516aa2c64456832722da0c744718419213a267419a8a2f0926383438d8c6f230a14d2637cc27183201cc0e38fbd16a72e44395938a8e371b04162401197a60f7c193802311521c6c4ce8011284218cc8e28b5322da2e44a0195fb158500464548e0d181e22b44818bd316ee222c0088c6f1a110046011832722da16a424480110d9e038a008c89511321b9c0084d099116008c2d388a907be18349a68df31ad22a2420c92b498df22a41ef8327115a45b44718419086e10d47cf948d137e3a74686906c96a7008c4548b7706d60c9ca108633238a03048b68335280638340e386c118311c6e01188a917a62ddc1b5832716aa2b5458c88ad13822a0c548909d0832108c706831d0e364714530d16d11c51c6e18e8bd307be22d4626851f16aa2b5458c8c0f030618a45a9929118421afc639871a8abf005c1c4800a8a6b22b478185b50b6e157c29a84ad108e503c3ab91410cbe29842d380b712063424a9d948c94c31d5c53089028a6b16d42d28dcf237e298432a80690a6a503c63751bf8eae2a7a781cf030b52373c65f95549e0712b4a7e4cfb8e6e33ea308cd8503c618442d48343095a484a6c2c3451b0a0d22771c0d5001254d2700c80d0cca33026edc8a929da3dbc27e87d70c76182493f80e2918f0c544634d85911658e49094c8b99161c6678484090e31322e6458d1d01ba102c2d586f7095a4a9a645cc8b0b49353e3628dda9917169c5b380dd095e12b4a368e4700d62f14909888711b2078c66483411126173c5ea47198ca23c2468e81e30e320d1c4ffc88b2d26484a38ccf0903c6194468e85a30dfe562c6ed45dd8c2652c21a7d30516c50bd66c28b62858b0ef470082c50d1e191432485b50b6231748e985a8858b0ef42d285a705ea121425980672532555442382c90b4a0bd424285a7077a12cc03392992aaa211c68493b51c0202dc29591fb15c2169424988eb11f20b145cc8ba917462df45d6821b18f6005c8d98ba6858b23e447485b51a12169c060867111f223ac872836106ca224c20c843519160b1432f8ee3002e1e9438c929285eb0ef42d3916d018216942498e0111d623e42d885b720b619c4339806700ca0524a4684b324ae00840f585dd11361bcc1c4834f1e5e4bd4888888d217a0bd460e8c2f172a51ac63d811d18550bd685e8d4f17160bd460c82e1114e27fc00b4d4f87be38ac6a78c27114e54826a7c4d123422e322eec0c1005e224c2ee875f257a080411d92f52222005c16889ff861242f41e5841f06d60cbc6a784448bbb45b406088e90eda45c44ff87ff105a48f41e18f0328be177400b4e019c0216c43398671291a16dc44a872b11320ef473e838906aa1db43c186450c92191c82d85a90926495c8b8882d26ae47fa82dccbf2532555a3c1c5a50b4e4c4c3c14e0191320d9c44a83bd23ae030473e83890cae1db498984cd09961c5c99c948d27de16bc1b28419086a005c82d860d0c8e3b8c70091bf0f821772389cc2f20e230aa2eed29304350ef66a89683005e0ef42d885b70ce219cc34793db291a169c1c183151af617743b6820d29a6477473587288bbb08049d482bf047607740e9806b095253f21decd7b11d65a0c01788930bba4f6c2d494210b4a16d49948fb90cae4dbc3b692270e1e132c38b8fd9291a0ef406d84350e254dbe18a9565261a08040fe9484877b4ca447584cb0e2e484c06d888d077a1c4a2eed1d30c8a14ac9b786710ce616bc2ee4e019c022e2a9b7d6831da216d4a13869ea6cb1b1c72d53218c3e24aa1dac7b107694c5603593290d3a14ac2d24de9811a37a2735c2cd1cd537863e08f86860b3784182530786ea41ba967c7b12c9135b630c8d26999f2db40688bea84374bd45d48395199e35b410d4b238b8a2e7210dcba9199e2e8c3e088b307b22c8c4e78bab1fe64c1c5be874517364b3c2c8867b0e8a1f045968af1155a29b45398f61145a3aec4f08b9f21323d4c28d856d09761b8c429821b09bd4c1ea828baa999f2a0c69d8ba317522df43a28ccf17564b3e9fc8890999f2a24490839517522df47f98e7d2a4e2e644748cce9adb2e8c3e08017290e2c8c1c3860d1cfa2e843098d6d173e46acb0c86751fa2492ca694835906a3a62963c6c719094ace18a8b2b14722a3c6fe931522a9496e506923594722a3c3104a0d945a343436d8a0d1161484647a889c9f4f2f7c5c18bc5250a2e6a6d4c0171152500a52ed16d0b5101ce03992b28e3b))) (q (q (ReplayFast.packedGroup 6 0x194e20f89a91a1a31342f086d300e6194c4528309159e510407b8df30c1a28643044aef9136169c1b38f5094331b4c57746539a1a37cc62687ad1352107caee8247013e17843698073057a510421d8a190da635241848327072a194c9828e049433453404f42bd88761d6c363882100c6276cab680692a6e0af4b2b82fc8baf35241ea83090b22268450c83b1114a1b1c2eb4a199a1a0f544568eca8bc3027c41d8d0d1be626a420f94410256313428f87ad061245240488d4907aa22b42f089e3195a0cbc49781b914921f3c3ba8073203a28642c8859507623fec3c74a199a1a313404f883b061226a420f91491be6147c0489441025635242f089e3125e29243e78cad2bba1dfc4b48195039a084402d8a190c5f34346f989a9083e51040958c4d0a3e0c2400389cb0cf6179431745e1813e0d9c1b485e11da62e2a2f0c09f06ce2d6a04fcd0d1be626a420f94410256313428f95dd061245240488d4907aa027c01480a7125e24ac6fb8969130e251c4a88ef72052313c2f08ee106d603546b68595020a01dc50489ca8bc306542f081cca0532fd44d08b768bc337cc095841f064e0e5410895212b6240ec0d989bd00ee203c67081050bc2279277bcd0d189a37cc28f89a9083e51040958309229202441ea8d492bba3bdc04fc32f06660da41b5802b032a2ddc4978c4f205102466a48d0d07aa0c240488b3d22ba2d6499b8b35189a37cc90887ad0c1a2d5462795b116922d442d386c101820cbc19983690372027c5945211a66e2cd40488b3d22ba2d646a48d0d07aa22b41848c4d1be61eb4306933916521d9c2d380c1065e0d9c9088cbca673107c038806f00da013c04b804b009a0f545738369169232b40dc8681203a2d344e290a0a66f45745ac8d0d266e2d541ea8e7d168a336494688b51ebe2d043d687c10c1a2d444528b490d8249fc70553379cfa3e54003515d9a920f54184915d01820cbc1b98b24a657260cabe53058d564ad62f289caa2bb3434048915d16794abe06083330372580438088870d824aba138c7ad251902466868e991a92188c30c8b4516824ad45ac809101a22c92048c591076201c4037806d009e012c02683d506120cbc1998367195e27c40e38b2904e21b1c04852b58b8e2c920cbc6d5032d387670e8df2a567147428d88b8a43b187c688521b83ba0c541a291dd9f66036a8ebc3cf1a21467e8d9948ca23b168c308510d8eaa00ca877c75d006541be1e9957ca0db0c54a234cdb99b6214a417c6f9105e1fe2832c8d9243a037468e4bb5913e2ed282fc5430a9217aa814c9690399408e3e09480821705340a4810b0a0a02fa45bc0210d9e22da4cdc7bd133512f636088a52c024eec44681a9016e12f42d48903004a22527b9c3851ee60d7c7e8924b275e16ea51dd345103a108451d4deb8f9637ac88e4ed982fa0f8c04945118bda1f044588a7d19c22a0c50288dd11c2477c4068159188e279c76c8511093613c276cced90b42029c5634089a7ca59e4811865d011213445ff5023980619746074d9f9b3e01fa2c1c5830f413e06360880b0fb62a3437c96870f5128a60e3836907be37cc942890915061f34186830b133a28a490d4f03914e53a2764c38d120536a62bd8da89d730624b2f4da98c8a059a0b5c16b1dd51f8644f87e0955f23e47f948b78f461ea42ae85069083107c75a800b152e2df4490906e907b0efc21b855f886a523229ac8f91a3112e63d88f46867b036c1a1430591161b2c36480db2bb50b4e2d384b90b5108b67de822d002230bc4d190ee851b2abc5bb4087a66e38b2008c22d0022288c5bb85c525a100467de80110b3a342c169822d20d90046456951b1f7a1ffc21d8011221a226c44a89030766484cb4182c520521afc45b8f71099a0cf49a0882f060a168c06d933d2a7e5232008c43b045a3ef4a8d889b0abe0044456889512060f7c19387ff010e1afc29a8ec4845b200cb3e822d1e06288a116c8031f7a226c7c088031d9230ac7de951b20be3034685859d051a443411687ff23423e2c86f95290d7e3b1418e8f0d0a6b082c29a428d9f7a35ea116cfbd11360e0c11642578d921b2c06d422d8c1a3ef4401905f181a226c1b38d0b0b3a59f47648c2b16a22b4458a880d101e44341ef822d15062a244ce892112b220f442090230c3a247c30f8b4d1baa01f462392ff130e107c7c090650386003412b828c923f108c0bb93d2908350848e280c122da4a4c6d4483d90821f1c3e48eb915be05dc5a6422d90063b2461583df2a363ef43ff8c4d28fe1eb441f883d20521afc36c84bb1d8a1bec9688493045a06e45c79265008a247a82fd67d10064d42764cfbd13463b24b3e4fbd9f7a546c3ab82c520be200c8774ec99d924b4282fd51b1f7a1d5c82f82c51819028e47588a3014543be169906d96ee172c96850239806200c6004fbd94464ccc4018f6fa33e2f8a781c5c517c53b262e582d29d832f243098bd69d3b172c6074d4b825a4282684cd4f0dce16a2680cfd92b5533ae1c187332565258e452918b19d60c745a98c731f6618f49a6863b01c630bc1318963078a00441fa92f499d733ac306863d269a340414d90ee9a0330bc4528fb30a0a4d6418a87ff2a9a34f432d932b0b6933ae4528c6f1f661414760941d282131be2d2829b114a462c96e4b53914a0c747d98b5298d7) (ReplayFast.packedGroup 6 0x30b41b98b76832f02444d48d491a1a0f54184928d116a3d7c816851f0bd2164435d861f032e3b841998029122a24bc4a4898701e63b8a0cbc6bb135234341ea883b1ebe40b445a928d0a3e024430f802b125e261c4b185e512d20c244e58005032d1aee2f485911a1a0f5445a928d0a3e40b40488d49064e1aec50a802b141208441b88ff31ec619ec84c4a098d762854686928d0f820f5445a902d1ebe26a450c46bb872a0c9c686809f10764a343d687c107aa22d430685e90b2235241848c051836519c6ee92af224d17a66868091013e2b3c56c883b17ee08d44bf895123e21aec1ea88b5251a26a46a48309000a17a45048332959f1aec686883b251a1f0481683d51ebe22d44d48a15000a28662f4812b2ab2258c0ca90b1130517a60158d0d251a1f041ea88b50a3e40b47af809113520c2448a892f0b2e255c4b48987139607344b180af032a5612065cd0d23e20f5445a928d13520c242ca80cb139604140ac85e8942b34341ea88b5251a147c8168f5f012226a46a483091dc20ccc1b98029026a245449789571292261c7718a098b2a032c4e585e9131310942138a092bd517a6aee94410bd2282235dcd0d07aa027c41d88b5251a147c8168f5f012226a46a483090bb6436c30f95ef157a2c0448a892f125625244c380050ca63b8419983731dc5194e68683d5116a187c946851f012226a418486530d7525960d995dc92c70f5418483a32ab20ac40d946bb8b2e272a2ebc0911a1a0f5494688b50c3e582428f809113520f5418485d70ca6272a2ebc6bb0f7e175a491cb1d15b231223c7ca6318451dde04f8ad9163a02444d495dd2882093407d8c388cbf1d8c17d83850489175e4d4908f0efe175a329c5e519860654aac45d7a0160e9a2cbc2892782065a15ed4250cbd027e6a48d0d07aa0c2415e915f0b2e027c47c8da4813f175c04f8d0d17a64a343e08bcd2bf6002a2ebc597013e175c329931d1799194e2cb809f0bae23d46a491bd170242bc57d45d79cfa165e04f8d4907aa165c2eb8bcb11ee194c60487771dc2447c7988b888eef071c7ca8b888ca7165c04f85d70eee2f2a2ebc597013e02444d48d0d07aa22b41848f6d251a22d43d6851f0c1a175c36987610ca606e401582890df6328c340892f110e25a400382111f2a07347608195142a500a329c5970bae1d841ea8d491b423b822ebcd0d07aa22d4306928d0a3e1eb47b68cd90b2e20ec15e809f0122352418480730eea175c5e68bfd159223dc9048289066603042d580251995175e686928d00e61dd41ea88b50a3e3db466c8597057a027c04889d70bae2b045e4892f122a23dc4c389490ca6071c7ca8b868ca716444d48d4907aa0c2477083331dc60dbc7988b868baf3434946807307aa22d430682bd1a920c242eb88a51a1a4a343d683d5116a183493f89d70eea147c7b68cd9012226a4184802b038224bc48a898712ae55f48c580a5020a01dc21382532bb9165e15e8d0d07aa165c369956728fe303c66c8963180517a603b81048b2f34341ea88b50c1a4a343d682bd1a920c242cb8c09181e3d7c0038c0d0eca1b0437d81b90baf42e419945978b2e22b400387650635165e68683d5116a3364306928d0f5a0af45fe947f24fe31ba15ecd0d07aa0e5415e83b10bae165c2f48653216e30243c786bf181e3d7c9468c0d0f5a225e45286d9251658023c7c7771811194e2cb85d71a1a559c3c788f71a1a165cab3878f0da60af41d883d5115a194c363925c8f1f22b4ad38e988ca70c241ea8d49057a0ec42f48d0d2ace194c369859707aa22b41ca928d24ba1eb441088a50f1d17a62cb85d7057a0ec468683d5115a0e545f6928d0f5a17a4369956724ba2fd43638821114a23dc3ad878f9aea3c6a2f4cd0d07aa4a343d683b11a920e545f786d90eae1afc37d81b91dc20d9c05088f7259252ba2cbc5d7057a0ec42f48597202e2fba2cbc5e90bae3524686956717ea3e545b5859706de2e122f4c5d7057a0ec468685e92ace35241c388f906120f5444b86538eb61d7c5bb8249172117a62eb82bd076235241c388f901420f541848b711246092401781b913122e2a2ebc2bd0762027c6a48d0d07aa22b41848327072a17a45e385d72ace2f4c3ad88f5113a0d9c19785e181a22d9a2ebc3b10e0634341ea8395179a415c35f8cb317a64a347af87ad17a21b6496486fa857b027c68688ad057a3a3c74c42bd9a1a194c1c382bc8b2f0f54184832f195a0c9c57d89651bfd0af668685970bc223e41ea80a10f1e559c8098d0d07aa2fd415e8ad5163218642eb478f9a1a436c5f745e191f235245f583d506122db46678249065e2e1c1b3962e8b2f027c6a48d0d07aa0c242cb85e117d62ff45e4865311f22db41248581170d194e456860f1d3117862cb809f1a1a0f5419383950bc22f1c5f78777115a22d4a7285350c1d178668683d521b5165e68683d5115a165c5668bf116222ffc3c796ad0baf22e43db87cb0f9a02444d48d4907aa0c247ff85990d5e1b54805957d22264bf22cbc09f07aa0c2426886ab1396370415e8beb1806165c7ca90908b2f352451681c70e66165c19942bd9a1a16145fa8e990b0a35241ea83271f2a37fc75e8ee106de2daa04fc9a91a1a0c24626841f1be61eb4aee9441048e027c2f086d300e6175c15e865317e20ec435592b517d5)) (q (ReplayFast.packedGroup 6 0x24546fb8a49142e01dc4e585e5201e01d4108862e815f4394391407785121b543bf87ce80eb02ac686928d05120f5445a851f012200ac49789871256259c48a895713520c240e68e112afa02bc082807702b22592019c197013e00cc6168b1916ee00141d385c7031900ce68683d5006601d400382110386075466c8b09074d07565b685cd17f5070e0198007015606e40e1802f0cbd070e686809f00664a343d683d5116a1834039927f114a001c87782fb015606e41c293ef047a07f4a7e8f72831b343494683d5116a147c0558289005602446a4830906e63d942e6909880eb343404f803307aa22d405581b91fd6166403a8b9305f60cca03ac32704223fca019c09f00ea070c5bc8033013e0f5468680ab0372071c60d8d49061209241b7832f018225647b28091031a09fc602861d11721eb43de81d484ff2fdc3199126831b2fdc0e38c1b163a00ac0dc907f031a4714602418da11a423c6118c33185100ce04f81c300ea00cc5c988fb070a06320ead0fb1851070e03a80330cf6352468683d5116a04040e180359ec600d20e1c8fb064e0d9c0c69146806b0c2404880ab005634341ea88b5251a147c2cb89cb051219ec6a4832f0b2a42641d38035160104060558d0d251a0a241ea88b50a3e00ac0cb80911352352418494d11eee0dc4a20832f1ec6482413f859503a901d633d80ab0056065c0488d491a1a0f54184872b03864a3445a851f051201d4a688f7706e23d8c44892091a76040203ac09f00ea2ba45b083a721de2db21d3c0ab1a1a4a3414483d5116a147c01580910ca64c8203ac0ab1a1a4a3414483d5116a147c01580911a920c241b985c71eca166c84c892b00ea194a0e1c72b006602ac015809f012226a46868a2d07aa0c2458e8b790b3230140e18b930ec61d7460d8be7184607240e0908d0d56272c70d8cc32016260c495957d0c3e38620e1c09f01561664602872b0122352468683d50612071c1b78c1b1eca25643aa83a717ce308c959861d008a22e428c851503861304332881b12b6277426f41c3813e02ac2cc8d4906120f540e38c1b1a1a3014048836f1eca25641d3861d11721eb40dc87bd18521b0437f91f7038600ac58e81bb0eaa308c846890f130626a4abe80ff12162f9c022872b11f6441484589232bba0a94153881d048e523411487a5031225cc42d8ce111ce196c3524599a21a43bc41b8c1a874f2c7401581c720fe306c3aa908d184500ce47d8579074e19ec2cc809f163a14e404680ab0056065c0488d0d07aa4a3445a87ad0a3e0a240198c050c3e40643bb8c29241258740e3887905f62e4a2ccc72b0a7202ac0158197013e024468683d5251a22d428f8289006616642c8859b15d22db42eb861f241224ac0e386528b3702ac686928d05120f5445a851f0e5600ac04f80911a920c241b98f65112242645399159147a109c0189019084a165c93d8aed0eba42822ccc0ab1a1a4a3414483d5116a147c01580911a9222b41848ecb06e6171c7b2889116022fac80c915880671eb488680331f1a01ca1d3c57911f634341ea928d116a1eb4306887306fb158c34e4333870a3a4a0eac5e52131063617d924b08da0624a4680cb805e0632055cd4906120f5419980291dc2065c04889a91a1a4a3445a851f026a032c36980ab03aa2454904895712920df41b989cb0efe0e841d38159014e1664082437d8612027c0558091032e34341ea88b5251a147c6a483330052032c369813503aa48243c787030bd23b841b3837d17aa2de41b78b9325524e0a1bec09f0122065c68683d5116a4a3428f8d4906120ccc01480cb0da604d40ea920901563b841b3841f06d23fec5c99343184509fe686928d013e26a418489cb00621dfcaee41d59a920c241ea83331a1a22d42cd8d4906120f5419989a91a1a4a3413f83a7014e03dc8a481590f7e02ac06588b5026a1eb42f480c11dc20c9c1be83711bf60dcc4e5914701aa1aa44a18951020a176c66c8b6b0ec60e5437d86f903aa12b49f780bf25f62dbc5ba8b672c3a23eca98437d9a920c241ea833313523434946827f074e029c8a488b5026a3b8404f8bf7083e244406a8945134a00c41be49118bd2343494687ad0196027c3df8c290d820c244d49149083e2f542128d4907aa0ccc13f83a7014e03dc0ac80ab01823b841b3809106de00bc5c9865f0ec6595c0ea86f9031a308c25689cb0d6e1ad49f78923017e14e497d948c8157352418483d50666343445a81350c1a4a340608ee1013e02444d485950156244c13f9149074e05642f2810512aa251c48849138156165409a860d0a3e030401489151292244606a8373224d1aeea7e80be8197352418483d50666343445a813500523b84065859501561aec07980d48d7734341ea88b5251a147c04889a90612250c4a48951122a09fc8a483a7084e179408240cb9a920c241ea83331a1a22d409a928d0a3e00a4770809f0122272c065837301862c7460d8ee9298d032e18489cb1a1a4a3403987751a920f5419988b5026a147c2f480291dc2065c04f809113520c9c0658c1b161a48241b8827f2292451cb2b83a7182a029c35b86b51222244c4ab8949130e26242ccd0db01a9032e68683d5116a04d4946851f005202444d4830913ae166448a892f12ae25244c38ee32afa186406545e9832e0f546a48ee1013e) (ReplayFast.packedGroup 6 0x1c8a291c06316aa0a7c0078b5d165a08f436380990136148c37d87ff0f5a017c5a0884f14ae34346268f47166a342c5a24525813202541b88a688a47018c14f8b2d047a1b1c10886fb00be1e4c36a87aa84db018c5aa8b2d001e2d7411e86c70132025c221872304da2cd41ef8369089617ec264c7511671110e14f823d0d8e3e0a136c6c7047a4e9c14f81ad04da229c13193cf088620ac3ca92b10e02044c084968c88871b1c39084431ca2043408484c92919110e45387010f42121429280e3263509b60d6826d0fbe1bea031c29f00c630cc5a4406388862cb40078b5d047a018c0f787250a462cd41ef85e48a47003c5ae823d00c607bc392897501222cc418e88a71a4a29cc363842b279e148c5ac8f0d070e23dc4bc87279efa3ee22f2cd2513860da4aa7444388860a4c11e8063258e43da291c3710905110e4108b2d001e2d7411e86c700e201bc036804f0096013436c89f10e4e179422185230e49110e1e48099012e25d4692809113862cc44538f1f18ce10641f88b3506d2110a393c04d009e01b40378071009608f436c89f1001e2d7444489db00c6325424581ef29be1c94598803312e91796026804f00da01bc038804b047a1b644f88821165a003c5ae86c70bca07bc392897501222cc445383c5192a1e8c7bc81110f251c960e38099012a089432fc74b1671179611e8062853f2cb411e86c7042201c4037806d009e012c02681b9151a197c4f881e903da3a8c0d481a500d20a7c2f28b55104255b439345e5801e2d7411e86c70132026c3e087450bca2d643918c5f0ffe20b4426948d14b2295c652809f166a2cc445396728cbf084454681b9001e2d74596823d0d8e026404a80970cbe2cd41ef83690db22d542f2844b16b227044df8977133a027c110832d166207bc18388a70e46317c392883d1e1620ca36cc7d3094e469232fc211151a2cb411e865f0db246945aa46d9965a0844546865f0372003c5ae823d0d8e026404d85e516b241d436c907303521eb43918c5f0ffe20b43c8948d109e295c686809f11662cc41e496728cbf1bdc11e84a70d8e08443948c5b1e06197a394c6c70daa1e8c3d4882b23ed1b56453865f80162cc22f2c371066d129e36388211e361e94292931b13b50cde3a785e515fd003e11e84a71692202c87881b9066e2cd447688f116b22d543a7800f165a0dc4317c8910bcb334c870400f9ffa2d14201800f0e3216fc59e4337894e2d24363823d0fb61be444f843b066e332466296108757202c66487db0df2227c8e18525296a3c24a364337842208f42538b49066e43c436387db0df2202c44f8b2d1f022a347c687a30f5220844168525000a2414a468b310c6e19bc6df83ab1ee9129e44f86c70c5e2d6432f8b35094e0da42f244a78c5e2d6432f8b35094e2d543a28099012e1b5405c8b310bf6107c22445fb847a1b1c04c80951382270c4bb8ebb0bf51b5611e862f16b2197c59a84a716aa1d14369889f0d8e084404c809b165a320c4ba8d2512ee35244e18a5915ce553c42991d516620f243d687ff265e235c39087a118da4a6a32fd0031912194e59e8b450b822c92317c89f0d8e18bc1b885e48c5f129c5aa8745047a1b1c04c8095112229cc75d8d250bf7475467f8228894f08f4108803f16b21d2425388f1166a17a61bb823d013202544488a731a4a08a4291c1ef00c5129e3638821113e1f543d187a110ea21cc6b082bb0a460bf467a8f90847b08f444f86c7094e17967388b2c894f129c2ebc36f164908f611e85958b2a2ce22ccd125168908f65ae84a7047a09245ac423d809a013c036806f00e2012c11e89f1094e0d9c395809901361d6c5aa87c110a6295c68688990b3223e45968369166916663638ed1166a3e1c6428b30894f0134027806d00de01c4025823d13e21cac04c809b06662d643ad8b551672129c2cc8b5d0f82214c52c8a5712ee343487088b30372166e1e48e268b3317ec2ca44a784220ccc5ac8b390eb62d54026804f00da01bc038804b047a27c439586c7190625dc52c84a716ba1654260889f0132026c8ea88530ffe1eb43d1941f052611622cacb450a97172c59244df8ffe4752260c8eb11a1129e04c809b01e10e9e36384cb0e5216c48ce85b686672c942e78b38847b08f43aa875716b21cac1998b2d06e22ce45ac8211013202542e48b450b6216dc33993c311224fcc53981ef277d0cce3ab80e884ff09b427b87a4847b12ec59c87550eae1cac3638b59047a09261bd8b24847b2d545ac8099012a026c8438a731d7634944f0885321c2137c3d68a1c83ab41ac17141c3a876357a0cac03306e2129a0c6c315249904ae73b81f11aba152c262411b83121a6cb0e94628203098c1e240ab8156187c30e892e815722d445883e30f9624ba00dc39111ee0bec3b3801b1df209140d2811a80ef1b046424075891621542428ea0806b124c2d6403380ea01dc68683d5006622d46a4832727223fc40038101006901d603b8d0d07aa00cc45a8d49042201d47b1837306da2d9a03acd0d00664a341ea88b50a3e02ac144802b012226a418489150b2e255c4e5812b084e107c57c83a700ea0024916412b9a1a0f5445a80ab13525774a2081950bca01d203bcd0d013e00cc94683d5116a147c05582890056065c04889a906122c745ea841f2bba51040ca812b125e)))) (q (q (q (ReplayFast.packedGroup 6 0x13c00790a100c62d5459c809116920c9c1088b2506de171459e85cb168a11fc54f83b507be12b44038b511082153c598409794b2463a048c06d00de0134038804b009e003c85087390132026c0e387c11a622b94429406380c6522c59a406380c60dd4592406380c62cb400782110122553ca5483c9079e106459883171c4e231c5998d29034a083c2719555011e0b0c41e83c3115204f400f409180c601b4037804d00e2012c027800f214227040488977129a2cb404c8095012e438411481b903de0c541c18cb5068a039c06080f51649018e036806f009a01c4025804f001e4284108832706d20f7caa789c112ee018c4f887331905018e0318b5107be0da4aa789c112ee01b4037804d00e2012c027800f21421a040dc90e101231cfc59c406387be0da4aa789c112ee01b4037804d00e2012c027800f214213243d693170ec22ce439f90e10372546437d400f80e201bc036804f009601340078b4d01220c1c0508221165a08f459a80f116b2018c01f8b5d07be1324aa78337138206e47bf4063801e03c45ac823d166a088459680911112222c0268071009e01bc025806d169a084404b809b16aa08b49f48063169206a43ab907503ca1bdc034806504da2d740428da729822d04475860d168a197450f426d801e08f459a8221165a0134038804f00de012c0368b4d0f621322031c0f116b2003c5aa823d166a088459680a101222224445806314be2484aa783cb0b3103c611e8221009a01c4027806f009601b40078b4d0422026404d80f116aa1d3ca558a731d761492078c221165a08f459a80a104da1d5414f80f1203a2d743d683df08850a7e1108b2d047a2cd40508091060e06e414f8b5d07be4e34aa7429f8442084404881a904da1d5444590750dee22246d388ef1fe61662136c221165a02440268071009e01bc025806d001e2d3410884b8847b08845968091009a01c4027806f009601b40078b4d042209b45ac823d16aa0a7c25cc9f10a462d7425c81a903d10a7e1368b59053e08f45aa8221165a09b45ac80911112222c26f87e516ba06542ccce0d1661137e11e8b5504da2d64050901d037218ba11ec221165a09b45ac80a1012222240268071009e01bc025806d001e2d343a7823d09be2d74532859884db088459680a1009a01c4027806f009601b40078b4d164a09b476b8b55047a1d5c6858b450b962ce2136c72b2a1a09b2124c8f72025088618a8090814302442eb831516590246112800f009a013c036806f00e2012c05089f1012206e4110865f009a01c4027806f009601b45a68099013643844ba8977145a29647078b5d007e2d5411687af109908860268071009e01bc025806d001e2d3405089f10d5a02440dc809901363684395875b16aa08b43d791cb1099028604881b9001e2ce41248b590eae02845aa822d0ea2166c6d090e0814309245ac8757196209245ac80a1012206e45978b2d0d7e17a411040a1965e2cb41b38369014223dc59a4221968a1afc04c8095044207bc76287ff165e2cb401f8b5d1dae2cd41ef954f137e26f46868ce11f0a37ca2f4cb45007e2d744ba8d0d013e2cc47868ed71682327c59a424996721d4c04881b9049218ba2f2d5e503c9166e96c91d48a4b200c428452386e2071c3a489af1aae4382048c0910449137e04c809b0e9e1ec429240f181e22d5425cc371009a01c4027806f009601b48c189f1038e1d2431740f186e20134038804f00de012c036800f169a1d3c078823d80e201bc036804f009601344f88e411aae46c2078c6bf01e102460488b5d007e2d54007823d165a0134038804f00de012c0368b4d00c6296451791b116921afc3ab86fb0eae1afc44688bb11290246007823d165a0134038804f00de012c0368b4d066e132459a84df168a3b5c007804d00e2013c037804b00da2d3404c809b16aa08b44278a5914ae28bc6868091236212e45988b4916821afc78644df809a01c4027806f009601b40078b4d066e132459a8099013632cc5aa822d109e296451791b1202e2d22264c3df06d2110e88c954e866f01c4037806d009e012c3d693170d7e3c3a11ec33316b22c9411e8ed10b2908f60078b2f16aa018c52f8921166a0dd42cd954e80c70134038804f00de012c0368b4d107608b404c809b109e47543d687af0e56441c5a4400f847a018c0078a37044b0ccc5ac400f847a1b1c59a822516b20ddc0078b4901e22d543e9901d037218bc14fc753167103c604c809b0e9e0cdc57f81b914e61bec75d8d76801f08945ac8b35001e2d7404c809b164e1d245398ebb053e03c45aa429f966a08945ac87490bd10896112859484db13245aa4225847a32cc5aa8da10992018c6598b55166a003c5ae86c70bf6553ca5483c9079e10645988f3d062a229c5594063801e2d7404c807100de01b4027804b013601340318b5504da27c43e0874510a6003c5ae8b2d00c62d54026804f00da01bc038804b04da27c40e387450f8208f43638099012a296452b8977194a02447208225166a2cc41b381ef18be492cafe426d853e003c5ae8b2d047a1b1c04c809704da0f2426f8b590a461bec22182930f5a394439190f707e22cd44598369222d137e0318b55165a08f436384de8a4b336c57f426d80c62d54596823d0d8e09b42918b5909bf0dc43a78aff0a4a29cc0f78ebb09be) (ReplayFast.packedGroup 6 0xa2e007828a824b00dc0078124846b003c11a4837801e3182419c00f203d20b601b800f1ba9202e01b800f14490866007803704310fa600783e88fbf00dc9cf417b806e003c0bd4669801e00dc33447db806e003c89e4795801e00dc9c44793806e003c8054791801e00dc84e478f806e3ba23c2c037001e412a3bfc00f006e3d823bbc03719851ca600792148e4b00dc9074711806e265237ec037001e1e12375c037158d1b5600780372031197e0079098830b00dc0c2456b806e15aa329c037121518be01b800f20cd188e01b890e8bf700dc48345e9806e003c62345d7806e003c757459b801e00dc4994599806e003c48b4595806e003c496407d806e003c03e454b801e245229ac00f125d016e007805a8a4b003c4954523801e318a288c00f1bed138e007908a89bf003c01b892889932e345c584d1172112e68298c1f0e6e2f8a243cb7d1702027ca9c447f806e494a23dd3e721262e2a221c7a50a4e55b21dec87926ee0bf21a2c5a5280e12ca19bcbcf179a2e04a8a8bd086673e4cb37429f87da49e2136c3c31f7216da110c00f006e18642c287c11b3a22c453e8ce1138e3914288417583c6447437f40718ce2489a01dc0d9273500de01b822080730e149a1403795fa2ba40ba8ae9006e2c4401d8afd0072354c162807082eb1714580403b95d22bf401d80718b962c2201dc039161a23d447588f916322c8457c803b15da468457883bd15fa09b4580403b806e0b245884039806e2c4435f875700721c441c1838715fa2bb45788af900e200ec58488f511d6195c9d28b4b16322c843f990e527de1d4439183650ffe4f0c89187b1162901c601b9141162100ee8268ae8807300dc6578b10806f08840ba80370e56225201bc22102ea00e401d80710d562c3401b870b100e36dc58c4071a4f628fc4be8037053e01c41108389044205d444c429f84422bc40ba8d50806f00dc51f426d8b8a2ba201bc97d044205d401c8037112a22643b0876506ce2c645768e53070e2be211ec38b0ec6078417d8e92844b1b0c738417582ea088658e8afd0b9e2ba20bac039006e0894586817504422c64268872d1ab62c8451f88ed11d625f457c8b0921d22bb40218ece844305d41128b0d007e23dc47a8af9007200dc01d82211aba28fc4be90e9197a2bb20bac225161a00e401d8af1047a2c6447b88f515f22c241368811162a05d41108d5c82eb00fc3818a3d15260a7c57a91671c5a196c58281751af50a7e45383170e06462444686cd053e2c1432e88e1083253f4694429f914e0ec463580e301b618ec9bc934c84db00fc59086ab0e0600e401d870d147228f45498eb511be237400b84190cb6197458283b1115225bc6ed8b14847b0894586803909a2201c6ad8b21147a23b405c8a9315f23ad457a4225844a57ec5768703007200ec1368b21047a23dc47c8aaf16322c2400b88070e721c2c51e8a9311ba196c32e8b05076222a42d893a115fa2464306863f269a33ec7598b14847b2bc45768703007200ec57c8369047a2c643b08cb11fe6005c14f8d3f162a00548d28681114e2a3436087a9090e153a14fc76119622c245788af916421c0c51c8d0d1be618343098623160a2c049ef88a9210255bc96e423d807200dc01d88070e7208f2136c22515e257ec5768039006e00ec01f88ed16322be4403873906d208f63858229990e394a112d5fb15da00e401b803b044a2c2447a88f916322be440387390e1628fc4be8e5306ea2ba2112c703044a2c141d88d7b2c26224c704934d2a5a11ba112c65d1af600e401d872b0ec22c644038e9484431cc457e407195da47641b78ae880df2044950847b160501b613582630226042427d806a809b023441e404b980600fc60240278dfa121464d401b801e009c01b8c64801f0ccc5ac800f16520e2400d833316b2003c594804b009a013e0219644809b194c025c22506662d64036806f009a01c4025804f044242840078b2911d623d45ae8b551eae13444f84225866622645ac401b86662d64036806f009a01c4025804f044242840078b29044a2d7400d85351f2a27c42688b54803708945ae800f16520ccc5ac839104522d5447b8d19005e006a114c33316b201b4037804d00e2012c02782212142003c59484d11eae2d22112c00f16520ccc5ac839119dd08860078b2906660b245ac41a991f611ac43d8189034b15e4a46410d8c8a1482078c7190b5612bc2568e47254d039e6a785aa81430434035409b8dd6223204cc2011596521204bc02f1bc502563d88efe81230c749af4063862a100ca23400f844a018c5ae803f16aa025c59a800f012a0ec45a0806d00de0134038804b009e428439c8807012247545a48a5519c23ad446e8b310cba48045a2409780c644bc5ae4095812a2d1473e806316ba02545a288eb001e00fc32385a50f0603b442340958a962ce2048c06d00de0134038804b009e003c850806316ba00fc5aa88070e72475452a8ce114b2397c4bb8a2f04221b4c6ad81ef01222cb4641800b1cea0da459887ad1e9e2cd2048cdf51665018e0488b2d00c62d54036806f009a01c4025804f001e428439c8099012a025c4bb85951da22cd440391d514aa338446f8b2508320dd4af88228812f018c5aa806d00de0134038804b009e003c85087390132026c04b409180da01bc02680710096)) (q (ReplayFast.packedGroup 6 0x295c64b82d51d523d7c5858ebf0a260f9c16b853b0a2225fc25b8251001a13ba2b2c39516022fec3d3888f009602e438d8a5f179210ac2b24b0d8c4e18a40554b098e962f6a581c7a7170e17d46758bfc95cb20342f44a5f90761e9c5c385f517fa30041168a9a942b0dd45b6491f9dba2b9486140bda42e02f23d3d6a316da2f6c2e585f517fa2fec3d388f511d6300c60384d105922ffa3d3c5f5112a1d9c162445d8eca00bc22e45f58bea1e9c5e488f916051e9eafd8b87142a301c2fa8ac116da0dd458188f518060b843d38bff0e72201c48f927311be237452f8d2512ee270c52c8adf21a6214483487c70a461c4252fcb6d2bf62e1c2fa8b030f4e2f6c02288f518062ffc4038a15123e237c20c8eb5002e0dd439c8c0724ca394c0dc81ef166657f45cf8893076a448c9d68c00923f17d450a95fb170e2db41ba8b0311ea300c3d38bff100e1ce41708c0715822a445498a9712ee397c75d89211cee434c428906915be1f1c288853512d2297c48f90950842166c2b48bda94bf17d447a8c030da6073c9328bda8f4f1d5c35f85f5160623d460195fb142a301c21d8b090df606e43d38a5f190a1ec46004b098f5a297e5818caf2bf62e1c2fa88f518060b8450a8c0707062e7c6268a8515123aec49091b5002e1afc6018c8517b630041168751161527a635f87611c162cbc80e8a8d0db222ac52f820b13d201bca38917294bf2cbc80e8a8d03ca0a7452f84372729297e35f876100dd285650a80b9002e17d4475803f111e012c1dd8b8717b6297c312822c94bf5a2c5fd4a158bea23ac5fd888f00962e7c1dd8b87142a2f6c86c8a5f124246d400b88a32ade383436190d4942b00fc447804b045a201c44f8bff0eae3e022facd51173e2c24603803f0b0218941168b051792223c0258b870bea285400b45f59612301c90088a30bea49b2584c581170e2c145e48db7180645046a88bff173e0ed4756807718012c1673e8b0397f62c06a178b6c95fb0c5c7fa4af98bae33340fb46d98eaa1b6257bd501095e17e238ad0f70f4a1c548944af599ea587a578d6411c29058e444931302ca058c1af4aed87121d7c78c4ae9995e3b248a04acf973224745cd4acba91a10d48b68ac701b2052413283c2958f222482d8c5d1fa6133a55bc38303c648e41a04ab38b6a32d469485b702e64b7a550cfb723b929a647a8d509493296452a8e5f19c2188251fca252bf628dc36184ad1ce22a7a51bd3ef29fa44ca514c4b70a2119e633c945c944b289425693ec944b4fb48c292dc943f34547a04a1d80d250c250cc6c123b5285620f944520750c6618c94329423074ca774a0981b6169a4f5c6bf1c920b0490149e7802e107c8cb8e8c93c3304432d865d1b6a390c602474593c21d1457b49e197221ccc61049dd93ce17a24eac4cb204925be257896e8a1f1ffc9f8417b9f96143c29d85cb0a4605ea4dbc07d13220b924d7c5b5119a31724d2c02f08ba34624cac99517b9266e5ee8b890ea2303a4cac73f1815264e5be8b9b0ea22ea24a1c0652bf20a5c64e46858ec615461c08e688a8758d4a24450983fa4c3226ac0dd1a9e5784035443f881a1bfa037cdad10524b9ca4640038e6a085c359880700de10fc7228003148a290c72f8a571fed10fe39a8a911526397c75d8ff6842f1acc4038ff911ba2a445478e5f14861c142a18fc680df1cd4403806f09aa39140018a4714862a1452b88b115422122001c735055210fc0af85d7199a16644f685e9100e3f1c87e800315062a1472f8d3b1d7637f4448884b0332085c0fb4003916622c409b827d0a26177c291800309dd135639a8a8f152634345218ebb11623f1c42485130d0a15ca037c43f0e6a0aa440389f713f601bc2cd899311ba33047378f4908462a3c10b8d0d14860b8c459827d21f910fe39a82a90d66201c46f8da32542350c5818a91151e2a4c28985431cbe34345218ebb1bfa22cc87e884b10921a1413e843f042e1354b02406f8d6627542cd815f254201bc26242a98d66201c1548a93233641ac158894316150aa64038ebb147a212c1548dfc88c718cc4ca85090aa2023434e869f08c64c4a4cac6332065256e116895a931303740784973811e0e149258d8892df1f9c3804965959a20445684963a4722802150c1370cbd08ce7e8955b0b6103e607c8117011622a47e8955b2a8503e607c88a9046614143669177269a098c55b82a11de5257e739810a8bef4d54743410b80e622c207cc11701f222a4a6f95c11ad205bc2da40f981f2537c454817302e217dc085917681f322a4a6f808d01f205cc2fb81172c1d256eb348c28821722a408b83c11ad213f47a1810b00d5256645484ad0a9e500a135c26b2605041e444810721c925363df87bd0a21250eadc8a569267188c2eb492f8eca4a8a496cc19007e3072055c59b0a21003e00780aa9247003c4914597801e165a495c00f241124a600794188933003c4cd4037806e003c24c4917801e00dc5144615806e003c30a40eb801e00dc0754915801e00dc95c4913806e003c4db4911801e00dc94748c9801e00dc464490f806e003c4f54281806e003c14047c3801e1f0a485c00f200d241e00780372c61234601b800f1eb921ee007803718b1216e007803723a1215600780372c6d213e01b800f12bd213601b800f1421210600780371cb1) (ReplayFast.packedGroup 6 0xfc38d822d0146480405c843b17ea516c77e489d807e08b45f28be317be2a6ca2d8b828de3009490080a307324794475871b007e127c2e28b7516ee31eca2d8b60873300944758399014659541f9c8a31aaa0fcc3934399804a39f45b38bc507321bc45e68c8b20551bc65b38bc520561b4c01f82c487332d9c01f8bc507321bc436985c5058a2f1a378cb67179a40ac47589a30c8e236437885a48733005c5cc803f1e0e0e645e689a30eca00145c0439996ce2f1436985c5178e0e642d38149197e2baa3c1c11307811bd659d91df0bd109ae0fe826a86071bd40c34025a3c20c0c8318c1311ea3cc45ca8025183a1e0c73e8bd714d2548c5d68c25153e124ca03914b24ae474c5158a350b62338467c865b15ce2f0c6428f3f1855224e7bc826301c61e9408e85032919211e6a6859b28d11e0e181875b206d0a5e1c382c5062a0c1455980ed031e1e0c2d8829708620d6c9e3882b291d0a5e07687830b620c54b118387113625eca698d41291a53f47e784a928924e4c035829719c51e0e9e290e516651bd62ca89608aa7128c36f454f8ae6016c4fd4303804a2dec5f482c50b96304a03ac6bf13fa356461e807527dd058e3ab89de804b00943b09036804b47840128e7d205d00966178be917ae058c6098903112a45043958765184a42cc5ca968b21b22f0c52a8a4919c230ac4f786c1114e153c02f8025267d058e2a987650eae058c51f8887111208a497b91be84535a0c1c18f71146e12b4863416397ae2dec2a98765172a0dd461782e10eae309418f81632d06076c7b88e2700d22adc1e4952b248a4ada0b1c783230a1b1432b85530eca2e545eb8c2f175a46fc25786f5214e08a42d381630d3e196c3389049299e2f0a114c553237e1bd43788783113246145eb8b7b0eca2e541ba8be9008a520c3ab872b0d1e4ca42d884bb0452103c18188aa84531b145ca8c2517ae30bc03b8e571b3607bc11447838d8a195c2a987650eae224c1c193ed0f061bd4423932928d60d5472b455397ae30bc44d8895113a22dc010865707120e0c8c28b95175a154c34786710b4e2b2c00b952b06120f2c81d89c1133a2bba2a9c31f230a226c1c186570b6a16c41aa8a1527da4f74257855303b24ca40359309273507660ec94cd052a516250ad2270e4626bc9e1968103b24e6a45bc89d112a22dc34786710ce6169c84080b701b6555c06c84cf111a0af456348b7913a226c2da83890706289ca7e489d9136221c447c6bf144921766188c29185a308c3598801191d1ba63ab83d711523cec3748e5a864b573435f875706491f864c085e88f4f1ec45228a831d0112f602f84bc8e9336047128b82830b055c0c24301898e3c9a090c64f1e1218f4451936702420c02260c3710981185629a89908acb14943bb89ca89831d240e38cf2885f0f7c19a8ad301821b7c2498e1c877b20047e390fd2012212c30a8aa680970ef400b87a7170e17d45fe888f158210bc0258c07160a2f24b4f84c1173e071c1848369119113065808bfb085e29a4601442f90762c045fd84c11da210ba260c3bd0f4e3ab2217cb6d085e0ef400b8b0117f61e9c5c385f517fa2f24b4f8375124e30042608c07079e2c22217cb0507920ef421783bd2d3e2f2400b8b0117f61e9c5c385f517fa223c025803f11d60b845b68375088a27044e1899d1d762b9c5cf87e1180208b48b7442f881e2f2460383bd2d3e2c045fd87a7170e17d45fe8a691806285458443bd96022fec3d38b870bea2ff42b28c0714362c0c5cf8b11085e2f248d08c0311ea297c94287ad10ba10dc21a961d291a15e4ad183bc90bb10bc5e48b0117f6159460385f517fa2c0c5cf87a7170e46846018a5f250a1eb447a831d16223e6c50d88a710ba2c5444e806b04c635a424788b71f72209488a489d8aca301c2178bc90f4e2e1c2fa8bfd16022c0c5cf8a5f250a1f2c3e68bdb038e2b040918b6d0dfa2a0c6f985c50cbd217618e88a705323e8c20b813f023910be58883c90f4e2e1c2fa8bfd16062e7c0e38565180e10bc60194f50f82371c1b78b6c885f2c441f8936916022fec47c8a1b0f4e10bc58e845510ba59847ea875b05e6083c048485d91f2217444e4b1d8fae15ec47c94632c3a062474d442fa6d21f5c217842d089a587458cd4630af215ec75c948c96232c045fd8b1114be23d43d38b870bea2ff45818b9f038e286c4538565180e2b043938bc906d20f7c5ed92850f5a2c6420c8437086a5874a46857910f20b4422289c10dfa2db258cc31d11ea229c79e83bf0782098c1349621162a083c1b281692c3a34b4a464b158eb6208443a4b1196062e7c50d88a70aca301c5808bfb0f4e2e1c2fa8bfd180646845e488f90e4f0e1c4bc842b0e4e4f3a581c38316052c263e082e122412c0e2fa8b0117f6286c4538bfd0aca301c44c88f5180613449b28bfe94372c045fd8a1b173e2c0c7688bc89607286c5cf83170bea2ff460085652576301c5808bfb0f4e2e1c5818bff1966300c11694f51e2e295c1c18b2a943715942fa92bb1802301c3d38b8717fa297c55f8a31150a286c6268bc8943717d45fe8565180e1e9c5c38b0117f6286c6018a5f157e28ac6558cb317fe37f40f783870121297e3d38b870bea2c245fe4a1b8bea2ff42b28c07072a1e9c5c38ac129ea200c8d88a1b145628c45168c8d150a))) (q (q (ReplayFast.packedGroup 6 0x49cc46e8b4d0cb6031a250d5b1150629f472f8ce109411506064829b263a002c00b8327034201dc1da85f507be2ddc56a8b91184e23a40d5856d0ca6397c2a0465382ee108c4e2456d87be2a0c5488df31166052c30f894c8a8326743598b9115aa169c0608be51e5e0cbc6738cd7097e216a1dad31d0022002c00b81a10bea0f7c30693291be62d7c69e827715062a1453e8a890846108432d866512ee397c75d8a4719c224840a585e913020ed461384a19e5e18821dac3b5171e16c43d886b321fa12ec699870c876b0f7c1b48d9905c20ed4869844b0f8e14440be8b7485374c746108b8d093e005c03b829a893f027c6f2429b8022307c3d88f2f22450686319942111522564840956f01c5032605e8bf1019257ec05e8bc7034202f45c2832710760ed4a72807717e5032605e88ad2abe46f405e8bef07622fac064861d0c3e2fc45e383df157a0c9c5c28dff1b720da451d91ad17b2152c288894902962a444ce86fd2539052e59d894b0b35032605e8bf107622fac5e383df157a0c9c4568df3150629f45178e5f19c22cec4a580c90da6557c47a8bd90e623cc45c28dff06d224248a9885a819302f45f780c917e24c745fa88070f6256845f98077002d03266f98a851d7602f45f880c917de052c0d0d31d17e9052e05e8bd90e6e201c72795fb1709032605e8bf1157a13445b58bd907be2a0c4ce934706d628bc73a86ab1512248439886db0dfa386c24b81c9038217ec4c593750a2102f67df814b053602f4025859100461b24363888700e2351c33593ca817b06840a5829b0d8e01cc05e8fbf0b2201fc5418a851512281475d892123ca3b44064429b83420a6c4fd422185be2c5a0d0c0bd19fa052c35f86c30d8a0e0c51b414b817a3efc768829b017a16447df86530442012c1d880231a8e19ac91780170b62489c6dd814b09960044909849f09422a0ca3f83c929fa231c46681a0894301cc05e8591145e399c0dc838324c5127e0398dbb179a4edc60c42218ca6164424f8a83150a2a245028ebb12424794064d4ff053602f47df85850c3227ec9178dbb13de19ec0648b6917ca2e0c3e082e106ea3c5c76e8adf101e203411084a10ae627dc4fc859b0a46108c97f422186ea0b8430c858513de16844dd80c501de1bac22487110441032614d80c921a1127e30c80bd0536194c0858ca129b1032624f86190b0a0a6c05e88ad0f821d0c2e2807f13762a948888a83150a29f49178a2f140a3aec6708b610b423f249398b3b21d63c5c2b685410b3617a428880c90dd5194e05e8383195e0a6c99994ff0b220ec402586190ca634347548d6d002e32147b74653817a16441c1829b19fa4a5c0dc8f2f2b4a0c544ba8a39151e365c40388df1d6a106400b8b3303de083c16582c30ca637f478f8b748ca702f42c88383252e06e414d8f2f157616441d8804b0c3202f41c1929703720a6c7978e7124ca57b46428b8e8bc316dc2da867124c1121e13495e885eb01a43cf429b817a29a47df421b8f464bcc43c40bd8b22121c8f282f50436012c30c8585017a3efc47a8f31090e0a6c5418a05133a39940e385e116d23d1473e94fe8bc327bc3a585c5122e404214dc04b0c32042c74c8df321b6005c1e488a70e4e53fa10dc653017b121c7df8591115a02f46dd8a151436008c00b95211cfa19ac10d85b111d2132c14d807300224a4c9db85e09437121c05e8dbb1f7e286c5f28bdf0f8239f47d34a1b8096186405e84870b2247942e28b6316c2310c5bb4a15890e27ee45689fa817b00bc24388ad017a27ee6d88e5c8ca716447df8cb307610d36754834c890f27ec3b2848700963efc2c88e7d11d20bd4b2a8761266623045448921150a3aec541899d07be1d943b0872b0c32285418e8ecd1f7a49dc3298f8b05c2448c21084231616214422587c717c62dd42b4817d1699194e3298b60942b005c57191b516c127ee243804b0c323efc6858cb1113657ec1b389fb16fa2e645d4899305c228543608c85002e55eca93841f248528565d48011174e53ec7908b0a93f73efc6588d0b11360d9cafd800b002e0c7476680110ca62d845b38b6916ee2dd43a893ea8ca718642c280d12d320f7c46085d516be34f45418a8511020c341858421084619945028a470bd227bc2d086530b8a11d45f293fb17c5121e7df859107621d5c80b95fb0046005c35f805f0cd616c465880272a4208b400587eb03722b3c24349f58d82396a4f7c02d005216820b5c16b078911fe3c9847e93470c7446e8ecd25b5257e32e8ce1138e23848ef92910bda056448948eb8b8232a202fc3b10d7e017a45bc0a7024e040a44ec22d12bd225e08289530bd11e5e423868a80bf008c02f88968e37027caf140bd95da02f2378c5cb16cd0e6665f91fa8147009401f88eb073210ec05186f10c8e16942d38555a39e14ac2aa46f191d61bc46a88b9a8de32a2c5918b628147028c01286f1002e00fca7589a28de30e640518025007e1bc416291e5002e0f2c1848327083e23ac44c83670e360e246ff89f517091c6e475889906ce0c2438d83890f2d1c6e47588991a9226fc8da83891cc91bc61cc80a3002e0f2c1848025007e2ddc5f2871b113e3ec4378471b807e30640428c2700961ab41628bf52052161469146f18b8a2fd2051c02511d6480438d80b9072a0e6444e86f111d6) (ReplayFast.packedGroup 6 0xcbc44883a1294a111c8658445043a04b41538153014e34da247c85110960a2428c85228907262c1724115864604521edc3db0785112e683850a87b74e9c13743c5886211aa1dec38b2c790ed60338b1a8737208443b434d8d563574a0d8af8866f125c36d42279be635941ef89090b260cd4441830b0bda17ac69e81270a8e089a15ccfc710260ade27683bc85370c54639422b97ee1614531415592d6581a098c3e32b2904163e395a8808f2a5c49086868037006c0828c2280370844193843b26aa006c6a48a6d2955006e108935502621eb400d8c15038e0da4193860d08763814241815514da3094516804717e216fc60588ef11b20f24569839a808f228c46b83c915a60cd402386de82ab147c1b4848314da352451681c7159a0f7c3e6832d15a60cd4185830d0dbe04d42928623092e2f82082c01b06d23054306843b159a031c01f8c0b184a184c3138629009605544cc8d49133a269c4df8a83189a275c3d680730a9649fc5a988a52316255c5dd9097014a52947e2810482ab006c01f8c250876031c6058613009655d45f88211064e38140aa8073208604c600d860d182a071c1b48211064e10ec0988adb15060a6c6a48a6d116652ac115429b838e0da45698e39250a08ae611803f184904c660a83c907be0f2c6128bbb007e228c6118e391dda1f5446b401b982a071c1b48211064e10ec5668c210e8a0b8400d85170262308c448902314da29cc53b8c25145a3524692892118ae3814910822b11460adc09b805b13a60a6c71c90c311021abc26d86d709450a6e1088369038e145c4488a6d1a9229dc4908a2d18ae29cc6929221056e408c14d42b788760ada14dc7ad1c7e3092098cc2104221d141b4860d0876031c605867f0d1204c43d687c10f5e20fc6128c1f113e235c1e4957f1a2e26f2098c5710d12145c17081c706d2084421d8acd026204dc1ed805b13a60a6c4e08a5908923c5c15c84230ad50a6e0e38369145e267478e90c30b3e21ea098d57f15b6270200dcc2105c230541088745038e0da4306843b00360a6c4cf8a311d7634948d888511dba307c7f487ad0f82147c3e28c25113e235c7aa83c92afe2034211813121410a6e00d8c2105c230541088745038e0da4193860d0876381414d8853123e29642498a2f0dba220436b8331124a2fc214dc1c706d20844306843b0f5a1f0428f87c5184a228c14d8a5912ee488446b83c9056f43cc15b429b85c2071c1b482110c1a214476e851f0f8a0a6a15bcacd2afe0cd4881812d03f23334292429b8f5a10ec46b8f5507920ae4abf8335101a108c6a5401b98420b8460a82110e8a071c1b483270c1a10ec4e089c3137a28bc4bb899d1a763aec67091b1244208ac7028c3b10a23b7460f82b7114e308c3d687c10a3e1f140638c251816235c1e48335101a04d45a3801a818f031c051424b80fa26420dfc37f0af615e492590a883431fb422c40df81be2dca0bdcb750b9624c206ac76b1719002607a80c9115a237419381a11fe6005c474804b01aa002483b40d591c21064453831d02b900266f98a8912422a1c5108a83145e23743ff88e10846477c1ef80bd2bb23d2c4b2824b0b36262c004805500ae048c0c092690d16112c2b3884709b20b4406a876127790356a1b80731dda071c37040098dea25144a98df3150e288453e89c715062674470842323be0f7c11380090616040c197832d0bde03540df817a84974a4440b8c1e844f37cc53e89c711c2108c8ef83df0dea175c4a987770bda22dc113415d94c2169c0ae85a8844f17541868102834303244568cbc82bb14c432a814118ed055618e80f911524624b0e8b531f663f6c449934c81eb2f1406486f1179503260638bc5018e2f3c07a80c9115a42f4afd800b002e068403b8bd117a62e0439c85f502aa1ec487a8a490495055651e8e5f15261e9caec40f5818e2f3c55a80c9263a23d47988bcd20222e045e29043038e011407a815517a20cdc4088a2b19c232ac25a88e682ab23d444c8367038e1aac98e832715860a6c0258017013e0c2457d8975147226641138cd7268a269c4cb81f10c5e510207ac8f511320d9c7988b81263a2f340e3832702aa03d44088dc717a20a6ca93415591ea3cc45e28b812022011444c8367263a2f340e386ab10760c9c03987cd0536005c04f8425084e25d451c822b19ae1f7a07ac8f51e622f145c09011008a22641b3931d179a071c3558ab5064e39d45158a33146a32ac646894f12fa33e466b8e770e0a4d141158afb22c212ec25f8913002e3d4c0ae81550536012c07a8bd10186324c87e85fb09ce09e4288429b914e0c747d98e4d11ea32141a286450c924ca492b8f7904c616a48b683c7078a10dc14c961d091d031e14d88f50192031c0088327153e501c92b91d3190a16c400b865b0e350a6e00882c50191031e00880c90026031c0088073189a29f46708a831cbe28bc821829b1cea18845c7429b8c42305a063c01100e631345418c15018e2e348218ca4818f00440648013a37a0b12008d5fb01924c741ef867b064e0a6c0058017034217d403b8011076a15042508ad1171e0da417087390442004c3e380c7151e2a4c54b8d0d13923aec490834d10a2388484a861f084610842a58525169a255c4b086650a76061c548899d1cbe39dc3bb85f3268e040a063cb3b1296)) (q (ReplayFast.packedGroup 6 0x37c0bd41639a1a3d1a06fc04b0c263b7c53e8ce11e7e037a0aeceed00e630246068c0b17121ccc92d411380460c744538fb3190a1b3c96e80110226008c54f41138012321400888a7063a3ecc71b82d280eb0eb405f400980ee22b400980230012240c2c088ad00963cbc089865d2bb2184ca6a80748227303c5e58c0d18162e2452492ce8013004c011804b0ec2002483b8c0d18161acc5b78bdd17962b144568d7b197a23a45d08b8907be06ac4ca86530ada267472f93471cee167a004c04b0c261d840118d7b001201d65478d0d1e5637cc07a40098ec235ec025865d0c26004401180091345008e00988ad00461d5c0b18075063a00443ab8ecd0d7e17642258e0d13fa090c03789d522e627a410587e9243e044c1ed4075915a5052011c01300960044140802302ba3e841c3842b012209246dd92c7045a226c38b8075181e30246069579145628c45168c8d150a295c83888b128fe212c123860d07920b4413691ed0b4d057618e8e850026008c456815d03b1089e7a388b317420f7c5e5415d80221d6c18e824302ba089c4438829104e45cc38f86f284871d6c44d8437086a0d44121948c844f1d6c1d98011063a0574443806f0e46082c08982b9096601a411342b980220c740ae88870b4a375c50e82279f360f6a0ecc0130046012c07292c7045a1e7c03ac6130cba2272011c013115a0e0c597829f28c1004e008801319660b1400887571af60b2419286bf063a195c03893a516961fcc56590e527360d940ec94fc802739f406480132bf64c74797802317322e948878ba916fa01dc1709311174e2924425402380220e0c01193291e0a076c9d1923a80470c740348ab68027004473e80c900262e8c53482c48027004436980130da601d4453801100463bb473e80c900e6089c5348ba5174e36e492d4227802239f401180c90da622b411340238da6008a140d2c700e5089e97a876d1af501d636980111c1a0b1473e8a69196623d454f940724ad008e65982c480230ae44538281004a02f4008831d00462f1c1c38c8518e601d2011c2b9114e0a0401280bd063a10ec0118329044e0b7c4fa955e85bf0c7474282b8844f10ec5ce8c73018d008e21d8281004a0ae400880bd170a2af4011804b0c1e41041ab8b9d06d237cc53e8a8919c2271c490822705be06e46ff8bf50d022fba1abc2810022535459783830572229c18e8d7b1aa21d8443188590dfa1bac57942df817a2f1c5f683df2b010ae60088281004a02f45c2831d057210ec93682df065302f447a8cb31aa203245ce42df817a2f645f98bf514461ec43a882e116d6393c8918f2514b22e741e4897707061fec1a042b98502009405e8bf300462f1c73e83870122183c82081ef1eb22fd4a8682490e565132140c8ad014649b203ad1890d9a28da008c0110592008c14080159146020c8c486cd29fa510c7d24011804a02f47968011237a32f2008c011004a02f4796852f0712557c3af82de802314bc01280bd1e5a004401190410029004601280bd178e004467e8b9c802b160418e8025017a3cb45e382b90eca008c30789031a7a01d43ff8dd3114e1b048d28015088100463b28581071223d400882df805e480a15cc0bd07920f7ca098b9c85030eec01f88ad045a028c1f980b90422012c15c8c0f179630245d08c0b181a2fb4562872d0f5e0a04333835718962f745338a2b1b2a55141858ce124e62342140c585007e22b40518c0f0e5a2b1479f8e6f285624dc5488a93152e0ca4aa28a2f1cbe3aec4908280857300fc11683f3009619743d38bef178e2af45fa8bf317e23d343968f3f143e39bc7a4942b15222a3c5498b3705be28bc4e48a431d76398c15c47a7915a028c475479f981e2f2c6048ba1181a4fa45c443f391da0fca25cc02900560cd20b5c03f045a021418e88a3115a028c46b87ad02d6091c3c484b9184d05ae0b583be8f17005c5e0476b8f521e8c2ae883c8e870db47b4472785ee0a8a16cc80505b11c6e0e38e3909820cb409987c28dfb0c541b0926722651bde2d580f1095e1bdca3646f18a462cfa377c7a30f4244ac9fe46eb8d9e4a1a36bc51d106519f6108873d0726545c6fe4441a96a1e8213cc41f0e4a11044a9852304f24292023c41f008e19f48b34683879e1a0c470804725a91ae66a786ef2b79039e38c84af01cd1a4e36196928d130c3431146878cc6273446e467f94da29ac6868ce109be237232ac6c7040a3e4c925926f238e4fbc07693c327a11946383870b0d6a13122b7c56f1085063e18a837f1a061194076818e8487133412145f586fe20c2090c6510241065e0cb8ea48b7f1cac778459f91a21c122b5c0db0725150643a869310ed14ee51e8ce10a271cf440a86b31ae6455479f84ef82be244a131c8df056213ba050d31f06c901b6134826300da523427b9319014113be3c4878b0d72144c2a28a2909dd14c62bc924a89b710b4b36444f8f96148a14fc42b053d0a9e9cc94a0853f340c6288fed1f720a7a025c04b180a0a9c5b643af862a17e432281bf11f6148434e83af089e454426ccd1f141112d619f85a6875f0c542fc82fb08ce492c8f383ae89473cdc7e044a18d5635cc48842a78b9e2f6a10ec3cb061227044df899d13520cbc1d094a50566056c0538127112d054e1e5830906da2a445478a97133a34ec4d489211bf6) (ReplayFast.packedGroup 6 0x28ec04f8c0f18e20b8475a8a9115262a5c72f8ebb1242293c869885108923eac3e1853d02ee166a08ac05f1812002400b8bcb083e03240898b8906ea04542588ba10796071c9c782e12236303a08ac05f2236303c604811317122f2c08a8bed189602f463d8025181a048644f829a822b017c88d8c0f1812002400b8bcb083e044c5c488991a02240c44f91b88227017c1c4909b009f017c027410580662a3a07ccc0b01eb04848da40c980be2dba063c09f051a0e0c0638bc5013e017c064889b11321db46458902819316f45e340c7818e41845c140c78162002400b80c716d2201cb4540c78012005c20f937c81632f8402f96a8813f027c3b08009002e226c02f83831fe5027e01f8025017a017c1db805f2d5600fc02f809f2086002400b8025016226fc54792352b36282c02580c7129603245628b8917962dbcacc91ad079e107c59d865b109a16c428691d31bad032600480171c5a5962058d0430012005c012805f145a3434058952f083e565c3558cd51796386c10c8661130902c6686805f2086002400b802501621dd45058ab3009603b406380c90c26349c8d792828193002400b86ab141a1f2c68689cf145a335402589a900be2e245e5943914760f3c007860d0c3e261c2d28511092619e436f85390366166c07f83a4818f2f346048b8b16e259e4a3940b18012005c02f815d00e63bb45068bcd17162dc4a3a8c16813f017c044c00926c5017e05180bd0112017c04f8b9d245e028c05e88ad237a33f4aaf409f80be028c05e8089178e031c5b580a30012005c04f89bf0ebe0f3c20f836b088a0b440178e4880bf028c05e80890012005c5e38b8500be2e7404f89bf236a2fd465980c680bf022405180bd170a002400b8bc7079e107c55e832717b22dac1ba804501622fd458482e129b61d4448e8bef088a27044df89c312ee343475d8e531a4e3d7c082819317e6073c02f89690096187c29a40b181120ca40514089816229a405888f511320d9c0518cb3019246f40048017173203d4974808925b503d605180b111ea4c748de889906ce022403940b1816257ec16240b1858a02c407c8115009502c607a82c50012548405880a3115a00245be8115018e195c08940b18012005c05180f5093e264c47480a30012005c0588089174d03e62ed80f905890486403944481eb048407a804a82430b1408ad48311365084257863321024714004866b235604ec23140f5858a176c05188ad0012195c07c8b9901ea044e3ab86bf16964e9470590e511560ccc76240f9814622b40049683062a35ec1c18f710dca01a444690a701f222aa05ccb7d17322e8c20f8b088113022416286c101725a0c7b88069214e03e6b418f7103c61b0432b8383062a35ec7388caf227e4ffc114817504c206dc34f8207273102e600480170146002ca938b7d17362e643f58ba913260114170841f088a27044de897719c2394c75a81ef0ffe3b1488740898012005c0518cb319624c7447a91bd01921cac44c8e4d27da3544025940723a62d8c5d2959f1746549c5be8aad17362e642d891ad083e196c47092d5130a2a5c30e89211cda2132011c1a722d100563f0825080231e8462084fb2329002618e8011001222a407c80151f66462c071811d1a42523200ac009010a0c744548011111a008c00a83870706022453082d2811300541c1800900460c744548011111a10d4119916d05a5008e00a8009063a22a4008888f1119005600a831d001222a4008888d113622646bc85a50b52373c9a68023011212343878a370c823f0c94c40898022002407c950f0b6210d488540238d8a008a00ac0090712226c3b287670ebe1902009c14d082d00260048025002a4b1c05188a3063a004c44686c929fa16d42db8f7b2325005600480250026022400a88a300220c7444680b90da2122454f40898012009418e80110026228c44680238d7e28fa009c009004a228c18e8c7f0012009445195cd0022002401280430046004418e8009004a04841f980b9007e028c0258395022608b43cf865d00262f3c60a80891719044e08a8ea303da01949854089804a00fc610822d1536307a009c023001200941f980b9007e04f45478089145a3a8c08a8013179a2e045e98b9923622f42009c0230012009405c804b007e04f40448ea3022a05045478a2d15263aec52189c90026064405180110b22044c5be8b9117162aa45c488071d222e3c3d79247042e0b6450f82b728550456367811481132a4c75d8a8f1486004418e8121114602e446b80890fc61b3c0f6811482830c741fe83ad1f720d9209ed5f72bb1044e0118009004a02e408986cf1c663a8c08a4113801200941f988a3017200fc051831d045a57643cf8a8f15262a5c5218ebb124202241e48113078e10647148f9f06d2439a089c31d036a4e02044ceed00220c7409088a3007e235c789816a80470024012831d03624e02009c025007e1d144968c150e722e2a004c011004600241c3842b012225e414f8089002606b40768a9f095e4da41e18eeb027a05042d3401380120e1c00880890046004c0488f57053e083c047808b0cf22a7a044c009291600241c389790046004c456804b01124f9430980df00e637ba06fc31d114e3ecc8c494fc8013002445680130046012c0088113197a057432e804b00e6058c54788dd286e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca44429f800e4fda14bc0072a0d0a460038606851b001ca3c4281800e3a2a136c007240909860038f9884a3001c7e64249800e519a121c007255100c600380308467001c7d7422d800e0e4a114c00711fd089e0038b9283db001c60841d9800e2b620e7c00717a906ee0038904836f001c61441b5800e30b20d9c00711f906c600389008357001c61841a7800e2f9a0c9c00717ed05ee0038baa82eb001c5bc416b800e1dc20aec0071845056e0038768829b001c60d4141800e1dca09dc0070edd04860038c34823328b42d2811589264d3a089c02f047d03e6003877c81cb03b46d540c98bd617c40ad92ec818f2eb43098ba0817b036c8448a0881734d54a5540b1800e30c45e18c1d2b122e52051c007182230c45e0937f16f1027e18e8a60811301cc11340879dda55dc5368a430f122e3c60b8e39174d02160038c3118524d8460d406d800e5384614405fa9be1e0a027c7a300da1e82021c59914a500fe134843505e1005e05684ed09ce11fa004c00711fe1552003c04f002e3b44004803f18164164003403f809e005c043803e804b37e43d24009810a013c00b803f1da20e3400380090e06022410880c70eda010c012865b013e16c41eb8c0f18e2114448c86111a122a4406e88df083239c42a18b33115601a425787dd25021c52012c025010a013c00b8ed1000e3a7404280070112084438180c70eda005c0278ed1004a201c46e8a910b961142021c03f002e013c47684030e324192012c04f002e0e34021889b010a001c04482110e061db45bb804f002e3b445b78aa5100e1cfc01280b1013e012c46e805f19010226381804f002e028c1488085002e013c5b08089222102c6042803f002e02c488840a3809e005c76880070146172c5c440a3809e005c1c68703008622640428ed1000e11742e593e481131d944d24085a916013a02fca91151e1f1c72f8e770171010e897804e807f017c9364017801200fc0518043017a005c02788f90112346ca72403f808649b200bc0171966022200bc043007e009405e8b9d0112013c124804f0012021400b4043819202240278009002e3b5c1628043019222b402780891dae0b1400480171fe6013c76b875f06350326044804f0012005c3ab9017019223dc3218ff28193450404440c793be013a044c089009e44bca45867b0012005c06386591fe5031e04480070b964442044c05f009e002400b912f12f6522c9f28659155d001e0278009002e001c5ec80bd004a028c01f811917ca012c965967b01122e6c0638be1100e3fcc818903d0229031e00480170112001c5ec80bd014600940278fdf1fe50226027800717b202f41488024800f2ae4027805f17ba001c76a838d05222f9444d80250e5602245f092a3100e19645c1809f11ba2a445478a931cbe3aec73b856f0162012c05cc613139234340048017217e43b42928cd90eee17b41ce908d0f2502c6027838d0c22037444d8d0908de2294ab4409f809e196c32e86e9009502260278007010f0e3444d8ed500be0a44574875f052d001e02f804f1736021c47688f70112226c0048017000e44b44974089809e10ec82a40878012005c5cd805f009e2264042c391000d017e73e804e808700940218ff2809f013c2c8813a809f032474b8087009e02c402f80c7013e0324004801701ca23a404280251206549c8a080b9006626fcab189e7163e2e02042c0c701ca027c0648085011208b479580c900961974b2c80c70192002400b89e7207e2792044c6c7113e31cc70584cb074e0d642db4085818e027c02f8009010a45e489b84bd15c1021e02780c7013e002461080e52a41013e0448389013e1c0c0648009002e013c5ce8bc70762012c0438b6a81cb00bc1c480c7013e1d7c4f580e4818f00fc044805f1979022602f8089013f027c1c7804f0275027e07c809f0226032409080850096197407c803f0012005c5878a971242031a090c13b01f2048444f80430c4a24e2090cd5101f2017c4818121009e027a090c0f9071e027a08ac6ab17bd03e608a80f9007e08b4312889f028204ea07cc115024204ec35f875700120eac07c8895117645aa090c115007e0324090828c8283010c6804121824204ee74b80c8824304540908009002e0454021803f0192017c042804b0cba04ec52a8ce113ca596209dcdbb0e9241743d78dc32c990456597811380be5352083c89f18e503e63ab86bf0e32223437b9213067212b46e240c980be041c6078bcb02262e240048017022a2e8407c81130192045402f8ba117122f2c0838c0f05c20dd45628009002e1c0c20f91b5138226fc4e18977133a26a40198ebb15ce52940128c090eae21bc5ee899b0c4a012c0229265181a08b407d8e530376123c20d8b56822b0e0c08a41078226027c004801700be2f2c089803f004a107c0648b8906ea1d6c59784b1174200cc547810711ca196c53885b1266216d2083c75b007e00940048017079e1ffc1d993ef02762674573832f195a302406081b90d7e4c3caf99611193a082c083413b8eb6002400b841f007e009405e8bed079e26ac54183a1189a37cc123877b0f5a183460684a70b49045608a8caf00be044c5c4811517ba2f2c00480171816027c6078c7101ea3ad45d08a9108a235ea08ac009002e017c5e5841f0192044c5c48375158a302408a8c0b0e66) (ReplayFast.packedGroup 6 0x21f47c7869b0199008e2b0857f00d5007611988fb0f5a007414f8023011623ec46c84590d221a340d082f90ac60336925846a811733d432588ce804723ec9cc843105e643140118af50af621f4a9e813a803b08cc3d6801d14ca222447d939908620bcc0118af511b215ec0b4810906b9008e34888c508d500761198023011623ec3d685810592007434681690199007600e90810b4a176c9f795b6819b1a442c0843126520bacaf285db0d264614190408ba73208ca011c233036e1eb4011815d10221eb411988fb0116492c0db81ab0046057435987bd0f7e196c0ec8673291a0bcc43e8175037e1a3434a81a702f60074a05940908d61e2c1138367079200cc39f8a39151e514c673827311ce12fc21386d50b02138c066858d0c1d022e2bc856310e5008e47d86bf228a0af40c481711a063c5401185e50df5008e10291c6803b08cc47d87ad063a10ac00e82a900461bdc9e783bf0222022c03582f904b62c64a4685630aba1802045c42b063a0aa401183bf0dee23ec2bd808b291a165c34e4023855210ac18e88fb26d215ec01183c7022e16040a7860102d213d4a46401d8f5a08cc00e93690af623ec0a7816927321a720b4c2f3059621e20a7d3690122042622b8520816b1d548a24023a6d215ec47d802301170bcc163887880470fbc1379399035a1a8c22b8090803b08cc3d68659053e10ac18e88fb003a4f3c1df802305f20bcc13781af01160d942308169291a4e646684023885623ec235818b03121824011401d84661eb432c829f085623ec00e846b0316062401186090786097c132820e804710ac47d846708d606240c58023016a518c2bd806b04b60f0c167801f06aa1a5443a8755070502d6047831d25620b1c1b283c30143007c98f402391f62c64a46855706f9007644382330f5a196414f80b505f60be417980a1003a079437d8871054d0076050818b05e6221c05a842b02da523408483c3029e008c00e86eb0df505b62bc82a6814302d417d82f305f210ac47d806b0af6028410783c30c1205b43cc420f910e008c7ee82c88143221c18e81e504de407437f83c3041e12ac05040b588560c7447d837f07da314449e846908ce0d0c0f181db03120bcc1378afd07860aa400f80b48def0aa408b859f0c0915ae2b592888917489411943a38b8a05d2140c48b162503fe4d58a9101fd09360bd832f1332269c14085810ded03fe1d183a101fe03ec3bd824d0a22239c332859a8def03dc30246eb91f60be4438932921063f72374c49f1c8d0cce9f78333297117062e081928dcb0814b35411385f6044a335c2a9063a3834ab7866b140216f4a4a891907111b163628ef4802b0ac400a46b98d8612b437c46818d7e383233ec1ed0b96069a33bc7630ced19e63ed91548cef07846c886b90e0119d60f087192b1e4e8c723466f81c602fa336c5c5034d08967448225146d138627086008cd7596c071408b88560efc0488d6f08ce06bca1f404d8116008c026465991e23b1a2dec5bd0a7a5232321c889119d19061b781748b8317040ba463f8e62069a31ec591059118ee3009541009518e63bb85248c6f272431b84ed0bd518de4e489cb05ba0c3c3c945b9ab9216e231ac1b7036a1ebc0a64633836e1ec40da42758ab6141a0efc76305ee533443a827503be1c9a13ac2c704e918961938373076200cc5bd46118b0a3aac86d460f861226b2305c6cb04163bea174c84b0a3221420eac1d505d10046366801089630e0490d412b8e6604aa000c30b0001032644180c8876f0edc258404f87ae013a001c7b10005176e2ed88aa8c13176c775401f8bb6007a285c5db0a15141e2ed8506823f176c08f404b8c12012a300c60100951816302804a81c7038c025410f821e012a27fc4ff0095181e31d804a8c0718fc02541118222012a08bc1170095176631e804a89f313e402545bd8cee012a2cfc66f0095165e336804a8b0319ac025457f8c72012a2b5c6370095158631a804a8aab18cc02545038a06012a29ec675009513d627a804a8a0b141402544fd89fa012a1c9c8a100950aa6454804a84fb229402540958e6e1ec440085711092295c52182a914aa338446e866325220e4c87e809504fa2c3476d412b801a04aa000c001121514be453876a897b49042aa42199bda0862258d5332285129e3099324875f0e2c1d7449f80ce36a2247c0671b911236853857e88ff12540d5446f91de3b92231d4bd0355013e453804e882b1d8c20a417382e637a222ec06926f10c8e9cc9484863f10c497740e5863e0392135c32304d50c06366830088a31b249e8444b8056165a220c31d107907ee04581fa88370dfc88443058d7e0c1220bc3812c51100e362879a87fb1b1c50743f3914e4baa1ebc8a70dd50eee3628d6a87731afc54043b7a8de06aa1d8ccbb0f150eb69c381b6875748a40d543a59d4e05321cecfe3044d0e4e2e481d8851f30dc0bd416582ca0a3a1c8d147044d0e3e5cc837316cd0e36301804a8713182c0254387975a06ac1b68bd68707456c2dd435791161b2c10686c906ad0d6639a870686af53f41b24007800e19f21a8c00722610cce003856a8457001c1154329800e2782192c00710b90c6e003892285e3001c8cc42df800e158216cc00711a90b4e003949e8593001c1dc40e9800e03a2162c0072c150ae600395c2856f)) (q (ReplayFast.packedGroup 6 0x56c1224393839e0e4c0ba83750cea089a1c9c1cf08120e4c113849186ea05d21c9c5d907260c541b3802f09220fe472384ab0b56284457084a929fa18041b082010b7912ae18a840d0c760afc27c80da89230c54446836706864f841be4409839e0c541b3849101ba05d40178375044e099c78484ab11460fe49b68fa906824c2c1be8d2b009a007a133c40904cd12ae0e7849102ea0dd411380dd062a0d9c255834104ce074c271c4d900d5090e0f782430e6239ba255c1cf092205d41ba822706ce391c20684ab0b490afe0fe82bf22a112ae18a84a909b233b40fe82bf86c208ec0b782bf0871124618a836729320d0c14e86ec891703742ec839307f2577c2b588d306fa01ac29484a927b61802230c65d198111660ec85d70636138c4ec8e770e1a1cfc262439f91060e7c2f64453a47a53e2201c2d311210fee6fc860087df152c50b43c78a0618021dfc0211faa3264033850687771d8cae743a395fa0fb41e1860905510e0e0c584532be90df6909937b01b50cf644586cf0d9a0cf21b4c1e113fe2bda1aac61927c50c8625482fb0eba21dc29685a485fb04441768fd501c50bd667b87a085db09f428286cd0f410bae3658c6880bf46cc363827d07ae1e84281850509fa136ca46936900bd0b8e4078ae485771b1c41582ba859f09f43d083f309fa01aa165c80f05c50b1e30185a68577140c3d042a78d7e36b214fc5030533165c300425f87de0fc47b8424b8cc6198446d88512b0641ac12581d484b313f4300424d8e721cd4113423998421ec46124197984e065c5de40cd8356309461783871a7102ce3d681b70466005c31a8633036a06ac3da87b3019a064c32380b30472469c32b918521020c8caab808f099d08e632388d700e205c435f8e0b1d12461485586928167228c3c580b30343191c0da8071234e195ca4685a52102030410684af15ea073c068817b07960c240b8822706d2435c8da4171a7e248f402040d181b65a0c1dd82591ee102ce0d388a30f160e4c4ad81b70c8e06d40ec815d0e6e16948d39081095e2bd40e7841f254212ec25f9557097a064445f879320fa05ec8b5947b02d50236a69821506bd00760f08381294d005e11981b70f5a00740598171011a03440d587bf002e0684115c5a70cae42042d8931326d6133a00bc0d1035605740e781b703b2196c9cc858106a23cfc5488a8f1cbe34344e48207032608ac2c2861911820b6416e85eb086a005cb4b819b05760b1ca29872b0a81081e2c08671273219cc2d385a5210235fc2db95572a22461410385db270a076c56542318552038c30240d191de06dc46c835101a2195c9d986a081a3073c47783fb0f16107c0ae865b11ce2a3c06880ff8ce2097a068c8ef119e0e4c1fd878b11b208ac184817b1c8e102c2bd8166811b02cc00e82330f5a0a7c47788d901a219c42bc808d11de4ecc35140d18f5a02cc14f823311de190c46c8171003a03fca46883901a2391c204857b10f221cc17e8239046233c40b7835c81a305c43d68233003a0a7c059825f04660a7c3d680b311de06dc0a687bb0f72236400e81cf01a2489478340d187924d9c06840ff82e208cc14f87ad016623bc32188d9029a00740db8299058a0a9c07f820111de391c1c0857b26ee0d7207fc7ad11de23641e487bb0f72073c91280d182ea05ec3c58309083e064c0ec89a101a20dac4ce80ff07260932153c8ef029a05740e7822702760bd49b38e470f161e040bd429984660a7c0b880b3003a1eb412fc8ef11b216946bf825ba34e052447785b70dd231720b8c171053e08cc107c657029d06bea46882922e105c611987ad0c7a064c00e80b311de23640b88657291a20a40a7820d08a20d120b8c08f0af2209c43c887305321d7417e40b3846602cc32382c8816708cc0598579003a1eb414f81af0ce205c20d7c08f104e1afc3aa93f110ee250c17e4171803a06ac14f80b3011e02340e78233036e07643d6815d02e206842aa93290b620c8c25d94cd230a1cac2ed92a119ce3f0c2108e5f0ada05ea0d0c1a70746064a0b8c08d0af2051a0b6c2a91c1903de5418a910cf102ce306801d04661eb40b6868f0d1a02cc2aa86470c8a4ca414f850b0356196c0e781b7273219cc176814f10f221f40ae8351058e0b2c39586b31e7e2a445478e5f1a1a1c146f984bb02f640942db83bb29f902ce119816d0d1a1a3c32d860d003a073c0db81d90f5a064c2c093990ce616149bb820f08b2192c13b82ed10f221f43ff8829058e0b2c0ae86b301ee0c1c1ae80b3029a1ee40d740b38ec605c411680b30341083e3d69377003a06dc14f81ab029e05741a88f3f05b22a3cb4b82c727f906be245878b083e18dc97140f7910a284c2f685eb01ee1de49728419083e1e2c18e88a31ad106b636484cb0921068672385fc82db05b416441718776100c116414f8d7e053a0b6c2330f5a191c3249329053e16d42d886572a2204240a7c75500dd04262678d7f0d2616a40f18cbe803b08cc3d6801d019a064c0848647053e053c05ac6490c8a150c2da85b10cae317405a90f8829f08cc066819302124ca400e88fb0f5a15e4b3f8480821308cc084818b11f603340c9801d029e101498a414f846604240c488fb019a064c00e87ad053e02d42d8869d210215e42674109803a08cc47d86a0819b19b40ba408b91f6) (ReplayFast.packedGroup 6 0x4d609a813706690fbe1f7863082cb062c0b24529a3be17243cb4521a4e62cec2cd450b826e1b7499682870cbd130e179948c897b0bf40bd44b5a4e60d4c24fc5e905c6353475f448fa19a1942245c4c109e211be05386670be507ae3ed85231ae63534b25896d0d6e32e40fb407b80f641ac0f544579042017a203c017035644e437044058c5637aa069c3e70c5a034c2ea43c787ca07246e3404d914e048c7b583e71ef21604688804d078d0f161f38d11026a087a13dc605022304447bc804c834b005c13d41a391f60bec1c2846d2692587410081a528c505961f8846e80c7005c5e68c1d00e6313200bc233002e018c164401983462dc200bc2c90466006400b8d130c8e23cc0b28d451186062c6ec86a7273221ac1e241658c8e005c2d285a7080a23cc46c8af5080e043498a905b08ae059433887f11afd122633088171981121629a8045132245fa206c40d174d11b60c4843308d9025e17d875d012d11be26d846a812f0e1404b4453a47e28da224c58f15f110fe925808c881b0dcc5ba424b8ae2092a205c5bd022d0f1e3068604822f0f1c302811729190dde48c8600803308cc00c82c9002e23cc32385a5091e12bc1bb401980320b221ccd3f9072100660318647002e23cc00c8399234d0fe672282d50cb613821ccc5a5076a103434e86711afe416a031d1a70c8e005cb47806301ba14ccb0d4019802e01c49258657291a08342fa86470b4a469c47983b500323174321836486ef347457a436b80e226ba0e2c31507024cea016cc550ae900ae35687bb038a1b72014c02d005200ac9288aac86c3290c5168e0720020b5202ec309079601746fd434597761cec5d8433786ee1af2194c5811c1a54442da42fd81fe073a174c5810b610b7e2248b4f088d07ae17481ea8337066c0fb4107987629b46a48a2d0b361c6c57c8e63020e440a161c30b15f109b600a915484b7071c8644243905a1f0c42542418b3e52320f5c54f10a1010e021881e83231afc3ac93f100820b343724017802e0b2204dce452336200c040815f013505c61858688829f130c274894082930c243bb8793130641bc292410787ba1f0a07fc36b02e903d6a62889081734dcc19b4017802e08ca041c4fd0096013617e81172c3900661208c53029222f200bc647010623bc8d38657002e4c4c3f2814f01fe1a8200bc6470b4a195c8d38083244a23bc00c804d068a4c4c01780b90042121465f86a70d42073c0d3801702f605343c581b705e2096c032865b1bce38540f5822704862194435823e8173013432385a5010611bc4438657234e48944778019068a4c4c0178021090a32fc35386a10646096c03285790cb638540f581af10ca21ac07a8329017103d6100823e8107469c32385a50cae01348b6931301064204257840d097a4fbc34f8d8f0cb64e6433882a5020e05c426795570322461445d826d02ba0b7c0e781b502f605d43c580b3036e03d4737836b0796085c3298af884db09b41c7954a84db1cac36285b882e31afc1068171045a0d841ae85af08a5041e21a85fe810701348d386572626020c32385a50182103434f865b2732041c0e7817b02ea1e2c1b583090796107c65b832e820f0b4c0268493071e09b44488cc1113e29ac3ff8ce11d86385c161810708a24fba1c7c38f06f24bc2041d1a722da191c2d28657063a020c206848924ae1a7c03393992532317482d8435023a3f4c368436d8b562b8402542bf86da0e3a14cc58107f50906789839881cf06b42d5409b802a325a026c2330136391c24f809b1c8e193c07382d308160fe40268241057e169432b84930a56012434f865b04d906ee6d786e2835b012c856860481e3220c2f8409b81e2026a068c1ad0996142c2ad85b08137026c44f88d70faa4c2c06e8bb5234e06ea04dc2330136228c026824115e2469c14c80dd0cae16940248493097a22ec206869f0cb64e64136947b210245ac06880db041605aa136c26d1d6e459c80d440d8a561232194d09f14d50a6639582d30aa216e204dc31511ae026c2d2426789fe0a620d0ca6d145a211436d404d8482073c0268bb503420f241fc88cb01ce099c15fc89f062a2a848d342678f1607b444f83151f6638dc2d5817515c2384c194956a8343013425a85210c8e58fc985404d809a03c63238232809b073c11981750a5a01340db802f01ce05341fc878b1c8e06d418a81cf234e103419d84d9057e107c493822681cf391c1fc87ef095e039c21f85aa809b03c4178814d12b606d405981b705a601343c5841f1d6a249c294404d829a256c0db81b511461fdc026822722de249c52b841914863cd4924404d91460c541c082672b1e074c1a1837d1236013400f848a81e3256c0da80b328f6089c0d387511c9e29644bb9265037203c44c48d4f1a3a5a14944816b03421e2a296c23311de1ba457845299522089c5178e9f2b1d14860dd8bb4896b006411944ab8e96069a120c2410465102618a81d3057d0e4e0338315142216ac25494fd19da02fca6e811e848312ac32384b50a52019c03483670726055401784ab0a420c5489a8f71005e056c2048241040247d2255c6470a520e4c18a8367068212ac0aa452987260c541b38e4706860d0406e806b03ba0552290c647062a0d9c477849f1c8e0d0c46c80dd1a89127e477849e8957074c26c4409805e))) (q (q (ReplayFast.packedGroup 6 0x2c460e8c19179a03c400b8c1d032a06c410d4195802e307403987ad17161554118847b032a2ee2058c01700be0d3c16480b11b7630bc5c88bd31122071c5368a2d1a1a352421740b1802e017c1648029069e02c40d8824104a2086e3d680730d8e09f441087a30f4244ac6de821a848300a402f80170162540a0ddc55505520fea058c67b069e0b242c880b1037611ec0fcc8911d0e29b45168d0d241631344eb88b31702411c15041bb8f5a01cc363827d10420bb470540b1802e0b242aa834f07562e54a9180b108c606ec4408493124a1302058c01717ae0d3c05882c90aaa1eb40fc82318552208415d82ed23660f5c120823083f3005ca9183ab112229b45168be922a62f5c6a48add059254cc61586df0f72124c2d680c106620c344834127802e11fa02fc34f024e017a0c3c0172a05049e04b8187080629b40198126830f005c04b8c2e80bf017c00c40a7802e30744488a6d1a1a22cc1f28a6b19c2290c74386290c4e2b24244867f09be098c4f8405f802e10ec014834f0e060b242c880a7030e36ec6178ad52a422e446078891038e29b45398a6b145a34346928ce1157e275c0c08f6d2802309c28885350a4a29344c889d10d0e45fc2cd866111ba1ffc02f87ad2186137478e4187814e3fcc1648029069e061c0fc825188f616444488e8714da28b4686920b13ae22cc0c083e7073a197c29281c70b92274478e4203a5f23c720fcc7ad00e6115c7dd4187802e3fcc1648029069e0eac5ca9523178622445368a2d030e118c86188812a66124c260845701823de430185aa830f005c4488a731a4a29b46a48a2d17862b7421d87ad08ae30ac3dc828b17d2454c00b8add087605c44c78b7b008a3f84142917e830337b48238b88814f0b240148555014e23ec089c5810b6216d434e86a1099615ec0c584b318ba16b2053c017059200a42aa867b069e16446dd8c2f15aa54845c88891038e29b45168d0d1a9221044eb9047184e00d43d688b1011304d432f40358552017c8d996710b3e045a014c019046600a444882d30cf6022401488910e8e12540538211069e0b242c881a9178a01cc5f183df189a044c5418a2f133a00d2089cc4d14fa338459d83df1506267425c8a8912422a1452386ad006e25744c5818124d2015c273818719261e340778819102e4a4c8e482e5002a4252044c029014e044c4484029892a029c1a78a6d14d634ec686803319c200a410181f92cae0222101c9d71ed62b545df8bd307be31343c88b3b28fe1eb43e58419084246cc29185e9040a0c7429c821506c907e633d8d0d059216440d48073189a2ad45e28bd10e8e21020d4c75d274a20844ed83fd05d64ed49cc92fb0b6900a624a834f014e00a404b960c805300a4089c09705a500a65368d0d13ae3dac53580331a9228b40148113024f3e845df411399c20bec47d8127116222cc30e83c90a4601c4089865b0cca199c2da85e91b660a94a46411385f61d7466088e10ffe106498082eb03523e741018112824f1d743d6807310424c02053c0a7003103c66268a831a7611ec44840a7869e0b2407880a708f6049a01ac277039246a49948ad3018200d437041819316281c288926902fa174a01bcb3b006d049e381859111223a1c536860d0c2628b46868033241631344598841079200045c48b7f17022e445c7882111f601c41df80c30b6216d434e84cb2aaa15ec8fc40c391f6512c9cc40019d0e187c4488a6d145a482c30e8d0d13ae14944e88535132225c46268a6b19c229cc6928d490001029e00b80f1069e2b741d58b952a46118c44881bb110254cc35686b10d5e29b42608d4915ae04cc0c080a717ae1d0c28885fb01862dea053c017075622445358ce114da26a45ca843b024e029a0c0c017093a2fa2093c01707a24b1c5e140a7802e04cc56e85350a22261c4d885fb07d6029c7bb83a911be0acc12940f1869e0b242c881f901e211ec3e587cd0e0622445368a6b1a7628b46868d49139200cc6708f6b0052148c2888951024e0f7c3c88b3b083210842f485390cca33042a3818116fe0c74116808c8303071c72a832d116e220c2f941278f9a1f2c4488a6d1a1a3dac29289d10a6a26444b88a6b19c229cc6928d49145a00045c040f1802e07e41a782c90b222b7461783ab172a548c5eb8891016229b45398a6b14ea29dc1ca8a2d1a9227246928ce11442248459d812701e211540548181026a1974294412780ae147428f85150dbe494443f86b10d5e40e42f88955014e188a078c01717ae2e541d587ad0f76497c8d18c2b083207bc3638821114e478c92782508153005c4488a6b19c22cec53b892114da27246a48a2d15ba0fbc22a83dd240e395419686df0152049c0968883061603c422385ed08ea1084332893288ab005c59d8add1066144401bc78524aa00da1f7c01715ba04d41f741f988f607e2111c7cd112229b46868f6b0f9614d44c8852513a225c45358ce114e634946a48a2d000107e621d87ad069e1c0c1648591112229b45398a6b145a34346a48d2519c200a424a8f6b00e61edc3e687cb006614d42928971132226e452889d1000207e45c4865d1a0a1a1c69741f988aa2e42000c1c728020b9c11181f9001a00043588fe10aa5115647d88210d8e2dfc18e842b114e013c8d987a1279e575c58c84f708aa023224ac0170929) (ReplayFast.packedGroup 6 0x4d545168d9314ee24845358ce114e628f401982c90002006c04f8b7f170201341ef83530941027e00b8d0d13ae00cc6a48a2d038e39d48a5842f0f5a124c5d788a7009a12840a8961d07ae0c8c21a809f0b51006e5e78b8d003637ca000d57714da34344eb9355145a364c5358ce114e628f433d859111f600043558d73208a03bc09d80b10f5a3de47438ca71166048c32f81c106561592077cd0d13ae05440c4867312221a847b58554816323ecb0e887310ea15e42614001887620ec9aa957714da28b46c980330b222e345dd88a70152088c00040a98aaa0a62043c89114d633840a5851100bf0f8c90e40358032002c33d82c90b2200d40398eed26aa55dc71c8a6d155221045c7403580e6002c9aa8ba5174e2df496d889119ba33040438a6d14d607cc0f88a2d1a1a290c670934f14f622cc64988df072e243a00cc017001630943559523172a2eb456e93550cf60b242c8957708c629b45398a6b145a352451e8ce1229637346b98035003230bc00290b32582350c6ad8cc108e6057c42d81071225006600b8bad172a3094a91914b0a3a1dd441d80191786124c3d686572c3a0f5c1918a5d0239006600b8add003240544194035802e3094516914b0a3a1aac6b98dcd287630ac66088df29461ebc0af8f77122602a4334401987a611e2005c019069e0b2402f849500160844077803501620adc6048ac9112229b45398a6b1a1a00cc75d8ce1205a3db45dc8f8917be15c404e81811d0e31347118627106d02c61a78019092a002c0779223187629b46868033016217245d88fa1178902c63e0922328aa3e845e540358b223a9c00b883b28be488c3a08c45187602c43138a6d14d618a45168d0d00663384b3a902d1f12016c4f68361006903be00c82b7040607e4164805f0aaa002c24a834f112229b4686803317721bdc07787ad189a3e845e64203802e017c0fc827d0d8e19ec0058211092a006441d834f0592164491187410f82311461d8a6d14e629ac5168d0d1d763384b3a902d1166142c1f382a11252143428d8ebf10a61b8c3ff880f101a0b440ea81b9160e262c28285030b361e3c0a880a5291a572c10484312a4d07e633d800b092a017c00c883b069e0b242c880b11592437c15b80171076517c4488e871ace29b428b8d0d205a0a84a3f40b1802e20eca2f92230e8230ec5368a2d006659d4420803581622f42005c00b006a3a9a0c0c7ad0f8e27c40a880ee806b002c1a78019092a372c4488a6d1a1a40b4516805f059216443e08c450302482c45982a107ce14944e885c90405002e00b84950592017c00c883b069e164433d8555043a1b1c13e800b0a0a099c300804b0b3e59c4a4687a10f5638bc13492948017005c13e86c70cf6372c4488a6d1a1a40b441d800b006a2b245dc86f729be59c407787ad189a3a1c4598bcd054214341184035802e09f4363867b1b9622445368d0d205a28b441d800b0f82311490581f911660a842868517208e359c5bf87ff006a537c118cb070ffa140c26d95d0843b005c6e5889114da34348168a2d10760b242c8945f28fe042cb3a83e7054224a428d8d671ae2437a0ddc55504fa0a620cac017183a20ec61583b70e260b54722919b05621514867815f13b9049600b8be880bb005c5eb8bc32a560172077c2a901dd017e00c834f0592164402f8125032a3a9c91187c1188a30ec3098a6d179634347d09454832b372c4488e0102a629b45168d0d1ed640b40dd87c1241659440ca88410a2203c45c441bb912229d45108a6b19c229b40a98ac91812148c309865d08c2058c171883f2b250656b288028824b061c02fc01910760d3c16988911c0229b45358d0d19c212540198f6b205a054c02f812515922ee42888fa10a422f32092c05f0422006441d82d3092a054c1a7889114da34348168f6b006629ac6708a731d7628b433d82c90b22488c3e0920b1166210429183c9131a075442587ff05c6054433388e1083204945d78bd11fce229c038844104d20c8a092c65501633e845de405f892a006441d82d3069e0b240a080b1003220ec0a082d3092a0d3c4488bdf00be04920a9c7c70c3a3a1a092cac914d633845398ebb14da343441d8c1721be51fc722919b231a2c2c333906b0e5102c64488a6d1a1a40b45168e010cf616443e08c450052482c30e884100be02c2078c4b7112229b4516920b14d633845398d251392071c71c940122a621fc440878f0916166a058c89114da34347b58a2d2416144425b8a6b19c229cc69289c9171e35c40e38e39092e500443f88810f1e13c45a6846f098102be9cc85b080bf1b1c03886f30d8e195cb3880ae80531d044488a6d1a1a40b47b58a731d7628b470092230f823114905861d0a6a148c292899113f227442b98f1d1d7e214c0e382ca80330064058960d002e30bc1a7805f17a60f7c16480290aaa0b4c4488a6d1a1a00cc459947f177e1eb413e86f701df0aec8cf40b18162017c0148153046603c433d834f2a4e595c03988b3150629f45448d3b19c22484448874717622f14acb8be3252652b475a93d31a6a2064077812482a7005ca81834f0052017c058821100aa03c616480598b0206ea02ac01717ae2b745e1952b06120f2c0a98eb522ce34d410e8c7506a6111c156891513160b9402a80592196453c13c40b1802e017c014834f0592)) (q (ReplayFast.packedGroup 6 0x11dc2fd40c78e5e22445368033176e229c3558a2d1a1a04545358ce114e628f469280c707ce3dac68881110c1a047420540c780662edc215830729264114397843b10761284292853502a205c44c8961d08e20b9c7f394fd25560d9412d8b88805b006c044872f0d5600044488a6d145a34340058d9314ea28845358ce114e628f44e4843b10762e848228d7301de031c8768629172e3b7c08588b5114e0f24094812f005a04449e7402d8c5219742c585ef0d1613c42e4802c81df00045d080890e5e002c4488a6d145a364c5358d0d0d56006c21d89cb060e031c8768629172e042c45a88a70792409c08883c11402136c2de85030711031e5d0872f0d5622445368a2d1a1a04545358ce114e628f425086631ece33045cb92db002e229c822872f07d2344430680c7013f102c088811c8113002c000949a8037000400b902e801f005c612872f112229b451686ab1ffe2f0c1c2842b19da4af4048897903de03b466e948d0ffe50ec18088a70926591c6204001802e19ec00582c90b220004108801b001e048497a889114da28b46c9809f01de01f40448e3081df1aac4488a6d1a1a275c51687c1188a27cc69888b3265a070409b86390541022600b809f0b2219ec090889114da28b46c9884100663bbc5358ce114e628f42688c27114e02242aa858108161804134842d0a0a13f4052d4df27ad022600b812100663bbc68689d7145a364c7b580890941027e00b85910cf604844488a6d145a364c42080331dde34344eb8a6b19c229cc75d82111842307c91187c1188a229c71888b3026e027c32f850b125214343548ebf10a61ffc0ea8b0713161414281878f09b63f9c052409f802e30846228121112229b468687c1116604dc9118e3100663bbc4eb8a2d1b2629ac6708a731d7608440a985350a4626440ea884b05c602260a88667027a4f54191400f8036000400582c90112003c397889114da28b46c9809e8173587401f409f8e5e22445358ce114da20ec108867b0b22027c2aa807d173200cc4208baf17a20aa437b81110c0a012c32d85970a0a2384a4694df090d01f6397889114d633845398a3d1b9a29b482286ab145a343408a8a77124201f40ab842300c2185416f407d8e5e1aac6b98dcd094201f41f1899122c6344204fc72f112229ac6708a73147a1aac6b98dcd14da41145168d0d022a19ec2c880f1010e2e645d788411ed62f4448881510cce5874afb803f0645003e044801b001602e40058ba5179e0f7c566867b0592164468680331c22275c6268df31776307c3d687cb0c1a229c007865f0dee044404181232c3a1814167806b0b2e222c2af8d68801f002c5d28bcf10760b24ace8d0d13ae2b3462687cb1ed6152c4ab800f14a214942918d4907be481c7088033139228b4448842f14d629dc69d81c119c2248442a877706a610844e590a1061a05c43328891198229ac4e68ce102061bd427485f2811303bc397809f0002006c00582c9112229b45168d9301121cbc355889114da28b4686811514d633845398a3d1ae60bec47d80f1069e3dac48881510cce58744708419210a030ca318b190af609a49b48d82822b1f3445982870db903c6397889114d633845398a3d14da03c41ec921c81e334344e7872f0d5635cc82289110daa45f2077c00b209d030e7bc864903160fc40618868815f0c7418f80ae813f006c03982c9013e1cbc74388910c1a0464536409f8036002c1648591159a2e9460f809f01de29b204fc00b013d03be33d959d108102e6536809fab3a2242044c55504fa015e2c0837705d1015617d8385006a4d2448c81b9007a542c65340358b624e6463c940a80531eb408a401b802e002c61286ab0e5e2eb456e800104220b244488a7314d628f46708dcd1ae6006c0148bd7006a30bc8598d431ab633040af82c3020d00d600b8bd70eea1cbc4488a6b19c229cc51e8a6d1a9228b45d6883b006a015c2aa827d0b0209ec02a4057802e2f5c355872f1ae637345d68add1676175c3bb89cb061a0d344688be8806b005c355872f15ba0c2c0e091c90e860cb465386df02661b5a014c017184a1cbc4488a73147a006c0148c2f21663ce45274029802e2fa40dd801710761dd461286ab0e5e22445358ce114e628f46b98dcd14da35245168035194e1b7c8a987ad0a3a00a40a88667011202c44708237045e109c0488bc28053005c56e85990bae292c0b88028806b005c41d8775139228b461286ab0e5e2b740dc81c1011216542eb803512ae1ddc02b849d265a272c7ff80c90a2a1b6a044c01705f623ec33388e1070a068c20c87d7028900d600b81c9038228b461286ab15ba16642eb8a4b0eee1f444e580b902e100a69a987d08037005c4488a73147a50ec79c81c2803304ec058400180320d3c005957714da34344eb9355145a364c5358ce114e628f46a480350eea19ec16485910002006c2688dcd208a2e440e380291c6237cc043808880530b242c8800b0cf64d5400c80350eea0d3cabb8a6d145a34346a48d930002006c2688b91038e452c2498a6b19c229cc51e80290aaa1692014c017059213445c88a2d038e452c24986ab1c721eb40198eef1a1a275c9aa8d931ed612840a88667027a07a41918d8b20f5006e4eb8c21171a1f0462281c7208e04d432f85111c0203c40144001801655dc5368d0d13ae) (ReplayFast.packedGroup 6 0x164c5418a7d038222144d381498b160522104c14d02ba040c3e081b50f961f340ec861f0026082410ec03f0f150826355803314722a3c6b98dcd0daa45f42f4400f91f615542c0800f04fa1a843028d7d0b69081e18492cd0eee18bc9954203829a18fc0ae41fb8956089a0bcc31d25560c7c10a407980f205e4378868a83f3229c9e74017802e081a066c017019907de00b823883e3005c2ed41e9802e18920e1c017070d06ce00b8eee8147005c0514085802e0212004c017001106c600b83248357005c41741a3802e38ea0cdc0172165061600b91108303005c85e4159802e0b620abc01722f5051600b8d9a827b005c97a413b802e557a09ac01714f104ce00b943a825f005c1464129802e54aa091c01728d5048600b87f8823b005c1144119802e30aa08bc0170365041e00b81b08207005c0d540f5802e2f5a077c0171759035600b8bf8818f005c61740b1802e3092053c0171825029600b840e813f005c2094089802e3072041c0171729018e00b8bc280b73cfc7378a8f1a6656e2009c7cd089d000600b8001183a2e8c0058c150026306461f8a6d00662ee4686902d14ee24845358ce11a92048456482c90b2247cc00188dd182e196c453805b1812018c5e6940524e6313430687c7010e011c32f81170c0a1414098813501c63f5c0dc86cf03f5018e00b8c15183204848f9805b1812350c60e8c3f14d6338446e815f0cb6000c60b841914da00cc5dc8d0d205a29cc51e806302a63dac70089f1056a2aaa031c8a70aaa011c08b850509fa09a4052405b802e350c60e8c3f14d6338446e815f14da34348168a73147a3aec56492911eda15bc4f8852520d60ad44ec848e809b005c60e8f471811011e2aa827d0c01004e00b8001183a011ca148bcd002619ec0058c1517462b2402694371dda305c0398063150a29f45448a4719c224843c3926b1e7e0d4c2a285d70cd213b42f38171132d0136000800b182a013453680f4809b00040058c15298a005c0008c1d174600cc5dc8047179a34346f98c4d0a3e18346a487750592004ca14883b15920134495828921720cd2023c017008e000460e800b182a016ca1b8eed182e01cca62805d912233047438a6d0bbe571202dc00b00023054a6280170026000460e800b17460b244488a6d00662ee401fc0c30cae58741eb80c30cae0c8c058803f0275011e009800b0592006e2aa88fb05d21604350869d031615e46bf84cf197e16b2009c017000230740058c151812006ca1480130c2653146884013802e000460e801b2852002c5d18bcd18123054a628017183a3444009860d008e09f404f8bb880370004604800b182a531400b843b0002307441d800b182a2e8c564889114da29ac53a8d0d19c228847b692910036118432e86131e8e17747a0881d1256146434585cd0309006e00b8001183a002c4488ba314da00cc5dc82c9001e004e00b8c1d286e305c0398cc10cc6029a007c2a901060444aeb4001802e0004005801302424f9497a889114da29ac6868a4319c2003c6128c2100661f0462296511dde22cc30682a907920fe460f840b011e09a4220400f802e002c0098121000222445368a2d1b2629dc4908a6b19c229cc51e8ebb25ea4f943558d731b9a003c85e8b470b36175c666801b24ea30bc80483590486041c1ee819b20a2444200dcd0d13ae3db4488400f802e0004009800b024222445358ce114e628f46e686ab1ae64f9421d801b24ea330446f8663001e0e54489400f802e00040058013024222445398a3d14d633843558d731b9a4f94164859125ea006c93a8cc10cc616542308c2f06b24f241088449001d006e268960c80270004005949b0036000400582c90e5e22445368a2d1b26005c397889114d633845398a3d14da343451686ab00262eb45d08b99022a2d1c38e84a08027005c0099502805b005c5bd4029802e54ac8aa805c802720ec0148591002500a6397889114da35246868f6d07ce2f2c688807d038e04d2009c72f112229b468686ab145a04545358ce114e628f469d84a100262f2c21188548027005c397889114da34343558a2d022a411402d89ed0a6a261c292894714d633845398a3d094214440198dcd1ae627246a48663168e33044708f3f17a22ebc3ff841902b2095445395f7063a00a407781031702044401f83c11ad2004c2054029802e00cc5d7831d114e272c0638171022211c447186ba8037006c044802d0e5e224453680330d5628b468681150016364c5358ce114e628f44e48d4900020b242c890451ae6524c0148f6d0942149429a805b0a9614443318947199a27644c389ed11c23cfc12a815901aa03bc081858f03ee3c0423e85c90989040e2c5861309e217ba077c883098203bc7f740d5859200043978891001629b45168d930d56343408a8033208a29ac6708a73147a35cca4980291eda1284331852513b2333421d89cb02e211c406380d50422066c78084bb097e29bc9a7807304fa3e9206ac3070592238420c8ce9055203540888e7901070aa430387d7010503560398e3901a9031e309895e80531cbc4488a73147a29ac670949314da411401986ab145a343408a8d490b2221045db8c0d114e031c1e289cb094214d42888151130e587412a8b6f085603bc5c48385007e33b4a4686cd0a020c0401487a081df071c49d914b2c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5d28b9b0e7653c44488a73147a2e94119808500224b6ca5d8ba6800f029400d8233010a02d400380b1179e2f845c683df0ea63444306861904462fc2003c0b5014a00a400d8233010a41e406c94ab024a020c5398a6b147a338406a831d002204cc08c88df0832001a06cc2c920f222445368d0d01a637cc306822280231f4c453961d01de0f5c9cd8f7100220362077c6c12c3a0fca05ac0a5003608cc16480b50109034e8b28b66816b088c322864904521052052c029046602941648673031223ec08686a126ba597a052c029059208cc47d808504be029432493290fea0be406986910d36518cb3f80b481a710ac23540a591f6296c84085a7291a133c179816520b500a6014808b8cae08ca014c01b046619ec0428029020607640bd815d0f160c2401983d5137e2a3c04580a5039e034c20f916716763ad40c9884f11924f4c22290bb06a203040dc812d05a2245428887d327360a8c30e82471069022e164823311f6021400d817b034e040c0198a8f14720f54184815d01de1834045872b0ec6089c08481b701660d44359881504e6339c52088b9097e239c5418427110a163422c41098c921fd499488fb0d82587424085790d1a523412e822c81df040c1ea830902ba169c2d2908114b6030425784cf0a0e0cbc107899f133226740db80b306a2291c54186b318fa1e1c2f188b88053006c1198085043a046c01480ee81174ca417c86490fea1ae443e8f8f0d1a539a014c0b1024a1cec031889114da29ac6a489a919c258ec4a5808b01ea00a459d87e0811702c4092873b112229b404585c30291022e47d80b1024a1cec4488a6b19c2018c32493290fea077c1e4808b0ec6020c7bb88df11c21ffc32d84810b6215e4084408b85f2022a0efc6490fea02c4092873b112229ac6708a6d13520c2410f80c10b52077c373876301063ddc46f88e107421ffc099865b048e08b622185b082370d3c10e860d0466021408d95271a221cac1a28593037208a41648649193908a6a8885e082371834042811b06120f542ea8d1101821cac16481df91f6192499485a90fea0be443e8f8f0d1a517208dc8fb087618340428bbb17623ac439d86492652224468887f505f20f240ef961d0236518c298846a83bf077c0fc421d843a0b2400d8233010a088e2d284af2102169c1158671002e35fc283820e843b006c119808511f608745cd94f10b4e16948408a5b1afe12bc283820f002e16c210ec21d092903562e180d4843b08cc16488fb0b4e169452d80c11afe52341799085061200cc1ea9293151e087c3d6872b10ea1ffc16688dd23d6196c62e85b2841f1f4cb0e87a526e2555a00dc2330036083c04242099a1a290c45887870c1a1382103c8251e2102e65c28bf30e7a02e2101c60d01d9034e0818033151e26fc1ea830903b2073c069880b083e3ad41a984471a6a207418141fb975e2eec19b8b7e8037006c16441f994da29cc5358033147a33845dd8b7f0a262ef2076c27d0b0200fc30089190a0a16ec07681f929f906960d280d48037006c1198555010a1604115401b803608ca0fcd61d2c9d07261548680838f2534672851083831b645468c32829303540198bb282270c741548e0d2ade1b0ca8883330cdd02e64488a730a7629aa04dc6030c0e01aa042c085001e00040ec8103029a05ec04d81cf10760a44089878b017208ca04dc001029a025c0fd40858002080c007c001001e02140978001029a05ec0e78103052206d43e08dc70382313c53e8ce1151224845428ebb096a0f1c52389810292026c0db92c70f150526939841f1be2466c1294085800208cc00781d9020605340bd81cf052220ec089878b010a02e618e80710cae0a5c046948d06ae4864116408580020764081814d02f6003c0e782911076044c3c582330592021411392850166229c70680df0bc102160ec8103029a20ec089878b00ae057433d859102ea02e405981b706a20f1c6e388410ca6324404281c1151e13ac13640b98cae587405c9399290a52342d885591931015e2aa82a900ad044e1848033083e26fc54788e1212a237c4648353122a0ab40e381c9090502be057842b02f2131c73040c3a30e0f0a027c42b1cfd00fe13e829e801f10ec00082330cf605ec0a6810303b20b242c8800f016606dc1e3884114ae2a3c01f81b512b639148cd884b1d7e14fc0af82ab0e22166c0d3898b231a075429181c707ce371a01fc2c90b2200040bd81d9046619ec0a68103036e21044ba80b3078e10ec41d8031007e025c11381c7157e069c6e38a3107ce2a1476f81750c3a121201fc8fb0592155408940318b2205ec0ec867b020606dc4208a8f147218840ae400f8002003c09792c70caa0922007c031059208cc000817b029a23ec007803f0f16030c0a486c71042013a0a4c14d043a00fe3ba810303b20f5401f8dc702ba071c0d48226807f1aac184803307aa4a3451c8a8f1b8e2a0c53e8d731b9a07240e08a2f110a269c103932d029100c61648233000205ec0a6810303b21eb43e081b511f6003c01f81a90d8e208411380310f16013e8d9804f07e64e6458c81f92652116c3504031838e00cc2c9803112ea2a3c30f88e111be34d400986671fd217a201fc2c904660004081814d0f8206d400787cb0f9a1dd40bd815d0d56082401f817b020607643c582610612) (ReplayFast.packedGroup 6 0x1c005813d17522e940018ba7000a2e646a1841f00ee2e5a018c3df06a649cc4038735010e00c432f82e1026100c6043865f078a220418583591ae62be2005c2330cae001415f8001000e047491983b511223dc453680691a1a12340b381470c1a196c6f990f519810016005807b006200141b3817b020601c432b924b011a5234445831d27de08343c584cb06c600cc2d88a8f23fd00c6005807b0062089c00280af000a02ec1644005801602ac002807b007200f2055c00b0206001c0da814d0f8200140f6807b02f6069c16985710062089c7d086550f16256c1ea8f22800b002c0ae8007025e001c00581b5100e07b40bd8103087602ac3c58033000a295c54781a711ba237c39b824a818725fcabe407b8016043411380ef072a042406c80d50466001c0da81030876069c3a8811b0186064c30c80770c6606dc045807f1b4619943338a851d7601ec58540c3800e002c0da8227034e1d4408180770c6606dc03884db04be0e54003800b036a040c21d831d0cae5234152820d06ca030c3068edb1b463d642b484ee8187169c84080c304ca555208dc00b000e0364077807712b5043606a8fa101df036407780d48213035406c81c901df001c00580390491036600382d3001d03561648007001606d40818233025e057405d80d5044e01dc319824d036e085c0528175072a201c21d81a702d6011406c860d1d523d646d18a830cce244c4bb84e481b310ac12f80070b4e1694061916d095e2a349e788870df60a5409040d5846602bc05dc00b000e04bc0da815d100e05ec08182490f1600cc54788dd11be0e1432d84190b6233b426384ad135e16a2055c007001606d40f68103034e025403b81b68017002c24a4047884e45f2005c00b06ce0e64023823300720814038865724965234676915105de132c9a485b1269625cc34b846680170d3c05580470466002c04b8039000e01c42dc86571122523453682a51a1a00cc8168f6b0176173c0038ab91762015403b866725a2330205dcaa516ca015403b86672cfa3302055c04704660b242c080070aaa0dac2d3409da05a3db47c485e921fe148a02ace0102a602aa023c495008e01545d2837316e5011e1a78055008e4014040c42b013a08ca023c04700aa0dcc1b88097100e1cd45b2803314722a3c46e963b1296196c33385b109760202023c055012e000c02340818e161c140ce8af8808f0dcc119858116ea0ba448c80470591015604b808100aa2e940018ba700ee000202ac081072a000404b82330876001c02a80a5015e01dc0658b8d2a36307c5398a6b0e9e33040fb8ebb19c23804333884b2baa01ee16b891280ab02041198001072a1b4c04b867b08761cd461f8a6d1a1a40b405780bb1ed6054c61f8a6b19c229cc51e8d251d7629b46a48735100e350c4a58cc10cce244c0fa82b506b2220435a89e30a2226cc03d805516c102ee1198081014a000205bd02d201a47c4291409d863a398418f817927323ca2040c001013a025c5d2823300062e9c3608007051e443c660889114e63aec5568b970efe09f46a18425084e19ec334853901021eb42c185051c15027604b8233087602ec0658a6d14e629ac6868d4900663aec6928a3d19c240b46638bbb16fe02dc7b5873502a6148c4da867b087601ee39a88071a8633043338429013a07cc03d84e509ae1c2a05bc0cb0002001c2c080b681972bfc61f8b8c816f07e4360827d111a02dc9f740bb8176025c0658bbb006629b4918889081971cd461f815314da34347b58c3f14da35246638d0d205a148c4c68a6b19c229cc51e8ebb00661cd410880010da610ec4038d4303aa330420c885116ca3984388847103ea015205dd04f046616040008097000e000c6a1819708321b0413e8e61016f14143008389004615fc94a8fb5154500fe37b803f291902961548328812f001c8dd4085800e104202ac5350a4a25a40e696270c4500d629e8f2880532ee49068bb6800f001c01484bd000e00a41c74031a7f200d2014c031000e00a404b803d872200d6320817a8063001c0148097073100a60038233007a05ec17e817b000e0d9c47d817506de089c17d846d005205740a6800702f605d41b782270592069c39881030062001c1b380af076200cc51c802f006900f61a7800706ce08cc1c788fb07320bec236803d005300a43b180cb064500f60038233071e0dcc0168b7307322dc4057872f076207a41ea8a3916d200f420691751c5500f60038367071e00bc1cc80af03d228e41d8837316e62dc4397802d006b23ec17d846d2c3a00d425d89191aba07bc02a823b146200f454282710f4900a60fe8e3c8037204435990dd1c06093c3114007810a001c00d823300520b2201dc437238100a632b8755274a0a9c35f8829291a4ab4a289219038200a4b0881f1014a1fd43f4803a814b1afc3aa93a70582486439193cd203a21dc0f2829d0d32030a014c755054e514441493a50d7e02dc05d939b0b4e16d43468942800f006c11980850052001c081817b014a073c14880b5114e1b043e982072732195c45382072c3a52341eb87a11232140495240b582ba076408181b701660d443598c4d150a29f45238ce121fa204c3c38b3b1e7e455415884ed0bbe175c0b88a408117367c46e40118d6629b45358d0d1486338445887870bbe3cfa003c08b0052)) (q (ReplayFast.packedGroup 6 0x30e03380d28177107473640b780820b2205ac27d0ddd00ce20f803281632eec5e790970d06302a03dc16b00f502ae360827d00c50076000837f2b4a160418a81e12b760c7c00e944924c6547cad9856112320e32053c0012d0a1bfc0f0816a814b000447d831506fe06fc7f287f50a8612bc322922b0b5614dc6a780db09e61bfc925833f08d2119c0c484c2812f41e45f087531719019e04b82c8804300042c0837f2b4a008403384010afe0634a3d951f01ae08940b5838d0d8609f40d584ff1dcd0086000837f2b4a0c542c085430ac20084aea841906be53f496284f907190086728802080cb00041bf831500ca100494f947b05fd008600080690d8209f427e9573264616f4010922b1ba2180204bc0010016025c119409d8002025eb418f7100d2150a044c00100da56ec0f88d4f1ce101f6000823d062a0dfc7f285430fea01a4257922b146e089435c81f109f60c0438a924b0be901ee000831506fe3f9491b8543146e181c840406d80020e2c0f08d8501ba39441b440639ce20002030c3110bf500ce6a1889123ae29b45358a770032343467089211f0e455492f851f1255006620f806080170b240058494801f23ec00096830cae003c92584310ce2296ca4293150c8a075ca24400f800206fc1bf96830bea42a40348533262a05a49cc400b846600cc0059355112229b45168d9314ee24845358ce11a1a0064031807b079e003c8eb4063a6aa29b45168d9314d633845398a3d17762dfc5dc8baf208a524c89d80868033000411980330cae0c540059355112229b45168d932d060dfc031877f00da30546108b2b0032307a036c00126aa22445358ce1008e29b45168d930efe29cc69280f12c76252c5c58c1916e2166c47d81bf131601b420c924b11be19c43ff943707061a92036c001087617d40f79035008a2f7a031c001087629ac6708a73147a5a0c0d98bbb16fe144c5de80199ef20062005c23300da02c400080890e5e22445398a3d0d5629ac6708d7300c658ec53b892114da290c5169683010a0844ac783c9001603d4094809f06a6350c2228277136d002e00083152d0602141d7831f00fa5124063800b0329021600081dd03a64ca4271407b956a2f3c0788bcc80db08cc03680412b3a22445368a2d1b2601ea03ec0010702195c18a831f0bf24e64a468645072616c42bb84c708be0df203dca77124229ac6708a6d1a1a1dfc03d83cf1a4e003e7c3841f088a111c30f861d24be003a03dc00100f603c45e683af183101ee0008bcf075e3082036c001042206cc5dd8ab1177220ec03e83af175d010611980338aaa169c2d285810cae0ba4a168605071a09f477384f50501003e2918724801709f430385bd04b1001e0008381062a09f47d9888d231638dc19e94fd096202fc09f809e800b0c9c000c005000205ec0e780ff0002001c00781b50066002c113803d8ea2069a019c00705a5002e0058007000a047400081cf02f6040c9f88041032201ec0ba967108321e2c01989bf214605cc0f6400f801e001c000803d049201b4005831d114e5842036c00102060014003895b00d900f6000817b0206002c9f8804100f61ffc20c878b020a237a000c34f000a0afc003803d018e0004092874d112229ac6708a731d76002c0928007018e001407a811d010a01dc03d81190106068c72282e121b2214432d80a70ace195c0a34085800a03d4005800700c6048c2878eb480f74fc461e8f0b008100f600282bf0002002c03d8007012e00f42dc874d27e230f402087ff08323c2c46f8105176100f601e83df000a0afc4488d1114da29ac53b861f1a1a35246708921205a12e41a98055a4e6015203dc07b013a02143a691cc810b01ec042409d80f6002c00282bf00021afc4488a6d006605b4758407b800a0afc000800b000e01ec2dc9343008206441a5827d18e501ee0058005057e00040e48591007a0f7c00388911a2229b45358a771a7634346a4803314fe338449084b9177e1f1c3e487b10f2249cc1a99529013a09f4639865f060e0f1201ec005000e2f4c01e8005057e001c4488a6d00662ebc0008bd300f6054c5358ce114e63aec6868ab5001601dc2ce819117a2237c46e8b811ebe2c2c0af82d70e5101ee00282bf0002002c4488a6d006607245d7403d8e9a2f1201cc61d0c3e14443c980c28017002c00381b502ba201c0978103000a0a440e7817b046600e45478eb50f1601dc05a80a4807300140e7817b0206001c6868033189a1e2c03b8632806348cc448400b80160694002838f001600c40038005155a0a3c5d28b991752443c5ce88910442350c2108a6d14e629ac6868ebb147a3384806927d03d500c60058233000a00e405580cb14da29cc5358a771a76343475d8ce1124240b40188acd179e2fc45c6879107be0d4c80680b705c21d3c3ed82e3168500c65368d0d205a29dc4908a6b19c229cc51e8ebb1a9219ec40387351a8600f41ef8df3189a12e428f80310fb649f46a68d73197201ea055c039001602ac61f92d2815700e4005823325a629b4686902d14ee24845358ce114e628f46a482110cf61cd46a1803d07be37cc62684b90a3e00c43ed927d1ae601ee2258ad2807b00141414039810a002e00380050016070c05880c70336000461f8d430e6a033453981290cb628f403b85b109760512005c005071e) (ReplayFast.packedGroup 6 0x2f203ac121009e46440df40578592029c02b80751dda020407280af983230540018c16810302040054057814e02bc03a8eed00ae0174072c0ef01c901767768c17286e03a402e40e5801604a406f83ad01ca064451c8a8f22ae37f206fce87112218340d040578016015c11940af80160bec090842b015e063a053c07300eb002c453812901de029c70680df0d9a07941af81d700e9015659d805481370aa40cb809b06d9000673d800083eb0e8c00041f3a45600020f5c677000107a61dd800083cf135400041e5867a00020f1d47b00010786112800083bf102400040bd817a00020eecd8d0001076e26c800083af38dc00041d58bea00020c7c18f0001074e99d8000839b54b400041cb84ae00020e3c543000106360c68000838b1a1400041c3847a00020e0d11d000106fe83680008367353c00041ab860a00020d4ca190001035e06b800081b7036c00041a5ad0600020d1c3b9000106762fc8000833756ec000419788ba00020cad4d70001001600283e883232cac000418babbe00020c4d49d0001061ea798000830b524400041819f2e00020bdd55d000105e6a24800082e74e5c0004171a77200020b4d5a50001059e91c800082cb3144000415fa47600020add2370001055e54e800082a7001449f4149800a0c4a0a3cfe500010516725800082830dfc00040dd81ba000209fc315000104f61a0800082770cec0004135800a072a099c347000104c61a48000825b0d0c0004129862e0002092c3f50001048e1fb800082430fb4000411b87fe000208cc1e3000104360eb80008213076c000410583ba0002081c1e1000103fe1c5800081df0e0400040b580020aa408383170d82044410380b50a5e16f43ce8388807f008c00082a9062e044401f40d9806e071a025c57b0d3d00fe025803f09fa258a065c5810c01029e00081d304d5027e0658ad48017002c05381550592000400580a706ce03640f095bb28f604d434980dd005e036c284809e81b3000400580a701b203bc0c08379030903ee5c2837b16d5029e486800100160d9c18a8fe5014e150c0348f710465029e053800b01b20d9c0168233016301c4041402d805a39741bd84c8811f023c415827e814f0004053966500e208ca053c0010162029c0f083150466002c1b3831f24c64e642da40b18002029ca3d93930802036402140a781b2061405385c70275029e00080d904660c542fc864502b600bc20b84d880870004add8d4f095e14cc05340298002010c05880bd00e603ec3ff8c81005200042fc806b06720b1a07dc0010eba598c17d8877064240847d640f5800207fc99340d981a60364005815501e30004077d3b9272e018430b8e6a8107000418a843e805b020c1bd802c81b3034c005815501b20b22074cb7106f22f3206cc0d301b2002c1b3809881cb2dcc1bc8bce8133000418a86572d0602141a0809f05ee4d240fe809881b3034c06c8155001503660c380d901a6002c961837916ca129c5b740d9926a000406986850016001c03992c3075a0de45b9925916c9035647d855505d2296c6bf85a481a708cc068c00f0591033687b9348818f2e241bd8b6e8187000410a841a811b0dec2e68b8880cf000418a808d0caa0502030c001070208149cb8451005e1024a7e400b8016049a023c1c5000100a630384d88017002c0208028808700043aa86bf07790106074800080530b240008029008207c4005831900861cac05e93a50465010e000800b005201cc743860d1fb2169a018c0010632169405e864501a100a6063803101860b4c4488a6d1a1a00a4a6c860d0c32002455e80668013169c00485a48073187c30e851100c200e2018c0c3018e034c23d889114da34340668eb1006229dc4908a6b19c220ec3ba800b0e06010c69382828087011c30c8157115e46dc20f9167088a1534156804281a7033400581a9126903360058233004b000441086c700e25a0c32b8f79035e132c05e937108860092065ccdf2ce9031e000800b018e032c0a08315011b0004363837f0c162024681808d29fa20ac1d940cb8caa002a058c0010eba0bec0589537111217e2063c001018e1f5c9c98f790196002c363837f126a23ec0c590a91c3e10cc433806e818f000400580c70196208418a837f126a23ec0df848110f254f4066834124c6113468140cda322079c3d280e5257e5232065c00f0465031e363875d05f606a46d6839b2a6e15f2061c087001502c600088210d8e598c17a4087800209f414d406797661dfc5fa405380021afcb01405181f6186c1e6918080672244687947e805353640148613181e2f2c6f08c0880633a1c7c381568017002c24a401980020784add80090dfd002e00c80b700162b345dd8c210efe00c2005c019016e019c00586d300a2014c20f8d4315aa48cc019405395622efc39a8d4302a60884210808680a32ebc55a8bd30efe30fa00cc0b700ce002c00c8bbb01624b4c0008bcf0d0a025c8eb860d0cae088a00cc2c90002014405b800b0d0a030c029801920f2224200cc41f14da29ac53b80191a1a33844908f871a4e252c8aa80472c76497c28f8b4c80a702dc0338ab1055e2ef40fd8b7f14e6004439e8a3d0f7e1ef440a808680a300040058775107602dc36985bf112229b45358d0d19c2252c0618b3b24d61664525908500663e1c02880530f9d))) (q (q (ReplayFast.packedGroup 6 0xb4003867b039e1e2c007802f03be00fc021860d004605643ec810505ee1ffc40d881d04760bb4334820119da054421c40438b0209f406580ed0c0a14140878f78807f000c093800702ba05340058211004e05d401681cf0f16003c96b92d50f5a080a016c127000a000c0c981cf0f16107c1e786ab0c2218642c290db06220c3c0ac92d515062a2440d881d0cce281449080510bae17a418d89670026126c20385a1026a03cc85d40278016001c0778098800f000c00281270016073c3c5800f083e0f3c0ae814d0d5607b407c8007044e1ccc8d68a3b02ea4404a39818306ea27044df8093145e34349968794801f000c09380b306a24ba2003c003024e1e2c0e781ed094e001a005c2c9001e049c001801f029a07b4309865d006e009c453800a804f000c0f685c1003e20ec0138003044e07b40ae81750006049c002814d0e661e2c32e86130d5600b464088dd1a7a1f343e58a91151e0f241ec8a2f1cbe27240df8525268a39dc38281b90eee417c8a584d3007d00b600181270f161974309881b103a00b42e5803e805b000c0938005103a206c0a687330cba184c3558f4702c62a0c53e8a8f145e271c7b388e1194e0e7c01685d6807f000c0938005029a1f343e5803f151e2a546868a2121da01e4074403f824e00143e587cd1ece238442382190daa2a1c0bf8a98804f049c001814d003e07b4309865d004e00de0018127036e0d449704027827e06743eb806901fe0bec18f80c3104613dc3d291ef0199007e16480d50465002e090842b279e128c03a400583b2000e0028041001611ec001400b800a010400582d30005002e00f80050d7e000c3958103193a002c0d187e70302050c037951f0252061c09181dd00a64fd401383db057a1c8442b8934803f0b2404680058592000c91980050006002c0378096800b5674001c4950592000c1b38005001604a400f803f006e074c0aa804d002100de00f800306ce0014005803702aa040c0cd815f01ba010a01bc01f0b220014005842b006d00fe002803f06ce001400581550206057c25786070b4900fe00583670252048409681b302d9007e0018005001601bc0aa80a50465000e00280410005004609491e9024205042158165031a06fc039897929a604249ce955504de11941e18161003d000e0088055000a1644057803f112229ac67095d52a36015c02f80b500064d6a05ac005007e554a057c00b02420514054c14102ca06340b4845280ab0044002803f112229ac67095d500aa106401b405591220044002803f14d63384aea951b00ae017caec865b00a9017e5398ebb14da343460f8c211ebe10f45854055800a00fc4488a6b19c229cc51e8ebb14da343400585b10b6a12eca888ce702da309c568805f24e2015202bcbcf17a2000c5e94037807e002c094843b024205140a0816503aa04f405c8073038e3dc48fe810903b6045c070401180ae00dc002803f0b22001400580a1112229b46868a030c3216144f785d124fa171c5b9801116e9028609482a902da55bc361951101c602fc06b87f50142078409d866a81430aa40f48dd10359027e3e988a70d82081c0888033016a102c2de83890a4e059a008c8110021026e0d28f7080e701a408c815e80df040c3b181eb12de1fd406e818080af015c01b889114e628f4002800b00de2fc455e8bc71ba6513c5f98cc10e0a196c25d949502da017c008406f806e01bc002401194d633845398a3d24d61264008406f838a002c08982330cae069411187f51ee2191408c81812482079a02bc005007f01dc0054037800a0b2404e8232806700fc09288a702520444080803e805b06f43bb8996800b001424a402b8002169a002c2c9005a015c005803b005a015c01b80730056002c1ca815511223a1c0198a6d14d6183430f86130c3a28b4670809f00de001201dc129024205940a081bf085625e401d9191078607d4050406f87c201540048c0e805b00b402b803700e6002c09480ef02e605c495e803b08325234266807106b61ffc64088df181230340c88a8e809b4b1c005402b80560b22002cb81179a00145e8402b805600dc03980d301360554743889114d63384306802d0b4e072c0d280710016195c0d7806f291a012426590e510da10d405e91ff1e2900ae01b807301a6026c0aa8e870152184c4488a6d1a1a22cc09b8a2d2cea29ac670804d171230345e5802b01b102a601b807301a6026c0aa8e870c1a00b400580a78552018c90b81cb0d92038c073409b805a02360058129046600bc02ec75d274a069405e808503fe1b2c1758ddf03a208fc9cc932910be218434e4057805a015c00540058056001202bc129055205b400092170d92038c04d403780164b1c016c05700160e5405380731dda0174057802d006617dcabb813714da29cc5358a2d1a1a290c75d8a3d19c2364c08a86db265a148c0028511096e546caec95d5006e433c21184211926127c613405d80ba0b2201bc0e5006e307a02ec0a9014e3bb40398057011a055406f805c811b02a400780a71dda01cc02b800b031e0d9c063808d00ea3d1c5b982db16e902a605482c88173002c1ca80fb01722fc2054c00b0552029c776807300ae06840aa80a9031d068600582a900ae01d20c7c0df074903a600985e8814f029c16440e596761282053c00b0103229c094918b1f66) (ReplayFast.packedGroup 6 0x4001801500ca03e400a81c700d2394400b81a9095e07cc00c924b0b4a0754293871480330034034808e802b0054963800c802b049c00380030f16053400b8227002a073c20f83cf09222c2200bc00d00820034963800d02e605c40b7967100c20056006800100cd004e0068003052e05c2007c087001b001c0008003024e00140ae81a70e6e004c00681cf100e003c0c98221002e0e5400c8633036e085c00d822701de040c0f1815f0792143445981b101ee29f472f8ce11bfa237c0cc84230029006e09380010006001c00c8633001e064c0ae8807034e1cdc00681cf21a6295c52a8d0d19c2006a00cc019002f001c093800302ba00340e7800f0326201c009878b002e4ba2007c001024e001c001815d100e069c39b800d039e003c3c580190c6606dc00f822705c2434c2c3803914b1007e09380070006004c0ae81a7001e1e2c00c81b7012a07b4077819b031603747b8401980ee004a007c127000e000c0ae8807002604fc00681cf079e107c75a800f152e24841198175003a089c0778157003100760018007260e073a00cc0010d8204fc07780190382062200dc127000a001c001800d02ba201c46f900d00fe004c0e782210fb6085c05581b6802f000409380030c6602ac03b861902b1004e0008003025d0036093800700060004097814102ba003400988070c6632040f6801702d6056c0f081f1003e01cc04d4017828a022416440138002000c006812f002605ac1648141027e051c0d440138006049c0a0813f00da066c0f18189032603041e484930b0a18646b190da801b00040018127000e0014097801302d605040ad815d034e00340db809503da18cc39b82170d66201c03d801f03c2064c010878b05b603f42c490e3046a2a44547900d217e220c25b8a4300361492009c0010006001c093815d034e00340db809503da04bc0f1811b01360072006c001000602ac09740078002000c0da40018592001c0208003000e004c0698233000204a401280710cae003414b81a5105252344438049041a45c4973845106ca16bc05e886d2b960434994401384660164000400d806200ac446864524ad002e154808702da485c05381cb0d92181c30180e3032e01aa000c003029a003411380070016004c0d3874b027e073c3c5802501660bc401684930b52169400081f10aa9004e068800a801b002c003875d274a00bc9f7805c8017000c093878b02ea001c0f6800b044e00340e78107083e0dd499a80a3043500360058007028206ac09f81470106209c26680631c6a061406d803503e23de4180850109521e948c881788017002c0018127000e1d740f680ff05f603d4017819500520912005c0f1000f000c0938023039e002c00b81930c3216140068395000e1b4c0ae8013036e02cc1a886b3011601fc6d183550cce19945418a850842281452385d70b2a1e243c3817513a2067c27384ed029203142d085c50949008e00381c3002e003400fc1210151005e0938003000e002c00980b306a232040f6801f001a026c03487e9023206040f39241002e08aa00fc1270006001c005801301660d44640809d03d9004e0068077000d003616480030f1600340e7800f0006073c005800703ba089c009801f0cae587200fc0070fa6026c08c869327de430403486c10016195c11185a302660a4c22187a504ea16c2009c127000607b432e947302e90036005807d000d002e003801f0016027c0508007003e002c03781128017000c00f81cf0f16003c05580078006001c1ca800b039e05740a681750026009c11380330326001409386ab0e66161430c8037080a0dd451d91ad007e008c29185110a4a17a44a884b70296199c5488a8f110a34344e482dd019202b40a9800d1dbe13c201fc005024e46b435584230fb617a42eb8a831512148c4ec8e5f110a0f8c0be80cf02721714056812b02a500de4a5881b15222a3c72f89c920be1c12019c1270006053400581cf02ba009c1138a3b235a1ccc00980070006049c002839502ba05343558081036e02cc1a880370c3e187401985110cce25fc02d40378006049c0db814d02ba042c01b8a830073196c7ad4033824e001430f861d0a4614442f4897f0cca016a013c233000e002c16481a5010a03bc32b818b257a057c02493292732012a011ced9024d004e0938003046619ec00381290016073c0ae814d0d5616041548033002606dc05983510832108c210820914722a3c79f86690a9235cc69f873303de089c077835c8027000c093815d0b020aa401981b701660d448aa8209151d001e0018127000a05d40a6815d0016073c0118227235a1ccc003878b001e107c1e786ab0026064c20280270c32436c0ac92d51512206c33389211099009e001812702ba002c0e7878b001e001c0118227002605d41ba814d14761ccc33d841f079e1aac162802d0f5a03b43068159004e4b52016c1272b5a3e1a009c003024e00140e7817506ea053451d87330eea1e2c20f83cf0d5606ec016815925aa349c049881b0cb6199c5418a8902fa16c42f48a2f1cbe248400984bb088a1b741098708805b00140938375147646b420f83cf0d56183430f861d0b4a1444292849302962a445478a95152e28bc4d48921229602ec0de884d0eee053c01c40278126206c0bb86688047000c077802702ba0534005821102ea)) (q (ReplayFast.packedGroup 4 0x5c09380070022073c0058005008e089c4ad81a70ea242d472781ed14ae00246868f328023003c000800d0016001400880188017003400281c900310016001801b039e002c00280130031001600780030002049c0028017000e05344ad82271b760b848b789271d06295c210842307c20f8c52180eb248d004e001800d002605d4038867c801700040078015001a005c00181270032002c0c982a90036073c178895b003a089c0b88013083214f410494c8803b001c00b8003029a0ae463d401b8032006c0068fa10075006e006814100320244105816502423e8400582a9009e4f3c8c880e3247e04c200cc00f001a006435f80b703e2018a00cc015024e0004001800f0f16256c00c800f0006000405b895b001a000c0008015024e001c0a080b103da069c169864c80334ba40e74017801e000c0db4015801e049c00080030c65003e00692c7024e000c3c58017044e006c0e7841f079e003c00a81931ada2a24490801d02e9005609380070006000400680190f16006c08e81cf083e0f3c0078017044e069c3a8813f002a1b1c0ba804506ea00744e089771ca607bc04d806300120ed40e685a3074e195c08f817b0d75006e00c800d028202c200cc00100061e2c08b8019039e0034001812703da021c3098017044e05d41ba8d868033) (ReplayFast.packedGroup 1 0x78127002a00040038003001a256c0028047044e002c00881cf0012064c03f8a851d7600f47274009801e00340018001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472487 : (runProg 6 (evenMask 217) (s2472487,get4 s2472487 0) p2472487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h76 h91 h100 h105 h107 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472487 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2807,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z929 91),Z3703,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1519,Z4135,Z1519,Z1519⟩,(R Z2323 u105 105)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2927 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z3875,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),(R u44 Z2440 44)⟩,⟨⟨Z599,(R Z3313 u127 127),Z599,Z599⟩,⟨Z1213,Z3957,Z1213,Z1213⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,⟨(R u91 Z1403 91),Z4035,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2062 u100 100),Z2712⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z3762,Z972,Z972⟩,⟨(R u63 Z1543 63),Z4154,(R u63 Z1543 63),(R u63 Z1543 63)⟩,Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z3901,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,(R Z2484 u108 108)⟩,⟨⟨(R Z631 u69 69),Z3339,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3975,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1926,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3569,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1450 u61 61),Z4055,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2142 u58 58),Z2747⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3801,Z1001,Z1001⟩,Z1601,Z2363⟩,⟨⟨Z421,Z3192,Z421,Z421⟩,⟨(R u71 Z1146 71),Z3921,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z668 70),Z3410,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z3997,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1968 7),Z2658⟩,⟨⟨Z854,Z3616,Z854,Z854⟩,⟨Z1477,Z4087,Z1477,Z1477⟩,(R u44 Z2236 44),Z2764⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2895,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,Z1630,(R u63 Z2390 63)⟩,⟨⟨(R Z469 u76 76),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1181,Z3939,Z1181,Z1181⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3472,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R u91 Z1372 91) u123 123),(R Z4015 u76 76),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z2003 71),Z2684⟩,⟨⟨Z886,Z3656,Z886,Z886⟩,⟨Z1496,(R Z4107 u100 100),Z1496,Z1496⟩,Z2280,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2812,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3729,Z937,Z937⟩,⟨Z1525,Z4140,Z1525,Z1525⟩,(R Z2327 u105 105)⟩,⟨⟨(R u71 Z310 71),(R u121 Z2941 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z3879,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2450⟩,⟨⟨Z609,Z3318,Z609,Z609⟩,⟨(R u57 Z1223 57),Z3963,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z775,Z3534,Z775,Z775⟩,⟨(R u91 Z1410 91),Z4040,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2074 57),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2839,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z3771,Z976,Z976⟩,⟨(R Z1555 u27 27),Z4159,(R Z1555 u27 27),(R Z1555 u27 27)⟩,Z2345⟩,⟨⟨(R u1 Z376 1),(R u121 Z3150 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z3905,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2488⟩,⟨⟨(R u6 Z641 6),Z3373,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1271,Z3981,Z1271,Z1271⟩,(R u70 Z1941 70),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3591,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1454 u61 61),Z4059,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2751⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z2880 u64 64),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1009,Z3816,Z1009,Z1009⟩,(R Z1612 u64 64),Z2368⟩,⟨⟨Z428,Z3199,Z428,Z428⟩,⟨(R u71 Z1153 71),Z3925,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z676 70),Z3417,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4001,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2662⟩,⟨⟨Z863,Z3625,Z863,Z863⟩,⟨Z1481,Z4093,Z1481,Z1481⟩,(R u44 Z2240 44),Z2768⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2899,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3854,Z1045,Z1045⟩,Z1636,(R Z2404 u43 43)⟩,⟨⟨(R u107 Z513 107),Z3301,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1189,(R Z3943 u76 76),Z1189,Z1189⟩,Z1863,Z2571⟩,⟨⟨(R u71 Z723 71),Z3495,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1386,(R (R Z4020 u76 76) u100 100),Z1386,Z1386⟩,Z2017,(R Z2694 u100 100)⟩,⟨⟨Z895,Z3665,Z895,Z895⟩,⟨Z1502,(R Z4111 u100 100),Z1502,Z1502⟩,Z2289,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2817 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3735,Z951,Z951⟩,⟨Z1530,Z4144,Z1530,Z1530⟩,Z2331⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z3883,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1687 u105 105),Z2465⟩,⟨⟨Z616,Z3323,Z616,Z616⟩,⟨(R u57 Z1235 57),Z3967,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2624⟩,⟨⟨Z792,Z3550,Z792,Z792⟩,⟨Z1419,Z4044,Z1419,Z1419⟩,Z2117,Z2728⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2854 u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z984,Z3780,Z984,Z984⟩,⟨(R u91 Z1565 91),Z4165,(R u91 Z1565 91),(R u91 Z1565 91)⟩,Z2355⟩,⟨⟨Z391,(R (R (R Z3179 u58 58) u61 61) u64 64),Z391,Z391⟩,⟨(R u7 Z1124 7),Z3911,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3380,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1293 u58 58),Z3987,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨(R u65 Z834 65),Z3603,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1460,(R Z4078 u100 100),Z1460,Z1460⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2755⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2884 u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z3824,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,Z2374⟩,⟨⟨Z437,(R Z3206 u122 122),Z437,Z437⟩,⟨Z1163,Z3929,Z1163,Z1163⟩,Z1800,Z2537⟩,⟨⟨Z686,Z3441,Z686,Z686⟩,⟨(R u91 Z1353 91),Z4005,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨Z872,Z3635,Z872,Z872⟩,⟨Z1486,Z4097,Z1486,Z1486⟩,(R u44 (R Z2244 u43 43) 44),Z2777⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2904,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3861,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,(R u107 Z2413 107)⟩,⟨⟨(R u44 Z542 44),Z3305,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1196,Z3947,Z1196,Z1196⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R u71 Z730 71),Z3505,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,(R Z4025 u76 76),Z1390,Z1390⟩,Z2028,(R Z2698 u100 100)⟩,⟨⟨Z902,Z3677,Z902,Z902⟩,⟨Z1510,Z4117,Z1510,Z1510⟩,(R Z2301 u61 61),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2821 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z3749,Z962,Z962⟩,⟨Z1534,Z4149,Z1534,Z1534⟩,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3895,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2475⟩,⟨⟨Z625,Z3331,Z625,Z625⟩,⟨(R u121 Z1251 121),Z3971,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1921 6),Z2632⟩,⟨⟨(R u1 Z804 1),Z3563,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1431,Z4050,Z1431,Z1431⟩,(R u44 Z2128 44),Z2735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z3786,Z995,Z995⟩,(R Z1584 u127 127),Z2359⟩,⟨⟨(R u65 Z405 65),(R (R Z3183 u58 58) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),(R Z3915 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),(R u57 Z2505 57)⟩,⟨⟨Z656,Z3386,Z656,Z656⟩,⟨Z1303,(R Z3991 u100 100),Z1303,Z1303⟩,Z1958,Z2654⟩,⟨⟨Z845,Z3611,Z845,Z845⟩,⟨Z1468,Z4083,Z1468,Z1468⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2759⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2890,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3828,Z1031,Z1031⟩,Z1626,Z2381⟩,⟨⟨Z454,(R Z3210 u122 122),Z454,Z454⟩,⟨Z1172,Z3933,Z1172,Z1172⟩,(R u44 Z1810 44),Z2557⟩,⟨⟨(R u7 Z700 7),Z3456,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1362 91),Z4009,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z878,Z3645,Z878,Z878⟩,⟨Z1491,(R Z4102 u100 100),Z1491,Z1491⟩,(R u44 Z2249 44),Z2783⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2909,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z3866,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R Z2432 u127 127)⟩,⟨⟨Z583,Z3309,Z583,Z583⟩,⟨Z1204,Z3953,Z1204,Z1204⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨Z746,Z3512,Z746,Z746⟩,⟨Z1394,(R Z4029 u76 76),Z1394,Z1394⟩,Z2045,Z2703⟩,⟨⟨(R Z924 u27 27),Z3690,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1514,Z4121,Z1514,Z1514⟩,Z2306,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z2808 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z3708,Z931,Z931⟩,⟨Z1520,Z4136,Z1520,Z1520⟩,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2928 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z3876,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,(R u44 Z2442 44)⟩,⟨⟨(R Z601 u5 5),(R Z3314 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1214,Z3958,Z1214,Z1214⟩,Z1892,Z2594⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨(R u91 Z1405 91),(R Z4036 u100 100),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R Z2063 u100 100),Z2713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3763,Z973,Z973⟩,⟨(R u63 Z1544 63),Z4155,(R u63 Z1544 63),(R u63 Z1544 63)⟩,Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3138 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z3902,Z1105,Z1105⟩,Z1715,Z2485⟩,⟨⟨Z633,Z3341,Z633,Z633⟩,⟨(R u121 Z1260 121),Z3976,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨Z814,Z3570,Z814,Z814⟩,⟨(R Z1451 u61 61),Z4056,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2161,Z2748⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2865,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z3803,Z1002,Z1002⟩,Z1608,Z2365⟩,⟨⟨Z424,Z3193,Z424,Z424⟩,⟨(R u71 Z1148 71),Z3922,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1758,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3412,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z3998,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1971 7),Z2659⟩,⟨⟨Z856,Z3617,Z856,Z856⟩,⟨Z1478,Z4088,Z1478,Z1478⟩,(R u44 Z2237 44),Z2765⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2896,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,Z1632,(R u63 Z2392 63)⟩,⟨⟨(R Z471 u76 76),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1184,Z3940,Z1184,Z1184⟩,Z1857,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3477,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4016 u76 76),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨Z889,Z3658,Z889,Z889⟩,⟨Z1497,(R Z4108 u100 100),Z1497,Z1497⟩,Z2281,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z939 91),Z3730,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1526,Z4141,Z1526,Z1526⟩,(R Z2328 u105 105)⟩,⟨⟨(R u71 Z311 71),(R u121 Z2943 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3880,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨Z610,Z3319,Z610,Z610⟩,⟨(R u57 Z1225 57),Z3964,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,⟨Z1412,Z4041,Z1412,Z1412⟩,(R u57 Z2081 57),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2844,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z3775,Z977,Z977⟩,⟨(R u91 Z1561 91),Z4160,(R u91 Z1561 91),(R u91 Z1561 91)⟩,Z2346⟩,⟨⟨(R u1 Z377 1),(R Z3155 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z3906,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1274,Z3982,Z1274,Z1274⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨(R u65 Z828 65),Z3593,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1456,Z4060,Z1456,Z1456⟩,(R (R Z2168 u105 105) u122 122),Z2752⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2881 u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3817,Z1013,Z1013⟩,(R Z1613 u64 64),Z2369⟩,⟨⟨Z431,Z3200,Z431,Z431⟩,⟨(R u71 Z1155 71),Z3926,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u107 Z1786 107),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z677 70),Z3418,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1349 91),Z4002,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1977 7),Z2663⟩,⟨⟨Z866,Z3629,Z866,Z866⟩,⟨Z1482,Z4094,Z1482,Z1482⟩,(R u44 Z2241 44),Z2770⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z3858,Z1048,Z1048⟩,Z1637,(R u107 Z2409 107)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3302,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1191,(R Z3944 u76 76),Z1191,Z1191⟩,Z1866,Z2573⟩,⟨⟨(R u71 Z726 71),Z3498,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1387,(R Z4021 u76 76),Z1387,Z1387⟩,Z2019,Z2695⟩,⟨⟨Z896,Z3668,Z896,Z896⟩,⟨Z1505,Z4114,Z1505,Z1505⟩,(R Z2297 u61 61),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,Z3737,Z952,Z952⟩,⟨Z1531,Z4145,Z1531,Z1531⟩,Z2332⟩,⟨⟨Z315,Z3096,Z315,Z315⟩,⟨(R u70 Z1091 70),Z3884,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2469⟩,⟨⟨Z618,Z3325,Z618,Z618⟩,⟨(R Z1237 u27 27),Z3968,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1914 6),Z2626⟩,⟨⟨(R u1 Z795 1),Z3551,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1427 u76 76),Z4045,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u44 Z2121 44),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2855,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z986,Z3782,Z986,Z986⟩,(R u91 Z1566 91),Z2356⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z3912,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3382,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1294 u58 58),Z3988,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u65 Z835 65),Z3606,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2756⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2885 u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1027 u5 5),Z3825,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2377⟩,⟨⟨Z440,(R Z3207 u122 122),Z440,Z440⟩,⟨Z1164,Z3930,Z1164,Z1164⟩,(R u44 Z1801 44),Z2541⟩,⟨⟨(R u7 Z688 7),Z3443,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1354 91),Z4006,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨Z873,Z3641,Z873,Z873⟩,⟨Z1487,Z4098,Z1487,Z1487⟩,(R u44 (R Z2245 u43 43) 44),Z2780⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2906,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1055 u69 69),Z3862,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),(R u107 Z2415 107)⟩,⟨⟨(R u44 Z543 44),Z3306,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1198,Z3948,Z1198,Z1198⟩,Z1879,Z2580⟩,⟨⟨(R u71 Z732 71),Z3508,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1391,(R Z4026 u76 76),Z1391,Z1391⟩,Z2033,(R Z2699 u100 100)⟩,⟨⟨Z905,Z3680,Z905,Z905⟩,⟨Z1511,Z4118,Z1511,Z1511⟩,(R Z2302 u61 61),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2823 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z3756,Z963,Z963⟩,⟨Z1536,Z4150,Z1536,Z1536⟩,Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z3896,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2476⟩,⟨⟨(R Z627 u69 69),Z3333,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1252 121),Z3972,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1923 6),Z2633⟩,⟨⟨(R u1 Z806 1),Z3564,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1433,(R Z4051 u100 100),Z1433,Z1433⟩,(R u44 Z2130 44),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3787,Z998,Z998⟩,Z1587,Z2360⟩,⟨⟨(R u65 Z408 65),Z3186,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),(R Z3916 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,(R Z3992 u100 100),Z1307,Z1307⟩,(R u7 Z1962 7),Z2655⟩,⟨⟨Z847,Z3613,Z847,Z847⟩,⟨Z1471,Z4084,Z1471,Z1471⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2760⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2891,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3829,Z1032,Z1032⟩,Z1627,Z2382⟩,⟨⟨Z457,(R u63 Z3231 63),Z457,Z457⟩,⟨Z1174,Z3934,Z1174,Z1174⟩,Z1812,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3458,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1365 91),Z4010,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z880,Z3651,Z880,Z880⟩,⟨Z1492,(R Z4104 u100 100),Z1492,Z1492⟩,Z2276,Z2784⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2910,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3868,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨Z590,Z3310,Z590,Z590⟩,⟨Z1207,Z3954,Z1207,Z1207⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨Z749,Z3514,Z749,Z749⟩,⟨Z1395,(R Z4030 u76 76),Z1395,Z1395⟩,Z2051,Z2704⟩,⟨⟨Z925,Z3696,Z925,Z925⟩,⟨Z1516,Z4132,Z1516,Z1516⟩,Z2310,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z933 91),Z3710,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1522,Z4137,Z1522,Z1522⟩,(R Z2325 u105 105)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z3877,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),(R u44 Z2446 44)⟩,⟨⟨(R Z602 u5 5),(R Z3315 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1215,Z3961,Z1215,Z1215⟩,Z1895,(R Z2615 u59 59)⟩,⟨⟨Z760,Z3522,Z760,Z760⟩,⟨(R u91 Z1406 91),Z4037,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u57 Z2070 57),Z2719⟩⟩,⟨⟨⟨Z35,Z2836,Z35,Z35⟩,⟨Z974,Z3765,Z974,Z974⟩,⟨(R u63 Z1549 63),Z4156,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2342⟩,⟨⟨Z368,(R u121 Z3148 121),Z368,Z368⟩,⟨Z1110,(R Z3903 u76 76),Z1110,Z1110⟩,Z1716,(R Z2486 u108 108)⟩,⟨⟨(R u6 Z635 6),Z3353,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1261 121),(R Z3979 u76 76),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1938 70),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3582,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1452 u61 61),Z4057,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2749⟩⟩,⟨⟨⟨Z161,Z2871,Z161,Z161⟩,⟨Z1003,Z3805,Z1003,Z1003⟩,(R Z1609 u64 64),Z2366⟩,⟨⟨Z425,Z3194,Z425,Z425⟩,⟨(R u71 Z1150 71),Z3923,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u43 43),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3413,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z3999,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1973 7),Z2660⟩,⟨⟨Z858,Z3619,Z858,Z858⟩,⟨Z1479,(R Z4090 u100 100),Z1479,Z1479⟩,(R u44 Z2238 44),Z2766⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2897,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,Z1634,(R u63 Z2396 63)⟩,⟨⟨(R Z473 u76 76),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1186,Z3941,Z1186,Z1186⟩,Z1858,Z2568⟩,⟨⟨(R u71 Z720 71),Z3483,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z4018 u76 76),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2005,Z2688⟩,⟨⟨Z892,Z3661,Z892,Z892⟩,⟨Z1499,(R Z4109 u100 100),Z1499,Z1499⟩,Z2283,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2814 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z942 91),Z3732,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨Z1528,Z4142,Z1528,Z1528⟩,Z2329⟩,⟨⟨(R u71 Z312 71),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z3881,Z1079,Z1079⟩,(R u65 Z1682 65),Z2463⟩,⟨⟨Z612,Z3320,Z612,Z612⟩,⟨(R u57 Z1226 57),Z3965,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨(R Z786 u76 76),Z3546,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1414,Z4042,Z1414,Z1414⟩,(R u57 Z2083 57),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2845,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z3776,Z979,Z979⟩,⟨Z1562,Z4162,Z1562,Z1562⟩,Z2348⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z3907,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3376,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1291 u58 58),Z3983,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2648⟩,⟨⟨(R u65 Z830 65),Z3596,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4061,Z1457,Z1457⟩,(R (R Z2169 u108 108) u122 122),Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2882,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3818,Z1019,Z1019⟩,Z1615,Z2371⟩,⟨⟨Z433,Z3204,Z433,Z433⟩,⟨(R u71 Z1156 71),Z3927,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1789 107),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3434,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1350 91),Z4003,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u7 Z1978 7),Z2664⟩,⟨⟨Z868,Z3632,Z868,Z868⟩,⟨Z1484,Z4095,Z1484,Z1484⟩,(R u44 Z2242 44),Z2771⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2902,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3859,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2410⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3303,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1193,Z3945,Z1193,Z1193⟩,Z1869,Z2574⟩,⟨⟨(R u71 Z727 71),Z3500,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1388,(R Z4023 u76 76),Z1388,Z1388⟩,Z2023,(R Z2696 u100 100)⟩,⟨⟨Z897,Z3670,Z897,Z897⟩,⟨Z1508,Z4115,Z1508,Z1508⟩,(R Z2299 u61 61),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2819,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z953,Z3742,Z953,Z953⟩,⟨Z1532,Z4147,Z1532,Z1532⟩,Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z3885,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1694,Z2470⟩,⟨⟨Z619,Z3327,Z619,Z619⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3969,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1915 6),Z2627⟩,⟨⟨(R u1 Z798 1),Z3557,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1428,Z4046,Z1428,Z1428⟩,Z2124,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2856 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z3783,Z990,Z990⟩,(R u91 Z1571 91),Z2357⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z3913,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3384,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1295 u58 58),Z3989,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2652⟩,⟨⟨(R u65 Z837 65),Z3608,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1465,Z4081,Z1465,Z1465⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2757⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2887,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z3826,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1624,Z2379⟩,⟨⟨Z443,Z3208,Z443,Z443⟩,⟨Z1168,Z3931,Z1168,Z1168⟩,(R u44 Z1804 44),Z2548⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1356 91),Z4007,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨Z875,Z3642,Z875,Z875⟩,⟨Z1488,Z4099,Z1488,Z1488⟩,(R u44 (R Z2247 u43 43) 44),Z2781⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2907,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1056 u69 69),Z3863,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R u107 Z2419 107)⟩,⟨⟨Z548,Z3307,Z548,Z548⟩,⟨Z1200,Z3951,Z1200,Z1200⟩,Z1880,Z2583⟩,⟨⟨Z739,Z3509,Z739,Z739⟩,⟨Z1392,(R Z4027 u76 76),Z1392,Z1392⟩,Z2034,Z2700⟩,⟨⟨Z911,Z3684,Z911,Z911⟩,⟨Z1512,Z4119,Z1512,Z1512⟩,Z2304,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2824 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z3757,Z964,Z964⟩,⟨Z1537,Z4151,Z1537,Z1537⟩,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z3897,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R Z2482 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3335,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3973,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1924 6),Z2636⟩,⟨⟨(R u1 Z808 1),Z3566,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1434,Z4052,Z1434,Z1434⟩,(R u44 Z2132 44),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3789,Z999,Z999⟩,Z1589,Z2361⟩,⟨⟨(R u65 Z411 65),Z3187,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z3917,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,Z2511⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z3993,Z1309,Z1309⟩,(R u7 Z1965 7),Z2656⟩,⟨⟨Z849,Z3614,Z849,Z849⟩,⟨Z1475,Z4085,Z1475,Z1475⟩,(R u44 Z2234 44),Z2761⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2892,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3830,Z1034,Z1034⟩,Z1628,(R u63 Z2385 63)⟩,⟨⟨Z466,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z466,Z466⟩,⟨Z1176,Z3935,Z1176,Z1176⟩,(R u44 Z1814 44),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3469,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4011,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z2000 71),Z2680⟩,⟨⟨Z882,Z3652,Z882,Z882⟩,⟨Z1493,(R Z4105 u100 100),Z1493,Z1493⟩,Z2277,Z2785⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3873,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u44 Z2436 44)⟩,⟨⟨Z592,(R Z3311 u127 127),Z592,Z592⟩,⟨Z1210,(R Z3955 u100 100),Z1210,Z1210⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨Z751,Z3515,Z751,Z751⟩,⟨(R Z1400 u27 27),Z4032,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R Z2059 u100 100),Z2706⟩,⟨⟨(R u91 Z926 91),Z3697,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1517,Z4133,Z1517,Z1517⟩,Z2316,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z2811 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z935 91),Z3725,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1523,Z4138,Z1523,Z1523⟩,Z2326⟩,⟨⟨(R u71 Z309 71),(R u121 Z2939 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z3878,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R u44 Z2448 44)⟩,⟨⟨Z607,Z3317,Z607,Z607⟩,⟨Z1216,Z3962,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z761,Z3524,Z761,Z761⟩,⟨(R u91 Z1408 91),Z4039,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u57 Z2072 57),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2838,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z3769,Z975,Z975⟩,⟨(R u63 Z1550 63),Z4158,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2343⟩,⟨⟨(R u1 Z373 1),(R u121 Z3149 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),(R Z3904 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1718,(R Z2487 u108 108)⟩,⟨⟨(R u6 Z638 6),Z3372,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1269,(R Z3980 u76 76),Z1269,Z1269⟩,(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3589,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1453 u61 61),Z4058,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2750⟩⟩,⟨⟨⟨Z163,Z2875,Z163,Z163⟩,⟨Z1004,Z3806,Z1004,Z1004⟩,(R Z1610 u64 64),Z2367⟩,⟨⟨Z427,Z3198,Z427,Z427⟩,⟨(R u71 Z1152 71),Z3924,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1783 107),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z674 70),Z3415,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z4000,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1974 7),Z2661⟩,⟨⟨Z860,Z3620,Z860,Z860⟩,⟨Z1480,Z4091,Z1480,Z1480⟩,(R u44 Z2239 44),Z2767⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2898,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,Z1635,(R u63 Z2398 63)⟩,⟨⟨Z474,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z474,Z474⟩,⟨Z1187,Z3942,Z1187,Z1187⟩,Z1860,Z2570⟩,⟨⟨(R u71 Z721 71),Z3491,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1375,(R Z4019 u76 76),Z1375,Z1375⟩,Z2011,Z2691⟩,⟨⟨Z894,Z3663,Z894,Z894⟩,⟨Z1500,(R Z4110 u100 100),Z1500,Z1500⟩,Z2287,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2815 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,Z3733,Z947,Z947⟩,⟨Z1529,Z4143,Z1529,Z1529⟩,Z2330⟩,⟨⟨(R u71 Z313 71),Z3052,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z3882,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2464⟩,⟨⟨Z613,Z3321,Z613,Z613⟩,⟨(R u57 Z1234 57),Z3966,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),Z2623⟩,⟨⟨(R Z787 u76 76),Z3547,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1416,Z4043,Z1416,Z1416⟩,(R Z2086 u43 43),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2853 u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z3778,Z981,Z981⟩,⟨Z1563,Z4163,Z1563,Z1563⟩,Z2351⟩,⟨⟨(R u1 Z386 1),Z3178,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z3908,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3378,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1292 u58 58),Z3984,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2649⟩,⟨⟨(R u65 Z832 65),Z3602,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1459,Z4077,Z1459,Z1459⟩,(R u107 Z2214 107),Z2754⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2883 u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3823,Z1022,Z1022⟩,Z1616,Z2372⟩,⟨⟨Z434,(R Z3205 u122 122),Z434,Z434⟩,⟨Z1158,Z3928,Z1158,Z1158⟩,(R Z1795 u100 100),(R u121 Z2532 121)⟩,⟨⟨Z682,Z3437,Z682,Z682⟩,⟨(R u91 Z1351 91),Z4004,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1979,Z2665⟩,⟨⟨Z870,Z3633,Z870,Z870⟩,⟨Z1485,Z4096,Z1485,Z1485⟩,(R u44 Z2243 44),Z2776⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2903,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3860,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2412⟩,⟨⟨(R u44 Z540 44),Z3304,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1194,Z3946,Z1194,Z1194⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R u71 Z729 71),Z3501,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,(R Z4024 u76 76),Z1389,Z1389⟩,Z2025,(R Z2697 u100 100)⟩,⟨⟨Z898,Z3675,Z898,Z898⟩,⟨Z1509,Z4116,Z1509,Z1509⟩,(R Z2300 u61 61),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z2820 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z3746,Z956,Z956⟩,⟨Z1533,Z4148,Z1533,Z1533⟩,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3886,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2471⟩,⟨⟨Z622,Z3328,Z622,Z622⟩,⟨(R u121 Z1249 121),Z3970,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u1 Z802 1),Z3559,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1430,Z4049,Z1430,Z1430⟩,Z2126,Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2857 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z3784,Z992,Z992⟩,(R u91 Z1572 91),Z2358⟩,⟨⟨(R u65 Z402 65),(R (R Z3182 u61 61) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z3914,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1297,Z3990,Z1297,Z1297⟩,Z1952,Z2653⟩,⟨⟨Z840,Z3610,Z840,Z840⟩,⟨Z1466,Z4082,Z1466,Z1466⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2758⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1030 u5 5),Z3827,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1625,Z2380⟩,⟨⟨Z453,(R Z3209 u122 122),Z453,Z453⟩,⟨Z1170,Z3932,Z1170,Z1170⟩,Z1806,Z2551⟩,⟨⟨(R u7 Z695 7),Z3446,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1360 91),Z4008,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨Z876,Z3644,Z876,Z876⟩,⟨Z1490,Z4100,Z1490,Z1490⟩,(R u44 (R Z2248 u43 43) 44),Z2782⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2908,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z3864,Z1057,Z1057⟩,(R u1 Z1649 1),(R u107 Z2421 107)⟩,⟨⟨Z580,Z3308,Z580,Z580⟩,⟨Z1202,Z3952,Z1202,Z1202⟩,Z1881,Z2586⟩,⟨⟨Z745,Z3510,Z745,Z745⟩,⟨Z1393,(R Z4028 u76 76),Z1393,Z1393⟩,Z2039,Z2701⟩,⟨⟨(R Z919 u27 27),Z3689,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1513,Z4120,Z1513,Z1513⟩,Z2305,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z3758,Z966,Z966⟩,⟨(R u63 Z1538 63),Z4153,(R u63 Z1538 63),(R u63 Z1538 63)⟩,Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z3900,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,(R Z2483 u108 108)⟩,⟨⟨(R Z630 u69 69),Z3337,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3974,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u1 Z809 1),Z3568,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1440,Z4054,Z1440,Z1440⟩,Z2135,Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3792,Z1000,Z1000⟩,Z1598,Z2362⟩,⟨⟨(R Z417 u105 105),Z3188,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),Z3918,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z667 70),Z3408,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z3994,Z1312,Z1312⟩,(R u7 Z1967 7),Z2657⟩,⟨⟨Z850,Z3615,Z850,Z850⟩,⟨Z1476,Z4086,Z1476,Z1476⟩,(R u44 Z2235 44),Z2762⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2894,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3832,Z1035,Z1035⟩,Z1629,Z2386⟩,⟨⟨(R Z468 u76 76),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1178,Z3936,Z1178,Z1178⟩,Z1822,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3470,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4012,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z884,Z3654,Z884,Z884⟩,⟨Z1494,(R Z4106 u100 100),Z1494,Z1494⟩,Z2278,Z2786⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2926 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z3874,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1656 1),Z2437⟩,⟨⟨Z596,(R Z3312 u127 127),Z596,Z596⟩,⟨Z1212,(R Z3956 u100 100),Z1212,Z1212⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨(R u91 Z1402 91),Z4034,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R Z2060 u100 100),Z2707⟩,⟨⟨Z928,Z3701,Z928,Z928⟩,⟨Z1518,Z4134,Z1518,Z1518⟩,Z2317,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472487 ok2472487)
