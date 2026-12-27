import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458776 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522835) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 15435874321) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 1585320401457250336)) (node (node (lf 1187857) (lf 3309885) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 13423345736) (lf 3959840803) (lf 3959840803)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 972865490509791368) (lf 3359083) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855787295844155546) (lf 17047683198) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540278906820018198) (lf 17114718439)) (node (node (lf 10805829789) (lf 15704563818) (lf 10805829789) (lf 10805829789)) (lf 106115691389105) (lf 105181121531399715726917660) (lf 16980484285))) (node (node (node (lf 172037) (lf 3244321) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 14362001448) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154308) (lf 141302345474209)) (node (node (lf 5570224147) (lf 3539273) (lf 5570224147) (lf 5570224147)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 61030211084363)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 136904298930391) (lf 16040730801)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 8265136760400524181660) (lf 17114587327))) (node (node (node (lf 900799099506311300) (lf 3260715) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 123157382692916) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 106993846205060452603936802)) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (node (lf 104465954168998) (lf 125358687682646) (lf 104465954168998) (lf 104465954168998)) (lf 5839167571) (lf 68726792478797)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 34638576148527) (lf 1794139) (lf 679987)) (node (node (lf 125906229502117) (lf 15435874311) (lf 125906229502117) (lf 125906229502117)) (lf 46734412161093) (lf 69825364451415) (lf 17249018081))) (node (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 129757943210148)) (node (node (lf 12282224791) (lf 3440993) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184565) (lf 16644833376) (lf 136902151184565) (lf 136902151184565)) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 4228112407) (lf 1572997) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 53332555817037) (lf 2089195)) (node (node (lf 127005338427555) (lf 12482723857) (lf 127005338427555) (lf 127005338427555)) (lf 8412634141899923931268) (lf 140202699612375) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 2031633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 31339638579237) (lf 15033958496) (lf 31339638579237) (lf 31339638579237)) (lf 7449747535) (lf 136904835916005)) (node (node (lf 972878685320413320) (lf 3506539) (lf 972878685320413320) (lf 972878685320413320)) (lf 68723570860085) (lf 122610110881943) (lf 17114718383)) (node (node (lf 123708011454623) (lf 16912523388) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 123709890977949) (lf 2089087))) (node (node (node (lf 1220741) (lf 3457315) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 15435874344) (lf 7315365933) (lf 7315365933)) (lf 1477224663142137864) (lf 9445746397716005126304)) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (node (lf 103366241058964) (lf 139651399532616) (lf 103366241058964) (lf 103366241058964)) (lf 8781650092566125297862) (lf 59930564976683)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 106115557138589) (lf 16711885015) (lf 17248919761)) (node (node (lf 1351717) (lf 13422362631) (lf 1351717) (lf 1351717)) (lf 5570617411) (lf 9298167940976408625308) (lf 17249067257))) (node (node (node (lf 368669) (lf 3440943) (lf 368669) (lf 368669)) (node (lf 4228243495) (lf 16644472884) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 55531981545509)) (node (node (lf 14295474325) (lf 3490135) (lf 14295474325) (lf 14295474325)) (node (lf 104465886920854) (lf 138552827412566) (lf 104465886920854) (lf 104465886920854)) (lf 6107619411) (lf 13429720636300764741676)) (node (node (lf 12684861589) (lf 1089543) (lf 12684861589) (lf 12684861589)) (lf 69823216705567) (lf 52232909905995) (lf 141303956054201)) (node (node (lf 1026919682631049348) (lf 2031623) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 9482770506747171569856))) (node (node (node (lf 647199) (lf 3178809) (lf 647199) (lf 647199)) (node (lf 1369121227842879504) (lf 12886425658) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241755205) (lf 1892455)) (node (node (lf 118209782145171) (lf 3375461) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 128658162139236) (lf 1531963) (lf 1531963)) (lf 121510330671253) (lf 69826438324327)) (node (node (lf 10805829783) (lf 14228168788) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 68725718605909) (lf 1925307)) (node (node (lf 1035923583015338118) (lf 13422362641) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630279) (lf 9371954918371161194702) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 837765199746654370) (lf 17046683665) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (node (lf 29140480991253) (lf 2031808) (lf 29140480991253) (lf 29140480991253)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810909) (lf 118761685827734) (lf 9372022478413690945710)) (node (node (lf 15101075617) (lf 1187847) (lf 15101075617) (lf 15101075617)) (lf 106115288670369) (lf 123709890928845) (lf 210015244501054))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 17046683688) (lf 12685025453) (lf 12685025453)) (lf 128106595147913) (lf 7181475939)) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 125358553464916) (lf 30239992635415) (lf 30239992635415)) (lf 12396576851988690042896) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3441021) (lf 2214830101) (lf 2214830101)) (lf 139100905971885) (lf 136903762026697) (lf 1153052362330144976)) (node (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 69825498701915) (lf 17249067201))) (node (node (node (lf 1417361) (lf 3375413) (lf 1417361) (lf 1417361)) (node (lf 11879702699) (lf 12886392886) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 1603336999258325028)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (node (lf 171527639580712) (lf 126458467762266) (lf 171527639580712) (lf 171527639580712)) (lf 6107586579) (lf 15906726093)) (node (node (lf 1302559) (lf 1089576) (lf 1302559) (lf 1302559)) (lf 11732696719070564040734) (lf 12765570287955624935450) (lf 140754200232120)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 119859250413626) (lf 864788446912544912) (lf 864788446912544912)) (lf 13758980293) (lf 1612349146651181094)) (node (node (lf 12416376981) (lf 3506533) (lf 12416376981) (lf 12416376981)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (lf 120960574849172) (lf 69826438324271)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751548574) (lf 53332555767885) (lf 68726792364093)) (node (node (lf 31338833174537) (lf 14362001425) (lf 31338833174537) (lf 31338833174537)) (lf 56630151028807) (lf 9371954918370892693662) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 12482723880) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 141302345474265)) (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172608782356) (lf 117661166649416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966989007) (lf 16712016073)) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187757) (lf 119311441764553) (lf 17248936169)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 9445602264933595480224) (lf 139103322218653) (lf 17249067199))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 15906349229) (lf 109963242962996) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 10182981046450943836164) (lf 3424597) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437260579116744491030) (lf 138552693194836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15101206735) (lf 1941613)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 9298023808194401632412) (lf 15101272265) (lf 1153052362061512880)) (node (node (lf 88255274378863047984037892) (lf 15033171975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692867) (lf 53332690001951) (lf 141304224751809))) (node (node (node (lf 1417373) (lf 3506485) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 130307766132901)) (node (node (lf 10256777031044682629126) (lf 3342685) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 139652607492186) (lf 12953526455) (lf 12953526455)) (lf 1531274456545771588) (lf 15906676941)) (node (node (lf 6375612447) (lf 12214902838) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 14967070875) (lf 2089213)) (node (node (lf 56628540137507) (lf 12080021521) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 123710025162911) (lf 3416479))) (node (node (node (lf 1433759) (lf 3506491) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 131407277777063)) (node (node (lf 14563942549) (lf 3424615) (lf 14563942549) (lf 14563942549)) (node (lf 11584834534455804051482) (lf 16644915306) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 47834326425623) (lf 16040943847)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 106115691421881) (lf 68725987057693) (lf 1711436585126035516)) (node (node (lf 10920688686960707141640) (lf 15033171985) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98530627489893313900199942) (lf 1585320401457348688) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 15436226662) (lf 58827831877675) (lf 58827831877675)) (lf 127007486189767) (lf 1585320401323032608)) (node (node (lf 139273) (lf 3162431) (lf 139273) (lf 139273)) (node (lf 3959840787) (lf 14228652116) (lf 3959840787) (lf 3959840787)) (lf 5436465227) (lf 127558852591782)) (node (node (lf 972878685320429716) (lf 3391851) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (lf 1540282755446259734) (lf 16040911055)) (node (node (lf 123705863954589) (lf 2031621) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389089) (lf 123709890978005) (lf 16980353213))) (node (node (node (lf 303109) (lf 3277089) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 14630469672) (lf 7315267629) (lf 7315267629)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (node (lf 103366442524836) (lf 128656283091016) (lf 103366442524836) (lf 103366442524836)) (lf 14966972615) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 15101272279) (lf 17248919785)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 9298167940976811344028) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 1876069)) (node (node (lf 117108525670547) (lf 3408215) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954168982) (lf 126458199326806) (lf 104465954168982) (lf 104465954168982)) (lf 6107603027) (lf 68726792478765)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 34638576148511) (lf 52233044189211) (lf 203416228479026)) (node (node (lf 810742502000967812) (lf 15436144742) (lf 810742502000967812) (lf 810742502000967812)) (lf 55530505183301) (lf 52232909938719) (lf 17249018049))) (node (node (node (lf 385041) (lf 3473719) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 16644489270) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 14429708439) (lf 3490145) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 6375596055) (lf 13422362629) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 68725987057755) (lf 2089179)) (node (node (lf 127005875298467) (lf 12483436602) (lf 127005875298467) (lf 127005875298467)) (lf 8412670170696942895236) (lf 122610245099679) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 2031761) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 31339638579221) (lf 15302393956) (lf 31339638579221) (lf 31339638579221)) (lf 5302214727) (lf 128108608659657)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 122609976533143) (lf 131407411994831)) (node (node (lf 12953329821) (lf 17046683653) (lf 12953329821) (lf 12953329821)) (lf 106115557171377) (lf 121510733455565) (lf 69826438225983))) (node (node (node (lf 1351813) (lf 3522851) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 15704342568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 117661971955796) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 61030076801099)) (node (node (lf 1946378261) (lf 3375485) (lf 1946378261) (lf 1946378261)) (lf 139101174472885) (lf 123709622493385) (lf 15906513073)) (node (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 6644359235) (lf 1826911) (lf 141304358969569))) (node (node (node (lf 630813) (lf 3178801) (lf 630813) (lf 630813)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 14295670933) (lf 3539287) (lf 14295670933) (lf 14295670933)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 13429788191944442740780)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 69823216672815) (lf 50033349713947) (lf 136904835801273)) (node (node (lf 1368103) (lf 2031751) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 3211577) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (lf 7315497029) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3391845) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638710399019) (lf 16644866148) (lf 34638710399019) (lf 34638710399019)) (lf 120960776315076) (lf 61030076833871)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 51133398294557) (lf 1794235)) (node (node (lf 1035927981531652230) (lf 13422960712) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 47833655337027) (lf 8265145767599913156766) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 1204243) (lf 3162439) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 16913006716) (lf 33538930286613) (lf 33538930286613)) (lf 7449862223) (lf 16712016101)) (node (node (lf 50031738707987) (lf 3309935) (lf 50031738707987) (lf 50031738707987)) (lf 11658617006051033448476) (lf 999917878962077846) (lf 17248936173)) (node (node (lf 8265006124671624773776) (lf 1187975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7121298999747529801888) (lf 139103322218709) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 15906250925) (lf 100067638165556) (lf 15906250925) (lf 15906250925)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579666835947558) (lf 126458065109076) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12396644407632502292496) (lf 13355929156955920744490)) (node (node (lf 4093911069) (lf 3473789) (lf 4093911069) (lf 4093911069)) (lf 139100905971869) (lf 14564368585) (lf 1153052362330144944)) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 53332690034719) (lf 141304358772929))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 13134568224772871192612)) (node (node (lf 47832446984211) (lf 3490139) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 128657491050586) (lf 106115288719541) (lf 106115288719541)) (lf 1744981) (lf 15906726061)) (node (node (lf 2214846491) (lf 12080021509) (lf 2214846491) (lf 2214846491)) (lf 106115691405495) (lf 12765561280206010400794) (lf 136904768684216)) (node (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311491) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (lf 14832738507) (lf 1612345298024710182)) (node (node (lf 14563860629) (lf 3539301) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115739) (lf 16644882534) (lf 34638576115739) (lf 34638576115739)) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751483038) (lf 68725987057749) (lf 208915598770268)) (node (node (lf 31338833158153) (lf 14362484822) (lf 31338833158153) (lf 31338833158153)) (lf 56630687899719) (lf 9371950412022486253726) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020251173) (lf 1572904) (lf 3020251173) (lf 3020251173)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 5570207763) (lf 3424585) (lf 5570207763) (lf 5570207763)) (node (lf 11363446580124630417428) (lf 119860189937736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040730831) (lf 1117020816129425608)) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 136903762043093) (lf 16040927441)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 9445602264933327044768) (lf 139103053717709) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035209) (lf 6913024035)) (node (node (lf 10537312403) (lf 3473749) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (lf 15101206733) (lf 68726792478821)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 9298010295745849426076) (lf 16711950553) (lf 1153051262549885104)) (node (node (lf 99517413499043) (lf 15033491552) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 69825498701903) (lf 17249050849))) (node (node (node (lf 1679517) (lf 3522869) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 128108474179749)) (node (node (lf 10671546515) (lf 3318163) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184567) (lf 125359358771296) (lf 136902151184567) (lf 136902151184567)) (lf 1531274456545771540) (lf 15906676909)) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 999920078253801626) (lf 2072811)) (node (node (lf 56628540203047) (lf 12080783412) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 140202833862863) (lf 3449251))) (node (node (node (lf 1695903) (lf 3522875) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 16644522042) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 14564139157) (lf 3457383) (lf 14564139157) (lf 14564139157)) (node (lf 11584834534455803985946) (lf 138554169589866) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540282755446358086) (lf 17114718443)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421873) (lf 68725718556749) (lf 1711436585126035516)) (node (node (lf 10920724715757726105608) (lf 15033573472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 98531217785703672605851654) (lf 12986944728738600452128) (lf 3260687))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 15704342545) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 1482805) (lf 14362869846) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 972878684649324680) (lf 3441003) (lf 972878684649324680) (lf 972878684649324680)) (lf 33539064504365) (lf 12617996332616565440534) (lf 16040911023)) (node (node (lf 12953329823) (lf 2031749) (lf 12953329823) (lf 12953329823)) (lf 141300197744825) (lf 123709890977997) (lf 141304224653533))) (node (node (node (lf 565253) (lf 3293473) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 15033172008) (lf 4094009381) (lf 4094009381)) (lf 1477220814650114056) (lf 8302034753247350751392)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 103366442524820) (lf 16644636744) (lf 103366442524820) (lf 103366442524820)) (lf 16040714439) (lf 59930565173323)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 136903762043081) (lf 15906709713)) (node (node (lf 11476983971) (lf 1572871) (lf 11476983971) (lf 11476983971)) (lf 6644342851) (lf 9298167940976811278492) (lf 1153061708313116862))) (node (node (node (lf 368657) (lf 3457325) (lf 368657) (lf 368657)) (node (lf 4228243499) (lf 126455917625396) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167352037526) (lf 128657222615126) (lf 101167352037526) (lf 101167352037526)) (lf 5704933443) (lf 68726792429645)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 69823216705591) (lf 51133398278219) (lf 141303956185305)) (node (node (lf 1026915284114751620) (lf 15704342535) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55531042054213) (lf 69825364451407) (lf 141303956119745))) (node (node (node (lf 647185) (lf 3506487) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 129757741613220)) (node (node (lf 14429905047) (lf 3514795) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 53332555816989) (lf 2089147)) (node (node (lf 127005875364007) (lf 1572881) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 140202699579599) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 16912449553) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 1319057) (lf 3178821) (lf 1319057) (lf 1319057)) (node (lf 33538661834789) (lf 15436611686) (lf 33538661834789) (lf 33538661834789)) (lf 7449731147) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860061) (lf 122060287959238) (lf 140203773452495)) (node (node (lf 15100813469) (lf 17046741118) (lf 15100813469) (lf 15100813469)) (lf 106115557171361) (lf 139103053766869) (lf 210015244632158))) (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 2031656) (lf 11611234469) (lf 11611234469)) (lf 119310502125765) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 53331750412361) (lf 61030076801067)) (node (node (lf 4093878299) (lf 3391869) (lf 4093878299) (lf 4093878299)) (lf 139101174472877) (lf 136904298930389) (lf 17248886993)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 6644392003) (lf 53332690034775) (lf 141304358969537))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 117110136348821) (lf 3359067) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (lf 5839151123) (lf 15906726117)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 69823216672799) (lf 12765570287955625001034) (lf 140754200363224)) (node (node (lf 25841275035683) (lf 16912449543) (lf 25841275035683) (lf 25841275035683)) (lf 117111478853827) (lf 123710025195735) (lf 3187075))) (node (node (node (lf 1302673) (lf 3227961) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 116560715481146) (lf 12953460911) (lf 12953460911)) (lf 7315628109) (lf 61029808365607)) (node (node (lf 7896026205551422750854) (lf 3424613) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638710399003) (lf 138553766936676) (lf 34638710399003) (lf 34638710399003)) (lf 120960776315028) (lf 61030076833839)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 7084410014100092207262) (lf 68725718605901) (lf 1144052859522465978)) (node (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 56629748359235) (lf 9371954918371161194654) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 12080021544) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486466157489704943750) (lf 141302345490593)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 17047224446) (lf 31339638464533) (lf 31339638464533)) (lf 14027448523) (lf 15638241481)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11658900734477227884572) (lf 122060220711062) (lf 16040960209)) (node (node (lf 1335331) (lf 327687) (lf 1335331) (lf 1335331)) (lf 9445602264933595545776) (lf 123709890928797) (lf 1720444884026638398))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579666835947542) (lf 128657088397396) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448525) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3506557) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401697964) (lf 16711885013) (lf 1071986469257216176)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 111063963566275) (lf 53332690001999) (lf 17249050873))) (node (node (node (lf 1286277) (lf 3424565) (lf 1286277) (lf 1286277)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 1603340847750348836)) (node (node (lf 47832447049751) (lf 3539291) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 16644784218) (lf 12416639157) (lf 12416639157)) (lf 51132995624981) (lf 130307900350637)) (node (node (lf 2214846487) (lf 12080685108) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 12765570287405265141786) (lf 1153058409375531192)) (node (node (lf 56628003282983) (lf 327697) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 123710025162959) (lf 3326211))) (node (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 1612349146650951718)) (node (node (lf 14563942551) (lf 3359079) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (lf 1761367) (lf 69826438291503)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 9371810785588483047582) (lf 53332555767837) (lf 208915598770236)) (node (node (lf 89462576903014139050622984) (lf 14630469649) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 1843297) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 4094009387) (lf 13422362664) (lf 4094009387) (lf 4094009387)) (lf 44535120453641) (lf 141302345474257)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (node (lf 11363464594523139899412) (lf 123158724870216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 1925227)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 14564384981) (lf 16040927409)) (node (node (lf 6644129827) (lf 12214255623) (lf 6644129827) (lf 6644129827)) (lf 9445602263833815416992) (lf 139103053717661) (lf 17114718431))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 12147925139) (lf 3490133) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 119861129461846) (lf 101717107859607) (lf 101717107859607)) (lf 15101206729) (lf 59930565189709)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 9298023808193998979228) (lf 16711885001) (lf 811091)) (node (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 69825498701855) (lf 17249050817))) (node (node (node (lf 1679533) (lf 3359031) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 130307497435301)) (node (node (lf 12282159251) (lf 3375457) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 126458870415456) (lf 16711622839) (lf 16711622839)) (lf 1531270608053633044) (lf 16980484301)) (node (node (lf 4228112411) (lf 12483338298) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 1810525) (lf 2072795)) (node (node (lf 88859811120685952352403462) (lf 12214255633) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377247941) (lf 140202833862815) (lf 3482023))) (node (node (node (lf 1695919) (lf 3178813) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 130857454854342)) (node (node (lf 12416458889) (lf 3506535) (lf 12416458889) (lf 12416458889)) (node (lf 11584825526706189451290) (lf 139653681234026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12617996332616565440534) (lf 16040943823)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 106115691421857) (lf 68725718556701) (lf 17249050845)) (node (node (lf 10920724719606218145800) (lf 15301640209) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118210990497987) (lf 1585320401457348640) (lf 3293455))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831861283) (lf 15704662122) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (node (lf 33538930286643) (lf 14631305306) (lf 33538930286643) (lf 33538930286643)) (lf 6376005711) (lf 15638257893)) (node (node (lf 972878685320429704) (lf 3457387) (lf 972878685320429704) (lf 972878685320429704)) (lf 33539064504349) (lf 122610110881991) (lf 17114718415)) (node (node (lf 15100813471) (lf 16912449541) (lf 15100813471) (lf 15100813471)) (lf 106115691323553) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3359011) (lf 1122437) (lf 1122437)) (node (lf 7315234853) (lf 15301640232) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154248) (lf 9445746397716005191840)) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101167217803412) (lf 138551887888456) (lf 101167217803412) (lf 101167217803412)) (lf 16040845519) (lf 59930565173291)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 14564384969) (lf 15906709681)) (node (node (lf 93469629776035) (lf 1572999) (lf 93469629776035) (lf 93469629776035)) (lf 5033746499) (lf 9298154428528259072156) (lf 17249067261))) (node (node (node (lf 630801) (lf 3522861) (lf 630801) (lf 630801)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 12147990677) (lf 3473751) (lf 12147990677) (lf 12147990677)) (node (lf 855785096552431766) (lf 16644751446) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933395) (lf 68726792429613)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 69823216705583) (lf 51133398278171) (lf 141303956185273)) (node (node (lf 1026919682161262724) (lf 15704580202) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042086981) (lf 69825364451359) (lf 17248821441))) (node (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (node (lf 26941189365801) (lf 139650191573046) (lf 26941189365801) (lf 26941189365801)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 3195235) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780468) (lf 126459138850916) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 119311307415701) (lf 1957999)) (node (node (lf 10805829787) (lf 14227767301) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 51133398294605) (lf 1925339)) (node (node (lf 819750800901554310) (lf 1573009) (lf 819750800901554310) (lf 819750800901554310)) (lf 8412670172896167501956) (lf 140202699579551) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 16912621692) (lf 129204361715875) (lf 129204361715875)) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 1450129) (lf 3195205) (lf 1450129) (lf 1450129)) (node (lf 33538661834773) (lf 15705047146) (lf 33538661834773) (lf 33538661834773)) (lf 6375989319) (lf 15638257865)) (node (node (lf 32437673615379) (lf 3162479) (lf 32437673615379) (lf 32437673615379)) (lf 68723570810925) (lf 122060287959190) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 139271) (lf 123708011454621) (lf 123708011454621)) (lf 106115557105825) (lf 121510733455517) (lf 210015244632126))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 11879686309) (lf 16912449576) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 84672462880915) (lf 3211601) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638307680279) (lf 123159530176596) (lf 34638307680279) (lf 34638307680279)) (lf 53331750395977) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3416479) (lf 6241361947) (lf 6241361947)) (lf 139101174472861) (lf 15101272277) (lf 15638077617)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 53332690034767) (lf 17249067233))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (node (lf 91277957943850287122169894) (lf 102266795671606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416455883) (lf 1603340847750594596)) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171527639580724) (lf 125358956118106) (lf 171527639580724) (lf 171527639580724)) (lf 6107586627) (lf 16980484331)) (node (node (lf 8117414157133615939732) (lf 327685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732412989545260630046) (lf 12765570287955625000986) (lf 140754200363192)) (node (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 125907571876035) (lf 123710025195727) (lf 3195139))) (node (node (node (lf 1433745) (lf 3277113) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 117660227125306) (lf 12953460909) (lf 12953460909)) (lf 14027432139) (lf 1612349146651181126)) (node (node (lf 10805764245) (lf 3457381) (lf 10805764245) (lf 10805764245)) (node (lf 33539064487963) (lf 139653278580836) (lf 33539064487963) (lf 33539064487963)) (lf 118761551593620) (lf 69826438324303)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548590) (lf 68725718605853) (lf 2072701)) (node (node (lf 22542605918217) (lf 14228267092) (lf 22542605918217) (lf 22542605918217)) (lf 47834058006599) (lf 9371954918371161129118) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 12214255656) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 123709890961617)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 11363464596172608782372) (lf 116561655005256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 123709622509781) (lf 16040960177)) (node (node (lf 2885984291) (lf 1105960) (lf 2885984291) (lf 2885984291)) (lf 9445602264933595545760) (lf 139103322218701) (lf 17249067247))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 15906218149) (lf 12886376500) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 7181492323)) (node (node (lf 10182836931262867980292) (lf 3391829) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437233557518980268054) (lf 16644735060) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448521) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 3539325) (lf 6241361941) (lf 6241361941)) (lf 9298023808194401697948) (lf 136904298930377) (lf 1153052362329948336)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 69825498701911) (lf 141304224751841))) (node (node (node (lf 1679493) (lf 3473717) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 10256632915856606773254) (lf 3277149) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 138553095848026) (lf 136901614297269) (lf 136901614297269)) (lf 46734814781461) (lf 16980484325)) (node (node (lf 4228128799) (lf 12214255621) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 14967087323) (lf 1153058409375531192)) (node (node (lf 56628540153895) (lf 1187880) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 1695879) (lf 3473723) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 12416458901) (lf 3408231) (lf 12416458901) (lf 12416458901)) (node (lf 11584834534455804051498) (lf 139653412798566) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 52232641470535) (lf 13503516619794991923246)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 9371806279240076607646) (lf 68725987057741) (lf 208915598639164)) (node (node (lf 10920724719606218145828) (lf 14630920282) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687948871) (lf 53332690051153) (lf 3211535)))) (node (node (node (node (lf 73733) (lf 3211553) (lf 73733) (lf 73733)) (node (lf 7315234859) (lf 14227767336) (lf 7315234859) (lf 7315234859)) (lf 44535120437257) (lf 123709890896033)) (node (node (lf 3422740499) (lf 3490121) (lf 3422740499) (lf 3422740499)) (node (lf 11363464596172608667668) (lf 125357748158536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972619) (lf 61030211084387)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665325) (lf 123709622509769) (lf 17248936145)) (node (node (lf 87650737709102135901454371) (lf 12214919222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1597507) (lf 9298167940976811344076) (lf 17114718399))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 7181459491)) (node (node (lf 14295408787) (lf 3539285) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 123159664394326) (lf 105015642742935) (lf 105015642742935)) (lf 8265082710607389065360) (lf 59930565189677)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 9150593986187843240136) (lf 811059)) (node (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021443) (lf 52232909938767) (lf 141304224555201))) (node (node (node (lf 918828892453732484) (lf 3408183) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 129757943210180)) (node (node (lf 14429642899) (lf 3408225) (lf 14429642899) (lf 14429642899)) (node (lf 12953526453) (lf 128657893703776) (lf 12953526453) (lf 12953526453)) (lf 12544200348022960848916) (lf 16980484269)) (node (node (lf 6375596059) (lf 1572869) (lf 6375596059) (lf 6375596059)) (lf 140200686117047) (lf 53332555817045) (lf 2072763)) (node (node (lf 100617059360931) (lf 12215001142) (lf 100617059360931) (lf 100617059360931)) (lf 7822338331541218279556) (lf 122610245099727) (lf 3514795))) (node (node (node (lf 927837191354318982) (lf 3277117) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 130857454854310)) (node (node (lf 828750302433935496) (lf 3539303) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11584834533905444192282) (lf 16913465468) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540282755446358038) (lf 16040943791)) (node (node (lf 1297054836638056464) (lf 15704342533) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 141300197744829) (lf 105180088500219139439820828) (lf 16980484317)) (node (node (lf 10920724719606218129416) (lf 15302008932) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007083520195) (lf 12986944728738600452128) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2458776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0c4eb81b513b624b45ad8a071922283a64cc2df13cd325e3dd8786992b1d645074c938f7a1e1a648c6bb0ee9323e0eb8672991b1d645094c8b898a131c58b4c898d1a1ed43a74c738122023c63947cf92521f3a643c0cb0a7d2c6658c806a8f4f0244047805300a21c043d386e50e69321635a86b108c2112a641ca1319031ec44f34b5b8656279a3d3c091011e1e9c5ad4c7f8e221cda3f4c7e9009931f60da8b4c98f716ac3ca4c79878a193263bc7c713cd1f365c5864c8f971f343e54c7587e613ea639c6b90e7531c60478c4898df24d43ef84da98db0f14635c64d18d32e2426c4c6780d61bdc3fe88db1225319610182070a9e153408681130892111458b4b1b81ca2c6a451c92711450cde1d8847107c90cd619b80590669318e0d082bd054d3186317863115e61be457c4bff8eee24ac3f1893916212e4625d8bfe865f0cbc5c84c5f88ee11d432f4c5d8e0a078433f4c31881a30c262dc47d00be16643724c5988f20f7a62bc40b18aa19f428a87050e0603ac03f4c558032102c33e86830e0a079a629cadb0a422b02628cc51153a148454c4c518a4a14dc55f4c4f88f20f92626c7050e71312e046809113e627ec290862a9893014402980910dca1cea623c27304ea293c3b28a66988b1d643ae8b01120316c456a45498ef624ac3f18901122e1abc2a48742988714e43154c4186560a9261fc4030cf930f6380867c987714742884c398baa188a61bc4050a2130d6347867e98671cec12b8730913b245444e4c318e0619f2617c6b90cbd30b61a28bec985725fc35d897698530f6c2774bbf85c61d425d0c2e30e9d20de4c188371742307c5df8c2785961d425dfc5350a52259c5df896a984b1f8c46084fa983f0b2c3a74bf38ee62f2e5be892a906f260c5d0883690a71f8c47a8672906f20dc4b58c250e9e1d4460f853517e520de29487510a5220dc4a9802300420b744ab894f04e60a6c42987d910661d34011801f17952e865d08982984b0b944af4c238b6e2fb4610cb6709f52f3e49288c4906f257c5d08bdd05c61d3c06885350a76259c4b98837179d2f1659184fa916f24ec4604837916e22ec3ec87dd178a20dc4ab4bbf977e307e45d87dd11de300a5e5cbcb03f530763e1875098372d3c4744c038d1a1a4c4bd8c0312ed2216035834f0ff624444424c1987e619ba5f7c80d124e207243ec48710f92ede0128021176d1ffe18b82a28faf01ac3eb87fe906f20dc5f74c1786120be260acc070f19304e26485ad0a9d2f4645b892f11bd2f3e0128021179d2f164198023003e2f445e24c1184e6254a5e7c4e10ae6157c5e78986981f0ebc2084c0d8de61e32605c2730535302616b875290771b6402f47e18fc220ea41ac9251069301e5be88e8980b2e2c5a64c03804a008c5bb4c0187b6197a5ffc6d90e752c4e36e8b1297fb0d7c5cc4bfb961221525fccb0911712fde1f98bf58c5e19ca5f9cbbf12cd2fc61a982c297df008c00f8b5703962f125f6c5b70f212fae252873897d3101433e4be796fa23725f2c25f00fd2c7658e893897c71714377879497c30b5c3a84bdf8c0221f6244878c862b21f418a4bdd85c21d425edc92f10a52f662e6850e97af2264475c92f11d52f5634c874c97a71ba433b4815924e20525e8c68d12f6075c4a744938f22124c3c74bcf8eba25ba5e6c06b022e1fdc40bc929102d2f2e0eb868d12f52f2627d84910f192f1e3f189390f212efe0128021177d2f160fd894e97871a4c3a64bc187ba017a5dfc4c109b92ef616b82c297771f7441b46e38dc6017a5dcc2db05852ede2b984e0976b068c1094bb3925e24b25d8c7c50e992ebe28d8750975b0b6c1af82c296bf00940108b5e9757146c3a64ba98d1a1d325d3c6890ea52e963d682e10e9d2e8e292874c97431f0c4af4b9f90ba21425cec7d911ed2e6e2d5850e97330b4c1614b978a2e2e562eb850e9727178c28a485b8fc2216a5c8c32d00bd1f7e3ef88bc971f1ee43a84b8d8ca22e2e26e8b8991de245445d4b87917a2e164728858970724bc45b4b819652215a5bfc52116a92df649d893896f7158c3bb4b7987e219ba5bbc62f0ca12dd616d874e96e71a4c3a74b7185ee21c63f1887096df008c010829a96db0b6c3a84b6b880a2d7244fc7df113d2da63da874c96cf2314492893e96cb0b845b1c7c30e9d2d8631b87428b7f13242df83f709f52d7e26184dc96bb14642884b5b8e021ce2425c06b0fea1f34425826896b30cac1ce4b5785ae0b125aac7c10e992106488884096a709d4184829696a309cc16681d7053619cc4288b4f927623d25a6c3c50ca12d2e317864e96931eac29d8750968f0f7427382a906522d16193805e9687130c3a14b418a36143a59fc6630cc211ec36d805e967b198c330847b07bd2cd62528b34967718c435d86ae967324ac59bc93b12012cd6131807e966718c435a4b31856619c4597c86311f7245447d4b2d83b2076c586cb0d000d2cae05884da96531f744774b27878a1362592c1d705652c8e58e88c096431f644298298963f136458ec7e311692c5600381b716292c6e293851096331fdc3e8c04d0fa21faa3e5c7cb000d2c5e0038b15809a1f2c49387e890bb24ec42e4b138dbe017a588c3450f1d2c3e202850c961b01ac3e789290fed2c2e3fb806a96131f6c4984b0781ca1442582c0cb09dd) (ReplayFast.packedGroup 6 0x281c37287110d761cd46798ca6882b1a6420a4d238d761dca687c3590122023402780530b521f0429d862a8fb31f643b3877e99f31be433e4c7397f2136245cc92511711f6634687d9196a1d323ecc8ef18e632d468787d891db249447647d98122023c39c870114261f644778a0f0aba33162db8cf898e71a2463989fe91df1dfc3ae88ee97ff33144a048ef91de282c4f9804f00a6146c29085a891df23bc4ef8a0f14161dfc2ae8d2317fe276a693c7ad0ea12ffe3b3876b140e278c5ff876314252ffe1848bff0dd2280c4f38d258f862ea2691ca0b13ce312e3e18bdc91df282c1ac88ef0bea1f0462548ef93e6282c027805311de16a260ec2db183933ce67987729137249444d4d218a322c3a68fc0cb0549347609985fc9a2318dc3748cb09a1f1d743bf48679116219a662c8fb0cdd32ee4978d0e8eff1dfc5054c8187e631fe27d866f132723ec46344158122022c4c98071087e11041e684148d9f024404786e70dd21cdc3678a068eff34446468d1d1a2232043c4875b0efe0244047806f00e22ea463f47858122023c03780710f0a331439d4c9d811e023419f8c9d19760e6a64ec08f011a327268ec7b51a21346e665878c9a33249446284fa9a2f024404786b90d761cd437c8a069a230d64640804f00a6344268ac33f0581344e344867e9a23024404685a518ee18aa687c92d0ee5343634a8c009a171b5c048808f0f6a2e16349873a917b22f45c282989a130edc26c4c819902341629d8a0a96b3023c04682e116b1340e34a873a8ff31fe40354cef8d0e197a640c04f00a6168429a8a0a97cf01ac3fd8911104605fa47ac6e70e6d238e5f385fc8fc7239447147db811a022c171853519f91e8e30285fc8ef31ae433045eb86061dda2f0c3090eed0d666818c810bd6340c2f089f30aba0d644f34605916e23721acca0f0122023c046860513be0d6416f839b073a1e8c18187390e6e1ae43bc892b0fc623d4505868d0d261a6450189ff13ae27ac0eb8bf686b3283c048808f011a014402789db1a0a1e8c1ac87390e6e278c19d86b906120e743bd89310fb6282c476874b19de275a682c08f011a01440278d050731341e50386fb0e6d1816047808d00a2013c1af8605073534163b2833a8c0b0e643b282d3067517ae2f0860500e201b42c685930bd5340e2f0860500e201b42f885830be5340617287508bc318142f08d01175e282a680c8c1141533e6048808f19f133fe3178c8e99e72d3c49545e18bc201c40368cf299fb032c0844cfb97961dda67cc73b0e721ae43738cf78ee633d65e5878c99e718242ab85ee91df146c4778cb50ea133c61a989e299df0244047874d0d1a1cdc3498a030d72336c4ff4ced9766237a675c08d01160394674c2dd020d339e31b866e99cb042c2a74cdd81623372671c83511c1338606282a899bf039461d4cdd876e13ba66dc1b51695178602985e1009e175c3ac85a48c0b014c02786050aae168266cc529177d1e16048808f0e721e1439a4cd78d1a1ce266ac6b90c99333626c8b4f116932f6048808b080a1a44292843e9963075c3384605996227bc30286090b9a27dc2618a0b0ea21d345d48ccd13b61a4c4eb8a0313fe18bc0da869913d62d3447487e3122e1d0c1398cbc99a709cc5cec1d70e8619c45ce891899a30acc667c93f10c324944304ccd97ba279a665c93f11f3249447c4cc9836a0a5c5c08b4c998f250c3ef84d8998b1b3c3884cc381ca0b640834cc18dae198265fc8c3125e246265cc1d713ad2c8e26083f3078a13ec59184d8996301c40368053009e155c2d387590be52f165e28cb2989306d45bb49398bd61d8c2f848ef85b6279a460c2e513cd1f76048808f0df61b3c39b474998e61d24321808f0f521d6462447498e921f6629d89fa8e93284c5038c730fb218c43218091011e16dc65c864f11d21f8c460891712721f7439c87490dce27ac298874f13de130465f47dd8122023c02980510f6a1e3437286e70e691d2650386310fb231cc50985b71972193c47787dd10ae23a43f189390122023c04687390dce1e5419f874f13ce0b2c3a482e107321d044ed8303052d31ce3ec8a070c6232c4509869918e627ac32788e90fc623d46534cb18e8a1f6450386310eb2283c35d864f11d21f8c47a8699196227aa657c4c109b12e7e5cf82b498e7281c048808f00e201bc35c8cb90e8a1a3463f47a78f5223d43ac8cb08e93190c3ec8a070c62024404787490e9631cc39c864f0dce23a43f188c111ea245c49c8cbf14261e9c6574cbf8b6e1d0c3ca84ff055e32f64f38cbb85b6277a65cc6bb141e1ed46394cb78e7632d63e189e69967130426d4cb180a6014432186e5140e18c4048808f18921cdc34686e7195f30645014ca78d1a329c5014cad83c61a12655c1e30d0532a6318864e98f331e41e28b8a994f0fcc652c6e90cdd328e2db878c96b713042b98b5b09b51f663ec89e696b72fe43bd47d994161f6417089d7036a276a3ecca0b16c6282c4eb81b513b6190c047808d00a601443a2839d07360cac372868d14161d144eb8b5b0fb223dc50386310122023c038806f14061cdc37387110ce20d7c0eb89de96132c244764ca185ae0a8a64fc3f30ce5327619f834507320c744f14c998dd219c25adc9d716b606d464c89da99370f0c3264b5b93ae06d44ed81a90546)) (q (ReplayFast.packedGroup 6 0x2bba4e7cafd13862bba4e5cb1f138f1aec32649c38c6219324dfc02b1a7126ee1a28790936f2bbc5188af719fe299a4d9c0790be117b60158029054d17a62f6807b0bd126be0458040933f29744c48a329247248c4cf8772935713bc0a584ea934703a4161499f8eea0c245208563147d24ee00a893a9337016c0914997807a00ec3424925834624924c4c1b516a524ee062892f854e0a9411a81c49247248c3b949298d221d4a493c6970ea5249611681c2924729cc2b18a70924306cc5a5401b92da006a48fc969124124764ac891e9237262448e491792ea246a48ac985122d24464c6891491cf260448848e592ca239a46dc95511c9234e4be88da919f25e446948cd92a2233a444c95d119901fe4b88888806f009c01b4041804e010200fc083005e007a009c01300fd0046008807e801f003c03f401b9366006a490c9af0035247e4cf801a923b273c00d491b9376006a48bc9cb003524564e9801a9223271c00d48e79356006a472c99b0035236e4e1801a91a726fc00d48cf932e006a466c9a3003522264db801a80eb01d400d407380e6006a01ec03d003500ee01d801a806f00dc00d407780ee006a01cc03900350136444804c800f2224003480b9112202a035c8db00d5209646d88248fdf24443f747d592221f52454c91111511f4e49187d290db248c436482d924620b2408c9231021201e49188068fcf248c3f3464192521902452c929114920fe494883e900b24a44024883924e220a41ec92710792036493880c9053249441448c9925e34d2445c92f119d21ce4978872904f24ec41347f392761fca43dc93b119908ae445822a8ff7222c3fd40a79116029a424c88b10f5211e47288d2908b239446447fd922a1ff20cfc915033d1d0e49087429057247c3a1482992361d0a413c9170e85200648e87428c83239c320424f9092093a115c84704551ff6422822a833f20a40cf47fb9056067a3f9c827033d029e40080a680d71ff403547ef8ff601aa026c7f300991fb63f6804c8fab1fbc02640078faa001a3e9c7d3000d2d0e3188b42968f00b45a3490f8c5e243a62bc01318ad31560098c54965b00cc5964d45807a35125e9c63717a5350e01e8d4287f70b6469e40d980620362134c08704d105fe042817e8173008405c41b9804606e206bc03101ad077601981dc87f300d41fc43c9806a0fea01fc0250791007e00f803e8967022425944b1811212c205bc021016d360617087fe96b31ee45ac4d37812234da675c52919d5303e01e8c0e98b300b462c4c4f805a313a207c03d081d104e01e8412882300f420843e3805a0f8a020c037008112fe04884be819f00a40674271811e09c259ac03d166907ae01d81ea83cf00ec0f340ed807203b21efc02d07bd072601581c8832702340c941e9807607a21f2c02d07c90f8601683e087cf00b41f341c5805607120e3c02b038d070e01581c288b311c422c4337805a0cda6bfc40d0d092d860c88628923324bc48c8b609afb1ccc24d873a920f24544834855924a21526b8c5c11559240e49789028fef04ec1cb47eb9aea1bbc03587f712521fac6b886c30d8201326bdc4c9155535e625d86289aef1b44369805e8feb1fd40354ce787e6339a6bac5791ae70c443bb4d718eea1dcc188830f0aee01326b7c24d04960aca6b6c34d1ad716f43c84d69826e0a623f8c04d11b61fc26b3c5c11acb132427d4d638e7a19326b0c563155911de39984770e71357e0c783989abb18bc55847cf8f9e001a457c0b10531223e4578929111d23162648925118a13fa6adc6e707d219f26acc5630ee524b6497892d0ee9355e29e87529aab16c46a9c6e90f19115622a83b49aa313245564d4f8f8e12f439c4d4d87b2197a41dc6db1075224e49388929a9709ec1a282f89a93078c164437182ea05e45a0436f86e201e41b74d1d926223842bc8d1d0eed351e1a685cb0f2135162078497094a1cd26a1c367166935062ce859b00bd16662cb859900bd16d62da8601090a13ea69fc17906e534f61ae80e1058534ee3b1876b14fd2cf659e8d39805a198a69bc477097d31b63178c6c98d7130c6354d3592321d0a699c3c5153534c63498a8a9a5f18dc5984bd797ae1092696c1d700a619ba5f2c03b17c934ae014802d09dd34a66858a809a1f29b45358a711a17130c5934cf38a4a2f52662c1b5197f0f143a449a7934e01fa65bc27504e6293a653c51b09d92d0e1e28b430c9a2ca448e4b69836a281c66d4b2f939601fa58fc62f0c622bc23fac9270fe9281e5c0829688b30ec422c490f8cde306c32648ef8e8632fc27d47dd805200b427847d9924e243a3d3c06b01ae1fec48888128f0b09d414b474989b22e2432846e5932613ea029cb2f0565014602888ef1a161ed44ff86e50fba1d2402946e58efe01442c689ef1a1627fc3da88ef0b0e27ec3ec8a030aba284c3c285b70d322c8c4f540538efe01442c689ef1a1627fc47784c10aba2da434c89eb078a2c7c3d340518efe343c2c189fb11de157402880530d2627fc3b3874880a7283c3b18a13196a3312028c77f1a1e1f64477855d00a21a4c0298a13082b1ea43a640538aba1dfc47787d91a1e160c4fd80510d26280c5078091011e32dc35c86cd140e1ba45f98ca280a313d420a89eb141e280c048808f00de0144038805313fe18bc3b187671426) (q (ReplayFast.packedGroup 6 0xeac24284db09b202cc20c84631bad1ff66ce87fd1b562c043c8893f127a250c45c8bcf0fc62b8456a8aeb158e132427d84ff156e222c5af855f09b6153426c85f90bfa04c404a83a708be0f140448035114e377c50a895b84ea23223fecd9d14e629b453f895b134229d451a8a7114de157c3c887fd098624fc5c1888b179e343c6578cb30a9e153420b83bf016a02cc6f04dab9b3a36ac55d8ab1155a2aac51d8ab90f22132413a893f1bb620a26d5cd9d1b562b045658a21157a28f455f8791036a130c2af8dc3127936ae2608dab15b22b3c51f8ad70f2209d449f8dbf105136ae2608dab12ee26f456d8a4315de157c13a8791127e24f44a188b9179e20a444587e309b232cc27d83ab0a9a17e422f8419016637626d5c4c11b56293450a8a4112a626644ec87910abe24fc49e894311722f3c44587e309b232cc27d84ff0a9a17f41e283c7077e04c404a88a69b5736ac3c88ae51b6628c26d5c275098224fc49e88b9179e20a44458b5f09f636ac2af854d0916371a6d5cdcf15c510766d5841d1bcb1d6455c8a7d15ae2b8c5258ac9145e2bb42d68db29bc721ec59b8c650d6110766ce841d14e629b453f895b1342278453a8a3514e229bc2af84c30ffa2e0c4458d0f09b232cc2a7854d082e0efc05a80b31bc2211445b894311ba1e443c685fd02ae12341268da59b4a04526f0c4fb09fe377c0ad88c9022a09dc3e988188ffb29b45398a710986157c4f089a11186237c49e84fb09fe17e42fe87910f1a12140aa824d0fae1fbc459881b0ffa153c46888b91a1e136420b83c709611ff60aa809d0252045227ec10d0222230c46f85f90bfa05f422e848302fe2fbc40e881f09fa0e5c1cd88a30fea1f441d3830304ca113410286bf0ff9377616e874e883b367420e8a4d147628545208a4312a626644ec8a3f147a157c2618ddd1706222c26c854f0a9a0f141e383bf0222043408988a709f621144a187910f1a0d1c179848d1616232431a87ce914f23ac2458ddf11920a043e98dc9114e1fb422686bf1241377e31786351b91377651d8a3d0986230c49e84ff137619260688a33177228da20ec2751b3a107455d8ab115562ae45418aad099219244648ddb8c6237163ad8ab49b53122c6e4844d0786118432a4649955a1324461893d09fe26ec0688bb914a9107613a8d9d083a25dc4de89fd15b62bbc5608acf0abe13243248b831116232426c8cb30a9e15341d280b30222117c6d484fb1b8a37662458dd7807e223444987cb0c760f226d4c845116e250c46e8da90f21371627d84ff091610642fc88dd16fa1e444dd8c1f868e1e9a324c4c90abe27f44de88c311be24f427f85fd0f2205546d4441d84ea367420e84c31b8a289451889d5129e26542af8dd71706232426c862f078a19245148a1d1b7a1a4460f4dd79442130c4618dd5927a13fc4dd80d1142e2ee450d4dd393763746464893c9b8b130c6ce8dc51b662b945718a891b9e230c49e84ff137603445dc8a5a9b9f09d446486311b971d6c56f4db3898609d42af8dcb1186237c27d84ff0bf217f4242883702aa36cc1668bef0a9e234445c8dc710512fbe0aa810d022605fc5f780d69b6702242428035036a130c6e786330c6a371c45a88bf10f6216c2a7854d0f0a0434089845d1b65371e31a86330c5e00d426c8cb3078a02cc6e34dcf811206d4261827510521d0c468885b0a9e15343c2810d08ba0c146e6c17f0faa208a6e5c55f098609d45c1888b11922d7c26c8cb30a9e153431786330c6a18c41e283c7016a02cc0888dc909f622dc46e85f90bfa120c454c17f089a22a44114dc9806a122c6e3c3c9000e22526e2c1b509862b2c4f889b1157e157c6e188df127a1e441a48da9868e36a26e1c9b113e225ac13a8b83119236f426c862f05960f145618a991b831a443a7441d84ea367456c8acd14462b5c55e84c1083a0b2c3a787510a7a2a6c6e088c309f60fcc3468ad09b8323246dfc63112e31d6c569441d950e13040da89f712e227d44da896f1b7a20cc46188df127a13ec27f89bb0f221e340688a5906920d1c24882db0fae0b1c45981cb03ee07ec132839b072a05f4197860108b610742584dbd84ea2e0c5ed88c905361e143198635016a02cc18287cb0fd215c46ddc3c709b136ae6d5875915fd36e63e988a69b6f28fc2d68a3c9b6b2abc55685ad155536ae6ce8dab1601368e3198da29b670c1458b4dab956e260c57089c914122bac56a8a7b158e29242af84c304ea36ac6d8c93f127a250c45c882911161f8c26d86330c6a36be2a785fd012e04ac3e581111b5b20740bf4dab84ea130c2af87910f1a0d241a38da911c2237c45c8bcf1052222c26d84fb0c6618d42a7809709222c326d4c4c30abe17e42fe887d0fde208c0bf81290262153c26d8da7917223426d2c8171615368e31a8b0c9b43132427f4d9d9b3a367c56685c1157d367e2d885b7157936765728acb0b5a2b62622cc4515c1366e13d82b29b3313bc1d785109b2f2b842b18ad49b2b033419482a49b27298435d8a5c9b232b942b18ad89b1f20ec02f83dd0cc9363612e8261034d362e0f086849b13298c53d89bb1601361e34a865e9b0b1a3c33e449f8946127c1da405580ae01542d287dc9b0700f401c8510993318dc64c4d3999fe29a269ac34514a133fe4dd8a50939f273c4e9cafd0d76) (ReplayFast.packedGroup 6 0xd2417c8307060a1fa44dfc5611a4110764df841d12861f8c49e8873127e23e413a8a2d15aa333c6f88a630dd218dc7038c990cde07540e883e91c5603945ae4e2b899e260c4e484d10fa61f2c6e78275154a1b5c1f887f911460d2417c8303060e0c143c387e90aba348625785f8937f381457989bf16d734845b58be9094e05dc2f749bf94162a444df86d71862197c62f83dd0e760cbc1378d410f0d38a6331865f1c4f08dc0e14c5f98be12fa712c2d91c4703941614e21860a06c414b4e1f912622326f9c1cd0a362f0a451c4d1099e0444586480b91461fa20e6cd9d039a190c6f9880b15722b5c5718a4b139a261c5648b030abe09d46d589bb14ca2a4c57f8e118d262dd26d5c4c1127e250c45c8bcf1b5620a2687c9bb1c222992405c80b1602202c563880b149236744058e1f0eb62b5457082750c8613246878e211c0e2be2710c4c913761e343738af31c42157c36b87310cbe12ac1db85f917a21362710ca5515061b5c399867f0cc209bc0f181c29c3f292456a8275099238147038df09a1f132449f894311722f3c41487e309f613fc01a8837156e157c6874e058d0e2bca405c80b0d261d3c6f7c2e5152936be43a88d118ca0bda405cd9d10162aac4b589b1157a28f455f84c304ea157c3ad8ac51bde24fc49e8943117220a444587e309b618f431f8dae9bdf37bc542480b8c863674349875b1c0a291c51d8a41147e13042af8e1b127e24f44a188b9179e222c3f184db09b213ec27f854d0a9e17e404a83a1088a043420c803f016e202c4484e1b937628cc5ba8a369c0b09d43ad8d9d1c3613247028adf1c0e2b743a78e1d127e21845e784fb07d21a0c0e582cb05ba0b9452d8d351b3538764dd8a5b16ea2a2270dce190e9d371e6e38a869c330b945434e0584ea1d6c6ce84c91c0a381c5158ccf14c22dd45474e1589561082702c6431b3a38647028dd78a7a375a702c4c912f638547028c209c330ba470c884512861d3c17282dd1a713866264864309f613fc1f488371c0a37f4341874f04c20b7470bc1e70032068459e4e05806a09d4559855f1c0a38564dd8a5f16ea2a32702c93f128622e441487e31a1d37ce0e68e051be5384e6678a649c0b1a4c7024e1196ea2a4a667c9bb068a0b340eb8ccf1b35383e1a28b249c1b192452b4e0b822e02e440388189c130d1415a4e078c6e1ba4464893d0f19381629a874c9c0712942074e0185ca1d5a6ffc75b15e137f6344867c9bf31a4c3304df3839a2bfc5248b01158e28b46ce8df31bf210726fdc6d70cbd37e639e8df10c6e2bcc548893f179e218413a84fb09fe03446fd868707d22bcc34181cb1bf232ac53182cd056537e61f48df915e537ee1f4833f068a298c6a486871bf319f436b87030cc2197c0e183db07ba09bc25f873a9bef1a1c33e4df384ea37cc46484c915a937ce49e841d8f1a1b9c6f886e915e61b5c343865f0e6219f41ed83dd092e12fa0e6c2e9083a07345758ddb1515379e4dd878d14ba2a2c16d875b0e9e2ba4374868d15cd0736174841d039a2bfc5638a491b3a2b846f98de715a937d61a483471631379e5808a2d09a606d44c182750992232449e87911056211c422882710a223746f388ee9be718c46f8c75b15f1379e6f384fe839b36740e68ddb150937be4dd878d14ae1ba416d8de5158507360e68ddb150d371e4dd878d14b21ba416d8de515a1370e13d8dd0839b13246e18dc7039937ae6ed8a369bab376c54a4dc785d2376c1b78d6f8a6a192616e8750839b13240e68a4d149635bc6e38bed127e2f3c41484ff04f619226e3c345146628dc16d875b0e9e291c6d4893f179e13fc6dcc0d1058536a63c686e90d1a29126b7c63117731d6c52344fd82262c5a0e6c4c904ea07345188a2f09fa20ac46488451ba913f6318824f8eb628aa0e6c275099206d427e8bb9039a2c0c5f6893f1b5220a20e6c275099236e4413882b119220a447788dd108a211c42f893d10ea00d46e785f90bfa13fc2a7854d0f22121422e817d02aa2a5441b810d02260e9c6e38c6505ee0c0c182839707321fa416582db04ca1fd43e58a671ade07341274db9836a18c46d487911b8d36a631886350c6618bc264893f127a23b45e7888b09f613fc2a7854d006a20dc0898db91b512ee613a84c909a637ac413882b119223744288845127a373c27f8791177137ae6f58ded9bb62a4a6f5c6311bb637826f4c7cf101e035a6edc5351a0113f60da82750992134c6ed88271056232440088ef11ba21444228847127a00d46e784ff106e379c54a8bb91b9e06d4264854f0a9a0bb43c282cb059a13f25dcca95106e03440da82750aca15845dc8a67059a034c3c2829b01720c1440387ec9bcf05846e78035068e1e3424887ef0fea20244118de70a9e17f4086817e9bcf09d42b285610fd20c1414e80950171376e3178ddb16062bd41a28a9314ca0b6c6f2c68d0e9d376e3188dc70c6218bc6ed8de18eb62a3a6edcdd905b61d3c3ad868d15e137661a2875b14c1244e48986f69baf1a443a64dcf811202143004dc78eb62bf26e1cae515c6290413a8a890eb62b7c31888c911de24f43fe89bb14b51ff616d87510e9e14c454e83f30d1a2b7220ec41d067e37943fe4db395b62b042d68ace93ef27dc009800f002201fa6d5c7e309f6343e45385f8934300fc0038890914f)))) (q (q (ReplayFast.packedGroup 6 0xd1c1d58aed092219ac72d4dbd945e36f457f4b9b90be24f415a879101a22e6a6dec305060e0c0c4c38a0d139a09d46678ac90b6e13047348791127e24f44308bcf105236f427f84fb15da36ac1d586930ae22dd43f48a650566073c06987ca9cd3333c56484c105ca261c50689cd067e0d141ca839714ca09943248b7501ea1a4c1638aed039636f441981f69ccf1d740e64e6589822b2a731c8bd196539864138e5f91d2193a61bc527186d39760f1840d1c35396e3eb87f9112a204406b80b307920f1426e4e598106021c0ff4e5785b20e5272ac3c509b21cf45a642418482092c0fb43bd898a0ef426c4e5390fa17e2675c9df19d627ca728cccf1589393e1e286549c9b18c45624e4b878a13824b6cccf12d939266678ac09c8f14a43244e458dae25e2721c4c50c7a20a271fc4c109fd38ae26088289c4f09d418380b5053136a60e68da91c431d7457f4e1d82da0e6270dc013001e00ea70cc29902560be2709c6b108c21ad26ffc6630cbe06847134dfb902e20fc10482fd012e045a6f8c6cd1bd91b5636a86649bdf20ec6f6c6870cc136c60da86549b5307343ae8da8979b18bc5e64d0f8d26343a6d4cded15712f363468af496d7091c5e6441d865e2a0a115c0971c1507360e6841d045629345258b6b14912ee62028b1a96d728ec5208a3f0abe130c5b58a431b62290451f85b11c3636a45dc4db1927e22e426c83b70d2637ea5b5c55f098616c44cc895316d609ec5198db10f220bcc51b854f05b623443a888b90a4a13641e28a389b630a0c140855f098624fc49e89431172222c3f184d90a9a17e41df83c7078a120c3e588ad915a12c25b5c5b11332254c6d889bb14662dac51b4db18abe130c6d8422b84562b8411581cd199e2a22127c6931c3908ae0e6822b049e2c026dec1b51b79093e2948def0ea108ae20e81cd0456093a6f0c2751c412f0e14d82678e7a135c328422b84562ae456b8aff0b62099c4dd8a6515262dae16d8de084cf16c42af84c3130e273413a893f127a250c414888b0fc615342a7810d022604442948b6b17862bb2115c22b04ce16c456a85b10a5238643a84d8997020a6a133c791067e0ba41338d891c4a2a42133c2e90a52099a4b8c8b909b1099e3a8864905ca34e2115c93d111624fc13a8971156e260c4e48a0915aa130c2af85b11052153c2a6810d022604446f883ad127a222c4a28c650c7e111422386a50f9e1f2c3f48b0b060a06c4133822a96d70eb431886350f9e001c40f88ab02fe17fc22e8483089925c64b885b116d525c64b88b6b955a2dac5678de78a522f0a6dfc4c5098e1f2a5b5c2751b7e2daa667c5291a012dae0da893f11da24f44648b6b0a4a2d3454d4b6b90aa23b43a882cb0ca2135c14d497192e214a43a687510c920b945b58ccf14a12dae5458689151925c64b88b6b0596378629487509b8b130c2af8b2696d706d413a8b6b0a5218bc49f885504ea2dbc49e87511b8a0b9439e89e5134a36f26e2cba915652dae49e88c9098637124b8c93d04ea18c446484c30a522a0c3a6875105b62954667868d1565093e5178a2d144616c450f855f0986093c4ca894f13aa09d47038a2912e224fc49e882910e6222c719863f18ca153c2a6810d0226044422284470fa61fb43fc8305068e0bda4b8c9bb142e1a345ba8a1a883b073420e897115c62b6c5208ae10a361d446e582cb0a3609d451281b515ca18c471d885f127a2a2416d8a5b13760d1415a85ab01a22d024b8c1cd1c7a25c45258a3f177228545b58a489bb30b641604baf89a21f4a5b5c5b10a361d445d58da9059624fc4308a3705b628cc1a28d9b03ae2ea452249719c7a10740e68b6b175e25c45768dc78eb62ba24b8cdc70b6225c456b4dc79b8e378457f8dd915e937866f88dff1bb3146c5d44dc7999e371c57f8a9314ca146c5b64dc79be218bc0da82750a361d441658e3b127a1e446ec82db1bc12ebe5b5824f145d2dae71e841d039a2dac5138a230b6228b428d8751175e2ea45144baf8596146c31882750dd21e3449f886111f219bc1f4851101a2382450b82db14352dae71e841d039a2dac56b85b115262bfc28d8ba90ea22bd416d8e1296d709d45b585ab0b622b3c56a8631036a146c286875107d20b2c71d88f7194a2ea45684b6b9bce38ac49e878d0dd22ebc6798b6b15e52ebe3c686e90dde1e441a38349137606d43188baf10ae2144594887b0c9e194435e86bf0d4200941db8e3f0a3613ac2ae8dc70aa22ea40868d999402270458c4baf975e1e3437389bb04ea0a6c0588e3f0a36329c69584ef0b3a166c0288d4107c20ebc6cc850d02ee17bc24c8ba916261cdc1378a8c9c57379c7158baf85960b345d78e3f9522298c28e80e51c6e144425183fb0bdd38ae0da863104ea38fa6f3cacf15d6146c6f3874d127e24f44a188f910e61f8c7158699153d38ae7158ba915cd38ae4fe89bd12ee09d47158e069c8306d471d4b6b8d1e2daa71fc51d1c7538f66ea8b009c7723ac5ed865119ba0a6a71cc0b109dd37ce3f68807017110766f9841d15c138de28e8e3581ca143a20ec41d1be624046f98b009c6718f426788c89c6305fc3014e2f83aa0744586441d9be610745804e2d8a3a13aa20ecdf315c237cc0e68aff083a2922715c4cf09a218dc3748275193219bc0ea81d107e21f4c45187cb0ff2) (ReplayFast.packedGroup 6 0x1e32739ce731392260c2f0857706121dd46ba85411d153a461ed84ea9d1f1e146f08e8d83562c5a745c5b710ea0d1c1a482751cda20943e88de1043e214417e88b7022e3a26266809d09fd39ce5638345067e3a2473989a51c4a2672744c95f1c4a255a743c3d509d53a1613a8de105321f5404b881b022d39ce1a28a6306920d1c49f8e731d071e34740c7eb1cfb1d9c57c4825927e238440f8825161539ce2d58e37156d39b649f88e1103620543f7881d0b76209643e817f0c011de62a08275039a0c243bc8ae5131627445088a310ae61784498892b126a22e45e788710fc621041668b01152a333c56584c1195e32cc6e08829074a02d441282f905ee06743e98819022e16e40a985fc904b20940b2886982ae17f2412ccb3016a32bc1d28dc1098209d4412824505fa045c40c881510221f4c40e80d70c6a05fc28088a70c0520961a88887104a01ac0bf85b4908315cc2f0893110aa22e450889d1131609d418487851c4e378414c8989160206a40d580b315de379c56584c1195e20a41db83a50cc61f2c34b87e907822aa23bcc275039a0c24434884112e627e4570877900ce2a246678abf0982172c74087908ef32b84512854104ea0c2473e877905962a246678abf098239cc3c7893f127a20a45d988730eea0bdc3538e6c9ce71bd46f28adc8ef327e44b9827506121de4739878e8ef309d418486f5048e2b7417b868d10ea212442a89370f0a26243ba81a90ef22b6a73ecae1144a27e44b9854104ea0c245448ccf157e130473e8e81927e24f44148bb310e617843ba82f70af615f4353819d043e1fc442182089cfb26e44b989f91cfa2a241668a5b06121e3c24987ef00d61fd440d8843009217843ba857b0afa1fa43638e7f9c222b6a024c275126224ac42a882910e20be417b819d0d5a082402481b1022e02cc14e4e7d84ea0c2473c84931ce724fc49e8855176621cc7138de10bc20be42bd8e73102a1fa273cc27506121fbc3fa881b1cf217843ba857b0afa1fa473dcde1043e2dc44284e7984ea24c4495885510e239cc17c4e6d8ece2b7a420c275061215cc2f0892b10e22df417c82f70f1e1e4412388411ce939a673b8a84908315cc2f0892b16fa1e442dd85bd0f1e0c2413a887105ee091c17c89350fc624c442a88b9176615045db8dc1108227544ca87ef1616206c08b80b5053a136c0cb8858908322e43c885bb0b7a16ac3c7824717da215413a8841059a39b47348a509cdf02d414e4e6d9b8215047368e7713e21fbc585881b1cdd39de2948e349cdb269466789b0908322e46e087910b7a16ac3c7824717da21542a082750f0a389c6f08e730356206440d8e6d108214a41048b9b0a1e390c072899d0fa539d62dd85bd145a39c62a08e709ce709d471382990166045a738c5730bc224c442a88b904ea0c245db89c914122c2c40b8dc11cdf045c05a8e67853a136c72ac1ab10b1370626380b309b521a60e68349068a0d1c7338869144a2a246678dc09c9323ec4004dc1957e13045448a5b05b627e44b989b904ea0c247088adb036a37042bd857d1c9224c442a8bcf10520a7431a863301661f3c4078b0b01ae172427f4e49957e27e44b989b90eea1b1c3f487f5151219245ba853d0d1a2a7456e83ef179937060da82750bc224c447688b9105239543178a9d1b822b72610c62f19912f262e48bc8979b17246108c0c90d30d1c1a28349061215cc2f08931125624d445c8855179e2df43f18bcd1c9226544ea83bd0fea21a41684e4994360d144ca894f13aa0d1c1a482750f0a389c14c80b316fa39240d781b705252f362b985e1126a1f8c4958b7d126221541a3834904ea0c245e68d351ce206d414e80b312be26944f288ed077a39bc5854e719a6237723aac6990ea939ae36386c5162d2f362b985e1126222e41848bb712562df449a87e3077a24c45e78855117223b41a282751c9206d472a829d016639ac2db84c109fe373c0188bcc9cdf343c13388289cd7333c706853d1531392672485b7098213fc2fc84fb104e00c44534e499cd61a4c7244e0d999e3832736c9b113e20a4a735cb751cd3333c52b4e67945a2b841a3834506920cfc3b782e90ae61784495893516fa1f8c6d482cb139228245488a631ca612262fe878d0bf205f4244839707361fd4118881d0676049c0bf4e53867e16dc7118ac69b5315cc2f089350fc624ac5be893110aa22e41a3834904ea0c243c28e271bc22dbc14c81ab01662724504829385260ef62dd8e5285271fd41de8b0a839b07341498da89cb71a3c5f44dbd8c5e2d326d4c75d14950ef63f483bd0f9d343e31a86330f9d307e2db8e3e85270734149875d15c52dce3748ade852736a473382931605216626284c70f9d0eae0d28210852728bc42c82cb059a2bfc549829314ca28344e68275199e0eac3a88b75159214f42db84c1154e1a4c57681b5053a02cc5b988c3127a13ec27f83ef17da2f361a48c1e96e72f344644293945e216457f82cd14ca2a4c1658293141a273413a8ccf0ea22dd4564853d0b6e1304553869315da0f1426e88b5116e2df441384fb09fe2fb43c686310c5e0fbc0b0834718cd21665498a2f15fe0b9442c81b516e62bb242cc8591b7a1e1242ccaff075721643ef885116fa22dc50689cd04ea333c56485b709822fb427d8c2d09fe343c3c688270692)) (q (ReplayFast.packedGroup 6 0x2b822bfc57f0faa235a0eec7790a8207340ee8601143e17dc1658b9f14591fae00888cc8bef253c4ea8275061220d42fb8791127e24f442a8bb310e61e1414c85e105f20bdc10d8197012e15dc3f687f10faa20b4421881b0372045c6488067041117de41a899513aa09d418485bd0b7617dc498892b10aa21c45be829905f20bdc3c7809716d517de2db8a210b5609d418485e10aba17dc516851b194e2eac275850d01620edc1f4842f0532287442b889d0841180613a83090c021fac16582cd1c1a1e4449f893d10aa2f3c43982f905ee2ecc13a83090bc235d43ba8577043e2e7c485c54114c6260c4e48a0915221fb43ea880710362cbc4858ac6965f282c71b8e230bc6177c1ad8b2e9c33004448a4e0d96422e7e29a875096433a6c53147eb8c02150413a8309106a34847368001906a09d418485e10eea15dc3f580010f2224fc49e894310aa21cc3f18b6f05320be404b8dcf1be500062f0855d04ea0c242db8e0d173e00044ee89f10a36329c5cd80b116412e7e41b8b6f173e255a000c5bd06121dd43f585e10aee20d413a880d0faa0004018899d10360ad408b885f10e60be2706c5b70b56383470c8e3713e138662db85ab106a203471b89b0906b09d418488349a43150413a83091cda150413a83090bc21dd42bb87eb141238644c18d209cdb24c4495885510e22df414c82f90f22025c2de8e0a9c331e4449f893d10aa21cc5b7829905f21f5404b88090171383671b896a9a43272440646018a8209d4184896713da26b455b8601059a29545418ccf155616dc5f6893f127a21545e78bb310e617846ba877505f215dc70687e90faa1fb440a880912173a2405c8117053a056c0d5850309fe0ea43e948359aea24c4495885510e23862412c529173520362dd85bd04ea0c242f087750aee1fac3e887f11616242c406878f127e24f442a88731d0a0be2406c27506121bc412382f70d9221d442a89888fd709d473d460193da259c13a83090c0216dc5f6893f127a21545e78bb31bc20a642f08d75012a15dc6f946019556333c54141dd8ef2077450f8a1b1bb628b22dac5771a411216407882516162f3c24880a18a0613ec05080d683bb1de40e6883503ba35bc6ed8d3483bb07741658a83199e2aac2db8a8313da259c1a2866d068e0d2419f827506121dbc1748485126224ac49a8855179e2df43f1878d091215dc2bc84af03620a7404a80b9100620343fa80d70922140a04ac095099a13fa257c7d1095e2c2a242c5b715060d1452a89ed12ce19b41a38349061217846ba87750aee38343e8880f103e2094585817f179e1fac4a187e30c0216d424284cd01ae140a3f5c9ed12ce1e343f58e6c9c1b1b1c6fdce1115612f7e137873a909f1ba45794835839a0ba43bc81dd156e0d145318e9b152228244e4898305960d1c1a4833f04ea0c243b7864110aa226c5e7882f125624d45be87e3091215742bb8579109e10a655b8429036a0a7405884ec905f2adc3208bcf113621541a28a631d360d1c1a4833f04ea0c242f08d750eea15742bb883511ba2df4417878c906b28244e48983156e20d4427c533154a213c40287d11d2a06c414e484f903e2c2c0bf84ad0c0120d650489c913060b2c7118ac7085206d4363829d0fa21f5440f8b0b101205fc05c84cd0b6910a655b8a091392260c5758e991d2202c42758aa5053a0edc0d881f30fa210a42568b0a905f28244e48983068e0d247404641868a298c74d8a091392260c1a38349126224fc74141dd9ce607744f28ddb13d907763208855061209d414c83450a822f7c49a87e30cda07742bc81310bfa16ac2db8e970a6a19247068d3483bb2f7c49a87e312562df443888551bc209d45b78347068a0d240ee84af8b760ef443e85771b9a18020eec30910aa1e140d58275053237845b788350fde01ac3fc8b0b1012208c417884f0fce1f446fd80b902fe15dc04d8603105212bc31b8269003e07725efc30910aa1e140d58275053237845b78347069217846ba87750aee3a143f487d10faa20f440f880902fe02e4000809b0fea20a42dd8e8b05fa21e442487e3128a2f7a745c6a7041139b63b38ab48c831904336c9a51bb626b2320c5411d26215c5dd8851126217842bb83090eea35d449f8875068e0d247368e9f104a1e3474586411bb6257a320c5e10aee0c243ba8d75068e0d2413a87d10fd606c410f86c704460bf408b80a50006001441386410cda07da745c54112ce2a0c7458ccf15553a7e1a383490b7616dc5858e9f0fa21b0c3b38e51151d3a7e4af8ccf12d53a5e52a8e7715553a4e49885e10aee157418487751aea24fc43a8347069209d45b787851bc20a647498e8503561fa405889ad05fa20f4653820913621a8c6514e73941239cc4988855126a1f8c4958b7d179e3a5a74ec0e502093a5e184827505320d145318a911d2e15e409885fd05b2394a74bcab71d3a15742bb8e969d3b0d1453189c9068e0d241de87ef10463a6c0bf85fc83bb07740fe4e9b8b5616dc71b8ac69ce717846ba855d0aee28247398855179e3a5a74cc4ed156d3a5e504827516de37843ea880906120a6405887d1068e0d2455b89c9161616ec2768e95956e02e404d80950a3a13fc5634e93927e21d42f085771aea0d1c1a4827506121e146f08e8503561f443f882fd1616210c2dd82090fd6) (q (ReplayFast.packedGroup 6 0x25ce1238e7492a7134c739883509a639cc690494f87d2337a49bc687198124062b2890092472be43188aea920304342a741dd83ba0732455c1e50d09077e0ef82c0915337ec14c4841950a38dc69a424f84ea093a406ca511c6e2a12241c68b17d1093e1838d6883bb2bfc3de8a90839b07740e68a4d049e28ec6f584828ffb0c2c3ba821f05ed18061a48347161517de3638920891309ec704448383ba2922226c791068e0d243bb87730bf20ef4185846716310b3e068850e849f27644a98a4105d215cc1278a3f0b62130c52482cf127e24f44a18bb311161f8c49187770a9e15341148461061a0bbc026882911560eb4352844d090617e2167ca3f098629042d8857313b226644a982e913761e443c68a3306920d1c51b8e1114860b3c4918777045217dc18682ed0fa2153c585887b11ba0ef2167c931125621ec2a7854d02260bcc2468da31051093e5248489148215cc4ec8953049e28cc51b82cf127e24f44a188b9179e2ecc3f187770ee60c2c1868ccf147a16dc2608caf09fe17f423580d51b990b3e2448a41049e28cc51b834514922fb46678a3c849f29242b989d912a60ab41278601127a2ecc3bb877306160c3451b82cf0bee1f44435460197da1e4451e85ab1ced093e2b9876f05d20cfc1a48347049d11be23784be8913290452484890c0224ac5d98b7d17da1e4451e85ab1cee14a4519827b173518065208601149119b64ed800f0026004446d46018ae61ddc186830b0ee612244ec89530c0228f42db84c117da24fc4a188b9179e1f8c65784ff0bfa11ac3ea882302aa05fa300cccf146d12262b9876f05d20cfc1a48345068e28cc127c24f125624d45be87e3146e0b6c4ec8999199e28f42db8488849f28dc1a28a3305b60d1c1a4833f0ae627644cc89530eee1dcc181830b061a0e5c0be85f70fa22c2c2dd85fd11ba2df43c686ef049d17de3628e1114850a4e1de87f5095e20742338e30849f1d9c52341dd839a07741278a310bee36442f089350fc624ac43d893111722b644e8898b15ca09d442084c3059a20a45338b010c0215342a7810d022604441d685fd0bf205fc241881d101a18fc3e5424f83ba0ba40e6876f0526093c5128a230ac6263c2f0833f06920d1c495893516fa1f8c50d8a25144616c44ca89d505961222127c29303ba0734166824f0ffa2b3452d8ae11ade180455787910ad219b23fec98f14b22b545b786010a862402336cbcb0bc1093e14982cd03ba09d40e68349068e19b44dc897313f22b3452d8ae11ade1804557856909861784498892b105221ec5be854d0a9e1e3424681131616343c1278ada8cdb0a4c16682cb03ba07343fe84d31c1a22a43368b6f0ac6178449a87e312562df41a38349067e1dbc1748dcf1ade122469a48a985260b2c16681cd03ba1ff4706834706920cfc174876f1b2e27245048a910bc224ac49a8b7d0fc612223fec34706920cfc174876f08ba150c2f08931125624d443d8b7d0fc61ff42d8878d115227b44d68489150522a62d888b9069209d426188290a9a153c24686ab075a0434406c4d90bfa17e423188a88ffb26d44fa8a59150e1224300ce471b39150e2b98d6088bb0d1c1a48275156e2b546cb89c91412130c2d885e1126224ac49a882910f62df43f1854d0a9e1e3424686ab075a04343eb87ef1156208c226817f08ba17fa149c1dd04ea07341848293144a27544a789951446158c2d8898f0bc20d241a28347126224ac50b885510f62df43c282990f1a28b42a18d6f143d150e26180b3105215340cc86008527077413a81cd06120a4c56687fd101a214442d887116fa24dc17c87910a861782406c7fd15c22034557827506121e146f08299131206a40d580b115b62dac4958b7d0f221a4c5d58d9c96d72b344fc8973137209d418482e91246178435c846d0aba15bc3f68ca71b3a2afc3c884c9127e24f4414887305f2198408986890fa618e456e480d959a15a42f08931125621545be89890f222b6c6f38d9c8ffb2b341a28a5b15122b8416d880d155e2dd43a8851b0a62367455f8a9d09922dac56d898910a21ff46124b6b8d12093c56e893f07e63462406ca890ad217844988855131239fa149c1dd039a2dac41a898f12de26d44fa8ad50526214442d8b7d126e20343c84293931e0a4c4c48acf131e36a44958b7d17da379c55e4da9931e134c0004b6b85260d145b58da910b624dc2f0856316dd36a61498b6b068e0d2413a8309053236a42b185b10bc224d43f1892b16fa134c3368dfb9b9e0ef42fe8dad8fea04c46d64da9868a2dbe6b78a5896d70d1c1a28349067e1dbc1748ad50ac61784495893516fa1f8c5488a63141227242d882d909110a4e13a83090526263c4b789b513ea2ab42b985e1125621c45be82f70f1e1e4424982470b7a39e24c7c5630b6224062f08bcb0f21235e2b985e112562df4480879085270d143bc8293155a295454185630bc224c442a89891bf50a4e13a83090ae61784498892b126a215443d8b7d0fc62dbc3c28e271bc20a640d580b3052616c4261878d0a9a20a424686ab075a235c003c44d115601344c7800691af11742fc4293816615cc2f089350fc624ac5be893111720d1c1a489b513ea0a4a3bccda9156d180624683ad161902760ad809d022d07763bc81dd0bef38f455d41dd8ef207745448aaf1bb6) (ReplayFast.packedGroup 6 0xc3c36387749cf718d413b88c89cef0b5c1604b8785322e1c26d4e1185be1ffa690c7ad199d309e3e18e10978313b4277814d17812d166ca8b448cb3196432d847e8083309c0e68d2100820ba43b783350f8e0d1419f89851416298c29c85230a5e064416c89af156e0e6c118826d067605340a480ff01a2038406e8e77125617842b48ad51cf212e42e78b609cf3004400980389cef2adc56384c1154a1f1c45b84ff0a0216ac1f483f316c22bcc39787210cf901060e682e9184e1dbc69083350f8e0d641a2833f0082298a73ac191021139ce1ef86669cd31be433f4d21952207343e38345067e34845314e5384de070a61cc4b9187138f63b384590ab5381628884a3181d309e1a281cd1c0a309c5328a931c1b14ec7044ce98a5a2db2613cc2719d13466349865e99d333a43e0834504ea383420e87c11a3238f43e08359065e12ec316838d0ea133a61a2827519d2309e29d87c1184e38f63248d34984f1f045d4834504ea2db44ce895713ba297c3ae875b1c7a298426186370dd2381c41388290b8a214446889050c02309c6f08e270fa2159c2228e1305ea154a674c7c119d23836296852114aa2a0c555875d16ea1d6c556868d156a17042648e07156533a63e083591a32383467485930f0e2c4c3a681430e4a18b2702c1cd1cd2394c57f834504ea26145058a6315220cbc2cb84bb0dba14bc55b8e0515d606d43ae875b15aa2be42618631104e23a429c8b4d1549381655b87bb0eba1d6c56a8af90986148c1fd8ac716c217cc2e084a71c0e38143984e67876e33ba3bfc3dd19dd10762c985970b0e1dfc4b4841c9ca70d1419f8e67068a0cfc7298a9088530edc2144e69868a0cfc0e6898514162bfc54887bb1ca60cbc2cb8e689ca7394c531404183220b641cd8231067605340a4862d021212f40204e71897618b2737c19105b20422736c4c30a9d39a625d81910c59399e5328a930f8e348272ac26f0e6d394e3dd8d208437065c10d8208833306640dc4e3d950e382452c4e318f8a376a706ca8314aa38263e28b6c9bf724ac6f7c87b0a9937ae089810d0171379e26e8da98fbe20aa6d1c1910c4d36462608a1e9ad310bc1d783e09ac3160c2764d31970e1372371cb2910011b8637086e29a430644676c2d9072d0d661ac8cec9a3300a401689690b2613ca1acc08d01220d643164cc38322148c6614ced811a02443154ce98b2613b211fc1ff03f608fc1344cdf809a22ca597c5550a9a044c0868567162d242e13a83071cdd07360e6890b165e1f0c51b4cdd87e63306337873d09f53096346875297ff15e45cdc30d0eed2dbe4708d1d0b6a1fa25b5cced0ee52cbe4858a4896430c2c3ba49298c7607443384927876211c41f0490b839a000454a87c31601210626184d8890b0fac4ed4429816213c20eec51909d500060e681dd00021f0c5444247833a3a2a024c53d124d00060ee8001039a1f0c50d400188520c240ee8275039a0004242898f0f862a0c2b985e1126224ac430887116fa0be43c88bed09261e3c0af85ab048e27940244247806200cc4d882b91cee2672024c275125621c417b824705f224c442a892900d61fbc5858843103601242638859022e06ac73748358cc2199434b83de901b2fec2f04485861209d41a483470f862a0c69a895f13ca26942b985e1126224ac49a88b910aa2df43f183bd0c02399c6fd85ab0b6e39a2115cbfb05310006214830903ba09d42698485121616ac2d885bd0b6e21044068835000224c4495885510e20a6411582f8901b0b34406490b89a60c2413a890b131e1e4449f893d10aa2ecc2f085350aba000427682cb01620a740da8d310ea5242e184827506920d1c69a895f13ca269429a82dd0ea61a4c346869915162a3454081b50c5e2c3c3fa890b126223b442a865119ba0a72587c6f307e22ffc60649db899613ea4b9ca8d1aa62a3a4a9c767151d24a601080230539242e18485e11aea1dd42bb86c70fd1235e29487529153130427d483f8a7a24a2417c0e50a5233a23bcc525161d12160ee87c3039910a60e6842903b911763e18a9288531f0c3da8a9283bb07745168ae10ef20b2c1668a6308522adc2428ad508ba263a242cae10ae6178449a87e312562df4438893110aa22e41848275090a1e443c782f905ee124c2de82471ce1121650489c913062b8413a8349068e394c6fd83bd053a136c72a8600885328b40ee8779059a2b841848b210852365c2f08931125624d442a887116fa1212320c6cd0cbd10a651681dd0ef20b345708b2109a60b2c1848275085224fc49e8855179e2ecc43985e11aea15dc32087fd12160be2320c1dd145a1de4214893d17662b84269882e885328b40ee8779059a2b84590830908521784498892b126a215443884858fc61e441a383490f1a28244e48a0b130a09d46fd83bd0bfa0a7430087f5035206ac0d881b5107e2074575817f024e04a417e82090dd237bc5794429839a07743b787c9145a1de41668a63059615745978ac715c215e42bb8b210f220d1c1a4878d09a628244e48983061209d4320848510aa226c5e788050fa206c414e8e9508511de65708a2d061209d44548779156e235c2b985e1125621c45be82f905ee1e3c4b98790915327245708a2d061209d44a98ad51b2e16c44c785e106920d1c498892b126a21545be87e31151))))) (q (q (q (ReplayFast.packedGroup 6 0x277a63bc109020e02a40764c2f876e30bc3b94bb582c21fe21accc7706b10e4e06584ec84a30d4c16980591dbe04f40a1830107261da41288bb505453b7e16982a49dbb293c53f8d1114f13b6e162895d05853b5615382a302923b5276cc2a3063f0c7c190805e9daf0a9c15186610cc6052423d8ed58472017a660cb4f116e3302769c51b09d53b4623e814d00bd2ebe2678bae9d9f156c3b581670276048a687c88b0a9a39b43c8848d02ba025c095824d0fde1fe4585881b0fa6343c08a8281119136962aa854d02ba04bc6d24e9391da21547498650993712f4295862291071b1464d434f86120c3c1a788830fd104ce2da85f90bfa12b40998b18923b277c008800f00262472766c5831d453b0625e87c70c59195601280230ca92d1633f867d07fe078c01e49db809a2434364418584e606121d0c3a113b500260048b44866700241994e79801239e2370c0090dc12f060048bc09cbb002472e4e1b8012386a6c7c0091b1d01d6004807480e700240394039801200e203bc00900ed00ee004803a9b0700246c1403d801200f24cbc009132d35060048d409077002441d4599801216626bbc0091aed316e0048c5a96270024589432f80120cba59fc009167d017e004805e9d1b17043c64d2b827e048a674c22d042131260a18398962b071415449858b6e17e24bac3c7077e2c52111c62f12f224844c0822292432d2c4908974844738bc58581f704461f424c0c1d5048219c24bcc1b312eb06b458b49658d322dd24b0c5370ea9255607582c2901b1f14674401d901a2d4a004c01d00120b644b0494d8e2a18a21a6c3c517160d3248ac5370e9917261f984c90b5a13ea015c0eb0591003613a894c80171724606400980562584006800b00121f7448a45ed84a60e6a015c00d001600240158914805b1324746402b930a25944b0800d001600244aa802d12ea00ac4bc800b001200342f688db078a34ac62488f10fbe13642af8573130131260158979078a31221a6c1b5069a1cfc5a6498592c22d8c4c24d2b8016002400684c11a56006a752c6e90f1d3a761dd86330ca13a362e084fe9ceb12e439841ff844607fa735c0d1067e0b0a722c5c10f2134c626485ad09fd34ae00e85291d3930863d6874e97630f14598c573195d26363d4874e92fb1304280415982ae05643c8496d85b203945f8496981ca148c5ec495d84be07a2015c02b1309256613081e892a30b640c88392929b1d9444449498aba1dca00ec01d12c1233613f84c71191121e3018487096120d62b48776904b130c2b484da87df1f045d442938a3a13ba0d8c48f0cdd01560d88e8c805317241f784fa804f05a4076401d801a002c00480270052002c004800d130a0074016c91f0a6a34aa00ec985003a25e4015c02d00561a4c331401d80160024006802b004e26146c088db00aa26344ac8273129a252400e883511d223c44798b2911d62df43ef87e310b624cc46682cd036a0a6c14b80b5061e1f744b283c512aa25d42b98d6d195e1dcc149801b0696209241ac00b001200340158027130a360446d89590fba259441a895092ab14ec4aa4835878a09cc4a68949003a0b340da8b4d069a36c431a8633016a02cc73547dd85ca14f43aac7c30ea90d360da8d30856b1bbc3fa4057869a0ad40b1879080531d7c48d4027804e003400580091229009e02a898d12b20024005800d0fba246c4ae8975166216c43dc8057005625b417280270a7a14d44b289690abe1d3c014897d106a25e2598c009001600343ee89819d4a246a0c2c62f11dd00a62db897d1c89009e014802700120b946678109020a0614076495d92ba0d1413d853b0016002400687b90eb626043a6868d11a623343748637166125561728e748fbb25744ac87dd17623b044aa4bb1801a002c00489150a763b3413d8bb1061200b4014800d0016002461084ef123d39d601480271ce93b36014802705962614765c53b1ce91f7602a898d12ba25641a2800d001600244ba8ec111b61f742f0892b16fa2fb44c287c312d93b06006800b00123b0448a4ec9854e0de4154444b8746112a02ac959001a002c004875900aa2452762c26d07310156004800b001a1eb4760876511b625743b182731d8a3b1c004800d00163b0446d891b061201544b482e518421d3a763c2e516913b16166895090d316e44344ec381aa13fa43fc7d510fe0c4a760c02900563b02598c1d716620b2c16685ed12a93b0617082a69ad70d246b5446588c6119465747dd801a002c004855d0ae61f7448f4ebd97663af43b94ebf8df2396a75ecb831192191426c4ebb8e0619fa75cc5211d6f1f145ee4eb58cfa3ace341870503cd3ac607181929d5f18cc31a87ca9a630f145a6829b0e7a34c2624c00d0016002434688d31892233245ec8bd09c1281e5038db09d3b00a40138e9c9d5b18a43a2862498431a4c61089789d5704240828169032525f6591868d12f93086006800b00121a3434c88d3119a30844b24ea9878e0efc58b4ea7904e24aa752c75d00fd3a8e28b84ec995306dc6544ea185c6347a74fc5011327264c33944418d32110274dc3f507ee2c32199c3310666017a74cc8670e853a5e26488289d2b23b442a864f1d271cfc14b4e8b8dc6193248bc9fb0022003c48b4e858c6a3a0e13b8828962b06bc58a4e818f1e34560e58d149cff) (ReplayFast.packedGroup 6 0x8e411b82aa9303031c4a6c2df05491fae2b98d2289231c4c4a64315809e004c3f542b7809e0b143418c830cfd088616681d70c5e06d432888e911e62d3c42e87e110b63c1c33982b3056e26040fb8297053612440b08221026a1fd418a4b958a422e5278fc04f0b22165402f4f1d99963c1a78dc04f0022003c009888888cb24fc47085b7194615cc6b6800b0dea17e468e87770ee62c2c23282290fa13a4602783db1d22197c33189ab08fa08dc02f4f19893a0ecc22b4f1781d20b2264ac16f19291ca631387290c493c562b487729e271ba45234f11832218aa41ec83d0fd13c3e137839c9e1b013c399873104de12ec2cc832f0f0d3ba635c84ab0e61337e2b985b71646130449f893d128622e45e78bb30fc632bc65984fb0ee61ddc4c283c7026a0fdc3638cde9dcf1ce439984ab0d722dac2fc446f892a11ba74dc34504f60ae2747c0db00e538be0278613031e35dc39b4e278146045270dc5210a19377e1e2890e9b93079433f4dad868a367e4648d99927a1e5267accf51a45358e25189e29a2f0fcc374890e98cf2df443d87910f1a1534126848d18cd33c631889c699d314dc3aac2e50ea932f61f9890e996b13046364ca9946a09ec5194ca59d4e1dca64eca75036a28624cfc99f142d32560568122991b013c0078e788a87150c55785691599246e02780110026003c48d4c8382ea2cd261fc26113bd2f9e075850e93bf013c4ef48a78e7a229a020c28500810006142800093971a744e54be58d7e32a22d1c04f027a017a2cfc59f00b6168a597c4c3165d0d3e188834e976b18bc7734979804625e24bac02312e92ec601a8e9a80031e240004b85806638ba509c08517cd283e4bd8d988eff1b643bf43a7874e3722505c3ad1bbd27fe31b8ca4848f087c12343ab84b20eaa4fdc1a319d127ce1db843c91a7013c008800f0026234a4d3c04f134d27be61f899693cf100c6c24997809e003c0098011132d278e0278be493bf004470d49d785ba0122048c2d306be0b02047c3451b35014618180b10549013e4f3804f14161f0c505805113fe02440478b8493232ffc6fa494b8b62158c2fc43a1970632ba1acc35f1c4902062818b6717d901c607282d50589013e02889ff0d721b5c0278a0e80df3bd4651404f93ce013c02889ff141601b63498b64809f013c4f38a0b00e201bc036866d0102277c16689d6809f013c5d889ef06b227ec2b988b912621dca027c04f12622ec44f783591e1627ea040c051184e27fa027c08113c601c4037806d0cda2f3c0278bb113de0d644fd857313e632bc26080511322252c3b2876b1426367c3b98cbb074224ac49a8bb5104e1f8c4538984809f282c5d88529009d27ae34984148103282c038806f00da19b45d889ef06b227ec2b983090ef624c445c88550102130c4fb87630002284a040c27506120a640598b530352389c1ac89fb0ae601444ff89910102252c26c83b70cc61a5c4f589d701160ee47474c718b763032605c3090ee92ec664e8a0a94071a1c33f48c18f863802029c7ad1bb501460298a1314161ea402847db8c5e3ba2028cc831416014c509835913f601bc0368071191a283c3ed866d196a31c434c8a0313ae27ac66d88f10fbe014429a852913de2ec44f9405194161f6c028804f9182013a028cc8300e201bc03687db0cda282c4eb8053142632d45018cdb11e6216c0da80511ade13b43a889df01620b2c60547db991a283c64180531426282c1ac89fb0fb62efc4f785290a7a15cc4f989eb098231b46784c8380a6284c6418cbd1929341e16681b51b622e043c24cf1996a280a675c0cb09e1335e00a80ce997b014c6838a129907014c6414c8d80a63232638c0531426190c048808f0e721bec6384cb984e60ada65ac7a919ad30d63808c3499270c7464942498dea1e3c1248f06976b0d644fd85b7116e2df44c8808112961d0413c827717da1e345e484ff0fa609345da405380a6282a64ec9e716b31f0c6ed405393ce014c4f78cb51bb5014e1ac89fb132202040298a0316b2283c68b85730ee624c4495893511da22e45be87e3193a27ac65e89f30b6e2fb46518cb30bfa0ef4434824d1b5932761e28d6309b12d660298a0313ce1ee4367c68d011b0b943a7405380e201bc03689e71e1a283c5ac866d0f723274367862f0f12023c046805307360e74678831d06ee1d3c156869913ae27ac0da8b4d11d233ac260882680a70b2c16d89df197209cc0298f069e1b1b3c4f3835913f615cc3e182e5011e02341cd839d067e0c0c67d878e8d9f18bc4f3835913f6024404786e70d9e283c3e187370e721ae434c8ee913d53c2e2b987729e1314d46124cbb8b6e13042b98cbb09f53c1e31786709a2f1a3468b4f058d7618c4648864f060606a41514f0383420712780c93f179e38fa367c7b50d9d3bfe26485c118e93bf63c88d0582c213fa1accd0506b132ee65d88c2878315f43bb408b8af60f0426c404f811a022c0278109020e02a40674cd78122023c3808cd69df71a243a74ef99d7a00fa77bc0d117792f2645b8b7d17913bd649f893d11722ecc61784d89de72fe44124ef18d76193a66fccdf09613bbe47d894119453bb62608c809dd722dc63a4ee98ae63b9a683c091011e1ae435d8d069dcf0f143268ee5965224cc3b94ee3859a2da2770c27b1c9133c6139827519e2)) (q (ReplayFast.packedGroup 6 0x2aa45818af713a61f6c5724fe98ec63efa7f3c9cf1605266e1f183e7002e266a7f2c43508ea0f9a7efc25504c63d0c1bf84750e6d3f0612f8263067e1e6c34283b70ec63f0219cc05b00ba0ce23cdc42f075e0f8a0ddc76b0376362c008825b13c61e6c32d81a69c7b141c2074d8b82f205c471e479b8ece362c34c879b0ec60edc3ae8f29867e3eb26c5c79b037611643b18079003200541db83e100b611d4091855b1e521a6c12a8263067e16ac0d487370f862a2c7ce8fde8f37098c3cd842f1b151e6e0dd84590ec6098c03c879b003200541f0805b00ba11d479481230ab6362c20785cd0d1a1d7412a82630e6e07243e4837f1f611e6e3b5879a9fc7289c5738ae914ba3a947eccccb1a211e6e0dd8fd90d2a06ec7ec8435085e00641db83e5066e3f5c02d87670f360044131833f0eba1a640088d8b1f593f863e387369fbf19447eec8e916fa1e4454a4fdb91d22df43c88b008f370054091855b00220954131879b0e6d3f6600c83e307be196c2388f299e523f5e0bc81710ab53ca600889e304b6069a10ac36b06d200420ddc76b042a1d8c794843707ae01ec03e837706e613b40dd8fd70b9e1a647df4fd789da06ec34c8fbf0f8e326a0ddcfcd019a06ec02f4fc3827a048a794c07b0ed601f43b1837706e60854794865b07ba3f347e185cf0d263efa7e1c01500fa01ec1b986931f7e12e43e386291d9e0e1c25087369f7f073453d4f2980f61dac03e876306ee0dcc10a8019002a0f8402d84710246156c7948b590d35327e5658af7193e2aa2683c1cd146a29fc64e8fbe982f09d460b444f8612341a10ac0191f8608542278fc48713188c1c486249fab04140838143019d3f4e31b86709fa32ad431b8ab2842b3f0c34982149f9f346c5594fcd9e863f2e16982a29f8f29bc2608a6c9a77006400a855b0246016c1ef853f886e10bc28642158ed61d8c7e1865b00321a5434383df08ea01ec00a805b024601744d7807d06e60ddc3b3855b042a16ac2ef85cf094e069c29f8fb303960afc7e382a30ece34ec7e4caf31a362be269dc1cd1a753f1e1be81069f8b1a541ef4fc380320f8c34c8fc29f273e4c5584fc380320f8c19f83b70d1e1d8c3b38fc18eba3eb67d68b009f7f3efc7ce88ed11f219447dc4fbf927e1e427dec8ed11f23ee47ddcf9d1f6d3ee65748ac115ce2a7c1f989fe9f6f19444e58a47036a28aa7dacaf915d633c457f4fb3870a0e0439b4fb185be347a7d7c9cb151d3eb657c8aeb15e62bfc7528c0713953ea67ce8fa9109f213c57c4fab95d21ba45734fa98f1e24fc476865115d53e9e3e487369f4b075c68d4fa395da27345068af5145e2994525822184e608827d0cb03159216dc5714f959f2a2b027cfcadd0b6e2b0a7cecb1f15d218dc5734f9b95962b945988aba9f332b1c2db8ae09f2f1e44603864c9f2b16dc56d4f938ae62b6a7c8c4331f1f11d41ef4f8d82de02b40764f8b95ea15a45684c3d8d1a30f27c4c3f30982108444f882a9e23016c02e833a86871f1c788434186820d0c5854f8783aa1bb4338491180222442738c7c71ce13e161ad839a9f0732bc26c84c315793d1e02f8f431e8d3e06186877a988712f46214f7f8506209a443c51d07250d46035888706a13c5e065829289fb043427e47a184be079a387c68b1d2119ee3d2870f059219ec7b0479d8bce17943d0879d132e07941648f170a16362a7bec0e51ef7148c2874f7989e203cc2754f779eee3c5c1b4879f1eca1a127b9c40b00791c3e075870e9e2f3ddc1648f170e1e3dcc01c4f7786d600aa6a1c9af02010d962068d4306ca0d9c4cb4f758d0a1c0c38280109edb10341ae835b1ed93dce20586849ee3095439b4911801e004c4884f6f86ba278c169835b191a0b127b6c0111ec93dae381870519193da639c8731046609c27b3c82d0fd919ee2f380eb0cf614527a9c7011ea53d96205840d001e00f200dc013001e004400d4f638a2a10344cb4f6183ca397428a4f5f80be0f742754f5d976635627adc67f03ca27ba7acc35f1ea53d5e24b840e9eab14bc78f84ec9ea71ec43d24f5183ca0da4160470f8e1a1c3c6464659854e0a9449786591e853d3e4d781069dab070476a86649e9b130447742b58de20ad27a5c2d917e13d26374863719013d1e06382a49e8b15a42a94f4386520c9c02f4f418192017a79fc51b0a193cf629886990829346e3748d1b1931380e33f8e030d05083e10780108e5b1cb43134f3b86360c6402f43258d1627ba191c3250646017a79cc44516313cde1a982c09e6b17046404ed187e623ba027c04f1da13b560278ed49db3013c76c4ed7809e3b5a004c04f00110cce02783329cf3013c73c46e1809e1b825e0c04f178139760278e5c9b1f013c6c74011809e0042007c04f001d004e02780129a83013c6a0483b809e20ea6a1c04f1a85166602785989aef013c6bb4c57809e315a62dc04f18b52c4e0278b12865f013c1974b47809e2d1a59fc04f167d2cd60278b3480bf013c02f4f33845221fa596c4c5098e2cb261ac04f13be003c0098011007a1a02201c701186a19f420189e29e63013c2c7858b00bd3cbe0a28d1e9e5b0b54792c0cb1e493cae3ac875d15b13bc63188ef09c33013c0098e189e53128c2538cac9e4f1aec5da431f809e0c7a792c04f1a3e0a9c0048f23846a3c860a683389907) (q (ReplayFast.packedGroup 6 0x341c03d837320060dda12dc21716020aec580833f04de096c2ac84a9132e1a141ae81e685770cfc3e4825b0e6e08bc11882a91f7d096e373878f127e23b45758af915fe31844e34255818611e46b4860d0b1e138c3b1858d1e6213a42c183b700fa01e4131825f04b609546838389079a1a142ac82bb0f86395215dc36f032626bc15d4559867e2c047d38fa91caa06a42ac43898186183423c87630b1a0edc1f0869907113fbe03e83769f8b1a641f0460d8eba18327cbc7b9199d3ca61378ff099c313043a448db91e21f7c55b8caf158d1c6613d8e8a8c1b0edc061847907ce1a643b183898d1e3ca20ddcf9d0ee624c449588ed16fa3f9c3268fab0f1d030e3b3876b0e321a4c38c8f9707ba0f543b180c31f8a196c0dd838906ee098c12a807511b633847df860d017e13b2670cf4319c1236e7e2837700fa11645ae84e71d9214bc7df43898ec61c643438f9707b6030c7e281bb0712236c19f900480130b4c00482a28ab30dfc11d43898ec61c647cb80c31f8a196c2ac8fbf0a5e0e227cbc7190d263e5a7efcafb14ca2bd46888a2e9f2f1d8c7cb80c30e320cfc7f78fdf0d0e3efc2e68faf16013f7e3b18fc51f2e0ddc06187190cb63f7c7fbc2df05453d262608f489fdf3f141bb807d08b2196c19f855b1f863b243438695181e3fbc8024edd94ee3b7450c4fef8a1a148c7df4f978e321a4c38c865b01861d8c7cb81bb1fee0d6c34a868703d23f141ad8fbf0b9e004c7c78fee9fef3dbc16982a3094e12641bd837f0e6d236e1ad85cd0bbe2444009800f1e363dbc00088da9f2f030c1ad87631f8a1c6432d85590d2a3efc3e38b6108ea12e400983de9d9b11c41d883de8ab33f341698471054e3f0c2ad43359caa017a062cf430551030e3ae8ecd1f8a1d8c1b9807d0376095412d82630e32196c7cb83d507ba01d406184ed0ab202bc284860d0be1030e06280c3066a08ec02f4f978e321a4c7e2876306e6097c131807d067e40347cb8ffd0d0a3fda7cbc7631d9a3f141b9825504c601f47cb500d8ec63b340dd8fc506e6095412f826300fa0dbc38c865b067e3e5c7fe868505aa0a9c05e8075079e4012805c0c1015d3e5e2e68d071f4d3b367e2876306e601f422c825504be098c38c833f0ab61d747e18f9709da0f6c29a8ecd1ffa1a14802cb0115f22a945638af31d4a0fcc7dacccb13fd3b367668fb49f8b01ec22c8fd69f2f1d8c38c81bb067e0dcc03e826304be11642ad8fc31f2e005c05690051ffa1a14349865b1fee0aa419c8fc4a00b1454217868708213e5e1b9807d08b2156c7e1825f04c6196c03a8123075e04fc34282a91f2e1a4c19f8ff7952a3ebe55b8a7b15f22b1c5798a4904ea13046e8c6371ba23a9215dc101057604227cbc36f01ca14526c5c07d06d91c663b58718993b1ba43ca47198eba1c6224acc9d14690e266c58b5d08b212541c44b5da00a156a38ccfaf0e322d743e38ddb1f2d3c4e7898a449f2f362c3b18f9706ee01f4131825f1fee2d7412a85cd1f5e1f1c39b84351fba1a6a804caeb15f22bfc5528ac715e6345e35d8d16a00b3f0c2764f9796ba3ebc3b18d8b03760cfc1db835b200a16ac2e789110026003c48d88cf11ce18c435d8f96a00b1c647d78b5d101a0d6c3e38d8b1936249c34d87c7200a18a47678387001e1c0c7f050058e3612e44cb4ff985a624ba5aecfaf0ec61c646c581bb200a0ddc03e826304aa3fdc68387370f862d742738ff896bb362c1bb807d0be2097c131900909da1a6c21783cd16ba02a403a500989da1a141d7803d018a3efa802cfaf0ec61c640dd833f076e40142d590090a6a1d1a804d009183a3eb2804c5ab0d1a1d1a802d005200f1f0c29a8b6ca00b0cfc1db8fad1b161a3c493855b1f86400e16c892f1f7d3ff62178ffa9f5f362c3b183731fee16ac12a826300fa0dbc19f83b71f5e18347fe868d0f822f845498a8b1f7623a45be8a950f2a400654786e915193ffe7e087911f7a24fa7fecd8b0ec60dcc13182551fee0cfc03e8faf0b9a097c7fe460d8c16183439b4ffd80fa0edc7d68fdd8d1e3ff27d7c5ab076e341c39b87c90d1a2a4c5458fdd1f5d362e03d8d8a9fef01f422c8ff70ab53ff63428ffb875e103a7fbc71900f23f0c276843704aa097c131807d0ec63fdc7fc852d1fc211d41f083af0d0a1a6a7fccd070e6e3ecc3a2837f054a3efa7fbc71900f23f0c276843704aa097c131807d0ec60cfc1db8fb50a5a145c7fc83af1fed3fe603e840f1fef1a147d64fdb95f61ba457a4fb59a0e1cdc3a287c89a0f10d423a84be8f37071c11d47198ed61c623a3cfdb1f691c663ae87471fca1e6c19b81bb1a0e05c44cd84370d3215640b88fc30ec60dcc1bb868f12ba3fbc25487190c463fa416986589fdf32343888fb30589341e3a383370ab63fbc34c87470ec60cdc2ad817906e60ddc0dd8fef0b563f941db83e307ce004c02e85df0b9e129c16d833f0f861a3439b81c506f60a8c6834ff584ea3fce1f98f4c9fdf1d8c0bc837306ee3f9419f8ff30026278c6468f6f07c60b1421b8fef1fd13fce2d585cf16021e4449e8bb3156e2bac57c8aff0fd62b827f8c7bd0e6d3fbe1c28fee9f8702ac7e14fef870618b27e0c76315291d1e7e0875d04c61d8c12a8fe503761a6439b83e70f861f043a3805d067207141518fed839a29a27f5caef1576) (ReplayFast.packedGroup 6 0x1c243d88ffc834f08340d3500da01a28ba83ac7c716c141ce81d8a569ac31dac6b05071862e3ec2837ca8b20db1aec547505f8ae62ad2750c9cb1612324246dcaeb0ca2236c55b8aff0ae62b826b0c75d1ac202a482f87631d4241b260ac767152a41a40e682c114e629dc53c8a6f03963052836cb591fd926ce03e89b29d433ecc750906b8f860b845cf4ea186723a82834d069203e2a3c69c86e91f3d41a680c893f11da23e476e8a8f13963f8a833c1e505813586054905f0a5a358482e8ff11f661f0423a862d20cb03dc3a84fe394ba0d147f150639a362a32830c53b1d6d417e054905d0d320f8a82ec693015140c68188ac8a05b40b457a433785c60a8a054c763015211e419b865b0d2a3164274858314f607340628a90a0b71ddc82cc38914d1415e0708c8ca0ab2a142608a8281531d7405450199fbe332c80c504b910e0732054c0a9066e1a1c3b387631602363653d8af9145a2bcc53186e9193f34446658b10992b29ec57c8a2d15e62adc5318ac704f6344431b84c11c91313e53f8afd15ee28c45338e6504f6075c31b8c9f100102a63b183370d0e1a546278767001202a464a904b1f7e1d8c19b8c4f0152002432d86950d0e32541ee8fcd1521325664a85cd1f7e34ee16a8e22992b0f7c02d8ecd1a76156c64a85150592104403e81e881531d8c19b87670cb602a41ee8d8d15223f347df4d8d8d2a1a1c7a48d8ca0a71cbc1cd50518a5e06442d58626a09f0b0407882c89e9314bc1c940a98ec60cdc34386950ece02a45808f9915e62be45528ab71e922b1a826cafb158a2b7c5988ab481530cdc34a83df08ea3b343b18687189e1d9c32d8009015236365808a7b145a4014163c041149102a62ac8fc30ab6173c82682d30e8e09b47f08c3f1b1a02a4163504d8672030a825c5cd0a2e2d7422c849d0a1902b60568038a0933d0c7d84c4f866e1a1c3b187670d2a313a64fc8fb193d313e03d8459208210445c99049189e2c02824c3fb1521411e53e8a730ae629b2822c7c702cd41060bb90409f333e645805043994629ca627ca7b189e4012820c16f0ab539967328aba82cf174c0b3855aa07f184c1cc416782ce18a2122c0c91ea9082617e82f9048a08223fbc13f0fed40f61f98c8ea077294c63a8a5ea0730fcc31b903784f623ba81acab3155631d454b4c4982923122819cdcf13f140c655f8573155540be13d8a62815302a401c502d8ae62b72815ca771376297a814c12100e5409e5848c0aa04b130474543378ece0cda811c30905f9408628880a91b05407e54a901d950a328c544501b9f860aa280bcac915ea31d45534ca9996e32a280ac1d714c530562db8d1a866f1d7419b44e7868a295219bc763066e139c34783b7160216ac5758af915fe2bcc4e586e91829404e0c88ec08e8f323416144e78ec60cdc2738009076e1d1c7ee500f954e2bd4564893b18323f9e66587949fbb16ac73c8b009f931c141368fe09cf329ec5758af915fe298c35d89bb180e270a3a3c5cd0b9e174c34d8747001e39e44ef82c88e8f1c140f28fdc89cf1d8c19b8009076e139c34787471f5a2c023a3c5ab16023efc16a82c103963f22273c3b7160216ac273874714f6313e1a28a62927729f41a28a64924f0f941a2901289cf0f8c49384e71f7e0b542ac82c1034224ba493c5572029009e084893b004e041221acaef15fa2c0c7f38b091a450cde5488763076e0cdc23c8c4f09d23fc41f0868f16023efc7a182a505a63eb219bca910ec6002419b87c7201e10dc21a8622866f0cdc49384372029249e19b892707c2156c02d8c95202d406653e8af515f629943748b10a02f249c4d7901509ce3efc16f893b1d9e03fa809d01314e90f961f28a5ca02b0e4c7df501399e229e21f2ca611b26270a19bc3b707ca0f8c19b805b0d1e156c64a8b011f7e2e647d6500f924e0f841f184750a5e403a808ca7514f212543188650a01f156c312816716b9352e7ce864d1b263fbc4e587711a9629e27d6ca7b14c60d147d6500d836a292a7fec26d0e6d3fc62c18c4e9fdf2a2c6918a8e9fd30b841524fc58d320f9a7d9c6931f893ea656285b715bd39367268ac080131dac0044fa782ea3232004c76700113dc653d85e114910de60e68a7e80130de4004460d957213045644255956a183455d40c385aa0a8a004c00901861d743b1825507aa0f3c1d7865b08f20cfc3438693070a4014764c5230a19318655b8a7b15f22b1c5798a49098232bc31b82751b51271e4b490048c1b3a9455943858b523efc1b7c14b029a0aa215dc07b1fdd00263b180c3070a13a412a85830cb61a1c3498fbf00123b241b740098b063efc23c80090b0616341ed84e3067e0aec28690048577104403d849705750e1612a80c30d2a31621c1c383070a18aa2acc2d5054d09563b3825487130c2451b425584aa0de62ab80c285770dcc3e4825b84c63dc212ac25b0d32096c12a80c308f2183427187630b1a3cc42c1855d076e0f8400c82170d1a257415d826f0f861d445ee83790f350aee19f837306de05d45ab81bb839a29e453a8a7d0d7606ea12dc60d04b610d43b180c308f20edc2c6858304aa3cc4274868f05763efc7a1838906ee01ec3888fb305490e2623c8fe91e863b7a15dc2bb1601096e3b180c308f235a430683b70b1a160c12a8f3109d2249c1f0801904b6)))) (q (q (ReplayFast.packedGroup 6 0x72c3b38c990376388c5624c7f94ee1ba453c4c6181ba00e260ac30904ea0bda5f9c5cb0f292f1e5528af315f21ba45638ce711fa211447b8b8307e627244c189af03222f1c55b84c11232140414080d101fe0a0c05880d709ba203c1dc87ce9023204406c4bc78b063d225c9c30b061a0bac7098df48caf195c0044b5d87e631d433984c1066d293e54b85731539266e383873691b71c1c3d247f3896a1cda3c5cb7d178e3e7c7528fa88e5b27fc54745a997e61e3a2abc2df1e8d14fe0078e188a13148c1a1443786aa3b1221ad07919450f9e37a87f487a31ba463f41ab835609dc0e887f2870b08d419e438389720e0a157caf313fe2be2061c0090d1a030a091c2e1125d030e3b18009018611e43b586870246160c80a8a9082471a3c1f340098eba0022054d0811561002605480c308f20abc05480c308f200241f387671f3a1d8c091853f0ed60edc1c285a91f7e236c0d4836e870b002405480c308f2048c1f38a91086e3f941a140098012030c23c80a9055d00263ae800884bb34d454a423b87f61d1a004c7630ece02a43b5905d0cb6048c0618009076e15741e88a91003211e41c2858900be08ec7a18c60847709bc3e383990476187c10b825d1ca90f461d7850d0a460e1623c8384879b28845618ac514ae075c7e943b18c3e0e6219bca1f03ae29520ddcfd30cea0fcc55140a98ec602a406185830b1a13a409184790aba0edc3498fb31ad2006479f87670ed62d647e081bb125e0b5c83441bb866e14243c581ba867318bc60c4337949e416c5e5901e81531d8c06184e3024611e405483371ad21432054c0c30b1a15741db83370ece1dac21a80a9079a402219bc3d51ac10abe3498fc482cf2c2477841238aae030e0048d6101861d9c3ae83d107621d8c00c876b0ab6005c76783af076e1a4c34c868d0246266c1f38fe500f2410402e81e9172607141648167055e0ce419b8fec855f1a4c34c868d189e1f0c39682e1054e0cdc0588303055d0f2e53e8aa715ea2b245718a6515720fcc2db827b1e990abe7ce90191a0e3f8c1e58ea1158a2b7c2db82ae8e5b3c44172839682cf1f040b341238d1a1a4c1d8876300321dac00b8ecf075e0edc79f872d16b23f040918079208207a416490688e9714d41c941238d1a1a4c3b1855b02463f0c6958b5d00b22c543a58c148e5b14b439646599f3a1962643c691135d301e52d857314a92d6e82f8ade8cb323b447c864d1f710f463ae83d08a1325cc0e6893f11da40421e8c0c30012358400c83b10ece0f443b585090d1a1a4c2d583b70ec61962527c1cd14f9196654a8973151e301c67845098d1a1a6434983b70f86293c7f283e70ec6321c3a5865905860b04820850903d201f42f846598e963fac02e81c51f3a16ac80c8b5b0cb20cdc05883030a52341c7f183cb1d420abc5624d0794f23a8453a4b5b8b5614a45ad4c879fd62db45ee9019039a29e45358a7714e629d483e8a6c949f293c29a87630ea20b841bc4a4f8b5614d43c4875116da0b843b381cd14f229dc50c8fa5149d2d6e7ce8fbd126224fc3c68fab07963edc47887df209a1ba43f58adc87a31d743b380c30ed61d8c34685cd0f821a6434985ab076e0f443078b5b0ea206447e0908305ba23a41719019124e3ffa5add06509d90f462e687c10d2616ac1e88fe50a7618b21e8c7c10bea0edc2a084d30a5a376c7e0868d12e624fc49e8bb310e61a64346869311f23ee44768f9d18061934328822707a22f847ef8d4b13963fbc362812f140a15fa1e8c8f91f723ef480643cb9a2e2ad2163ca9f15622b047f98ae6855f130426e88b516fa22dc41387911c7e0abc81d40c39ac2030c3ae87630ece1dac00483b7058e2d6c34a83cb079a14fc3478fbf07a22a425adc3b10ec600643b5855b002e3b3c1d78b5b135e39e403d90411a0e2e4c7df8a9105be196464381069cf3048c02c81c51cf23efa5adc3b10ec600643b3876b0ab60ebc00b865b07aa1a1c7df8e7900f241040f48b9316b539e6695901a858f358400b83b101863b3c39684370186358400b83b11d9e0b1c73c8ec9152133c65458cf115253b2639690450a5e3f92396c72d0c4939e62ad876b1f86048c4cd80591ea90b1e0048d61002e00641d883af01861d9c3b5865b07aa1a1c3b18ec9058d32568318a8e858f156c1638079208207a45adc2c9192a2c02163cd2b1f862c0415482c681871d740614b1b956e130456340c38ed6358480980c315220edc3b187671f5e1a3c7df83cd07960ebc1e88b1b1fb90f467ce8b011f5a236c0d48fcc8187404c6b0876b0ec61d9c7d78a91076e1d9c3b18b010b560ebc00c83d107ce017434d81c50186177c2f1908481872c047df8e7915d6006480180c301620c0c57f8af9156e2b8456386bb16b50f463b183d1202b41247df5013a02a10dc8098a90a02b35843b1876b0ece3ebc2e987670ec60ebc1db869b210e2c027d7c5ab0012196c1ea83d30d0e3ebc5808a9114f62be45798a2d039a346c7e690149f5f3ebc548508396fa22dc4b98aa915962bdc7328c749f5f06442e985cd21063d0c58082c794f63ebc1638a2ca10f16ac2e7908580261c144558e78a1071f1c2e7839904da004a840ca3b036a287a68bcab915562a5c68b8ab2a0ff130463a507d8d761f6a83dc499094e1cda83cc93f0c6e41de47c8c189ffb) (q (ReplayFast.packedGroup 6 0x1f347db86931c621d8c34c8c1b0a423ae470d8bd90ea232a41f480d1059634b44cf8b0315f62ae45178a651cf2292a4cfcca91a5a339c4cf8d69143a2a8c5548a531cf228e2696cf9d15de297453a8a271ffe0d146964d69878a3eea4cfc8e911e62d3c42e885b1dba26dc244899e99cf29b455a8a551562287c51d86bb1dc5306e54c8ac9158a2aac5609009078a0f34530cc1b13950aee7db8ce71f6e38c43b186930d320aec66790148f9b3edc3498e310ec63e7434c84f514c235a480a8a7715ce2bc45598aa115ea3f7425c83c50d76130416d89cb1d161f34478827501621f7c52282a5195e0df42ae8eac9ad31d8c27a8fb70d261a644938ce78a762db2530cf9d14c229dc5738af115662a8457a8fdd078a1aec26082db1d161f3413a80b105860b045228c63024529867ce892705b6298453e8b0315f62ae45538fdb19ce13041f988f71276256c0688bbd149529867ce8a61143a2a8c54b8a6b153e13046dc82751ad136e635d882711d2336c6b4d0611471298616d8f9d07e6298460c88f711fa23ac4228d69098236e42804d69956a2ac47789061210129861f98f9d1fca13046dc893b9ad23a7a493cf9d2026313c5308ee11276306447b88fb11d6249c27384c1078a404440044e789ce29b22c0c58109b940567ce901515862a645648ac515562b0480486bb078a19344748b4f079a0d6c1ae801aa02b0cfc7ce84f5202a404c7ee501586b60d747b78f1b1236004400780130cda247c47288cf11ce09d426083c50d763a2a809c4f51f3a313c53090131dc328745518a9714d6294c2608ee11a21404e60c88fb12821e3a808ca5d04f629d2530cfe5200631fc37484c107e628ac7e18a60a0132b2c3748ac484ab3e7460c88f711f623ac4a0878f04aa0f144e750059e262932801caa30dd22aa27ffcfab15dd3f9655a86e915753f767ce8a7715e23f7457a4fdf845e08d41cc4581826e16027eecae715662b0c5508a5f0d760f1413d90249fa712ec7a14fc5859a29227e1c27b1c92323a715ce2b158d362e03d8d8a901711a44054fc182d605d40834fbf8e120d843d24fbd87360e5c137833a9f6f1d8c0534ee384f60c247714ec98c5e15cc3bb893111da0894495887111720f145a687db09b213843638741098a0be417b812b032e3b227daca01164227a27d9c0110026233a7d7cfaf153d2d6e5ad8afa9f5f2b9c558907f15813eb653b8a6f14d63f1c63a4fa980f601f4383836d0f493dfe7f78f9316b62a0c3f58a889e93063c314438987121dd2798c0df00713c163178b4b12ea1932641ce3500e2388c2ef85e313c523666418f308b03013446c85809dab050c0a282a49d9f026c05c40a7814e2c02764c7e91d0336fc7bf87ca9c3b05e470e4e7984e618bc0da82cd1a222f0c47b4e2f84ea209a70cc26d0dfe38ba6a5c0b1196534560c8839899bb14e47604c8b8dbe0cb43c349178026245a5e3cf3b06aa0e625e1c8eb17b62f0c4644b9b94de09d451e4b9394e609d45204813953216dc54e47ef81120214301413992c627a455186e90f1a04e47da40a187e615747988219014224fc49e8943179e23e45d987e319ba140c3bb85fd0dea055409940a187e618bc587878d0f2226ec6b586f513221fbc4618813014126464758bb311062642590c089010627c41f98426938f0a4426e4991855e26424a2c57d1735114e25d8452885f138426c80b519150f9e2dd85bd17fe26443f483e70f1d0abe3638b2083bb052c02f40a78eba271c39180a715d62bcc34d854115fe1dac53d8767055e16ac68a8b931f3207340ee842f1289271e3ae80c3014e2bac579869b0a822bfc3b382af0b563454548876b14f607745e381cc83bb2be46a58f9903ba15746918bb3138d0abe5798af90dd228244c181390f1a332c1574d15956e029c5758aff15f21aec5168af315221dac53d8d151492409c66d4d15930627245048af315f2386453182d309ee23dc49e8c991a2a3a9270cc6bb0c5e344447b88eb176623344e582251a460efc2be89209c271bcc1fb866e9b1b0b4c1604d6983960b0266ac5f70d8e33526b0c6c5044a33565848f0a862b003c18a466b8cd613ea229c6d10186114a0eac1d50dea3c1a405c46d0c99114e36884530b0a11fa2bbc035006619ca1e0c3110781112e2bb86c50ee500261db8cd5001108961e386c50c9904e63c6893d12062ecc49f88ed19ea3bc44e58c91167611a411281390916202c22544f791d62ecc78243a9891e13dc1d483f89a9714ac2c183929a571f1c0c88c429a0f12f428f8622978f1f1c5c9c5831935271e37488f7127a27fc3c683e90b5625124b4c1b51de1251628c850c814f029c58046578b5641d20ddc6e9021f24c449588f916fa3a047e940a78ed629ec3b386570d2a36344e38a9105a6341c69587670eba1dac53d86951b1a271c5168a9105a62a945798af90dd218dc57f8a091392260c55b896915c215cc0dd893f127a251447c8bb312523e1c1578fd30eee3c2c5ff83ed07e2072c181830b0d821fb416282a50fa21fa43e980d101622c2c6df8283021e029a0ddc6e90c6e1e343c785bb067e06ec47b8bb312062e4c3bb49698ece1dac53d86951b1a271c54882d3055a25a48028349178d271e5168a49039a01044e34d2b9e6233aa68bcf6f0585341e02e8ed499e312ec02f41bb8582) (ReplayFast.packedGroup 6 0x12ac21e443f90ca0b9409c87c1142e10fc290874c887f219416e8a8d151604e44328c53150a18bc61187c1142e13041718ca9119223dc07e8c1b150103f63e084bd1886188c07e8441087e0ebc7f84c538a7604e2611cab315060b6c170876719cd301e7248c1a90cb04e450b87c10e9d04e63b18c07151a2a246038a931846301c7f682cb05ae2a0c5348a951a6a15cc545895f13ca26945288a1b0c5e33540eb8d611b36217c432886117661f8c49f8bff0271308e6038a89180e2a346038a1718461d4c292876715262a2c541857315023c9c5474c51846a017a611cc071526301c6118c070ece3fbc4958b7d05762a52611c5731505301e1728c0698371304317880116520f1419c8f890c9a1b9c7744c07942e2d8a602c76714f1300e3a08b2b96560a925ecc62f078a2c9a1f3c3e714e9249e5338a5314ae249c52e4a73839a29da1e6cadb14e62a7431783cc96bb03a476d4b279b521362527ca4d155228c47328cc4942f1d740504a01867e3bda4c8ce49183125ae495877a9293160c29684ea92770f14554490f977a034449d4719878a1c6244dc00f1f65208e13d8a5081431d9c050402781960b8c29a8026902738ec47b47cd8a7619223a5c84510551d161708f430cb11cb63e08699135e0b940c8853b020e18ac63b817520a51c8e41388e9169919661e282a5054602c40d48c04899b068401d44af87e6308a1f3ca6f14da29ac5399047124d0f0e34c83c312c627a454e8a971532204c5298cdf13750f0e31783c3079b289455f8aaf14b60fcc2608fc287871a6431783c3126224ac49a88ed11362f3c47c8b7d0fc6300c4418fb50aee35ac1f38a211556295c0ea85f7068a12bc1868ec8878718bc1e188c311ee24f41e6903107cf16dc5ae43cd97fe0abc31787730d8a1334012802312d633844b343c38d3218bc47583cd1806220c32c83c32062301c1f98c2d1996323a1e1cbff055e0f9c1e146599b2228821e1c4cd12861f8c49f8bcf10c218bc1e185bd0bfa2d740aa8a5703ae3a6a266cd6b0786285c6168a20878718bc2bb81d507860fcc1f889f116310f9e5ff88fd11f6227c3f189411f6a35ac3ea882302fe17f42db89b107cd0f365c188c904f629546038b26878715dc647866f13ba1bcc58c413987ce1132050cfb701421f0c5468fb701421f0c54980a10e46030c7db87c10f861d143b186930cb213ac2ae8a9502723fbc4958b7d05772a3c374901e82733cfc1f48fef126223e439640a18ec63edc3498f9d0d320aec4c880a114ee28a457389c114022b7457b8af115422bd435d81391f3e2b0c6b78a5f205609ec49f893d105223b45d984cb099a3bc44418bff12f104e628d8751059604e45228309036a302c74a893082730b8454640a193220aec3b18fb70d263e7434c80a114fa2c0c57d8fdb02723e846b7900e82732c0c28d8b411e7e1d4406883e9059627fc47f8867091229945f081cc8143264415d87631f6e1a4c7ce8699149e02845548a7f15fa274c5728139159635bc1f98a1113a2262c5188a67136e1f3413d88f711f60f0c1dd880111d62ecc26689210af23e0209cca7f0a3604e44e98a31152a29345b68ee314cd04e66258a9481433edc34c86930ec60aec4c88a4f0a82243c09c83cd14f225fc4e28a05158a2b7c2db80a10e9607321e6c5411f6e1a6415d86930ec626445278f9d121e04e437483cd203e24fc83b8a848273204c09c43cd8dd23edc34c86930ec60aec4c88a4f1f3a243c5ec86e9039a0b8427b894911ee0ce41e64bd994de306447d89412085252627b88f7127a326475281cb067e39da487c51b1e7e0fa44878a79039a312c547490f8d761ba44ff890f11ee0edc5d989491da5293e5778ae914ea3f8c0e68be10a363e547dc8ccb1aa5264615d8fb70d261a644c88ae715ba2bc45598aa115ea1aec1e289cf8fd62c244e149918576264454986599f6e1a4c3b186991fd62a0c2c08a8b15021964547499185761d8c7db86931f3a1a644c88b0315722a9c7ed8ccf1f42267e7768ac8821f043c785877706060a9405886c11e161b0c5ff87e9133e24fc45c88f909b624a46df499f87ce354a4c8cfb70d261d8c15d8699199e16024c3c52917b9196635d86e91bbe0fa4294850c8b0309542c08aa315522a7c5279003102633d22c0cf9d0b022bbc5608fff1f2a3bb22c0c3c50b0219645628adf16b6249e2db8b228cb31aec3748659197a24c481887728b033e6c5c489ce84ab3e745578aab14da259c4f689ad152e2ac455d8fe50b6e328c587893d1322095215dcfb70576160c296862309d61c9406142bb85762a347db869305761d8c34c8541124e16042908e1b17c20fa454a8a8315263e744c38a8b1ad22a024c3c8e9169e400433745818bea3e74541899f15922c0c57d8987141a2a9c57684c107e63f6c1e2890f0cde1af435f88f717061604657499f95022a2c541899f151d29864988774933f2a141e289cb11d22d3c1f989ff1529249e7db86930ec61a642278e1b07d22a0c5498a8115162a3c1e287cd8d76272c48788e90dd22d3c4db444f924e306a15dcfb70d261a6471887cd057629dc5148ae715e22acc5618aa115ea1aec2908eb9078a2db4522844f14bd0aee3e68fb71c6217d43b186930576267c16d8b6d058214846288c5303962b245628aab20120f145308f06933f))) (q (ReplayFast.packedGroup 6 0x9541c487630c5e1cf40368ac114ba2bbc56d8345095e1f7454f425581fa16ac12a8ab315862914260876315ee0ae43ae8af515660b8456184c10f86309c5ba8ae70d322a8432c83c506063a843b38af0857329dc52f8dc3205509561c487630eba095403682b8878710cc32f42b994fe1f741f342558f861d8c3ae80fd0b56095415c8c2716ea1a643b3858116062a9c7ed899e857303f43b182b90be2129c24c82550f861d742d5806d07962b2c55f8ac914ae2b044dd83c3127a1cc45d986b91e150f2e3ae8763079601b412a84c10ec603f42d58b650d320f342b9892704f620ac41388ef10521f7c44f892b006a0fcc7da846515510ae612a87c30ec61d7417080fd0b5605e40bb816d177a0e5c181806d05722b2c564903114ae339c3bb42b985720f2e58187dd07950ae626087dd079a26bc2b980ff0eee02c463742558f861d8c3ae8ab90572309c5ba86990ece095215ccabb01fa16ac2738791127e2f3c15c87dd20690ae607e85ab1576139c3c8893f11f2218452a827b15561d9c55a833717a613e415c4a3591ee323a4d9c27b1da10e267108a3482732a345348389001618bc07e8763136634fc51b875d15062a2c349813905ae301473b41398c5e2a2c3498a8902722a4a1c4ca8d14d2002c1c48a828bd72e0c5d988c90bd6300a487c803016d0e2607e8763136634fc51b838905ae2a14260882315020fcc4874c05999607a2411c6991aad20760d081e8871316ac542809d89822a5467f893f104620a2005c00b01ba2adc5798a7b013a174c2e785d10a7e029c1c4881d0c5e18dc5758af912a71f1c13686cd0dfe1cca40ec5d1014e09d45638af31c562414498875d0ba22c042e985cf0a7e16ac57f83090982256c461907f154a24f447b89c91412260c3e3826d097a353c39d86e70dfe1ae43ca8af90ef61ac42bd857d0406384c6fa409d81ba29ec5798ac7156e150440e8763014e1d7431b8af90c5e2bac57089c91412260c57f86cd0139207606e8dce87132a4406ec00b103a03742e785d307122a3431b8952911b1f0434c84bd111a1cec3308011045e070a06ec00b103a173c2e980dd07122a3206ec00b103a173c2e980dd14d20e2614280ce81bb1d74005881d0ba6173c2d582850712033e3e2819105ca14ec3ee89af18ee042408380dd191a033c136835b189129ce3498c1a87132a0c54284c104ea0a14549882b104e2114495907f0712269c35c8a81111b1f0434c84bd18652076446881d050a1d8c539481d8c6e20746024e3d8e7234de69b87329c7718bc545488d801616ac44689c115ba2acc4bd8ac314ee130413a876315ee256c414882b11be24f449887df0aea1d74816844d15e92236005888d0eba16ac40e8fc70ec629fc3ee8fad07ce230c6138cb7119138863b181cc99cf2f2c4dd48a7801e004c45348e5801e004c00888e4914f004448f488d94d220763b182850399132e34c84158a7a10520b1c4cb07ea23ba005c0fd15e6058c3ae80fd15fe1d9c07e8ab714f609d456384c1105224fc413892b15e62724504898315f21d8c58083090eea0f04752800b0d861b046fa44ad920e20020b1c6371cf902762b983090c7618e4317827509821ddc498892b126a22e45e788710fc62cc42ba8dc1076e1f2c3e987cf0cce207444688190352339c23188a7007e14040b184ad013a0d0460b4dcf956e373c53d4575816a15d426d4dcf95c22b1c2608d351c412ede2618bb696bb00545ae498186522602687c4c31e8909461908250889b373c2264bb78042343a099cdcf026511965db84649243195449048a7806a229a70cc6431f7501063c48040979b0fdc5e6472d8e5a306a425c0871095185630a8e189c3718dc7c34e018f8e3c32201c68f0805320e16a8c82835718ec0d54de98dbe3ca26efc275204536e62eb8f7c9b53079472e4c8b8f7a322a6c8c7b11f7d31061698c409ad3128c71e404f8472013a69ac2750ae634b675385e099cf17e430185b902fd32162db8d52942f025c10448a581e63b6a07ec75d01f9043e39d8d7d097d03f650b80fd16fe043c17288a5021e0b5c3b38763131b29a45468c85152922963b385410ec616f654985bd1505043e50b874f0f862a4c5448a69151a22943b38a83131a321454785730dd2257c4f289a5021e286a642ca8f1a6a18dc3748ea5127e294450d88f9196126364c68a94914b285c3a787c30a822a0c4c68767152616f65468a89152a15cc82d8931126624ac49a88b9120e2df43f18bb7077a25cc54785bd0c6e1ba451b8a6916fa1e3c717834713ca26942628b0b114a21641038c84931b285c4c64ccb837e3b5a4f9c3e913e532f623c865e81fb285c07e88658f86023207ec0fd10ca285c629c7c1184714ec603c2e30ead219607e8a170ec621943b38a85151a29a45418a81146e2a5454784c104ea18dc374899090cb1f0448a443f845e1cea07eca9301fa2a320b1c3f3098221545e78829053a41fc28086390c7602cc0b18de8857706fc59e40fd942e03f43b18a83151215cc3b38a85152a130477a82ba827315cc5428a51152a130477a8c2c80930b8c02440fd827203f42908a1716a903f621f8ab914fa04e450b8ac915da2bd43e080fd154e301c13d827514ca21945254c07898218bc60340fd8f8214dc07e875698371f1429d8e0090cb0b5c3a7444187d2) (q (ReplayFast.packedGroup 6 0x37da09fc2e318ba312467d41218f821ea47dc868d16ce113c5b2813f00f601e409081191f7603440ba80e703ce19fc34186e70df21c4c20782130cbe3004190842d15063ecc61282cb14a22a5480e893f10c22f3c2448c1f14dd048609f807900f61ea43da8fb90d1a2d9c227883b00be197c1ec8471081e33e434181e706ce04843b6413f9f721a342278b65063e04fc41d805f0cbe0f647fd8d4500fa09c218fcdf70e06374a09fc68d16ce3ee417180c100b61ea43da868d089e2d945d382a5063e04fc7908049081e35a403e849d0ab609c43b686cd1a890c8619083009f7704648054fb98d1a183a7dbc68d0cbe1c14381844f075e0f3c1e980130d0626bc02f81e705ae06060708181018e03fa090c0e702422ef40578fd7018211e402f4fb38e9a1f043a982e115113eb62eb86229f4b24c446889bb12be27942b184c90a9e15347cfc7730eee11840968f329f2b158c3b58a869da715747694e058a3638145a04f8980f605dc7c3cc0f1e7d236629a88d89e8b1a3460d4f2f8b922b62794c1c100bd3c9e00c8f1b8342380a786c6d71a190fc61f683f116193bde2a18ad715c6157c55c4431886226ba757ceaf0c7a1b22774ce7b04ee1b24771c63f1191202e770880b09b53b8626184c11579202e2a1855f15ad0a364758ef1035e2f945d986311a463244405828d062223243f68baf0afd126e24d84a70c553b6604c8135162d10ce06682e30a6a3cbc08442579dae197c03e825708661cc276bc65f1afa1cec219c43318bd3b562618ad89d87037c7b98684914f143c07188a69a7334e45e5905a92772aec49d8aee9d5b384c55b4ea18382198274fc6c10d861fb2473c013001e00444734e7d8026320a72ec6db0e69229e00788a69c9306940f34e3b83ae07f2710c7cb0fa61fa440c8203060a045c17e422d845a084a4bec035006225f44d84e13954a0f1457545b98b723b0a6e9c6890941373e01887a69b8715cc82d4893958e40dc53143f991260fe26d1cffb1c51355e56e8aaf153a41fc55f40f7873203dc1ca4d4f845e1cd259dc1bf0cc92ce659c8b3a88d311a423185f897ef2bec3188aec8dab2a9c5648bf715d918e60e086d482c718e40b14d4d8a5e368a67dc9af01fd339e0de866099a32bc45628aa3207a28aa23bc4771515321657c8aeb0d762bfa3cdc7a91bc9085e10b879a960b064c0a1814709d9204e3178273191e06d440948d9817e13ba061c5350726032c17188d90a6a0b8c58280c30ea530d63468c349907103c2504c6f967a38a40e1805d07bd30d63808c3498bb0b8c41f4c499daa064a61fc70d081219f2619c7c316e9301e62e8010980b33ec3c64bd58946129c33e4bc584ae094c33f4b358942278c59a867e96cf00ec01e8682914f004c00888a69693290c1398a5c949f18c452744a18d0630fc33e449d8942127433e4a478ec60372500c2e316910f3679d839681fb400c55040dd801602742e6876b01f90276005809d019f14dc3e08bd4814f18dc358409d80161f043b580dd01fa027406785ab0b9e174c170806d014e29bc53b8a6d14fe29ac78d8a750c5e0f3463f8eec8eeb1e445e5877493af2a3450d8a37151e39e452849b3803238a2135c26b178d04e61728191027116f60a1839c80171d8c00585bd133f1f0c667498d9fca2aca24ccab309322ad24bfc97f138a281458c496592ee26f44fe8b18914f00f401c85148bdb039416e85ed1c4516f63b585bd0ece26323a3caf51b7a2bb22dec5bd001614a464145bd8ed615043ae87670b791d1639d873104ae09c2335c6bb148d18563bb877516b61aec7c9460f85c6235a2f8ca8d14363e9454745ed93c60b122e8c03900760b122c0ccd10f1d08ae115877689cf18bc32c44af8f86259224cc3371a3511de8368a9286cf0d9c0738bbc88cb13045e240db817a036c05744538db23532227c05903822cfa1f3c31f1db20a940e080c700bd095612a8a5087cb2aa44eb8a6687971a4c320425584e620a2005c76b0015029e3ae80fd0ba6173c1f282e10f8a029c12a88d3079a3f7212ac0fd0ba6173c1f285d1079609521f2c2e10f8a38247b782c10c1e17b43a343cb81fa173c053875d0ba20b843e285d30796006c22783cd84da1bfc30a839d1e86114c23b43cb81fa173c053875d0ba2174c2d584c107960f343178a9f14ba41fc5b389ba879b13041c48a6514ba2474529826d20fe0f1446187451dda23ac02d84bb0dce0f946bb8fe087972bbc5548a670c5e26ca12ac0a705c21f14453826d04aa38247b7860f0735095655d8aab09ce404c4d78615027314ec63b40cf81fa02742e785d3019d027604e8a68814f1a64053409d946e02743e086931845029e3e08537180d02765468a851c762a0c07e85d10b561f043e6809c801704e455b8ac715e62b8426087631602029c7cc800b0c5e2bac3ae8aff0ae60ae477a88c30cd61e32005c1390ec62c045638a7b0016292412a8f9915c21d7455b84c115e62bfc1c4857314c60b4c2f5893d190a39f21c4c27b1ba50ae62b98b83176630bc5984255952204e600580fd0b5604e412a873d0e7e1d741c482b915ba2acc561902d15ea1d8c57b83cb17062ecc75e8b311e162b9c1db86b91a310f2e461893d183e40ac50087908573002c09c8255071218bc1e582b9184e1d9c7ce43cb80da29d215cc00b0272) (ReplayFast.packedGroup 6 0x3abe7798f149d2b158c6fd8d589cfb1f1c7a44e658ece3c6435b4e5b86c60d840064e538816392e28685d518131444604850c9c7b3c7c7af4d838cc2197c0e083dd00bd35463458d3f97aa128232ac5b1155d01de32a897680eb0d5c006407380e601dc03a800c994724ec7cd4c6f8da212ec3984c499e760d5c1cc4c3585ca14a43ab4bf38a760fba4fbcab70ad22b524d3c705134d277e2e08ad6934f1c0c006491f8c022fcc585419d90ea234449882f905ee15343bd819d075a118410f84fc923b2bfc6028b00923730c4624850c922f1c0472d49118f5e175c3d248e784fa09fc3e984491b4923960d081e691a7072c50148cf8986329244dc3931e2e11e4792488d952a1d8c54348898ac61cf45d9888b0ee61a942a646e5806200cc65c899c8cdb1e3412687908ba313244c8453f89863cd21e8c5c107a1123e170847b8f8a1d5a234caf90ec22c021bac36b00190c5623d84ea80ff01f41ba403d85ae0a9201bc46909b1006e60686f3091e19d2006c00d0a7d004e50985fc80231b9433a400d801a269a007c3df0cbd003643280130022003c01b83150ba2247401e8c3511a6075c3b189f70d321a4c47288cf001a006c1f98bf511fa21142e48139122d003601e8c3511a6004c008800f0d26233c317869911ca174448e876313ee1d64651891b123e130c2b483c5164e1d24006827b035219b46c08888807b004c008800f062a1f0c2e8891d007a19b4170803b111a1a6434988e5119e01fc66c801a80ff234c0eb89110026004400783f317ea23f44228eff00fe376c06e488d807a2d94336403d850a24440088013111a2d643b589f70fba31bc00d85c1007a277c44d403d803623940088013001e247c26185d1123a09cc01e8037078a04e448b855f164e2c8c31888d311ce32363468cf898df0044009800f16b20a1401b8c8d05ca14a47ea49df8d2631ba446c7c31bb60044009800f1112277c0088013001e247c2e8891d12220d1418a82cd04e60a143e188d301ba075c4fb82b30986217c4ad862f0c6e226c47386930d9a1d346378661111a394c76b45d18026004400789a705b6174269bc5ad1da1328e28d8d8293bf0044009800f007a277c3468682991303240c6810098bb05342d3447588ea11e431443a19c7a0e847b44c498816143c06fc0e301be301c01c4c25863e2f143828d369813142c0bb84a0976f2edc3c64c01860620d2497c03b05ae35423dcc51b05c610cc065892f020a04243dc8eb082d70b8c4178e2302d631225deceb31bf92d6e61b8e5b01c63daa59cc4470dd61aba409c7c30a6a0b9466787dd1e121d5c5658aa915ee1a4c51883f310262bba364c9f50ec62842002cbb31706130c41a877309b208a409a846b0fd21f540268809112224343648005016e0a3c59c8eaf1191001600280991df11b265c184c309b211ac44583c507721b2459c80b70132025c46486a51a1d2ce65c184d908d6370477487ca963b329c27783dd0b4929867778c18925f14d421980c31e2e0e4c23c85a487673a5453043a1897e0174138413185c600ee629868d16ca1e6c0988a8900762a542d88a8680771a345b28c8900762a4a06dc20505ed00ee06d87670d1a2d9401d8f09024230942928a831fde24c447688b915162a0454783c51c9618c435d83a081b71e6c62981310d1a2d9454480db0d1a2d9454243a18162194c0d482a686e72c0c2d88ad682631a345b281311f722a12098cc890d1a2d94549868d0f362d9454a868d16ca314c01d8f0915120dcc498892b126a22e45e78b7d0fc60ef46518bed049a2a0c43485fd09ea32cc4be813114250dce3468b65024200ec7848c5d1fde33e41f48a8115162a0c45483c502e30e8446140db8b6e2a5201dcc0105ae3c2460082d719121e6c3468c5302422d9477b876b05ae302406d80f3058a2ef401d81e502e20dca06dcc5d181214a416b82a71e4e24ba01dcc090a5240c462e8ef70ed60b5c2ae82c5177a07940f1833f1a7e0dcc497855b01b602c43b3844300760ecc33e86e716722b8c55c8b030c1a084c5f68b1d09b92ce65ad8f9316723dfa6c9cf951525300660085351b25393600c83af1d692c565498563150d0f863da87870dbe2c4c36e80cd09e22c5400c83e09b27314c6a887630eb23bda6b4c631151d3546346860f18a61a345b28a891aa21dac090875f18a61a345b28d9d050a2a4c5458a51152a2a0c5428a8718ba2a041e28b31116a22e45be8fa49aa31a345b2905518a604843468b6505c6322454a8a85151209742db8bed127e24f45e78bb309f60fa467c8a511efe2fdc1c48a7c98a71a3462947199582295c54c8e4d0e3135162e088a899f739943b18b66827f103c7ab807d027d2d9e5b38ee11555097612e8a68989b364c53249d393a62c0a5a2cacf15ae1aec569442d904a1374109caa7078a2bb20c0cacf155a2b4c54d863118f104fe3818f688243048434682e3199504863468121002e04fc16b82131bfa280c5a2840b075e10240f289af0cbe39f40c0883a842710b409087131f6d04fe09082130816048410983af027d30061718c2484271a34109413f885a1f043468121002e2d9432f883b0e26031c50181e700f203b409f4b679dc2354224ec4f1009e0a92216c68d17410d9e549856915050c8612e8d9a82431a340908ba0863f2f1462642139d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c7ce84d31fba07bc65488c911ee3b7449e88c30eba1a646ce8c4f20e6218c6688c9d148907be3ac825d0d1a039c06e8fdd0d323b5c3da875f05c21d6c19585bd1f3a1e1c152855d17ba02c430d84db116a2d3c4138edd04f63e5c49340e781ba1ed45b680e703de03e462041ef8f6e1d6c3af87b50eb2134c7ee875d04ba1a643468ed703f6293c11081ee83f71ed472341ef81ce1edc12e868d1dae1d6c7ce875f01ba1ed45b682db0eb2134c7ee875d0d323674527818b01ea2c4c16182c5067e0df40e58d9f0f2a1e1c2f48b9b127e15741908eed1172342c57340e78f6e09743468ed70eb63e743af80dd0f6a2db416d875909a63f743ae86991f0a1e04073832f06561e0c7cb81ef1b3a293c25a81fb039607a400c83e308fe110c11084130bd212a45218a7504ea0b1a2f4caa114d628e4338895b11ed12a6190855f1a16369c2a64413953a2b345c98add0ba22afa110cd9d1f3a134c07e8f1318fe372c190895b0abe230c6ab41fb85820b141bd88f50441039e3da825d01ba0b6c3c08f850f6e134c3ae8787072e0e741ae872f0e3a0034073814b0b4211cc3db80dd05b61ed45b687590eba097434c868d1f2e03cc2f48edb0952006420940e781ba0b6c3da8397067e09743c087870aba1edc3ad875f0eb2134c7ee875d0d3226bc3468ed718823e5c07f8d9d149e034407381fb1b973e7407e8f1318fe3ffc1e28275164d1e063c08f248c37186c7874d3d8b2e0cba110c0d101ea0e6c19f8d9f03f71e547808b9a83df34f400640dd8eb2097434c8a810eba2a1c0f781fb0ebe097434687b519b203741104d698f6a285629d8bbe844329445468a95150a29a413d862f0b823fca06ec25d0d1a1ed40f78cd903f63f743ae87cd1b3a037450a855f04422a1250acadd157e18bc1f983d11b9507ee76b8a8a83df1ed40fd8e4703f63f743ae825d0d1a3b5c3da832103de2a52190cacf157a288c5688a3f078a06d45bb87cd11d2367477541ef8ebe07ba110cb23151907be12e868d1fba3b5c54285c115162a3463a88c711f6227446188eb07e60f143178d6917ea10945a681ef142907ee12e868d151a3b5c3b78a8b134a279450d8a51146e0f140eb82cd03f60c841104fdd8eba3b445b38fdd09863e5c5434fdd9da22a0c768875d1f2e2d9a32ac65515593f5e56884c315653f1e56784c315613e4651184c3143d3cae02e80590b42322a768c7b51ade3b4268dcac31a362b12768c25d0d3226bc76b84e51b8f28a420dc027083528a63da8cd9083513963da8dda87c30b845ee832b054a13941f0486388361ed46ed825d0d1a1d6413988630d323b5c3af875b1f3a313c5dd880111ee24f45948edd19a232745508a2918fa2aca5ddcf9d1191218e76b8a4316922974431875915dd218e76b825d0d1a2b9c51382cd03ae218c15983450ebe29d2431ced704ba1a345738a2710c623ec6888dc688373b5c545825d0d1a2a343ac841b146e286c52881d7059a0c843af8a68883728dc12e8699150207ee43188fb1776217c475862f143629440eb8c8f036a0b340fd841b16ed35a63178ed084bb1ed43a6853504b9275e54284c9150d09763da874d0e9e1d6c3af875d0eb23b5c29d82e305ca14a429e82dd1b3a2a2c5b38a83149e09746548a851ad2275a527c75b0eb23cac572855f149d35a66b48d9f1ab63d3250cc07b00f21c4250aca1904ea2852057c0af00e52bf61b18398924f297c4938a5a81cf3e746cf82c7164e0f1407e403981ce00e2527caef1576293c57e4f699506130c5434ed59daa2aea64ec34519393b5e34987b50e9a3b5c34986d70f6a1d3c17282569daf3b5c34986d70cc208bc32f87b50a5a16643c38f690e9e0e2c0e1874500323e4276bc6d70d261ed43a6853b1dad094e13082530e65095e76b82570cc11de62928691080a1de42538c089f8706443e3839c88a71a542294fbf84da0d841cd4a2b94561aec5134f4f83223b047a74fbb8f0e0dec83d4f8584da3e127dcc82711d222d45a6829509b93c3e3c18f0f0b313ede0c887bd05be0cac1ce898104de2c4c2cc8f8e9f67064429c862c9f4b18ec464819b0ce5325e2c98c969f370bfc74c85529f2b211c4844f8f865636de3df87868e4f28f46db85b70ec6293215dc019057516f61958b130e4e16f4152425784ae09c611782709eff16640e08ff69ed31b5c03687b50d261d342278f691dae095c1384f6b84e21cd2486c0c712193da63dd85990e8a1e1c25d8332921b0b5415246cb921a1b2a060c0c100e53d7e2158f8e9e93239437e4ebb8bb63aea79ac5c10f293c96393839c9e431eac3a64ef99e520a8a040c5b701a2020275dc5dd00193a66423887897d7103c7ab8bea9367128c0bb800c8dff14b45aa46fd9d761a0c7018ffb1365133600c8015099a19e433043e58dfa1bfc00640dd95ca134c06e8ad90abe0b7457b8acb1b3a0f945778b2310462aa21f2c55f05ba0ab450889d113160f941f985c908ca230c349874f0f6a001458147b78f6e1f326fdc6890119366e6fd877280ff01ec03f4d7f84f63a646cd470b8e1635fa779c0c9029a13b2777c53505c6032c0824ee9881a2f5479f48c18a6a2302028c8e111be22e45d9842d00a220d2770c8ed117220a45a6829109bd179e2f3800c9d6716c467b4eb18282017a405cbcf11722d9c6ab880b2069) (ReplayFast.packedGroup 6 0x1fca5c7c0e31ef52dce1b18f52914b1f1c2ea85d90fe7269c006826d0e65196613e8ee28b97144428680e31a7d037e205840d01bd05be0b78ada884b1b0c35d89648017002c642424b9e860dec3f9416f8d762b7a091c5cb1df9027656286bb1581002e212809d08ee0b2c3ee87c30076333c44f8f9d001631340138aa3148e2d142b48a150076291c5b380f304f6125418b8659180626f44fe8ac115ce2e0c12540f396ce2c9c41583c5108a1b52005c7c3007630743e68d6f001605bc09188a501e6318c3b6835f1ced22960b78bfd0ed9048e4528122884b11dc1658c850f86379404e8477145619ac64287c305962e7c55187dd113e333c7ce8a47168a2d9c2b48cc515d22b0457383f3084a049429d85b513a52a8e55a86bb1561227e55186bb153d10967ce8425116a22ec45b8b2918fa1b566d98fae884b209426c8dc116be022c05a83c507722ba44de89fd158236cc36187ed0fa618fc57381d1044107b63e18de4813b11dc1658bf715da0274525900d190a1f743e18aa7173e2ae41098b4d11e22ca43ef8ccf1572183426e828b1001027651784770596027464287dd004e1f0c01d8ab919b207b204ecaed08ee0b2c04e8c8483e70d6c1ae800c83e33dbc69d41ed95ea2a9c56483f315da084c0f986d503da07c45eb874683e723dc47e88eb113e2ddc0f98424813b1f743e1803b154e33646b78af5013a2db655c8cd9142a2b243bc8ef716452d8e5738f9d0f521f044e98fff15b605ac5aeca61158128d666c8a15158a28d456f466b8cd6290a5aac7c71e860e5c1ca818f04de017a3ffcebb0f4912de34784b70e61094638086871bda1ec4501825311c905be18b825105a60d4c5f882c1002e0c0412c81a5045a1ffa00bc01702de005200bc0ad02de005a59cc60709d610ac7fd4b198a2e10342864afd83122bf253fc3431ffa3aea0d8cc0d0de606c215bc2b7058129a63798b7890cb1574760447b85b611ea24ac4950d1a21945344a7985ae00ea1f7c52d07dd29de0d081c294eb1a441f04495892a29a230dc5290c3529c62908a6c892b28a424a4a6f8a5a29b63498b5494d7381427747a38b5a1e8c2e44495892a2d645344a4f85b6258224aca47149e29b453b849514d1293e52787dd14d1293e53a8a4714e229b406e8a7d0ad229ac2618a7718da1aec3b08a78946b16b4591449594e2130c53a862f05ca29fc3ee8a6b078a28d45378529171e29f42b48c4b092a1d2251ac5c1164615a406e8a7c94530b944d1c69316c5264e29a87528e7b06bc39e8e7a931f064416c839a911f23c43ef8cae896300fc44784b0924f05640bf40059706001441248f584f202cc14d473d8e7a1d045e148d98a323a4206dc27b0fa61f3c3fc834101b5218e202851f1c95046601c8119015d212e29784ed1d0e02fa3dcc5ab0a191ede20c84d88f6b18bc11043a380420e8a30dc4a90c350f460108ed8824b18dc1e8411d8c6e2ce204ec763013901ce08e807282330464039411f823e01ca074c0e900e502ee05d8072817f02fc03940bd817a01ca055c0ab00e5024e0498072802f005c0924015802a0492076c01501d91e9e1b589e286cf0d9c5434781819216541ed84f28ef32b5c57185ad15911cb605888248def02c406881048c43032429a81008b873e2c55945bf9996030415242b188fa0e5c1ca81470466017a125c73f07e6130c46188f720fe16fc2808c190ce6170c04f82b104961e9a30dc0e505ba26bc5ae816b1fa913964d78eca82d30fcc2648637123228d2013c0cb05c626bc219816909ca009c1ee8d1f18a20a9a272c4e519b105a677782e30a6a33f40b488d91e2e03b22acc0cb0ab117b62b18eb28bd309cc31782cd1c81006e0eb883310be23dc49e81f700ae075400d884a8b6b0b94693443182222c621d1c54f0a9a04ac1d18b168327039416e8b07032610c446b406980ce01a437b41938586041c0828fc10192064a1a7c5b70ae62cc445a8b8311722df446f89310f2219b42da877710d20d3a009c5b7116a2e0c45c8b7d1792237c68e8d470cda004a2decb891b61142e13981b51cc11396171852907261ee43108cfc89530b742948e35160e13944d184a889cb14a4583840d1c6a05e42f644b59eda0d743418d3f057e3d82254cf730a16352223fc1791669110e2af83c518d5106e0658eaa88272b745b98ae487c7354c4ff85ab07d23cfa1f0c77917d10df629b83ee8643102c33e41eb84be07aa12ec345131d085610a840d195907be5498a831b862a2209cc4471e7103763da83211bb61d7c09c81ef0f6a03747ee875d04ba1a643468ed715622a5c5568ab3147618bc53682750f9a391c5578d37155504e60f7832105b61ed45b6875d04ba3b5c6208139065616f43c38ca10c363cac78180f316ad0c8606e8ed115050b1e13a882a84430fcc4c98c7483df07bc110825d1dae1a644d78dc6844307bc06e8a8283df07bc06e8fdd0eba097434c868d1dae3e5c2728ab1152e2ab450f8a55155618bc1f98c8f11ee23f442285c9155e1d7c3ad8d6919522eea0f7c0dd04ba1a343da8ab31bb628a406e825d0d1a2acc34c89af1dae106a09cc7b504ba1a6476b83e081cf0d146bf40dd83de039c06e825d0d3226bc3da8f9703220b9409c853b0e5a3c3c0bb8f4e83f72f6451c41ef81ba1ed4667825d01ce1d643af875b0d1a)) (q (ReplayFast.packedGroup 6 0x18bc4648f6904622ab47c88bdb11d606d4133829c84632ecc2f087c316ce21cc184876f04ea0a141748ef70a8e14a417c833f0461282e16588ae879327941e489ed16b228221e4cbb30792178223dcf4513c90f262698bdb0ae615a44fc89f51412291c1e480b10a7611ec53689fc88f714ec5ed89d513120b2c16689e513ba3b2c643847a8793134c523806500c601840238043008a0c2413a8299053a0b2c29d8ba712ca06d44ea41998c8e06621cdc26d0f8e06447e1839b009e096a1d2c3a50a9a22a422f8a0b091600fc70f83c892bb01c44ae8e22949b18d414088269463419c82b82c292a307cc4a84149846a052402f45378d8a3b94112448f8a6e123a4c5cbcb1e2924ee6b88aaa888332bc1db85f9088222a2409c6971745064e54a87dd03251f36170803a86f31d9c6ce41939462064c5338379004e2934166881315291b3e0de805e86f32a5449d8aa90f9a2b943e186cf06f1064e49d87cd03262a543e18acb15522b9406e8c271606328c45a88b70d9e2bdc5238f2e86f303745818abb159628444c589d115ee291c56c85c90cd6230a0c9c9af0f9a264c803841b0d26064c3b48378936f032c370493b933e2a523e6c7cd0f8237523e6c7c10a762ea44db8a4d148e3b5457b853b0f82033c5188a6d15de24ec0da862f16ee23a43e68c0514cd26de4db8eb9152926de3e0853b17c22aec06e8b03148e2b642b48ed5019e2aa457b8acb07e6308c349893b199a26da61bc5eb11ed10ee0c48c488463306c172819107360e5c788823100be05340a4862d1d9610ec4d74c2b84e6381a602c273104d05c60b888a897cf14c4387499385ba264a5e0c4c31231285e1f48d66886714b475b441b85c614d4219841a911b1a2432f46e1854e07045e082a48b3b16b42db888c800702e40018a16866338a4331865f03421c4c68942a99a820cc46a081c1055235040e0859d0dc213a43324b95986e149c0718d510a19280661283a08f5709cc0b440f18a7629b407844ef84c63e9a078ca0117e603c47638a8c81e33b1c51b8be718fa1eac29d8751059630146158bf30eca32b43b187ab0eca2a1c29d87510986132454285d7172a14347d480f1181e13bc5414cad8c5e03745498495104e21444c48a1a98fb14ec34c8f2098571d946548c058f561f325f3cec715152e6e0c4800c8a8b1dec2a286ae96bb1d847ce41e18dfa2ba403e807903c2320c6e983af1c512ba670b86fc954737243ff4a35878a1aec7c18b89138528ae574816f196914862908e08940b158c2648e950d5632924e9cf9d15ce3ffc54f8aef16ba2b6a4a5c8eb176619343b983b71da5227e0c98b5914a1064e29a82dd1ade307478488230f521f047ce8a81151a2a3c5448a950dd229840c98a848cd715a400245b58bb22f9a0cdc2d51a3d05be04c906e813b1f043e640998ede32145ac876f190a02640cd889f02de02720cdc76f0fba32120b7c6bb0ede32145518b9b148e2d142b48a350f8616d45918e5081332a8c3b78c851736291c5a284c30ad23e74335809913a61d9424a85e104ea3a9a04cc66b15461dbc6428b9b148e2d1426185691f3a066c0b78a2b12961a6444f8cc50131252e2da876f190a2e6c5238b45154628d43e18f9d18561ae460286e70dd21cc44e28a05095615a44a5800511bd301626185690f1a301449f88b910520a3c412419b8ede32140cd86bb15462e6c5238b450ad21f0c3ee8c7c946b1dbc64287c3173628d44e98cad1546291c5a285b10ad205bc0cd8ce90d7631f663e889e995b1dbc5ac8c848bd309cc0da85e9003528d63b78c850eca1254005c76f0ec62d1464287c30b6a2e6c02987dd01322a8c44f86bb0ad228d463e800b0cd5179e2f285e6991f15bc6b945b5973616d263fcf1f1a99266e25c899a98fb2bc41e287dd05ca130c4d78ecb0162137c45d8b29146a3862635c765092931463b5849497371dbc6428b9b0ede32146f282e520dd313e29a8ba896e717745b94c21857e1a12606c5d50bb200325cfc3fb0019279e38189e697371f0c837400b801605ba5b1c6e71b09266e3d8899a8dab1ccc6be871080171b540058aa28dab41bc14285f500a60732005c6d50d1a3e7434c889f0ede002c515830904ea332404c46d5a0de0a142fa81cd0cef0b9461045b595ce1aec57844658f861b3a1d1c2e51525066e7a2809881e7209c45a8824813b04c404cc0f31516066c7ff876f13a60b745cf8a47168a2a8c5738f9d0fba227c04c853f0139066e16e85b481e71dbc64280f3181902665cf889f01321dbc07289af1db620bc082814319ae312c5b18cd881e70b94545409995ce3e7457486c10d8627f44de876f0a7614a429a853d02de3e4c04e8aa3148e227c5cd84c107e62d1436a80f308ca230c46380991706222c47d8b310a9a0e8c350819b0ced16d65cf8aa30ede291c5a285691f8e2b9c7ce8ae90b6a14ec294853d1b661b5404e889f11863bb44458c4d8d4215322dac5b5151530363b78c85173e291c7e38ae71f3a28ac62681d7181a274c3d487510a7614a429e8db3013a088444f4c0d95ce1dbc6268c85173e291c7e38b451f3a28ac5518fab15161f0c3ee889f0a7e32c456088f719b22d244644b9f973e1f0c5454c038ec62fa6523892f17bb1dac5ebc1cd09292e6e2db8db30ec6274a5c9c26f1e3d1fce3e389a71cea) (q (ReplayFast.packedGroup 6 0x2f6c13a8309053a00841e488731766302c3bb846d026e000c321809b01721f544ed881b1012232435382f705fa057404b8231022d02e65ed827506120a745d98777026e302c3c2807703de21cc10f87fd05fa057404b80b90ad2045c40c886d16020d1412e436d8f8e263a05ccbdb04ea0c2414e88731766302c10f82fd012e1ff43bb81370f0a01dc0f78b01068a02e4402886b04bb0104168409b97b609d4184829d17661ddc09b8c0b079221cc26a809b04ba087c3fe82fd02ba151c705425d8136135409b846d004237ca001cbdb04ea0c2414e8bb30eee04dc010800309aa026c05c8bb306121ddc605846d00ee0f2443982751006202440a87d51cfe087c3fe8aef05fa0d242a38116800709d45d98c0b02de1a745ed8309053a07bc0018aea846320d405c400397660c243bb8137181611b401083c910e609d473f8e7b0faa1fc440d88091086000c10485690461091e2fa857e84632ecc1e083090eee302c439827509aa02cc464811702ba305460b8231048d096e5d983090eee15bc605846d079221cc13a861504b5086e10d8c1484b70664464418387922ecc1848c0b0eee15bc74f846d079221cc18482750306185446441838c7e1b0c2f040778c8e1d8c5d9830900ee1ae43bd855d03060db412e89d70f5e096c28b87151f5909760c186470ec607bc12e85d714162b5212ec36d17660c2403b86b90ef6157432387af1b2209746c88707173612421b6c76317660c2403b86b90ef607bc4fb4183830601da12ec7a506c6097215fc62f1581097600684b90a5e188a0c1c27503de191c5d983090d721dec0c1855d0f5e1d8c1e488731392260c56a89f70ada15bc12d825d057e01e43ff833f0ec2305460b8af9040e080c0898e33162d0976579825d15f22324366862f15d50afe3b181ef15aa191c3d78873057e01f424087ff0ec20cfc57c8c15040610c215fc6470f5e07bc0068a2d057e0c7c59a867d0f4a182c59c42bf8f1207bc475868715d625a4234425b8f5e175c4888517172e326c7d6850d09d605d425c8725166a303a0c1c55d0f5e1bec38087070e121c5475d800d0c52060c41d8bba80ef191c3b181ef04ea1d4c03b870115e6097448c876315aa1c1c384800d09862adc0718b96842b1c2475d870709c6003203bc7530c8e1ebc3b1878917b60c2413a825b00ee08543ff8911057e246467d88af13ad0afe3d78a8d04da263a12ec72d15a90856323876304ea0d7c5438db9151a097454240a99392260c586407784b61d4c32387af042a01dc398867f154612e43d340778d3a191c3d7876317b62ecc4758309050a1a1c347816f12f61dec03b855d0ad215b42b782bf0f4a1ffc2ed9067115607947fd82cb05922d4c7bc80a8857f0f24439833f06be0da41b58c15182e00341028203022212043e889a5161508562eb891106d20dac10a8f63057e3dda12dc7530d3a191c3d78bb306120ba448585d71222289c533868702de1dec2ae8a73132e1cdc12d8629070e0db24cbc64714e6175c0f784b9132e36445484a738c8e07bc5b98a9094cf191c2eb89110f5e1ccc6188bc5001a05d47bd4a278ea621cc323890b12220cfc60a8203040e305c3b181ef07920c2413a890310e627244c18ad514c62bcc7198111022613f406d86c10239242e3a981ef04ea242c48c8af30ea607bc13a890b119218c432387af144e1a1c5754a278e621ccc33f867d097212f45e2840f0032079a505c4c9158d25ee0f78ad492171e2467d864717b60c2413a88af03de2a42457c7af115e3aec7fe86070c16184c2768a0b1f7d22be3d787a51cb6266c25c826f070e3c7c314483d96e61fca271c6650cc21ebc0c484750ec61c7438d8afd0c5218ac2718c5c8ea707bc3b08af8886307bc4c189c9079221cc60a8c17040a0434218472d958e0974579423b85b20d7c6c887a50e0e08ea323c76303de2ecc1848d970eed17864398e330d4e178230ac547175e065c6ef45e189fa0bf223fc3090b850976264891883df07bc12e8bb308fe302a0ccc2271ece06622e1c77b08ff1d840b7425d84ba1d8c0f7c1ef03250d9e5ea847e84bb07bc12e819301e21dbc1b385351ded0d9e5d985e084cf1a4c3d48ddc84bb2f6c5d986930ea60b2c6058b530d7209720f7c1ef0002099c1b38a6f15150d9e00081ef04ce1f042968bdb14362624166864914a1099e0008e3103dd09760d486608463019c08b41ef976608c452381ef04ba099c1b385c30ae617822e1c7c31bf62b6a1b3c2311766190c12e83090ede0d9a133c25d03de08c45d983090ede099c32183678ece1852133cbb30612302c35c8a4717b62ac4344866103521e1416587c31df509760f782311e8a291a0f7c23117661dbc14282e903de2fcc523423197660c243b7828505d208c47b48367150e07bc541877b0bea170c4af89a504cd08c65d986471e8a2ecc118825d159e2a1c53986478ede3bdc2f0425d8462191c5418ab10d26309c52a825d18362aba323cbb3061220d22e1c309098615a413a85c315b62a2c5ed8b830c8e297416d8961135e14ec3968e6e8c8f0b943ee89af144e3b2c16688ae8b872ecc184877b0d722e0c3498d090cbd08c65d983090ede08c44bd8ab313822b442e18fd70ef6099e35d86c50d8e0f244398bdb061209d44ad8e7b0c66191c27e8209121620f2118c30904ea) (ReplayFast.packedGroup 6 0x1fe22cec04300121fd22bfc00900861f5a035c009008601aa2bcc0430fa915de02187f0809b010c026456d80861fb22a3c0430fa1146602187e88a0b00246d5450380862e12271c00900863192255ca890b3a2a12248c1230c0a21a2247c699091d121e7788aed15722fdc109865088f71adc2398e6488e31a3c43144699e3e3a8a218c0dd14c9109e52c8a5d14b6110c5294425a05e29ea211ca8b1de22a3a1f0cb0114f62bcc5758a630c5e0e2212dc1910a4e096c76043c98f623efa077c0ef05490e1e05e82a4868714e40c8886484bb032c7d883271ea9096e25e834307363032127c19119b9002600489c8848f387431542458baa2c62118c10f0f0e09bc6a0421b84de16620f7c3fb038f269c7ad404788a600d622785568067101429385ca805f1ecc02340098012270423289a4801300244d889c9005e00cc01a81ef0c6e18bc4e289bd0d9a071c33a86e70d262dfc3a6825700da204c5d5865f0cc23b3449286b683df15dc0e3c0091362272401781c719b226620e3c8ff10ce071c4ce86e5059a26520e3c9c9005e002472389b08333179446d402f805e2722018c519185100be3e189a4800f04b40034009833226d42648009006600bc0188947006a27240e389cd03de141446188c71766222c44e88fb17ea19cc33a89bd0c6e1b9c4e286cd0cbe0edc0fa89b90f821cc425584bd084626a20fac0430ac635643bb854d0a9e08a4230812d13b507be2e085ad032603c44dc41c781ba27220ccc9c9001219a40cc86ff148d066600481991196219c0e3899d186626920e3c76313a200cc0188e9b18a106663b189d1137216dc01880350a0500263348033006200d44e481c7137a18bc5fa88f711fa23ac4228199135a07bc4da8763001227444a489b90b6e140a0f7c9c90d3226a401a8033038e26f45fa88fd108a00c426485c90a0a26e42e080f10325071e34989c8833313d44be41978a9e0bb43c841378d1e0c7a090c7271481028606e8ad48113277c56440878cc60ebc59e40859dee2b243bc8ab9042605c2041c57b1b75010e02189d480df10145ca40658dae0cbc64b40638b2239c2021c043141101861958fca808f0b4c11d8ebb03223e12021c04303dd011629a8e37105e05b4582404393ca1f0c03787dd0086333c7da404380c2018c02280650086011c4f2808513b2226445080030fc2278404189dd05b6309c1a982c112ca072c0cc408380c2018c02280650086011c0378a0f010e020c1668e3a810b27943ee806d00c2018c02280650086011c0378a0f12ca18bc04489dd03ae27943e189e9130e0212044c9e50f861dbc0308063008a0194021804700de283c5ba8c27183a1a644b289e90c5e02241a9835f142214a44f88b21010a0fcc44b81cb116e2d5c6b380d113ea140c2d580a080a3130c028408980c2018c02280650086011c0378a0f184e259431787c316ea1a644f48e77039634ec042c9f116420fcc429889680df282409b8045008e01840318065008601bc4b281c7035202240228065008e018c021806112fe021472c40898d1a0114023806100c60194021806f12ca071c0d4813712fe0224042c085106502260e381a9010e020c0fc81cb05960114023806100c60194021806f12ca071c0d4813712fe020c044868307d20484213883f13d1048644c808591d63bc40f7406f941211ec50481f5038e06a4042806f032e04820fac2cb1df61f0c4f2412182421a24043808303ea072c37e85290435065e41c87e3032e086e69289e4810b0374506808701060214044878901e21c043cd86c913f2344c1658563039608c4301406f843601bc50442379fbe070a037c68b06fa03745f38dfd13f228344f6806f07c227c2118cce303e9086e20289f107fe1a2c0e38a0906fa037409089f9141a2f9c4f6806f0cfe37fc0d0865d1ebe353c0e1406f8ae61304373870100de2842104c5330e1d071e50481c703df037450641c98d1a1f0c61a41c78d1a04dc0228065008e018c021806112fe071c4f2847b13f2072446089ec839315cc5b587ee838f01940318061008e010c35c84250d12198209bc137026228220cbc9f9142240cc2db852913e104de0cb81371be227f20dcc769075504de4ec875b141a04dc0e5819910660f243b489e0833306d4043808303f104de09b8e68832f04dc4928197038e07240d0805d046e1be4732868083071b340c18640832f249409b8641026e19740c1c6f90ece1adc2388f1919f104de3468a08825f121c2fe41178312187c1f28fe081730b7c7e1407790761b6c122400383de01dc0018b00814b165459f400383de000c54840678a5e148c58d400383de27240018023079221cc5d9830918161ddc113846d014a02e460a819700ce06d44ed86a70006008c5d98c0b06121ddc236822707921fa403b8275050a060c46481cd1b7e091a033cbb318160c243bb846d0006089c01183c90fda07bc4e482750332096c03388c88173000c0118bb318160c243bb846d044e0f2405287d510de20240f78bdb04ea0d14020819905a20a6446484d51d9d02960f7887317b60c243b78275050a0ba40938579025e093c57082f905961f1c0c8833f1f79019e0018bb31816089c184877708da0f2401187f110861fb441687d5103621cc13a81b919220824052811700ce057410d409b81fe040c29c89ae8007)))) (q (q (ReplayFast.packedGroup 6 0x14ec306c8b70fbe00b437b84dc8b6f0b1c07382e90ed9039e5498433148e3d1416380e717b9117653c808481cf02142198a79148d021621982c7010a291c49780850ed61254073853b058e0732042c0e70a760b1c2948fa108661834564842d15da2a9c5328ab91dee021459183e915ea24bc3468a4b201a33e4139845c81cf039c549445d95da2bec5fb86e3090d039e6928a2f08662ae41638a470142130c2168aed15ea18bc5818a650426075c22e8a4b1f460b34073445d88ba2efa040c33f010116b643e88ac8a0f128c162817913c510ce5ac8a92885b28a454944078fba2a4a1d1c7c512290b1e26582c684b3096472442c781e21d8c0058aa7080e1de456484c90ec21d9424a8a2f07461a4c3468aed17ee2bd480b87b5108a072c0eb82c714ca292c0488a92827f102409f43a38f520e8c3a744079a422a4a1c0c7a90e022ea43d2850718790de636c8cbc86c7017c7a1814b054904862d681210f12300c6ce412189561f0c2d68379080e16ac0c98cfb0ec60d8c3b285430702125431b842d00da309c0908ca91a5910b62d681930ec636d42558379080e10cc2a1800b19f61dbc6d9887f126223b445c89691de204840d482e116ca0a9c34c80b1085916b65ac84aa89e71a4c71443798ec2064c3c4837889cf0f145c58e4e887310e427944e5816602d440c448f8da63a8222ac59d10c50e0656e8381158510ce51283811441101e56f8ac5070316dc2d681930ec6002a1b1cf5306c20d8c006868d187a100c0f68c3f07022faa0c0c40708a9002e0058a86811b26245c0896880170284690808d159e1f7454d80a100a62ab41e280f101ba3bdc511800b147e06d455e8ce10c5e2b4434686768017037456b80a10f5203c40468acf03022b445438ba50d322a6c0298cd90eca2ab477b8abd092a32d43b0800a830302843468ba5150d028654384e512de2b340468acf08662ab40508a3f1d720b84629848f16ce2b442738a9a814325bc56680a11e8a2b42050c181092a028456b830914460234567896f159a064c4cc8e0d14b110ce0508ad7030212544b78acd0326288c0468acf07de10cc4068ad1147e2964184899889cb25bc5668a8720c225bc5668a87144602345678a3f036a139442b8b29011a2b3c7188c1b0fba2ab43468a9b1b7a2b42272c0a115ae060424a82751446023456781b5150e0c0c4b78acd16a60a7416580b112c213924cec7c1142926660da8273059a0a5c5b48bdb0d8e006a21dcfe1097212ec21d800c83031da4050896f159a02345a28999147e2a1c170831708663ae4152848f16ce02c40c0499995a62a1c0468acf01422b5c511896f159a25a44748b4f03263d145688d11193229640e582db1e6d25be54388d716b22ab246bc0a112de2af42fa84d316ce2b5c77b819311ae29640468acf150e004c3ee8d33166125be4cf8a8691af17d4269896f0a520b7432488d70d321f0c30d496f855a17d455e8d9d13322a6c050808d159e0f1426985f5032625bc56b8ef716460d3c568892f147d110645c8bcf0881266634c8c33150d265e3a98776932b3c743c7408d811a1f0c543408d950e1a4c046493980fa01e449c4987830e3a3c08042319e1a08c24accf1b0cc1060e34381828cf30eac35b867912b125f644588c292f70cbc6db49799fb23272118c6d70f7a1dfc343832f00ca08c2092c3f3024925d610282030271259629886971d2122460268890929303a476d49479f123812490c53505c626da48fc5ef1f0d242e03e87071ed522b62ce88ac91cf01f403c8c8291b70c2c33542a1854213c246cc4f107ba3d0a465c20709f90af615e80ae915f016472e822f167d1b8606582d50a3a1b82455cf291f990dd61b483749147033406248a18396024244ec0d10911225e61889a71b920032442c0c9029d21fe0b7877290df14143c8486d884a209a432c77317fe218e36186c10a3121665708ac71f3216b43b18ad490a71a5446c4843920204e22aac5550aa21c542b2856c907f28b47e28a6290733cc4287482d837e3842220c7e30881206e6ae8ab2857f0afc56147ef91a224c449f854f0a9a26ec3f748198bca1462054c59d0a31010e02180a8900b010c4ed466b80863732004c009008619aa2f4c0090bd1036e004804301b504e602180090271006e004801a90070024021888480270024009434f80860d3a002c009008600123fec0430012239a3fcc0430012247a02ac043001201521f8c00900860fc20cec009008606721e8c00900860f423fac00900862eda3f8c00900863aa23f7c0431f3d0a36021800905191fb602180091c411fa60218e9e8faf010c6e747d5801226823e9c0091d011f4602180091e091f3e021887e8f97010c0048ec886a3010c0048350885f010c004842e8683010c004834089fb002402184fc856b002402182b48f4f010c66f475380863cca3a6c04316591cb6004804318cd1c9e00480431b491c9600480431bc51c560048bae82670024099470f8012010c4bc46ff8012010c4ba42238086002411146fb8086002449046e580862dba364c00900862cba33ec043176119d600488588cc700246df46018012010c300465d808600246fa46478012284a226c0090899185600487ce8c17010c0048dae8c0b002402188a28c0700243e945e580121f2a2f0c00900862c2a2e5c0090086) (q (ReplayFast.packedGroup 6 0x1418182dd0eca125418482671516290c1af8bfd01de0e5a099c051024200143b1800b09860b1c2b986431a1622d445c887b1262153c3b284950b860bbc5ae8826814700143d4864881430dd4006802b01d607a428a80190821014600287a91c8d001602482ad058e064c2698573000a30cc613868d148e002c26185b100a2073424a80fd12560282028c2c70326134c024800518661a34523800b0b62130c34c87c3184e0b6c3b7857300a217f40be8f850266207473b833f0f2224fc49e808911722ecc44585eb09b21dcc3bb854d1112117c3228229014504ce163819309a60124619868d148e002c2d886990f860b6c3b78ca1054e336418180b1106a202c4984005858e134c0a9895f058e064c2b984c30b620014174813316fa21ec3c8878d0cda35ac2a6854f091a044c17985e1104e1aac1d6872d0c761852099c049058e15cc45a892b0eee416c1818132800b0b1c0c985b109860124156857301fa22d449587770606001451b813385ae2caa002c2c70ae6064c49587730eee08a446e88b50b62130c4af80491aea0b744118a81011600142fe893d02b219aa07ecb7d10f61e443c6866d0a9a153c0ae848d1005012626982c702a6012449f88b9127a130c07e82c70ae613643498573176630ba024c2c7032616c426180fd0ae604cc02484d9076e0f2c514897280930b1c02480fd0266064c2d884c309a615cc344878d0dce37f433f83e9010e06840cb86b91a1222320cbc1930b6219b43c68791098615cc6ac8e95197624c4495848d10f6153c0ae85e1102e065c4dd84db012e04ac08a41978dce19a40c985b10986134c4ab8a5314ae0c8426c872d01260ee449786ab0c2a3a0c5194133832616c42618573116a22e443d89310ee61ddc114854f025a153423087910f1a19b40cb815d0d42123424a876912fd03f602482c7032615cc0fa800b098616c409980fd12ae294c52e8a5f06e618bc5da88b51172347458786c50d8e2df443d85470f2219b42a7815d0bc103f616381930b62130c2b980fd127e24f445c8bb311161dcc43f87770a9a153c230869d025a08a40518d0b12c62a842bb862f110220a41c48273062503f616381930b6215cc4dd849501fa22e449880a081fb064c16385b1137612543c685730ed203f46858faa82670b1c0c981f5001616c42618133009215cc3348213034a24c449588b916fa21ec2a6825502de0dcc6b689bb0bda1e44336872d091a1aac2e5882918221ff21b9ca531a16297212ac76917ad06963e1868d0ee621fc35c86f91cd21cc4129846f03ce069435b41f589a62fa2099c2c709a60124099815397d2235a099c1f5032615cc26185b115162a0468588b5170622e443d88df1262153c2fe87730eee054c114866d12be04ca0fac573127a2ecc12a81f5001509562698777148e1dac497905883eb15cc0c9893d176621fc34e87770ee608a4445893f1172130c2d8854d0a9e11840968d29014725dc4024049858e064c2698373148e002c2d881f500921f740518cff150a2a344af87a71515028e3ee8049058e0dcc0c984d3148e002c2d884c3082e15cc24a8255126224ac49a8b7d10f61f8c3c687910cda2a2c2a6854f151a12340ae862f0bc220a440b80a3022a012c09485ad0bfd095616380490ae602863b4887e80930b1c1b986990326134c523800b0ede167c02487550f86268c050893f127a22e45af8008814316c426185730f1a1b9c773826f07220e2c229805f01421ae46ac8eaf125602c443d8ce5029d02861e18730809307d416383730d32064c2698a47001616c42b9853d009234e454280a1074d07d616383730d32064c2698a47001616c42b9852504aa190c3aa860f1a720e9c2d884c3127a2ecc4458a51151a257c51b8c2b03e90e9e3b4897284ab0dcc34c819309a6291c00587dd0c1e2a34545862f098628dc00d883504aa24c200dc62f061e294450d8273059a06d4464801a86e71f7434882c70326134c2b98373125e0e9c0908a851a72130415c876b1dea230c005878d1ab635121d3c691102610142418bbd0d061c4c266437394ea1a4420b82c7024219a40c984d30ae624bc5428a8b1a7213043b5800b01ce351469883e9106e33e40b7887f1d2a28dc757893101663a141d342c7858e1f7454442c795120b944d18373153a2b6c20384d3148e2b742a182c6880f11945444373933e2a22163cabf02422c8a109c4d3125d05ae186865c828716c447189ba820b0374042c4070109039e4618bcf170624fc65784db077e1fd2050c93f0882250a044c93d111624fc45c856b09b604ac2a74085810a02244d780e7154e10cc55c842d15da0b1c4978af516da1f0c3e08ae31dee05ac1b98b231591022604282dd085a2bb44d7900d011214a40728e23160e38d41628fc11ac5022608280e7085a10cc55c8213154e2bb41638b03159202240508ef7164605c457a83e91919028655384331572021416e82c701ce02842168213160614ec3e081430eae1a343a34143898623a430688f0820b10cc55c842d17ee0b1c07380a1154e117457a8b031fb614fc56489af010a16dc53e82dd0a5203944b6882f1db6041430d8143133a335a22ec08508ba121c2548ac8890f2a9c2198ab9010a0b742168aed145e26bc5fb8afb058e039c05084c304262c0c525900d198a121c77b88e911e2) (ReplayFast.packedGroup 6 0xcc41ea8765041226bc37e88e704b2079c4728959167e1c4c6fe840f00f601fc076862102760514180441587de025434488c087df0fbc209c76b00150fbe3b4813101ba02141f78773126223b4346809511822a3c5458a1b12d228da1f7c0dd010a1a340e480950ac6230454441c987de025204cc76506c902562038a8303921f7404a8765125d025607e83130ed62d9c50f8769156a28ec04a8ab10c62142c04c8104862b11f418a440d89921d2c27f433d88fa11cc35b42db808a28da07ec76b01f907b60a6833c81fb1d9408280fd05b6268c0f6413d827a050465341ed83da0ab43b4889e81fb109c2068193082a002c0f682e90ed203f420985b10016064c0b78f5d127a1e347ff8a8f0016158c0c98d2312562df46a98a8c88273e740b78adb15be065c56e40fd801612ac0b78193055a108c4958b7d0f1a03f4209442783da1a4c4c940fd8ac62a1426480fc8847356454444158d1a264c0f64385924a0e1418041979296065a206c7c103da20342968be1081728dc1f7818483db1da43b280dd010a102c0c98005156a1dac541852105b63cdc32a81cb03da3f3a205c19301ba02140028ab50ed6002c1748b671556102c5418c33149e1a3454b81251565102e0428005032624ec5b3800b1dee001415680fd150624ac613887e880f001408243f5892a29ea1b2c19316010af62248445103103ee0728e350a2a102c1b28e230592352407d82bd023e36a2199c2d50666243477c43e384f2180a005c00b15a90f2e15a8b10878b27ec6f643c38e66184439a43b185b228c21d6c7c71af225ea1d3c4bd0d2a1cc21aac7c706aa0cbc2cb84bb0dba18a41c7873686ab1f1c1aa83a716261cac6af43a789761f1c700897b0e5e0ec21aac7c703c21e1c73e8b1280eb0d5403a43618f8e12e425d800d1e8636441b0826d207d0e86606850887231b142a3438b935e330a0f8c95d01ca07c469d8f6d093e14521c0cc0d1ef904d609a87ce86e714cc748431386261f0c52843138626376c528431394aa001421842dd91c224c449f8d1d0bf21dcc3bb844d08ce1d4a16bc69d0c6e248c6fb8af2859b20ec72a42c78a961aca06dc98314920c243bd8931125620a443884cf09a20be460a8111040e036a15fcbc1156d095628f825484cf064416a831706a61f1c1cb4255880a1a3c6558e5301d21442111c7af04da1c5c3ff421384de31220fdc4450ace15320fac2d3097612e40f98b5483c337a42cc41a58322164c297806319163d042764045808a0614546800515063cf40c9876f15120a140e684950ed22a3c6c981e112562df46aa81a483c3259443f41a58ed625ba022c005150614d450d80450f5227ac3a88a8b059606d43b0842311e6216c4c48c6a808b06140c98001092a2a044d781a500161da40c28a890b622a340028a83151e17c431b86e914a229840228a84834b06140c9800118a1065e47b893d07c506160c281590a5a1f04324418581e2064c54681590a5a294450d82cd14de2a2c4cc830f0bd105660028a828267137c147877a8037262c72240058036267400240f5830e038408340ef801a12e42ea8508813b0f144e1401b80360274002401b800a006c028c7c501dd006e0028a3701ea014426980f103262fcc5238a8d1516002c31784c30ad2006c3bb8a8112620f1477040f5800a14ec53640ef8a76340204ac68903c101460678005800a132c00287a901ea01443498ba080a304cc02880ef024200143b1800b058e05640c28f9d02de109c635816f098615cc38c827b11de058c413882b07e623a445a8845108e2a7c50e82251966025448086fa830b1d84002415981de00140998763058e15cc5738aa1146a1d84578413381ea00143d48cd881eb04cc07a80050a5227aa0a9c87b1cd904ce09980ef00a200145ae81530eca32da0a9c0050ec6002c26182c70ae620a4498876508fe1252099c0f501de014400287630016130c1638573148a290c3d4876519e632a40fd40f58266014407780050ec6002c26182c70ae603d452b8ac1147a0afc5428273104e1f7445a8d0b153103d6099805101de048400287630016130c163857302a603d40ac85c91646230c5a489190ec228aa0acc4c30ae6297c5738273078a2c9c3b08b1e81eb03d455087dd151903d63b1800b098605643ee8a1b151629444af80f482b31d8c00584c3153e294c4b18a1d01eb0b3407a4153948a290c2658b23147104ce00281330d2619dc5424133826603bc00286930cee2a32099c133058e014409080050ec6002c2b9815307e605c41db8693079619dc5478a510f56286a0a9c00509961a4c33b8a80826728a451b40f584e6058c3178185036a23244008743104e2c9c1fb8833118623dc594885b116a0f1c2dc88f50aea088a077c00501ea03bc00287a90e021a341c086770f4a2f5449c83a081eb1a4420a40ef800a1ea402880051bae1d94380868d08ca362c500405185ba01443cd800481471034610851480a3028c00282dd0a7a03bc028830315020d7c3d6839701ea2eb2028c0a30a7a03bc4b1805115322a8409080050ec6002c26182c70ae6134c3b782670eca2a7c24a862f02a6230c45483f50b8624c4495880b105221ec526809504ea24043e9890e81df028c29e805102420014163857309a604cc07782671f5e230c0a9cbb30b8503be00287a90266))) (q (ReplayFast.packedGroup 6 0xb5613a87ec81cf132407341f185aa07c2212c01912b108563ac821486ff01f46124089898602220b5c30b02d50496264812483df1a3c0f7424b86fe092a211c7bd1f75106e28e889a882b147448d440b8d76273a203c79d0cf50fbe23184b083f7130c0fd40218042139202ac5390879008e011805487c31efc7874025804a1fc21edc0250fa90ec60f983b084771ec411d43a38f662bf21c2c2d31a2d0df638184b68563013c15843718a661e0219bc52f191109ae02e826a86631c0450143238bb22e3a18ac3af1ebd0c4e2ad800a82ab055432342fb8eba002a173cd0d07b614cc4d5883a85cb1cd4398826d025100ee798803a85c70b0416981cc800b001442740db800a036a16bc00505ad0afe00282be85c3001441f42db800a2162116c00510d908360028424808700140214067800a019a0f6c00507c107ae00289228393001448e41a7800a224a0ccc0051d59065e0028e12832700146424185800a38aa0b6c0051ee10106002804082bf00146224159800a28b20a3c00515c105160028982827b001457c413b800a0b9a098c00514c504a600287c88243001457f4105800a2a9207ec005158d03e60028ab681e3001452440ed800a2bca06ec00515d5033e002869a818719b43eb40af8a9a154c0af8e26813f3684264809f1d1220ac423854e810b00145638aa5156e32d4575406d800a1d8c0058ac70992216457f8d970a99014e0028a9080a32314498403b817602ba013c91103321c240064015800a260c53d8af90226043415e4005804e014c835802700a60b840678417002a125402880dd0f8601b401d808519b2291c002812100163bdc5b38967155e2ac45558ab3206a1ed44618bcf03960cdc5d9888b11c224fc0488901089a064a029c05308ca009a029c02700a62d645234053880e030c2fa8053147603b451d80271a42005424a85f50002064a076c015092a09d455980cf16ce2aac6da8c75118624640018ab50eb60212029c02701da014c1b240ed8f12030c2fa801517ad030e203805101862aba028c051004d033e06180cf080e2a5a067c4cb004e005424a80cf0d2e0e8c03681cc819f033c2578026819f030c0768313019e0374042837d018600145558193002a12540138aaf185a24f400187cd1475033e18980ed148e2d9c0c98015092a037406780851b3a001440d838881db009c00a84950a4a312c06781cc81872d6401340ad8006230a055c3f3099223ba04cc4fd012900c639288e8804f037404280051506026401387a9189d009e00a8495004e00c40e6409981ba021401382da807b1d8c0054027804e0374042803d02b1009e17180dd010a00144118027150502562aa85610aa101fe35889750d5d00f64c985350062005420d80cb0ab226bc01e8f23087101262dd8b0e808b044417d4031820a0014541852d0f821d44171840b0209005607e83130ed2025400a804901ba02140908031158628840eb8d1b013100c602287c301ba021400280311bb6287a018c0450f8603740428005012a00c46ed8ab2806300c407e831301ba0214002804504e61da403f876b00162ad40b487dd152d01fe5ac8045806202540228104809300c40828005012a061407880fd062609cc00a87691c621dac5b38fd1131a2acc5ce8a1e806301240188095151a005454280f1032603f43b483131436075c3b5800b0b823252024c05100630374042800500621f0c0248ddb147501263e180dd010a005404a87690eca360418b82e1189601b45b2819303523fa47ce816f0d32274c32788e90f160cfc07c8396806303740428005146e2a0c0618a89012a2a343b48a8f12be005454280dd010a0484174800b162a13240188a810b921e8c4618bb311163d742a786c10252265a018c0dd010a00145418a89012a2a343b48a8f1e7a1a6429881930dd217b4748816e802f068c1164015802a267c545899f002e1da400a80dd010a05bc3b28193012a3e740188197151d00c64cf80951519005e3b4801501ba02140b78005012a03f43b281931f3a0c4c3b5898d155a259c55a8ab3143e2ac42f68cb115062abc47b8eb9051a28ea00ac0150ed602543b480fd14e203743b280850326012432a8498802b005400c83d5124213ca00ac0fd12ca009c00b8031037a069c1068015012a03f40f58301047237e2018c0310a36017c1ee83151a3100c600b876b00161d7c042809501fa1d944b280150a3601644d589471de603244d784ed08d2051c48f810905ca01fc18081a300621ae46fc4031812a064c3b48045200a17b452040179e62146c04a8b410a22128c4b28410802b146c04a8015015602b40188a6a802b04f43b58017002a05cc5a0409581fa025409880ed0d7204ec0a282090d12223433083dd07aa24940b6851b03da0c040e48ce70b463ac427641c9827604c407686b9028a02543448661124a03f4104888d07aa05b40f683010ebe2eac3b58073039107b677483711669072628d801701562d0458e860909d905b64ac86fd11ce079a0a2c0ed0ed2051209dc76901da04ec0a2c16f020904ee07686b9026202541048689111a19841ee83d5029208d40e18f3b064625640f68ca681db1dac3b280dd012a0fbc10489af0d120724098841501da146c7748c0901be246c1b385ef02da05cc3108385167d03b604a83ef0d1204c407e8415189e) (q (ReplayFast.packedGroup 6 0x4f4060810f055308c4076410f9a820cb4231877d055224fc49e88f9021d0aa637481470b621e5464e833f026209bc72b410f8efa1ba431b84631a82166c35c88c9099203f4686826f02b2043c175866f129e04c2060c0c100a509ee3b283f482b7119c236846b130a2f4465740d7809a1b2a060c7410e7e011406e8147027a051415480f9081e0fd4106828304f609d407880d702421b0c360857302b60bd407e82db0182230c46f893d1a6203445fe837506c90bd60a381210ae609d407882d906b234ec1b2833f0b6210a43c8415b824203e401e8365028e15cc13a80f105b209ec14187410e7e17ac21488c311be35ac04c83bd02b634ec12f82f500e20fec19f8f611d4a03b20adc74101fa0b6c06184fe81af08341fa827501e20b64140827b050603e40a38145065631040308333016206fc1c3839f07a618540f8880f01fa0b6c17d87410abe32cc45a88b710f638fc2a7815b01ad103e3af840f026209cc078804501ba0b7c18b86b9105a0e1c1f383d30cbe056415480f90e821cfc0a3813d024215cc3b28365186e0baa207c40f082510a63a0873f127e24f445c8bb30bd6136c3bb828f01e1103e3af8147055203e42af896d05b603f415687410e7e0514090876506ca002446188df127a027c71f83758cda0ef409187d685531d0402280dd028e04f40a286b9055210a4207907101e209cc13b8279026225b407e82db0ebe04843b286c30ac60dd2214c2a9008a0374209840f87ea083413a82d901e2347c06588d885530aa4231846908260fd41068f2d04ea03c2154c7410e7e011406e86b9081e0fd4106827505b203c46ca89b705521b842998d8301fa0b6c082868701da121c4508220881f15743a0804501ba04f40a286b920e203c4139827704f204c44b680fd05b61d7c09087650d860dd66868375020a218c15e85e50a9a25f424242eb8d0e0baa203c3b71b0d0ebe2d882dc85430f741508d8e86eb04843a08c8f062224ac0e4887b1899054e0a988b4808b190c0c9804506d71d7c1fa42eb9a2203b20f2ce79026103ee07d813f85ea1c146e440458c8604fc0c98045028e0d942d882fa808b1ae409e86bd0d7e190c0c9813f008a079417542f588c210b400642ed82b233145dc810485d70d9435f8631028e0bac35082ed1052234417d855f0a990bb626182fa85d7051c0a282fb042f130c2af88291b3e23441a38349108615320f2c1e50279026606880e50131079632183650c62014c174820d04ea03c43a084d3028e05143de832b1dbe0b4c030878702be0bec2ae814b018211f4461805d1e060b1406880710133307c07e4045827e190c0c9813d01f2014c3af83f5008a026413a81e48133190c02980f9032604f409f8045013207967d880f08133190c0c980530f7a1ae409e813f008a1e1c2ae80f90ebe0fd417d815f06ca1afc35e814501320c1c28c82170dde1a8c0f282b50cba2354088884905fd085e0a2875f07ea0c1c2b682850f7a1e1c6a0826f0aba0bec0af813d06ca18c4175821710ee21cc483893d0d6a111c32e879485d70bec10382eb0e2a367a10bc3f5027a085c2238b331212241c42389410aa20bb43ca4217828a15b428c83f5027a190c32e82ff022604442ce823d042e065438a82bd16663e542a640998f7a1ae43c38d4104de15743af83f505f6057c1b286bf0d7a18c40a3814505ea05640da8375052e215c428890710e221ec04c84470d520daa1bac2cb072a0cfc1b442f58dde1a8c0f28e9906d5011607c875f07ea0bec0af83650d7e1af40a3814506061e0c19580f104ea0bd437786a306d621e4423804502b10dae17e82f7021a1972022c1b50dde09d435f86bd0c6207942b285190cba01141ba887485eb09d407c83650d7e1af4318814506d20d1c1a48159036a0dd417a887511a20daa1bac8ed10aa1944214829c85eb09d408682f50af204e440486b5120a21546f5829c86d70bf4354820701290da63ca8d9f127a133c43982f911960bda192c20d1b59026635a854d040e133c04c41e58dde1bc435085510153044408680a8808b1a8c02282b4827f190c3ac81928183222c06084490a99030644588c91cda0a0427e40a381e21d843ac80c10f3a028c2038797027e05bc7a98a92827f028c3ce86b909062444198868702323d4c0f2844f18be3daa060c7590ec203c409f80c082331c341928df681831ae40c98701066237dc3438dc903c6197c22783af064a103c006845300be030408c43258946125c7a984ae827f0dd41b5879f0f320da41af87590ec211dc1928df70d0e04fa051c3750e1a1e7405144b1881237da257c687089e242a255c6370dd62de21b8c37110763432057c88b0cb2246413f82bd015d0f6e31f863d1706222c6598caf03f639b404b83da89531c1c7ac42d781f203f426485c1028e157c6578171164e22d41f48b7d05ae1b9c3ca449f81ca2c1c2838e34856f078c15b425f80e2097c69d419d8e7e0672073c5c101cd07c600c81f0815f1d0405740478d16011a24cc5410be512562a085a4890f15043b6447f8a82169a23ec5410b4111be2a0859e88af150422b400ba052002a234c58b001511962c7800a88c7163400544618bc6002a22fc5d3001511762e7800a889b173400544418b12002a21cc587001510ce2c2800a8863160c005442d8bbe002a213c7670015) (ReplayFast.packedGroup 6 0x46409584e9018a03c41708273164a0cfc68a412b8f8e06441cc8627067e31ea08cc7c704de1cbc78f8d8f031e18b2037c65b03521e2407683dd07aa1f1c098813d02b2075c68888ff0fc201bc39986d504c63452037c26504de07dc02f82cb0b7e0b82032c3d50d0e37b43f980651e3e13a467389af130d01963f9818900f21f1c313862d1c3a22943908f5711ca1a02022c13d001600fc01d81310d7201141ee806502423d0c0788f3b07ea000c49e87c7027a00f4218836509da05246f680ed20a23272022c3dd1e76083408281310d7201141b280a101da01bc2eb80fd018305a40ac40a18d0e20f2037c7c714fe31fc25c82351cb608543d2404587ba01940908f4301e23cec1fa8003127a217c09889bb0b56170407e82cf02620b84244403f8016064c0d280528077002c35c852b0076064c2c984eb07ae25ec029403b86e2002a007c14701f2157c26180ed028a03f416d8185164e058c468882700fa39b445a841709b600fc09588908017002c1b2875900160d9401d813d008a030400780a10d720374076863700dd02ae229844f1e8d01be34a8147007a03e42af803d098601bc32f40a1827a048436086c300160d9401e803b01f2130c02980450182003c076863701ba1ae408280a10d4205645ce85d102620d6407e40a182421d941fa8147020a00f42af80ed028a05642618637105620045938847076e0ee4687866509fa06a410381d1033d01f616d8105015603f201dc00b06ca00f40a38053008a03743ac81210ac604f43d880c1001e03b431b814500fa16ac16d85b30b5e1d9442983f502b2028409881d70076386c338859d0dce1a8c43288630f4a24ac186833f16e100ee0a381210ac623dc5d9803a8143364425480a080fb002c1b2803d028e014c02280dd0eb204842b1813d001e03b40a286b900fa132407e876507ea34340828119126224ac47c887b02b204fc1ac8130827f18dc0eb8e1b0ce212ac3508551025304340888454823303743b2803d028e1d640908563007700ec0b6407d80160d943ac8121027a030400780ed0c6e01f441488d080fb014c00583650eca0fd401e81470ac604f4361800f01da18dc06081450a9a153c27189010d4200540888195027208f403e80f102da24ac0d5815880fb03b40ac81e901222e74098403b9e2e0f5428e8f17072611e424a836f028206fc01d406f876e2c9a007c04501ba002c1b286b900de1a1c6f683310e02197c6fb807d092e003a03ec8af14ed01be02280dd00160d9435c828501461a1c6f683310e02197c0df87a103ce37dc08c8bc50e6a003e2158c5e8017011406e86b900fa003c078800b037e37b200bc6871c9a197a005c04500fa003c07886b901ba002c0e08dec80170114060813d002e03e403e800f01e201bc09f86b901ba1e24343865f076e056c00582db02ad002e343865f186211642438023025205ac202831518b20b94230800b062505ae75a84a101d60e12094c6871862197c094874504ae0c54604415b81ba1ae4343865f076e04fc0af82fb0986089c26c415781fa1304657832d116904fe0a385730abe0bec090406f802e03e40a3816b00de15cc07dc75f024101be02280dd00fa1ae4343865f076e005c07c84d9116a005c07c80c1028e104c2d884c3065a04f2007c07d008a04f4060801700020fd407c816b001d008e62a813f18ad003e0a381a302b603e40a3832d116a23744188157127e24f47218829111618fc352833301ba1a1c142815901f2051c2a680fb00de0b8462a8105001e15d426c8dc109b617e420f802303fe00820abc32d11ba22d407c878d0f2219b43778575066617f40ab864682b703e40a3814501fa0b6c260815b065a22d446e8333195e06ec28285f910d21e3433685ad08321a7c47743338d7215742b981211926014a196cb7d104e1a7c3c64227964e22d43528dee801f037435c845b001d085e25a8e248377051c0a280fd05b621ba03ec07d065a0fd20d1c5b1082505ae2618412823f0b2c170845307cd01f60ac813d01da001403e810f993e04c203ec13d028e030400b80f901da00140ac810f05f601f2087c637028a130c2d8855f10521d0c6cf821711a20d241a38227043e39b42a681130892111c28187fb008501f60ac80050f12005c07c80c1008a03740a3813d0d7204840e686c100a60b4c087865f00fa04141ec83cf1e8616fc455407d81da18dc0a2807c821f03b431b81450d2a041403ec049037615cc432877702d63a946e8893f0cc623e449440178f12011406e8147027a1ae4029801707ea01f407680051a1a04140878159039a03f464f86e10261043e21a80ec80fb1a1c3bf83f50f1200d40e64017821e014c02280dd0f121ae419682090efe1a1c6f68f3b055201f4618807518be068c08f8017112d068e6f6868719ce068c603805f02360c0208fceb505ca005e03c811f002e0c02172c9a705ca3d9203ec2090efe1a1c15483330d0e197c6f6820900fa3fec7938eb480fb01f438188e50cfd0cce79d8ded0d0e0d4c4738425002e0c0408f8073134e320c02f8df7092e22ba196c053018204f4002841301da18dc0a38d55127e24f447c8919099203f40ac8cb105eb25b409842a987aa197a087c75f00a6011406e82a905f6043c1fa80c1027a051c2d887891c0e132482580fc821f0fd4029804501ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c0f087310d0e064a022c13d03d618dc04b80ec805f00ec005813d0d7200bc0f5863701da1a1c1fd87f2805f03f402284c1005d011600580f9008a0cac7a18329064e064c2c882a0808b03e409483f50d72002c01d80fb01fa08ec1b280f1015e164c78f8193008a08d46f640af81e203e409483f50d72002c01d80fb01fa08ec1b287c7193602bc4bd8193008a1a1c6f68425046a070a057c1f30f8e12ec788862906aa02bc0c489a6825303ec00587c7063231fa057c1f30f8e0d54197841d0e2212ec1d680af071a0b02022c00501da002c0c9812106e2000c08288f7183100be01d800b008a1d94017812907e9011607e80fb0076002c35c8365027e03c419581f51e86064c09080d720ea0d943e3813d086611e42e08cef008a2e44398826d0e2104fe1b280fd01f600ec005813f07ea3cec18e812101ae12ec3e383b10322310c0768629020a14fc219413f850a04a601d81f301f6002c3e382e90252064416c898f1f0a09bc006833b01c21fdc0bd41298f8e0cbc25d859716c103ee005803b0d7203ec0c981eb025104e60f9839882531d7c1fa82fb0b561f1c7db819105b20fec07883e11f0a09d4606800d01fa108c16180d10819047e3e384bd0d2a114c39d821b12f503ee005803b01f61a1c34a80ed023e0d6c094411f827a04140058ebb181a0d9407e811f001a049422e411f824a117a07dc03b0d72002c3e3812703e603ec08f800d025309b41b641278972129c398411f827a03b43e385dd08be176450c836501fa0e9c08ac125020903ee3e387f306ce06240bb8b991a9208dc33040458d0e0112057c26d04c21cda022c0ed0d2a18dc02240978d0e1fca022cc81020900ee022803b082501be25c845d0c51019631e80648077011407d813d026200ec02282e901f2130c0b786c30ad201bc1b28159024e051443188150252014c00586b9015e1fcc0a880971116047c07e85c10a9e153408a86a51199047e19187f2812f002c0938053027a051436181310076011417480f9098605bc2b4806f06ca0564431881502521ae406b80af0fe6054441988c3127a025c082811f064603f208fc4c30b821e54014834b0b39025e029800b027a04c401d804505d203e4261816f0d8615a4037836502b2049c0a28863102a04a435c80af0fe605443f487e70f8e105c25e811f0e76099400f80471a5607f407885ab03a609cc09c80970a9902be09e813105d2130c2b4836502b2051407681d7015e23dc64c4129828a1a1c17580ed015e23da093c06f06ca014c06b800b0f8e056401d80f9027a05bc3b784c3008a04c435c8127025203b431b813f00be12ec0c881570d2a2e7408282730a7e03c407e8317086e0e820abc4bb027a03b431b87c706ca1cec398826d1432003425384a508ea0154082853f0a1203f209fc12700ba09bc23f8191027d052625e8d02827f1f1c5e38c490daa10ec006871b20f618a2094c1270016014c3e3816f008a1ae434387f3031204a4109805e8253014c005816f0d7204a2095c0b5170d04a634387f3031201e43e38ded19de114c47283d308ea229470140d780161f1c0b7813d028a1ae437380050d0e1fcc399873102a209bc25d82b500be049c431409781f215a436086c309861ae446888b91c8620a431f8021029101be3b28045807603e4098800b027a051435c83f5041a014c03781930242011401e80a1098603b431b882b108e025c07c803d09862e740ac40978dd61bb435081291a1d011609e806f02421b04361820d07ea00ec07c8131028a0d941a280970ad2011449f803f061a2c444dd849310c61bc42e3859c812f0d9403781210326014c10683f5007604c4005813d0d7204ac09f86870fe6035c31e863f0d3e1a9c3438345012e2c420a4c0f91cce137a04bc0f9028a1ae449f893d117221cc17f82f7025a1dc432f8863076e179404b84de81af05440a287431052212449f80d7068a0bfc17b812d0796218a09fc12b07ea04c41b28345027a08346e880ec82570d94037819300a6002c1fa803b01f204c409e86b9098203f4226812b01da001464f815882571f1c3438cef08e21fcc0c4847518aa0f7a037c20d07ea00ec07c8131027a01bc06e81eb05f604fc261812a827f0d1408c412b905224fc3a188490d7e1af40a2812b05fe0bdc09681110a321d641e583648257035c08cc75906c901be3b78053001608341fa803b01f204c409e81450d72190c3ac82fb06ca0d1408c8191025601bc236846b027d035e414893f01ad04fe2618cc7162104ae35c82190452087c2cc82f7075a21cc2d58d9882331d641b286e7000a1a1c70040d78d462c42037c4c301ae15ac086804510ea234417f86a90aa5019631f8020808b130c72188290c7e1a9c35284fd1f3500fe43a893f05f20bdc088810d0d46081428c87950b8a167201dc05300ca1ae401f80450076002c677813d01da18dc3e381050262097433280f102b20b840d4806f01fa0fcc71c8b5080df09cc0d481911c5a0a4c78f80b11fbe0a6c19f885110ba2c92032c52f00150116005852f007e0f7400587c700761ae4022806506ca03144cd83a300de003432d87090e6503163e3826f04da3c7c02f8ebb031e189a037c7c713360e8c72d800d042a0e643d286131ff901961ee806501da1f1c098813d000a01bc0ac8d1111fe23ec43389410cc2) (ReplayFast.packedGroup 6 0x1466080fc8063014c17d84c30abe1d6c09e800b028a01840d481eb023203740f98443020a279c076800500622d2a08cc05305a6018419587bd1b1a0e541378f0281cb014c1958fb0814f014c05382fb0eb604f407280fd02321d64118836501da3c3408a4119814e0bec07280fd09920b6c07886d70ebe0fd413a81470eb604f407c855f023233bc3ac83b706ca0b5c5938caf02e20d241a3863d0c7e22d443d8e6d046a044c0214119828e029c17d80f90abe039407e84c901e21b5c3af83f504ea1d6c09e80ed0c6e01f42038b2681cb014c08c8147014e0bec3ac83650b6203c43af83f504ea1d6c09e80e503c303b4002863703c1046628e8264812b133c26886150c0a0af40fe809481cb014c1fd8026814f1d6c07880dd03d604640a382fb059e0dac2d880530eb6002c0ac80a701ca03e42af84c305d9039602980e51c4a3db461d40a784ea04f4076800519b623a45be8b4f166e209c3ca81d5023a13442678349014d0b3e1b582fb01fa1324029875b02b206d40058e2f1cbd0b26089811100850b0e06e80f9033240920edc05303b604f20c5c2df0316031c08442c18c7e0b5215ac3bd0bf217f42d6804b0c8d03ee0f980fa84bf097c40e8070854307cc518427182a2200a132c2d9093e3892131c5c1005a39ac3ca42618d561ab4364830505ed095e2618d7a81a7034c0164255895a1ac202ac3e900a907f62d781fc847b1be450140378ae200da11bc279004a271c328406589862e0c5ed888b12b613743c281fb060a019211ac5c509161532113c44d0a19087e4758b831192271c5a6421b88be003210cc27707c501ae0358912842b001419c80ec840b0644297806283ff093c5c9898e82cb059468241fd8b661782053c69d0056010c0fb8207014e23da0fbc929008507a63a082f30a9d078607c84c30d3a00ac0a288011052367c48388d106921ac403f856b09c506f6098832507e9029e48180a680b303e46368104805f1a74015855d0872164c07c84c303c203b401780dd00b21a3c082819918d2027202cc69d005e01640de85990dbe1eec0f2c73b04de014a0dec5930aba181c25e81d31efa03f2017c05903c203b42cc86df126e1a1c1178235005e014a02cc1e101da166436f85930f76079449b868719de06f402c83151d6907963af83f502620d1410681e101da10e42c980f90986166436f87bb0d3a00ac06e81eb1052209c49f88e9013a041434784bd08e21cc407e86e71e690786334805303b703b4374863702b2076c08281e9049d076e3dd863703c20cbc0ac81a501f2064437481e90f0e076c36b872b097203747db895103ca03c20f4c1a501f2064421c83e109860b6416f813119a603c20edc62903b618b20f0c1a501f206443dd86dd0976165c73883ad1f1e3ecc64985230b5603c408283f51fea03f20edc5ab0a463bb407e41d3805604f408280dd01f20664447809c83771da43b2813d19320d920d5c68b080a3ad20b3c16f028e037409e81671e15045e21980af1e8609bc36981170739068e2b488ce832b109c09e4193884e00aa0bdc34b0dea076c4ca416d8d8e06dc327416b88962c244414169893610ea0adc5ed0825055e20983f482a7148c0a941298a463034094883882a73034453414d8ed20fd209fc56900dd04e618c831b1c7904a62918e52821b15ac086815309b103ee833813e81d73bfc07e40d7862a33ba04bc9a71b92003425c82710e6901762e0907e80b31a1c21f8dec808b017402c847e807f1874399403b903a1992015c00b00a5009e3438896801700ec005802701f200ac78f826f06da009c07c800b0056164c0c98371020a00ec2ca8591115603c409e81210d823c7c10c8431028a0cfc1af835303e60d941fa809701ae000c184827501da23dc01f863706d2056433789291c3620a42e384d107e100ae01380f901f6002c3e38d4c804f03ec00587c70076009c01580450c5212e40f98cec808b0644005402b80160644005802b0b3209bc01d80270f8e0b641ce402f8f8e1cec6be861f027100ae013800b0f8e00ec35c81930056025c34387f303e60624676402b8242064c01380fb001600ec35c802b020a0e2c09e80ed0c6e03f4022802f01d61b9c38e8c1911ee0db41af835306ca0fd409280030866110445580f081d71f1c7ac8e5506ca0494057c4330882017a022c7c7097612e430f81f3073209bc390805f1eb211040928364805f03b407e83f3098204f431b855d0f8e1cec398826d0dce306447b88fd170621146578501076e0344333881d005e12a41b28129024a1102017c1f3059100ae07d8d2b0015009e07d800b0f8e00ec35c802f004e34f40c9838b097a1a5428f873b071e18aa013c03b005e134c07d800b0f8e1ae402280af004e095444b835d031203ac3148b991a92315c25d82371ce5009e0578045005e03ec00587c700761ae4013802b06b60dec36a413f92aa0032015c02f1c4a00ea013c7c706be1e940138d91042a207401540af808a00bc005803b0d2a0e2a022c0fb00161ae40c98191075900be07d800b005e12e483a86b9001603ec017807b008a00ec254836501fa053404b80ed000a04a40578d3d032504a625c87c71afa1cc413784a500be10cc23c85c100aa3bb408240af89821a540828c190a7e23dc2198f3b1e860fd44ad80f0812f002c25c87c70d72)) (q (ReplayFast.packedGroup 6 0x76442f8cb90566058406c404d8c5e087c5ec812b104e3a2c6f3889911ee15ec47486c7016629a45a681af0099020e31780f901d2020c02a836481d31d04144828b1719020e31780f90e82087c47b8a691132020c1a681588107005c13c82770e8218bc07c8121028a17d405a8291051e32fc749857b126239fc0264031802e037400380ed0c5e03e40788121006200f43b085690056015404182e10eca0fd4184877b126236e40c24083802e1d8402a802b024200f426180ed0c5e04ac041801700aa00f426180f30241020e01e84c301da18bc05986e30fa1015613a827a8063001c07680f901e203741b2803105960b8402a80830982130c07e851f0b6a089c01783fd080203a400681df06b6014a041c0170c5e03c4090882711d205b400b812101f218bc41388b5010623a446488f710660b84156841701e2044c26d855d049e014a089c62f028a02d405982950a8e19443f2884d10d6009400f82d103aa074413481f880ab03b400b827507ea0a2c144827904ee1d0431780f902422e3408980250d8e1f4447887df00a9044e00b8741051604842be84db117224c41e04031800e00c407c404b84ee1d0402583c10afa02d40cf81aa80630d9407680f101ba044c0d28030839f131c33180250a3213845c482248063005c0788121039e005c09080f100ae00c402941b18af614da02bc3110afa02d411540318062130c2268d2a8063005c3178121028a2324413885f11ee24f447481b1049208942a385e100ae00c20cfc3110afa067c26d41cf8d8e070e18781b70765069606e80f10226069402941ab97f210ba0d2c273006300c4098412b862215f4095419f917e22e442d8931053e192c3bd4113802e03f4260836501da18bc0908145179a044c46188f7127a048c124859d033e0614413893111d239fc1e082250a31067e260814504e609dc13c867d0fae14020afc1b502b1044e4758b8317661cf44648e7f078208da026c04d0a3222cc2f284b307760fb42104055904a104a016c1911f0a0e02003c017024203c407c8007007a1d843b281130ad2130c01583f503320c24639877a800f03e4078800716b6066401682e1026209cc0ac801716b6041407880dd02420154072813f8986109a072c13f036a0d3439186350c66057a02ac0dd01e206d4291802b027a07ac5a18bc3089a089c02988990a120fa470a402d935e330c029400781f203f407880dd00aa03940cc800705c204c41398159002e066408280f909820374090834d005a18d4319813f02bf008436285bd010504fe0da86c7061e281a016c017020a037407c84c10242331466487710585001e00b81050d3a03f42608365024205140ac81b500a600b405884dd09ce22d445d88bf0d8e1b1445b887b1652216c2138029169a3a742b485c10e7e18d42a7854d053a3a24003402d935e13043e3819105b23e1407f80d101c2003409f84d9005a22d209fc55d027d039600b805501fa0d9407c80dd01ca048208fc4c11e9a27cc59340e5884e02542b480e680ab03e407e84c101e2037401581eb00aa0b8408f810501ca0b0a08fc0170242014c127811f0aba0fd418481199c5e25aa02ac1eb005603e407e80f101ba01540ac8017020a07ac01580f90982037409081b5069a0b0c14783b280ab12f434780fd098205640da8119026209cc4008053165234ac32985ab076e01544774119802e048407e84c102b204641fa8053023f1f1c12782d907620d4c158837c823338bc428898882271ebc38087610d1e14e425e81370e721cc475d823318b6188a04ac6f9084e285c6c2402f889a143a016c8b7005a109a00bc053005e0cac00b80950dae3dfc7c7402f802e014c04a875b0eb21b5c08f813d06ca076c01789370d0e322c0898f270385044e00b8053012a1b5c4bd84bb0f7e1e1c3438fc90e7630341c783ac812b005c04a8fb700a502560298017034a1d6c06e81eb05f603e40788759012a0d92072c28b18f1025609e84c302b2014c00b802f06d606d471788e9169a0196127810480c301d40068189072d00c616c825a802f005c0728060802f1d6c3ac82fb06ca00c43af820d07ea051c2d880a702620d1409e806500a6018419587bd0dae24dc3c38cef002e06fc1db8c5903560b5a032c75b0eb207ac09e80dd06ca03e40a38159006204c40a282fb0ebe157c26185b1041a0fd40de882910021bc437788d103f62404271854d0a9e1124089811100861c3c0e7819e80c31d643ad806506ca01840a38031026204f40ac80530ebe0bec11883f50b6225e407640658eb603c41b2814700620b8409e81eb005603740988159028a0bec3af83f5068a16c40da82730c9e142c47488f316fa217443d885b17c61e540478de1052e1bc40e78307012901863ac875b06ca018407c80f1006204c41398147028a0b8409e875f07ea0d1436b82fb0abe130c2d880a7126e33bc0d483b7164e1364032863d0c7e22d449e887110f609843ca40a783c204f2030c7590eb60d9406e80f901e200c4098814702b20514170813d03d61d7c1fa82fb068a09cc2af84c30b622c9c41588291afe182c3ef81cf060e0c146e080248063014c3de80a705f60cac3ad8c4100c20b4c05880e50eb21d7c07c815f06ca051c1fa855f098600c436b81bf03821e1c1b1838708e611e426d83b519de07c445a83e901da) (q (ReplayFast.packedGroup 6 0x23c220883b0fe6014a047c029134e03a4078800310be0d9400e8687004e057c0068dc90262234c047415f8972117483a8052825704ac029415d8efe10c4297807709da37b442580c90d9d037e29180de82b70b640c887c700de0a82095c4bd0f8e34ac127845f088202bc4d382cc81bf392c06f802e82371a1c0c186cd12a60f1204cc7c71a560644127845d08be02bc135800c8053104c1b28099004e0074074814501e203b407c83f504ea000c46188f7127a014c08d810502b603f426083f3005204ac213813d0016001431b8bd304aa209c1218203116a1fe4045854682b703a407883f50006217c13a80ed02b611342918e3502622c940ac415b889a0d147be8130823703a4184827501da046c0a4813d001618dc0c2893106861dea0a4c7c70d2a12f436680730292062422f826f015e18a208dc7c7089a341c08d84411075046e3e3844d1a0e052413780ae8133014c013801d06e2026420983f501d203c41b280ed020a03f400183f311ee27fc0ca40738d9a007a013c05302b6009c07c84c3028e0d942d880e90ac603c4025801d029a04f400580731e1617b47ae8e9504ee09e449586ef0de224f4224804310f61e440ae8e6c80e7130c2d880e9027a002c2f681a30d563a52013c15b003a012c029877f028e0d942d880e90ac603c40e6814d07ea04f40058f3b0bda3d7437386ef0de2237c49e8791004e03f4502886904e6200a013c33f04121dfc3438c310642280c25f88af00be009c12c830100e6046c6034027855a09c4013415b839a055a0a6c183124a37c2025c053039a0fd40a3836501d21da4005804a811b1194234805e803b00743b0813d01ba03c4074876507ea02340ac401d803a014a02bc71f0c49010678f8191040a3cec02f83371f1a2212010c3530322081416c83cc803b0d9402b80fd003a000426980f1028a00842fa80dd01d204f4146893d0056070c0f5814d0b8213247228e8d0cda1bbc0208159036a25a41d98e6111d20c4413b827910f60af4393414d81ba00ac0ab815f01e1007602b836501fa03c421385c1003a0534020c0f101d20c243ba804102b1007606e80e9028a007202bc36502b60004078802101ba03a40158161048a059c1fa8159036a0ecc181805682cf03c40af80dc82c3134c07881450bea03a409e828d127a23dc28b80ed13fe354c1f487b882b70d940ad80f101ba05340afc0e90612057c1d9415b81e203740748145084e00760ac814d036a000c00e8041106624f42b787910f1e124c06c85c704821782010c0f1000201143b0805503d604f4015814701d200f42b180dd004203f4264880110562ca4423864f17ca01b460981af0eca0052010c76100aa00ac074876507ea0c24010877b016224c4476864d076e0a4a025c00502b501160a38161005604f402280f101ba03a4025893111da25a40ac404b809603a20b0c769008b07341fa4017802e011209fc017090d04be00b84948243005c23f4113802e11ba036c01700d9044600b841a81e7005c0e440e9802e0482072c017067503663638390813310c43e3844d1a99007e3e383e50e621ccc25c801e812b34ac12781ff1e3e07cc369826f20f50136295868f097a093c0268f1f047208cc39c89a70312091a035c8b716fa13242e08e8d1792048c336806a80af1f1c0c8843702a501363e3868f049e12f45ef8f1e80973564209401f84da0032003c4bd0d1e1cc2000c053002e007c17082ad024203e400381470ae603c40a280010f1200f43b08765098600ac09e81eb07ea0c243bd892b10e221ec1ac82db00da138c392854f091a3054088824d06a1000600080ed000e0d9400f82e1055a03e407880dd0096005c3178121028e15cc0a282db01fa13043d38bcd1a6a1e4433684911005000600f82e101f2001c000819901b1000600b801f05c2001c1b282cb024203e40a3857301e20374026800110fe0fd44988bf1179e026200fc053002e048407c8007028e15cc07880dd003e041402b803d0ec2130c0f58cc502b1015e00380f9003e066407880d90262005c07c812104e6015c082819901ba0564072813f0129036600b8365028e041409080f1028a0ab41a780fd0107012c1b2401f81f2001c00f404b92da00041fa401f802e020c07684170242051c07880dd028a0564317857319aa06d46b0804b00ae2f0c2b6854710661f9c426801e80971d0413b8279009600943a44083802e04840a3857301e2037404187610eca00ac1fa83090ef624c442a898902b1020e078808302b1025600b8121028e15cc06e802b027a07ac0b3840b194a131c37f408381ba06d400b8365082e04840a3857301ba0514026802b03d621fc498892b126a23b445c885516fa1f8c32983bf078e15cc041829b09ae3292041c741043215d441088b1124e04ba026cebf084e03f40738094803f007c11f402d8f8e00b2018c27504e60bd41fa402185322fec3bd400781ba001c076862f01f203c401881050332020c026802105c23ee426084c301fa019e2268f7c809b005c090803d0ec2130c2b4802b18d9008600b80ed0c5e04840a285f506ca013426384c50042019c0d7860301b206dc0e7857b0ad90366188857d1179019e6c48b4c8043005c2fa814502420d9402684c3098203f422684c5098e13540338e3502622ed405a86c70d8a151c010880f0e7a) (ReplayFast.packedGroup 6 0x9c0598098803f012c0c887c7004e03f41b280f101d2003c17082cb00020374297802107ea000c47b893d005204144d780cf042a03d4084801f019235da014c7c703fe34ac014833f0b5600143ca40298f8e0252013c02700a6003c17082cb0059009e078800f05c2020c029401d9862245c3d88074801f014c01380f1003a00a401880fd0262003c03b805500af03b43b0813d007a018c0608104801f03f4074803d05b6003c38087651bee0fd41f48056801f00f407481470ac603f42648761005604f402a864301da18dc03e88290d2a2344498806d0ef611141878373001d01de19880a10db629dc3808df716e61a1c03b8087080606443d884bd0a72093c53f804f04460e62031c1910f6212f429c824f1a5629fc02785db1d76396c7624057815a3592018c029004e03c43b0803d0f1200743b28c4700ae03a409e802b07ea03e4184856900c601ec013801d16e600c203dc7b10d0e0cc448b8c5506fe02d202bc029004e1e240788c470f621d943b0803d003a214c02b814701d204f401583f50ac60c240318687186201d61bf8e5b0bce3d4a031c0e90ef624ac4388933120e0fd4098814501da18dc08e822d01b6134426783410c2a081c16382fc80af009c017c5d71b220c8c0774029804e03c43b0803d055a1d94014802f04ae03a40a280fd00aa04f401583f501f2000c18485691186237c3bd8931125608ec01f88b9105221ec2d58147195e18dc2a78da11aca37041d2841917de17ea01fc23b05b206441e48eba805f0d640134029804e1d843b280f1007a0d6401780e901da03f402a813d00560fd426486370612209c495877b0ac600a40a3402f803a009c1af87010d0e0cc47a982091bee2f540f18da280530d7c3d8852f040a03144c7402780a60d94013802900ae00fc12b802f003a053407880f90262002c09e80e904e603f42e085691b36068c3558cf6804f014c00e8027005e01063e3819105b23e14020807b0761010634389a7001a19fc6fb84b903c610243988c61107602ec04d403f80ae00740178027008201d409d8209135e00fc0c38062807f1dfc34389a70a5e31dc0c6883b167e017c673822f115e00fc42540758082007402b802f004e1a1c104852f00ee0aa46f6842518c2025c05f81871a850106017801d00ae00a40138041023604fa031c07904121a1c4d78f490a5e1a1c59f807502ee0cda02bc01d004e00bc0318057014902d64728b3c80af176403c868716b6148c0c380e30252144c04389af034204045018cd70296015c31340a5803a1a1c61889a7001a1284603848306422f1400e8687014a1b641ef8e28814b007434380d70e69018e3438c3100c601e40a940758d0e37b4052872880c71a1c618800d178a269c03b83c3082900c601887c70d0e30c400684a1180e0c7c18a8e2880631f1c3438c310062269c006867f00ee094a018c5170f8e1a1c0c485d90c4e143c78f80a502ea3f7a017c05301da0d940178029004e007401880fd00ea02cc031810481671a5425e80fd09921f1c076836501e2093c69580b306ae05cc3b4813d0056001450c86370e62013c05a40b39a56093c29c8695097a03f426483650b821f1c0768073093204f40158005024e128c31b883b009e10f40a083b7016624f43ca833f016b0ac418082d9040204c41398254816703a407c856917062ecc09982be80eb00a4018802f004e00741b8810506ca03b407e8063824a02d2020c371008202ca018c0ed01e200bc0148063006201d415f80b58ed204f203ac8f712da04c40ac81d70375018e00e8027005e145c0318074808326bc0c487c700420814109804081671f1c2978021032208144d78f3b008210dc36d826f02d20032031c5d903121f1c28b80630c4e2e4c6244075827201d478f826f0f8e06447e1843707320034606838280eb145c09c87c7187213b4006807504da03da047c7c71a56064421b8c0c805f014c1fa80e901e2000c46180ed06ca00bc01480270166041407580e90006217c13a80ed011e0d92059c1890f8e0fd407480f10006217c13a80ed003a0dc41278d2b002e05dc0bc81591c1e04c416c809b072e052c072408b83121f1c25e85d90a3e18aa017c3f500a60074013802901e2022c08280e90006230c42f827501da0d9401780f900ba03f4047c159135e383c6618130805f0074013802901e2022c08280e90006230c076836501d6009c3e3801d005203c4045810501d2000c49e88f7061209d40768365005e15740ac808f027a00ac00286371c3612ac4ff85490ef60fb43ca8931069220a426881f6811f165441d8f1f0a2e1f1c1f28e550972181c006820b08f61432017c51701d20c2413a80ed1d4613ac7438c3901620f742088457053200bc42b885110aa04f40158005120e24c431b85451c5d022e074830904ea03b41b2869506e203e42b4805300e604f40158005014e18dc2a4402f8d9a0f9435b820f204100a6209836501e203a400e80290d0e009c1fa82750612023c0a8812b020a037c2ae8431088203e441d802f01fa398c26080b3016a014c07483f5061209d40a2811b001604f43bd8931125622e4721882910e2022c160402f815e03a4001885f005e186430b81e4805f16d4017889d0261037e00e80270052023c0958053003a1a1c06f815d00f2056c574408f87ea00740148687004e)))) (q (q (ReplayFast.packedGroup 6 0x2a47364019897a1f1c7d98017003100960a280e901da037407c84c30ad218bc1b2813d0056029c002872505060a04474892b0bee272c0378024803300641fd83e4803303c400c86d1025100663e380f103223e1405d833d042227ec1d58019016a036c0728119209d028e0ac8027008a03e426183f5003e03b406e862f06ca00b4098820d068a075c4648d7f10be0b2c74d80d104b602ca022c029003f03a401380dd06ca051c2b185b1008a1da400f409f979e008200fc0e9028a037401381470ac60d942d880ed0c5e0fd400f80f9098607b41c48065020a01d407e87a701ce2f3460f809f1ad6030a03ac52704c90196074814501ba3714024c8b90041007e1b28027028e16c400f81ed099203f407f80a300ea11e4097401f81d20fd41b281470b62158c07680dd0c5e007c04c80fd060613245bd8931125620a45be887b03d22fb2022c0e906ca04f40028cf4804f104c02480f9004e1f1c07680dd0c5e0d941fa80b7026208341a2815903ae011407e84c111922e746bf88f7000a0b2c339811707e60192022c0ed03ae03741a280f9008a04f401580051a2234bc47b82cb11d6027412d8104816f009c07880aa809300a4013c41301d205140a380ed01ba18bc1b283f5004e04c4106810901f2012420b815903ae052c49f893d0f4e23e44148bb3196219cc262811d0de60fe2024c0e9028a03e42b9834501ba18bc08281990fb601240b58bd90f9605ec36384c7061a151c2b685e1100e35b449f88b9016e138208ec0e901ba112c08e414b81d2051406e862f036205ec1a28d6b18e21e442ce857f112a047449888f910521d341d48bf4823b03a40a280dd128a0abc28c4109804e04c41fa814701ba0d94076815903ae020c07e82db185a07b449f886111f23a6c27c8bf4804f0fd407480ed01ba03c41b28427027a001408488f7127a3c1c0138ea480e301ec08e807103c60712000c18b0001052659d8000822f045c00040a3910e0002007c00f0145050600782dc827707d4000413984ce000209ac361000104ce00787ee825718e4000412986c60002093c8ab0001049676f8000823b1b8400040918122000205cc0b90001011e02380008237123c00041198496000205ec0bd0001044615d8000821313dc0004107a0e20002081cff9000104067a1800081ff3c5c00040f78aae0002038c071000103d65fe800081e30b4c00040eb86520002065c0cb0001031e063800081cb0a8c00040e18556000206fc2a50001036e1538000816f003c05b40d7862e0002067c3270001033616f8000819315a4261806f0ef60c0c18580cd05060a04064802512e22342066c0011cc2209c0d488b51a960aaa064c30b05060a0417782bd1a1d00ee00080911b2a22ac41d877f07ba00ea043c087000103160888000818300040c88b5500be13bc063809a806b1a1c3e3803509761b64398403580021a1c01a40bf87ca35dc39b40bb8002097400b8362801b0004136826f011a02bc0068fd320e902ae00081f50f8e06447c2808d0c5210cc0578f4304de02e2046c45d0435022e00080cb054e070404680010156022a05ac00103e62e7c1c281df18c102ce4d7807680f30004343807904a20aec0df883b0db2228a056c00105be14bc4db40ab800213c4276865b168d01e600086870f620cc404a81e700f20dfc1b0831e814b00043bf8f430d0e025c02f80cd129901be2b78f80801b00043e382df01720644136826f00de0e5c006817508be03fc83a80c719e102861818fb1000102660cd8000812f113c000409580021c041698bfd1eb23d440bb89b31a7d00e6000868f05a60adc67c89e7038e0ffc01c838481170a9c0e08d950aae360c1ee849c810f02445fe80010196318c7fc408380020b7c088407b8ab2000203bc00103220b7c291810680eb2604000405b80021f1c169805b031e11045aa806f03e501ce00082d30d2a02aa02ac00105a6365445583dd08d233aa027c695011601ca010c00f0041013600082df0a3a26da025c00f106a04d44124045800211343e3819105be148c08b862680831ae40b783e50e6d00b600082d3005900c60f982e280530974000402783960cfc17140218ac60eba00fc00104be1562007c285000100266ac87730ad22aba001c5690ee624ac43d854e8003014c00782e1000600243e382cb008206440008f85009a14bc10289af021203d406489a7001a017c25c826f1caa18b40278fc28013014c00782e100060b2c0ac80e901e2051c004803d0ec21d941af823b0ac604f401583f506121dec518893117aa23b4343896901b90026007800305c20b2c0228687039a0fd41d88f4b056e1c0c2588c608007014c0048003001e00fc170400980a6003c17080030ec21d94078803d01d201540768147027a00ac1fa85630c6e0c241ac877b01fa3a5c498400380a6009c07e800f05960b84025801f004226bc01480f9098203b408283f306ca03c40748003027a00ac002863713fe264447b82871259000e07c80f10006230c02e84268007051407480030012055a014c7c703223e14297820501ea042400680c90972126c41d83348043003c17082cb0096007c01380fd01da03c40748371049e03e42ae84c100420fd41848029027a00ac31b811880531a5429c824f06e20644039814901c2005c081845303b90086025801f06e2) (q (ReplayFast.packedGroup 6 0xd9406e86c50d8e1aec098800501f200342b484c3000219a40a385b100ca04cc08288b91d7e03f400c806b05d224ac025400f80a603a4007800501f200342b480010ee624c400881050d1e004c04a8364802322e4008813d11da003c06e8005013a03e2009c0e9000a03e42b4877312562df44988bcf01e2000403a80fd1ace098c1f48b62802303a400280f9001a15a4000803903322102007c0e9000a000401580390332003c1b280dd0d7603e400685690cd2004407e8caf00d622d2008c0e9028a0014000802b00720664082800f06ca037436286c70d7603c407c800d0ad2130c334802d01f61da40a3848107ea37142d888b5170622e408686e516fa237c06c865d0fb21e4c2fe881f00d205fa006c05301d2005407e80130f8e0044002801f135e003405c80d701d6040410684bb086641d422f8041017e07ac161401f819a12f4695824f0736023200ac013089a1f1c06681910a46142431384bb015e04041378fc2802703a40028015002203740a280e900021a3c00280f9028e15cc01e813106ca033401980fd05b613040a08013179e32cc27d80b107d2006406b80e10d06068475a401981d213042b9813107ea08346168ebd1279004607880ab01d2001400880158332051c06e80f908160652008c1ef000100160298001014a014c06e8029020e033400280110ec203140f5801502b1004607480050262041c1fa8029028e033406583650032158c2d889bb127a2ecc0088776803303a40028131020e0fd41b283450052064c00c82db01421dd200cc1070105004618180de800b00a40a380cd0196000404c807b02060fec0678f03010e01c47ba8dd9058a0d9407e83e9010100060298001002200fc0128011000200fc098800500ae03f2008c0110c8600043b0802b027a00f40028019003e1d940748145026203e407e84c905b6051c2b180ed0c6e0fd4106822d207240dc5938829081a058c49588dd07ee0fbc46880d500de1dec2fd81fb11b5007e0028001007a03f426482db002203b43b0813d0c6e01cc04881050396088200cc001000a00640088761027a03b400f8021004b1d941064021807a18dc173807c803f03c401d401992723642008c0e901da00043b0802b007a0014008801901f215a40318084803300a4008c00501ba03b40008761027a18dc00880f902b21d94074814505b603f4015813d007a0fd400a80f101ea032406880508023000400280dd01da1d8409e863702b200443b2801581d200f40a3856301fa1324015820d1052398446881b3035a304c00a806c8023021c000400581d200043b2803d000a03e43b0802b01da04f431b8359041a068a002c0010eca020a000c05301d20d940128011005600142f6814701da04f431b8159003e03e42b484c3000204e40988b9d1a2209f447b8b831766240c3bd86b10d5e0874222844907a22092008c7690003014c00f83f5004a00641b280ed000203f42e08011027a029c1068073022900460128365000203f42e0801902b2007c07c84c307ea03b436680210f8e009c022810500ba0fcc5e78011127e072c0eb879502620cfc6ec404580321a54229811b01ed009e07485c10ad2130c37386f30dea0e9c082805d07e6230c4638171111623ec1dc8e6d1f4a0b22010c365008a009a000c0e9028a009400f80f909860fd41b280ed000204f401580050c6e17b40a3802d041a08b40de88291256171c482806f00fd000600c8159004a007c1fa836501da0084024802d009e04c410689af03ae03a43e380f90ad2130c0c88523000201342d586270a1212ec090404981d2051434e80f90ad2190c1b281470b6217b4022878d01e608a40828943061a20143f189be804300640ac8025003e03e41fa836501da0084016804f026226bc024404d81d205141a287c7019a064403b80d101c63a6c077885f10c209b4464839d06060672024c1d7006303a43e380cd032201dc06880e31d3603bc42f826d176630041ce4021828a03a407683650dea1bcc00c86cd02b2009400f80f90ad2130c1fa81470b62008445c8861104a136405883b7025619040a480310262075c4dd8e9b028602240aa403187ea03c40928949020211440c08679006101160748145028e03e42b486950c820edc0248840803f014c074804d004a00641b280ed003e011407e813d005617b40a38371022901361b2800500a6011600c86cd1a1a00941b280ed003e02b4013c0e9028a03f42e084c9020a051c04f8c74804b104c029802701fa011407c84c101da109c09e863706ca001401583f5004a051c0268131041a0d146e8404d804e03f407c84c1003203b402d80730276049c08284330cae3202022c365084e001400c815907ea03b402a8131041a0d140eb85810596022a013c0530826007c0ac836501da0fd4213813d00560014012814700ce043a012c14501d218dc07c85731e1616a4499892b120e2df43588c71040e0bc430086751949007e026801980a60d940768027003e1f1c00c802501fa17043b4813d000a056406b80cd032204e41cb8131067e3f9c688402581d2009c02280f9098615a407680dd003e0064012876900560162012c0d7011d00660748145003e009c07680dd0c5e0d941fa804501f215a42618159014603f42e08b23020a009400c820d045a06f40c288e90de61bd446885f7044a) (ReplayFast.packedGroup 4 0x22e41f588b710f624c471f80d30a9e1dec0688303025a03340c88fc30136056413780b1018e139c02f845b0e1d001e074800703d6004c25e80010d1e003400480fd0b821f1c007800501f215a4066824f0a72005c1cd811f18b608341be80d700c1001e00987c700021be400386d30d1e31bc07b401381d2003c004800501f200342b484c300020b6c00987010ec21d940f583f5041a069c59383e91b0a065a009c0e90012001416d8147001e03f4008813101f200342b484c301ba0d9400d806501ce3d740b2834b11be24f415a4009801200bc07480dd000a03e40068569000200242388199108222ec5948011020a22e4498877b0606027409e800f000211c44d787c7019a3f0c0c880770ed209b41cb80e306ed00260748011001a037400280f9028e004c0828dc5117224c4004401381d2051c008800f0262001407c800d0ad2130c06e80011d7e245c09e81eb06ca1fac0d185b10bda24ac13f827d1b361bc43778b7d089235b40214011828a03a4002800100561be435c80110f8e001c0cc876106ca003c09880f9001a15a4261801301fa170442088b90265004e015800100221be435c876907ea1f1c00389af0ec20d940078131001a001407c80770062038c0e580ef0e161a147618fc9041e12ec732401181d20514007802b0ec2))) (q (ReplayFast.packedGroup 3 0x22a44c280370f6e16b2001c0e906ca001407c81470ae6000400386870012130c08985b100163abc78580031eba02c4498810b11be22e42fe884102fa0edc6778641107604fc18d814e801700040038687012e002c0c181b9047900260748001000e1a1c27a8365000a03e42b980230826109c10b83f5027a00ac09883451e1616a4498892b0dce1bbc378886116fa120c5018d6d0222072c2e5809310223a6a003c05301d2001407c800d0ad2000400480fd00261f1c00383650e021d845b9813503a604dc34789ee800f03a4009800f001203f40088131000a03e40068569098603742e08007020a06644208171116a) (q (ReplayFast.packedGroup 2 0x12ec677862907a605dc05e809a8013001c0238000800703a400080070d0e190c00280f9028e15cc001803d0e021d843b28095098600746fb813d041a01e407e82db07d223bc20b8d6507b6230a001c14501d2001407c81470ae60004003868706ca000c07e82db09820ae40a08ef51186237c45c866d0246) (ReplayFast.packedGroup 1 0xa6001400080070d0e002408880030f8e00040038687012e03340c880350e06269c06086d906f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458776 : (runProg 6 (evenMask 217) (s2458776,get4 s2458776 0) p2458776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h64 h76 h84 h120 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458776 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3410,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,Z4003,Z1004,Z1004⟩,Z1777,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z315,Z3603,Z315,Z315⟩,⟨(R u57 Z1234 57),(R Z4090 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1958,(R Z2643 u113 113)⟩,⟨⟨(R u76 Z575 76),Z3801,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1475 u89 89),(R Z4166 u60 60),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2194 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z766 76),Z3930,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1618,Z2353,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3471,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1071 6),(R Z4038 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1820 u44 44) u52 52),Z2477⟩,⟨⟨(R u1 Z383 1),Z3660,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,(R u71 Z2000 71),Z2703⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,Z1513,Z2255,(R u120 Z2895 120)⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2377,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3522,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1120 7),Z4055,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2511⟩,⟨⟨Z453,Z3716,Z453,Z453⟩,⟨(R (R Z1370 u89 89) u123 123),Z4125,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2067 57),Z2761⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1545,Z2276,(R u57 Z2928 57)⟩,⟨⟨Z889,Z3967,Z889,Z889⟩,Z1704,Z2394,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3575,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),Z4072,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u76 Z506 76),Z3760,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1414,(R Z4144 u60 60),Z1414,Z1414⟩,(R (R Z2143 u44 44) u58 58),Z2796⟩,⟨⟨(R u7 Z703 7),(R Z3914 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1569,Z2331,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z937,Z3987,Z937,Z937⟩,Z1742,Z2420,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1027 u5 5),(R Z4009 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1784,Z2464⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1271,(R Z4094 u32 32),Z1271,Z1271⟩,(R u7 Z1968 7),Z2675⟩,⟨⟨(R u76 Z579 76),Z3808,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1488,Z2203,(R u120 Z2841 120)⟩,⟨⟨Z775,Z3936,Z775,Z775⟩,Z1623,Z2359,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3483,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1077 6),(R Z4042 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1825 u44 44) u52 52),Z2485⟩,⟨⟨(R u65 Z396 65),Z3666,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4112,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2005,Z2710⟩,⟨⟨(R u6 Z635 6),Z3868,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1519,(R u76 Z2259 76),(R u120 Z2899 120)⟩,⟨⟨Z845,Z3955,Z845,Z845⟩,(R u1 Z1655 1),Z2381,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3539,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1127 7),(R Z4060 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2551⟩,⟨⟨(R u76 Z460 76),Z3722,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4130,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2076 57),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3897,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1550,Z2287,Z3097⟩,⟨⟨(R Z897 u84 84),(R Z3973 u60 60),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1716,Z2399,Z3313⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3581,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4077 u32 32),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨Z516,Z3775,Z516,Z516⟩,⟨Z1428,Z4148,Z1428,Z1428⟩,Z2161,Z2817⟩,⟨⟨(R u71 Z717 71),Z3918,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1578,Z2335,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z947 u84 84),Z3991,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1746,Z2429,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1051 u69 69),Z4013,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1795,Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1277,(R (R Z4099 u32 32) u60 60),Z1277,Z1277⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,Z1500,(R (R Z2220 u105 105) u123 123),Z2858⟩,⟨⟨(R u76 Z784 76),Z3940,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1630,Z2366,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1097 70),(R Z4047 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1835,(R u57 Z2493 57)⟩,⟨⟨Z421,Z3691,Z421,Z421⟩,⟨Z1336,Z4116,Z1336,Z1336⟩,(R Z2034 u56 56),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3876,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1525,Z2263,(R u120 Z2906 120)⟩,⟨⟨Z856,Z3959,Z856,Z856⟩,(R u65 Z1673 65),Z2385,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3563,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1139 71),(R Z4064 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,⟨(R (R (R Z1400 u12 12) u32 32) u60 60),Z4134,(R (R (R Z1400 u12 12) u32 32) u60 60),(R (R (R Z1400 u12 12) u32 32) u60 60)⟩,(R u57 Z2083 57),(R u120 Z2782 120)⟩,⟨⟨Z686,(R Z3906 u84 84),Z686,Z686⟩,(R Z1559 u32 32),(R Z2300 u61 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,Z1724,Z2411,Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1210 u84 84),Z4081,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u70 Z1938 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u76 Z556 76),Z3782,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1439,Z4153,Z1439,Z1439⟩,(R (R Z2168 u105 105) u122 122),Z2821⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1583,Z2340,Z3178⟩,⟨⟨Z959,Z3995,Z959,Z959⟩,Z1752,Z2433,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,(R Z4034 u84 84),Z1057,Z1057⟩,Z1800,Z2473⟩,⟨⟨(R u1 Z376 1),Z3653,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1292 u58 58),Z4103,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1993 71),(R u120 Z2690 120)⟩,⟨⟨Z607,Z3835,Z607,Z607⟩,Z1509,Z2251,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1637,Z2371,(R u125 Z3241 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1103 70),Z4051,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨(R Z443 u12 12),Z3710,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R Z1348 u59 59),Z4121,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u120 Z2045 120),Z2753⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1531,(R u76 Z2267 76),(R u120 Z2910 120)⟩,⟨⟨Z868,Z3963,Z868,Z868⟩,Z1695,Z2389,Z3303⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3569,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),Z4068,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),Z2580⟩,⟨⟨(R Z496 u12 12),Z3749,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u76 Z1407 76),Z4139,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z695 7),Z3910,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1564,(R u125 Z2318 125),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z913,Z3983,Z913,Z913⟩,Z1731,Z2415,Z3331⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3595,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u57 Z1226 57),Z4085,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2627⟩,⟨⟨(R u76 Z566 76),Z3787,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1451 u61 61),(R Z4159 u60 60),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2185,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1614,Z2345,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z974 u52 52),Z3999,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1768,(R (R Z2456 u44 44) u64 64),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1013,Z4004,Z1013,Z1013⟩,Z1778,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3606,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1235 57),(R Z4091 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u76 Z576 76),Z3803,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1481,Z4167,Z1481,Z1481⟩,(R (R Z2195 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z769,(R Z3933 u60 60),Z769,Z769⟩,Z1619,Z2356,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3472,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),(R Z4039 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1822 u52 52),Z2482⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4108,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2704⟩,⟨⟨(R Z627 u69 69),Z3854,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,(R u76 Z2256 76),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2378,Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2541⟩,⟨⟨Z454,Z3718,Z454,Z454⟩,⟨(R (R Z1371 u89 89) u123 123),Z4126,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2070 57),Z2762⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1546,Z2280,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z892 u84 84),Z3968,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1705,Z2395,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3577,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),(R Z4074 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z507 76),Z3762,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u76 Z1417 76),Z4145,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2154,Z2797⟩,⟨⟨(R u7 Z704 7),Z3915,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1570,Z2332,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z939,Z3988,Z939,Z939⟩,Z1743,Z2421,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,(R Z4010 u60 60),Z1034,Z1034⟩,Z1786,Z2466⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1272,(R Z4095 u32 32),Z1272,Z1272⟩,(R u7 Z1971 7),Z2676⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,Z1490,Z2214,Z2844⟩,⟨⟨(R u76 Z777 76),Z3937,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1624,Z2360,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3486,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1079,(R Z4043 u84 84),Z1079,Z1079⟩,Z1826,Z2486⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1321 u122 122),Z4113,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,Z2712⟩,⟨⟨(R u6 Z638 6),Z3873,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1520,Z2260,(R u120 Z2901 120)⟩,⟨⟨Z847,Z3956,Z847,Z847⟩,(R u1 Z1656 1),Z2382,Z3296⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3545,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2560⟩,⟨⟨(R u76 Z463 76),Z3724,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1375,Z4131,Z1375,Z1375⟩,(R u57 Z2078 57),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1552,Z2294,Z3098⟩,⟨⟨Z898,(R Z3974 u60 60),Z898,Z898⟩,Z1720,Z2401,Z3317⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3582,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1191,Z4078,Z1191,Z1191⟩,(R u6 Z1924 6),Z2606⟩,⟨⟨Z519,Z3776,Z519,Z519⟩,⟨Z1430,(R Z4150 u60 60),Z1430,Z1430⟩,(R (R Z2164 u105 105) u122 122),Z2818⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1579,Z2336,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z949 u84 84),Z3992,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1748,Z2430,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1796,Z2470⟩,⟨⟨Z368,Z3642,Z368,Z368⟩,⟨Z1281,(R Z4100 u32 32),Z1281,Z1281⟩,(R u7 Z1978 7),(R u120 Z2684 120)⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,(R Z1502 u32 32),(R Z2221 u123 123),(R u120 Z2887 120)⟩,⟨⟨Z789,Z3942,Z789,Z789⟩,Z1634,Z2367,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1099 70),Z4048,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,⟨(R Z1344 u59 59),Z4117,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2035 u56 56),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3877,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1526,(R u76 Z2264 76),(R u120 Z2907 120)⟩,⟨⟨Z858,Z3960,Z858,Z858⟩,(R u65 Z1679 65),Z2386,Z3300⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1142 71),Z4065,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R Z2566 u58 58)⟩,⟨⟨Z490,Z3739,Z490,Z490⟩,⟨Z1402,Z4135,Z1402,Z1402⟩,Z2117,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z688 7),Z3907,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1561,(R Z2301 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z903,Z3978,Z903,Z903⟩,Z1725,Z2412,Z3321⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1220 57),Z4082,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1940 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u76 Z557 76),Z3783,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1440,(R Z4155 u60 60),Z1440,Z1440⟩,(R Z2169 u122 122),Z2823⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1584,Z2341,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z965,Z3996,Z965,Z965⟩,Z1754,Z2434,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1063 6),(R (R Z4035 u32 32) u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1803,Z2474⟩,⟨⟨(R u1 Z377 1),Z3654,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1293 u58 58),Z4104,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1994 71),(R Z2697 u84 84)⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,Z1510,Z2252,(R u120 Z2891 120)⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1638,Z2372,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z4052,Z1105,Z1105⟩,Z1844,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z448 76),Z3712,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1354,Z4122,Z1354,Z1354⟩,(R u120 Z2051 120),Z2758⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1532,(R u76 Z2268 76),(R u120 Z2911 120)⟩,⟨⟨Z876,Z3964,Z876,Z876⟩,Z1696,Z2390,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3570,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),Z4069,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2583⟩,⟨⟨(R u76 Z501 76),Z3756,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1408,Z4140,Z1408,Z1408⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z697 7),Z3911,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1565,(R Z2324 u105 105),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z916,Z3984,Z916,Z916⟩,Z1733,Z2416,Z3333⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3596,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u57 Z1229 57),(R Z4087 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u76 Z569 76),Z3789,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1452 u61 61),Z4160,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2191 u44 44) u59 59),(R u120 Z2834 120)⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1615,Z2346,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z975 u52 52),Z4000,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1769,(R Z2457 u44 44),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1019,Z4005,Z1019,Z1019⟩,Z1780,Z2462⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1269,(R Z4092 u32 32),Z1269,Z1269⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z577 76),Z3805,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1486,(R Z2196 u59 59),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z771 76),(R Z3934 u60 60),(R u76 Z771 76),(R u76 Z771 76)⟩,Z1620,Z2357,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3473,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1074 6),(R Z4040 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1823 u44 44) u52 52),Z2483⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4110 u60 60),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2003 71),Z2706⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,Z2257,(R u120 Z2897 120)⟩,⟨⟨(R u65 Z830 65),(R Z3953 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1650 1),Z2379,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3531,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1124 7),Z4057,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2547⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,⟨(R (R Z1372 u89 89) u123 123),Z4127,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2072 57),Z2770⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1547,Z2281,Z3095⟩,⟨⟨(R Z894 u84 84),Z3969,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1707,Z2396,Z3309⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3578,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,(R u6 Z1920 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u76 Z510 76),Z3763,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u76 Z1420 76),Z4146,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2156,Z2804⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1571,Z2333,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z942,(R Z3989 u32 32),Z942,Z942⟩,Z1744,Z2425,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z4011,Z1035,Z1035⟩,Z1789,Z2467⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3632,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1274,(R Z4096 u32 32),Z1274,Z1274⟩,(R u7 Z1974 7),(R u120 Z2678 120)⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,Z1491,(R (R Z2217 u105 105) u123 123),Z2849⟩,⟨⟨(R u76 Z778 76),Z3938,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1625,Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),(R (R Z4045 u60 60) u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1827,Z2487⟩,⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,Z2016,Z2713⟩,⟨⟨(R u6 Z641 6),Z3874,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1522,Z2261,(R u120 Z2902 120)⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,(R u1 Z1659 1),Z2383,Z3297⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,⟨Z1377,Z4132,Z1377,Z1377⟩,(R u57 Z2080 57),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1553,(R Z2297 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z899,Z3975,Z899,Z899⟩,Z1721,Z2409,Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3583,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u120 Z1198 120),Z4079,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u6 Z1925 6),Z2607⟩,⟨⟨Z526,Z3778,Z526,Z526⟩,⟨Z1431,Z4151,Z1431,Z1431⟩,(R (R Z2166 u105 105) u122 122),Z2819⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1581,Z2337,(R u125 Z3155 125)⟩,⟨⟨Z953,Z3993,Z953,Z953⟩,Z1749,Z2431,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1054 u69 69),(R Z4032 u84 84),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1798,Z2471⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1283,(R Z4101 u32 32),Z1283,Z1283⟩,(R u71 Z1988 71),(R u120 Z2685 120)⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1505 u32 32),(R (R Z2222 u105 105) u123 123),(R u120 Z2888 120)⟩,⟨⟨Z792,(R Z3945 u84 84),Z792,Z792⟩,Z1635,Z2368,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,(R u57 Z2497 57)⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,⟨(R Z1345 u59 59),Z4118,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u120 Z2040 120),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3878,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1529,(R u76 Z2265 76),(R u120 Z2908 120)⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,(R (R Z1687 u105 105) u113 113),Z2387,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3566,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1144 71),Z4066,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z493,Z3741,Z493,Z493⟩,⟨(R u76 Z1404 76),(R Z4137 u60 60),(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2124,Z2786⟩,⟨⟨(R u7 Z691 7),Z3908,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1562,(R Z2302 u61 61),(R Z3103 u123 123)⟩,⟨⟨Z905,(R Z3981 u84 84),Z905,Z905⟩,Z1727,Z2413,Z3327⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3593,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u76 Z560 76),Z3784,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1442,Z4156,Z1442,Z1442⟩,Z2170,Z2824⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1585,Z2342,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z972,Z3997,Z972,Z972⟩,Z1760,Z2435,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨(R u6 Z1065 6),(R Z4036 u84 84),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1806,Z2475⟩,⟨⟨(R u1 Z379 1),Z3656,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1294 u58 58),Z4105,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),Z2700⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,Z1511,(R u76 Z2253 76),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z811 1),Z3949,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1639,Z2374,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,Z4053,Z1110,Z1110⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z450 76),Z3713,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1356,Z4123,Z1356,Z1356⟩,(R u120 Z2054 120),Z2759⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1533,(R u76 Z2269 76),(R u57 Z2926 57)⟩,⟨⟨Z878,Z3965,Z878,Z878⟩,Z1698,Z2392,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3572,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),Z4070,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2586⟩,⟨⟨(R u76 Z503 76),Z3758,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u76 Z1411 76),Z4141,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z700 7),Z3912,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1566,Z2329,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z924,Z3985,Z924,Z924⟩,Z1736,Z2418,Z3335⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3598,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 Z1231 57),Z4088,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z570 76),Z3791,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1453 u61 61),Z4161,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2192 u44 44),(R u120 Z2835 120)⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1616,Z2348,(R u125 Z3187 125)⟩,⟨⟨(R Z976 u52 52),Z4001,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1774,(R (R Z2458 u44 44) u64 64),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,Z1783,Z2463⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1270,(R Z4093 u32 32),Z1270,Z1270⟩,(R u7 Z1967 7),(R u120 Z2674 120)⟩,⟨⟨(R u76 Z578 76),Z3806,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1487,Z2201,(R u120 Z2840 120)⟩,⟨⟨(R u76 Z772 76),Z3935,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1621,Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3477,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1076 6),(R Z4041 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1824 u44 44) u52 52),Z2484⟩,⟨⟨Z391,Z3665,Z391,Z391⟩,⟨(R (R Z1319 u89 89) u122 122),Z4111,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2004 71),Z2707⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,Z1518,(R u76 Z2258 76),(R u120 Z2898 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3954 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1653 1),Z2380,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3534,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1126 7),Z4058,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2548⟩,⟨⟨(R u76 Z459 76),Z3721,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1373 u123 123),(R Z4129 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2074 57),Z2771⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1549,Z2283,Z3096⟩,⟨⟨(R Z895 u84 84),Z3970,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1710,Z2398,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3579,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1164,Z4076,Z1164,Z1164⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨(R Z1423 u84 84),Z4147,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2158,Z2806⟩,⟨⟨(R u71 Z714 71),Z3917,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,Z2334,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z945 u84 84),(R Z3990 u32 32),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1745,Z2427,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1043,Z4012,Z1043,Z1043⟩,Z1794,Z2468⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3633,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1275,(R Z4097 u32 32),Z1275,Z1275⟩,(R u7 Z1976 7),(R u120 Z2679 120)⟩,⟨⟨Z592,Z3818,Z592,Z592⟩,Z1499,(R (R Z2219 u105 105) u123 123),Z2850⟩,⟨⟨Z781,Z3939,Z781,Z781⟩,Z1627,Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1095 70),(R Z4046 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3690,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1334,Z4115,Z1334,Z1334⟩,Z2022,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3875,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1523,(R u76 Z2262 76),(R u120 Z2904 120)⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,(R u65 Z1670 65),Z2384,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1132,Z4063,Z1132,Z1132⟩,Z1880,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z472,Z3735,Z472,Z472⟩,⟨(R (R (R Z1398 u12 12) u32 32) u60 60),Z4133,(R (R (R Z1398 u12 12) u32 32) u60 60),(R (R (R Z1398 u12 12) u32 32) u60 60)⟩,(R u57 Z2081 57),(R u120 Z2781 120)⟩,⟨⟨Z682,(R Z3905 u84 84),Z682,Z682⟩,(R Z1555 u32 32),(R Z2299 u61 61),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z900,Z3976,Z900,Z900⟩,Z1722,Z2410,Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3585,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u120 Z1204 120),Z4080,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1935 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u76 Z554 76),Z3780,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1434,Z4152,Z1434,Z1434⟩,(R (R Z2167 u105 105) u122 122),Z2820⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1582,Z2339,Z3158⟩,⟨⟨Z954,Z3994,Z954,Z954⟩,Z1751,Z2432,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1056 u69 69),(R Z4033 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,Z2472⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1291 u58 58),Z4102,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1508,Z2250,(R u120 Z2889 120)⟩,⟨⟨(R u1 Z798 1),(R Z3946 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1636,Z2369,(R u125 Z3239 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1102 70),(R Z4050 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,(R u57 Z2499 57)⟩,⟨⟨(R Z442 u12 12),Z3708,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R Z1346 u59 59),(R Z4120 u60 60),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u120 Z2043 120),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3879,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1530,Z2266,(R u120 Z2909 120)⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,Z1693,Z2388,Z3302⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3568,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨(R Z495 u12 12),Z3746,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1405,Z4138,Z1405,Z1405⟩,Z2126,(R u120 Z2790 120)⟩,⟨⟨(R u7 Z694 7),Z3909,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1563,(R u125 Z2305 125),(R Z3104 u122 122)⟩,⟨⟨Z907,(R Z3982 u84 84),Z907,Z907⟩,Z1730,Z2414,Z3328⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3594,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u57 Z1225 57),Z4084,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z565 76),Z3786,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1450 u61 61),Z4157,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2181,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1586,Z2343,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z973 u52 52),Z3998,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1763,Z2437,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3470,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1067 6),(R Z4037 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1812,Z2476⟩,⟨⟨(R u1 Z382 1),Z3658,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1295 u58 58),Z4106,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1999 71),Z2701⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,Z1512,Z2254,(R u120 Z2893 120)⟩,⟨⟨Z814,Z3950,Z814,Z814⟩,Z1640,Z2376,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1850,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z451 76),Z3715,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1365,Z4124,Z1365,Z1365⟩,Z2059,Z2760⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,Z2270,(R u57 Z2927 57)⟩,⟨⟨Z880,Z3966,Z880,Z880⟩,Z1701,Z2393,Z3306⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3574,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u76 Z504 76),Z3759,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u76 Z1413 76),Z4142,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R Z2142 u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z701 7),(R Z3913 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1567,Z2330,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z935,Z3986,Z935,Z935⟩,Z1741,Z2419,Z3337⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3602,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 Z1232 57),Z4089,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z574 76),Z3792,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1454 u61 61),(R Z4165 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3929,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,Z1617,Z2351,(R u125 Z3192 125)⟩,⟨⟨(R Z977 u52 52),Z4002,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1775,(R Z2459 u64 64),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458776 ok2458776)
