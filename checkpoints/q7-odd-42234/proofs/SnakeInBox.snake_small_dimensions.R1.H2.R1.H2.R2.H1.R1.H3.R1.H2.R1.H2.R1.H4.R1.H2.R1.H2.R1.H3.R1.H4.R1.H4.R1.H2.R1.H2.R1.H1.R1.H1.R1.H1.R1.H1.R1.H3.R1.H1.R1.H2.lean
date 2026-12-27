import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 138551887888456) (lf 548899) (lf 548899)) (lf 1080969475564880040) (lf 14966972615) (lf 14093884496544365527102)) (node (lf 10330428900450345598984) (lf 94905178124558541550600218) (lf 136903761928345) (lf 3178785)) (node (lf 12819095703) (lf 106115691405487) (lf 1144036915530023070) (lf 3408215)) (node (lf 12550774955) (lf 1646665) (lf 1657386792662171696) (lf 3441023))) (node (node (node (lf 13691617436) (lf 131956025983066) (lf 13691617436) (lf 13691617436)) (lf 103366442524836) (lf 5839167571) (lf 141304224751809)) (node (lf 120407194837147) (lf 68723839311931) (lf 121510733373595) (lf 3309867)) (node (lf 2885984291) (lf 1581121) (lf 136355549880520) (lf 3424613)) (node (lf 12684992683) (lf 128106595131529) (lf 1007699) (lf 98967321215016))) (node (node (lf 46732801187861) (lf 31339638497305) (lf 1531274456545656852) (lf 3416479)) (node (lf 4093878293) (lf 106115557187757) (lf 12839492372788972978204) (lf 3309887)) (node (lf 12080971941) (lf 9445602264933327044768) (lf 68727060930637) (lf 3342703)) (node (lf 7449468971) (lf 5436448837) (lf 140754200232120) (lf 117659824472116))) (node (node (lf 152834129723415) (lf 16711622809) (lf 122610110881943) (lf 3244303)) (node (lf 2214846487) (lf 9298023808194401697964) (lf 52232909938719) (lf 3162443)) (node (lf 128104447402149) (lf 13691846853) (lf 7584210991) (lf 3449251)) (node (lf 62126769446957) (lf 1695823) (lf 1711436585126035516) (lf 139650460008506)))) (node (node (node (node (lf 145140366901257) (lf 1736788) (lf 145140366901257) (lf 145140366901257)) (lf 1482805) (lf 1712209) (lf 140754603065566)) (node (lf 119307817394325) (lf 105016045559963) (lf 1117012018828214424) (lf 3227941)) (node (lf 35736342749213) (lf 12953575583) (lf 23891640356) (lf 3359067)) (node (lf 3288703019) (lf 1477220814650114056) (lf 141303419363561) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 1966192) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 5839151171) (lf 1157564759124410560)) (node (lf 12550660251) (lf 68723570860077) (lf 999920078253801626) (lf 3375413)) (node (lf 3422904355) (lf 11806208975238511067168) (lf 1941707) (lf 3408231)) (node (lf 15906250925) (lf 8560226109437932765320) (lf 2039929) (lf 116559507521576))) (node (node (lf 12147957909) (lf 66524816023593) (lf 120960776315076) (lf 3547567)) (node (lf 10537361557) (lf 103916399665309) (lf 139103053766861) (lf 3440961)) (node (lf 3154452519) (lf 5570601027) (lf 13429788193594314162220) (lf 3457393)) (node (lf 11879702699) (lf 7315497029) (lf 8523849851) (lf 136351522422836))) (node (node (lf 14429659287) (lf 101716973658265) (lf 118761685827734) (lf 3227925)) (node (lf 4228112411) (lf 9298023808193998979228) (lf 69825364418591) (lf 3178833)) (node (lf 128104447402121) (lf 1630279) (lf 13503584177088541343790) (lf 3187075)) (node (lf 11216124835161333678124) (lf 6375989323) (lf 139104127525053) (lf 119859653066816)))) (node (node (node (node (lf 13423018121) (lf 139652204838996) (lf 13423018121) (lf 13423018121)) (lf 29140480991253) (lf 114912858317001) (lf 140203706269886)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 52232909905947) (lf 3309863)) (node (lf 1297071879269629980) (lf 12819325103) (lf 24025874502) (lf 3277149)) (node (lf 4094042157) (lf 119311039013063) (lf 132507057856689) (lf 116558433779736))) (node (node (node (lf 1237141) (lf 136355548954736) (lf 1237141) (lf 1237141)) (lf 12752191638) (lf 51132995625029) (lf 3162371)) (node (lf 981886983952629915) (lf 68723839311925) (lf 51133398294605) (lf 3506485)) (node (lf 3557072931) (lf 141300197744825) (lf 1958059) (lf 3244397)) (node (lf 8707709976289488486564) (lf 1663051) (lf 25233924152) (lf 131952670539816))) (node (node (lf 14295670933) (lf 12416622761) (lf 120960574849172) (lf 3178765)) (node (lf 12684894365) (lf 106115557138605) (lf 1135028616763703500) (lf 3490115)) (node (lf 11678318759) (lf 1613893) (lf 16980484301) (lf 3424627)) (node (lf 11745452199) (lf 14832738507) (lf 8523833403) (lf 109963645616186))) (node (node (lf 1302679) (lf 136902151184553) (lf 136903762043093) (lf 3408153)) (node (lf 6375858207) (lf 69823350956091) (lf 122610245099679) (lf 3342675)) (node (lf 6789194545579406164104) (lf 5839069255) (lf 140203907735759) (lf 3416479)) (node (lf 132504104607919) (lf 7449862223) (lf 139104060407996) (lf 138551351017536)))) (node (node (node (node (lf 147339658756124) (lf 136353804124246) (lf 147339658756124) (lf 147339658756124)) (lf 11363446580124630417428) (lf 114912791199944) (lf 141304358969585)) (node (lf 50031738724379) (lf 1548349) (lf 104576584816600607743361050) (lf 3457321)) (node (lf 105563922088092) (lf 140200551866527) (lf 136905372803273) (lf 3342687)) (node (lf 7315365933) (lf 119311039013061) (lf 9445818464107210014896) (lf 131951596797976))) (node (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 1531274456545771588) (lf 3227907)) (node (lf 6241361947) (lf 68723570810909) (lf 68725718605853) (lf 3440955)) (node (lf 3557138469) (lf 7121298999747529801888) (lf 1941613) (lf 3211631)) (node (lf 4228259887) (lf 14698520779) (lf 141303956054201) (lf 102266661453876))) (node (node (lf 117110136348821) (lf 12953526425) (lf 1540282755446358086) (lf 3293453)) (node (lf 14832607389) (lf 139101174472861) (lf 1135028616360984732) (lf 3342661)) (node (lf 10920724719606218145828) (lf 5704851525) (lf 1135039063399170220) (lf 3252619)) (node (lf 16040583343) (lf 14832738501) (lf 1711436586065690716) (lf 1523770))) (node (node (lf 1253401) (lf 1531963) (lf 136903762043033) (lf 3195163)) (node (lf 12819112095) (lf 69823216705567) (lf 140202699579551) (lf 3473749)) (node (lf 1400875) (lf 118211393167559) (lf 1144046262788145326) (lf 3539325)) (node (lf 132504104607913) (lf 16040730831) (lf 1720444884832075870) (lf 119860189937736))))) (node (node (node (node (node (lf 17314627618) (lf 139651399532616) (lf 17314627618) (lf 17314627618)) (lf 3959857203) (lf 16040714439) (lf 141304358887647)) (node (lf 10330428900450345582600) (lf 94905178115550791936065562) (lf 977398781112287384) (lf 3211553)) (node (lf 14966579351) (lf 106115691405471) (lf 1144036915261587614) (lf 3424599)) (node (lf 12550791339) (lf 44535120453701) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 385055) (lf 136354072559706) (lf 385055) (lf 385055)) (lf 103366442524820) (lf 6107603027) (lf 141304224686273)) (node (lf 12550643867) (lf 33539064504365) (lf 122610245001371) (lf 3457325)) (node (lf 3422855203) (lf 11806208975238779568176) (lf 136355549880488) (lf 3457381)) (node (lf 15906218155) (lf 128107668971721) (lf 1007667) (lf 102265856147496))) (node (node (lf 1243022086335823893) (lf 66524279119913) (lf 121510599237829) (lf 3449251)) (node (lf 6241361941) (lf 106115557187741) (lf 121510733455565) (lf 3350935)) (node (lf 12081004709) (lf 9445602263833815416992) (lf 68727060930605) (lf 3375473)) (node (lf 4228243495) (lf 6241787981) (lf 136904768684216) (lf 119858847760436))) (node (node (lf 152837887868951) (lf 106115288703145) (lf 119311441649815) (lf 3260687)) (node (lf 4228128799) (lf 9298023808194401697948) (lf 69825364451407) (lf 3195211)) (node (lf 128104984289447) (lf 14228717765) (lf 69826572574767) (lf 3473785)) (node (lf 62126769446953) (lf 5436465223) (lf 141304224653533) (lf 109964048269376)))) (node (node (node (node (lf 145140367032329) (lf 131955623329876) (lf 145140367032329) (lf 145140367032329)) (lf 31339638579237) (lf 62127843418185) (lf 140754603065534)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 1794139) (lf 3309861)) (node (lf 35736342749209) (lf 17114341567) (lf 23891312676) (lf 3391835)) (node (lf 3020251173) (lf 1477224663142154248) (lf 132507192074417) (lf 98966247473176))) (node (node (node (lf 1695903) (lf 2031736) (lf 1695903) (lf 1695903)) (lf 12819308695) (lf 6107586627) (lf 1157564759124345024)) (node (lf 14698143899) (lf 68723570860061) (lf 120960977551514) (lf 3391797)) (node (lf 1351717) (lf 11806208974138999439392) (lf 1941675) (lf 3424615)) (node (lf 12684992677) (lf 8560262138234951729288) (lf 3080313) (lf 117659019165736))) (node (node (lf 14295441557) (lf 66524816023577) (lf 990910679573102740) (lf 3383707)) (node (lf 12684861595) (lf 139100906021045) (lf 139103053766813) (lf 3522881)) (node (lf 3154436131) (lf 5033746499) (lf 16980517101) (lf 3482023)) (node (lf 11879702695) (lf 7315628109) (lf 8389615707) (lf 138550545711156))) (node (node (lf 10671562903) (lf 136901614280873) (lf 999917878962077846) (lf 3277077)) (node (lf 6375596059) (lf 1564735) (lf 12913148743045081579550) (lf 3211601)) (node (lf 128104984289445) (lf 4899528771) (lf 17114734831) (lf 3219847)) (node (lf 97318524526761) (lf 7449731147) (lf 140754468831452) (lf 1572928)))) (node (node (node (node (lf 13423149193) (lf 119861129461846) (lf 13423149193) (lf 13423149193)) (lf 31339638464533) (lf 132505178595533) (lf 141304359002361)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 104576584825608357357961290) (lf 3326247)) (node (lf 106113677910169) (lf 12819325087) (lf 24025874470) (lf 3342685)) (node (lf 7315267629) (lf 128107132035271) (lf 141303419314385) (lf 117657945423896))) (node (node (node (lf 1269909) (lf 138554572243056) (lf 1269909) (lf 1269909)) (lf 12349390998) (lf 51132995624981) (lf 3187075)) (node (lf 1286173) (lf 68723839311917) (lf 68725718605909) (lf 3522869)) (node (lf 29140078370853) (lf 141300197744801) (lf 16040681643) (lf 3309933)) (node (lf 1433647) (lf 1486230763086635074) (lf 25233924152) (lf 136350717116456))) (node (node (lf 99516339658901) (lf 12416622745) (lf 990910679573102740) (lf 3195149)) (node (lf 14832378013) (lf 106115557138589) (lf 995415378645057692) (lf 3178821)) (node (lf 1384489) (lf 46734412128323) (lf 16980484269) (lf 3473779)) (node (lf 12819226795) (lf 15906480331) (lf 8255135803) (lf 116560715481146))) (node (node (lf 14429708439) (lf 136902151184537) (lf 119311441764505) (lf 3424537)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 140202699612367) (lf 3375445)) (node (lf 8560118005452542083208) (lf 5839052867) (lf 140203907735727) (lf 3441021)) (node (lf 106114751766697) (lf 14027448523) (lf 1153060608667254972) (lf 139650862661696)))) (node (node (node (node (lf 1417373) (lf 138552827412566) (lf 1417373) (lf 1417373)) (lf 11363464594523139899412) (lf 131955422773452) (lf 141304358969537)) (node (lf 50031738740763) (lf 35738222026805) (lf 104576584825607806998102042) (lf 3162411)) (node (lf 105563922088088) (lf 17114325167) (lf 136905372803241) (lf 3514795)) (node (lf 90673421238059478307651620) (lf 128107132035269) (lf 8892402629997261095088) (lf 136349643374616))) (node (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542185) (lf 1531274456545771540) (lf 3293443)) (node (lf 2214830101) (lf 95507501207548606221221916) (lf 68725718556749) (lf 3522875)) (node (lf 10773132750418941878306) (lf 9445602264933595545776) (lf 8389533805) (lf 3244399)) (node (lf 7449485359) (lf 14698537163) (lf 136904835801273) (lf 105565196386356))) (node (node (lf 954862087519273109) (lf 16711688377) (lf 1540282755446358038) (lf 3326221)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 1826911) (lf 3211591)) (node (lf 10920724719606218129416) (lf 5704884293) (lf 1957999) (lf 3375481)) (node (lf 8781505959783715651750) (lf 15906480325) (lf 1711436586065690684) (lf 131953878499386))) (node (node (lf 18143619768329) (lf 94902964506261946789871642) (lf 136903762026697) (lf 3244315)) (node (lf 14966595743) (lf 11732417495893935505438) (lf 1144036915530088654) (lf 3490133)) (node (lf 1342097980676988962) (lf 13826064583) (lf 1974385) (lf 3359103)) (node (lf 864788446912544936) (lf 13893198023) (lf 1720444884832075838) (lf 1638472))))) (node (node (node (node (node (lf 40134926082057) (lf 117661971955796) (lf 40134926082057) (lf 40134926082057)) (lf 3557187619) (lf 16040845519) (lf 141304358887615)) (node (lf 119307817394327) (lf 94905178124557991190806554) (lf 1117012018962530456) (lf 3277089)) (node (lf 14966841503) (lf 140200686117051) (lf 7315431461) (lf 3473751)) (node (lf 102266259734699) (lf 44535120437257) (lf 1657386792661942320) (lf 3506559))) (node (node (node (lf 647199) (lf 138553095848026) (lf 647199) (lf 647199)) (lf 101167217803412) (lf 5704933443) (lf 141303956250817)) (node (lf 14698127515) (lf 33539064504349) (lf 122060556427466) (lf 3211569)) (node (lf 2886000675) (lf 11806208975238779568160) (lf 131957033337000) (lf 3506533)) (node (lf 11879686309) (lf 8560262142083443769540) (lf 679987) (lf 105564391079976))) (node (node (lf 1243039678521868309) (lf 66524279119897) (lf 121510599237781) (lf 3482023)) (node (lf 6241624093) (lf 139101174472891) (lf 139103053766869) (lf 3375425)) (node (lf 1368103) (lf 4765294659) (lf 8389501005) (lf 3408241)) (node (lf 7449468967) (lf 7315529805) (lf 1153058409375531192) (lf 1474612))) (node (node (lf 10671562903) (lf 106115288703129) (lf 122060287959238) (lf 3293455)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 69825364451359) (lf 3244363)) (node (lf 101716168335497) (lf 14228750533) (lf 8523735119) (lf 3506553)) (node (lf 11215908654132681343016) (lf 6376005711) (lf 141304224653501) (lf 116561118134336)))) (node (node (node (node (lf 110512261243017) (lf 136353669906516) (lf 110512261243017) (lf 110512261243017)) (lf 33538661834789) (lf 1513254010252525640) (lf 140754602934462)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 52233044189211) (lf 3211559)) (node (lf 35736342732825) (lf 140200686117039) (lf 195720318058532) (lf 3440987)) (node (lf 7315234859) (lf 1477224663142137864) (lf 141303419363505) (lf 102264782405656))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 12819161239) (lf 12470404365078758056002) (lf 1157564758855909568)) (node (lf 120409073901723) (lf 35738221977645) (lf 122060489179290) (lf 3424565)) (node (lf 29139809902627) (lf 106115691421873) (lf 15906463915) (lf 3457383)) (node (lf 15906218149) (lf 8560262142083443769480) (lf 25233924152) (lf 119858042454056))) (node (node (lf 12147990677) (lf 66524279021593) (lf 120960776315028) (lf 3178761)) (node (lf 14832345243) (lf 139100906021037) (lf 139103053717709) (lf 3547567)) (node (lf 1324083581899038754) (lf 5570617411) (lf 16175177933) (lf 3359091)) (node (lf 12819243183) (lf 14027432139) (lf 8389615675) (lf 139650057355316))) (node (node (lf 118208171548823) (lf 136901614280857) (lf 122060220711062) (lf 3227927)) (node (lf 4228112407) (lf 35738356244527) (lf 122610245099727) (lf 3342673)) (node (lf 128105521160357) (lf 47834058006599) (lf 16175194319) (lf 3375485)) (node (lf 132503030849709) (lf 6375989319) (lf 140754468831420) (lf 131954281152576)))) (node (node (node (node (lf 368669) (lf 1753174) (lf 368669) (lf 368669)) (lf 11363464596172608782372) (lf 132505178595529) (lf 141304359002353)) (node (lf 1269787) (lf 103366643761306) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 106113677893785) (lf 17114325179) (lf 24025546790) (lf 3277151)) (node (lf 4094009381) (lf 128107668906183) (lf 141303419314353) (lf 119856968712216))) (node (node (node (lf 1269911) (lf 139654083887216) (lf 1269911) (lf 1269911)) (lf 104465954029718) (lf 46734814781461) (lf 3195139)) (node (lf 2214830107) (lf 68723839311901) (lf 51133398294557) (lf 3359035)) (node (lf 3020234789) (lf 106115557171377) (lf 1663147) (lf 3342701)) (node (lf 3288719403) (lf 1486237360290627659) (lf 141303956185305) (lf 138549740404776))) (node (node (lf 117108525703317) (lf 16711622837) (lf 1761367) (lf 3244301)) (node (lf 12684861589) (lf 139101174472885) (lf 1135028616763703452) (lf 3195205)) (node (lf 26940786663461) (lf 5704818755) (lf 139104396091597) (lf 3506547)) (node (lf 12819226791) (lf 14027432133) (lf 2072701) (lf 117660227125306))) (node (node (lf 1761431) (lf 136901614182553) (lf 136903762043081) (lf 3490073)) (node (lf 10805829787) (lf 69823350956063) (lf 140202699612319) (lf 3391829)) (node (lf 8560118009301034123400) (lf 5839118407) (lf 17114718415) (lf 3473789)) (node (lf 132503030833321) (lf 14027448519) (lf 2089087) (lf 116561655005256)))) (node (node (node (node (lf 1679517) (lf 139652339056726) (lf 1679517) (lf 1679517)) (lf 11363464596172608667668) (lf 131955422773448) (lf 141304358904001)) (node (lf 1270046982769180699) (lf 35738222026797) (lf 122610379350219) (lf 3195179)) (node (lf 105563922071704) (lf 17114325151) (lf 132506789159081) (lf 3375461)) (node (lf 11879686315) (lf 128107668906181) (lf 9445818464107209818288) (lf 138548666662936))) (node (node (lf 46731190542357) (lf 35737953542169) (lf 1531270608053633044) (lf 3326211)) (node (lf 4093911069) (lf 95509714830349899919622172) (lf 68725718556701) (lf 3277117)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 7584194637) (lf 3285391)) (node (lf 3154468903) (lf 119860593524939) (lf 140754200363224) (lf 109963242962996))) (node (node (lf 1237015) (lf 12416524441) (lf 1540278906820018198) (lf 3162383)) (node (lf 1302559) (lf 139100905971869) (lf 52232909938767) (lf 3227975)) (node (lf 97318121824421) (lf 11953868503918762827842) (lf 8523751535) (lf 3408249)) (node (lf 1450033) (lf 15906611405) (lf 1711436586065559612) (lf 136351925076026))) (node (node (lf 10330428900450345598996) (lf 94905178124558541550665770) (lf 119311307448473) (lf 3277083)) (node (lf 12819095707) (lf 11732696719070832476190) (lf 1004422578034032798) (lf 3539285)) (node (lf 102816082665643) (lf 14362935495) (lf 62129856946257) (lf 3383707)) (node (lf 1080961229026328744) (lf 14966972619) (lf 1720444884831944766) (lf 131954818023496))))) (node (node (node (node (node (lf 145138219417609) (lf 119860995244116) (lf 145138219417609) (lf 145138219417609)) (lf 3959840803) (lf 8781650092566125297862) (lf 141304358756543)) (node (lf 119307280507017) (lf 105016045559979) (lf 1117012018962432152) (lf 3178789)) (node (lf 8191210140627843104918) (lf 12953575599) (lf 23891640388) (lf 3490135)) (node (lf 1417261) (lf 1477224663142154308) (lf 1657386792527724592) (lf 3539327))) (node (node (node (lf 148439304618014) (lf 139652607492186) (lf 148439304618014) (lf 148439304618014)) (lf 103366241058964) (lf 6107619411) (lf 1157564759124410608)) (node (lf 120409073885339) (lf 68723570860085) (lf 122060556427418) (lf 3309873)) (node (lf 3422871587) (lf 11806208975238779502624) (lf 136355079848104) (lf 3359079)) (node (lf 12685025453) (lf 7969930299079227113608) (lf 203417839091762) (lf 109962437656616))) (node (node (lf 1243039680132513813) (lf 35737953443865) (lf 121510330671253) (lf 3514795)) (node (lf 10805813403) (lf 103916399665325) (lf 121510733455517) (lf 3408193)) (node (lf 2751782947) (lf 5033730115) (lf 8389500973) (lf 3441009)) (node (lf 7449600047) (lf 6241755205) (lf 1153058409375531192) (lf 131953475846196))) (node (node (lf 1253527) (lf 136902151184565) (lf 122060287959190) (lf 3326223)) (node (lf 2080595991) (lf 9298010295745849426076) (lf 69825364418639) (lf 3342667)) (node (lf 128105521160359) (lf 116561924391109) (lf 8523735087) (lf 3539321)) (node (lf 11216124826914795126824) (lf 7449747535) (lf 141304224522429) (lf 117660629778496)))) (node (node (node (node (lf 11275534473) (lf 138552693194836) (lf 11275534473) (lf 11275534473)) (lf 33538661834773) (lf 1513271052884099148) (lf 1153061708313116862)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 51133398278171) (lf 3227943)) (node (lf 1297054836638056472) (lf 140200686117023) (lf 7449665575) (lf 3490139)) (node (lf 3288703013) (lf 128106595147973) (lf 141303419347177) (lf 105563317338136))) (node (node (node (lf 13825851550) (lf 2080894) (lf 13825851550) (lf 13825851550)) (lf 12752191654) (lf 1744981) (lf 1157563659344281792)) (node (lf 14698373275) (lf 35738221977629) (lf 1810525) (lf 3473717)) (node (lf 2751766563) (lf 141300197744829) (lf 1958091) (lf 3178861)) (node (lf 15906349229) (lf 8560262142083443753096) (lf 25233924152) (lf 1376296))) (node (node (lf 14295474325) (lf 12953526453) (lf 118761551593620) (lf 3227913)) (node (lf 10805813397) (lf 139100906021021) (lf 139103053717661) (lf 3457347)) (node (lf 11745435815) (lf 11880072519325024026691) (lf 16175177901) (lf 3391859)) (node (lf 16040468655) (lf 13758980293) (lf 8523833435) (lf 105565599039546))) (node (node (lf 14429659287) (lf 106115288604825) (lf 119311441764553) (lf 3277079)) (node (lf 6375596055) (lf 35738356244511) (lf 140202699612375) (lf 3227987)) (node (lf 128104447385737) (lf 5302198343) (lf 16175194287) (lf 3391869)) (node (lf 132503030849705) (lf 7449731143) (lf 140754468700348) (lf 136352327729216)))) (node (node (node (node (lf 630829) (lf 131955757547606) (lf 630829) (lf 630829)) (lf 11363464596172608782356) (lf 132505178579145) (lf 141304359002305)) (node (lf 50029859676187) (lf 104466155389082) (lf 104576584825608357357895706) (lf 3424553)) (node (lf 88521290514584) (lf 140200551866543) (lf 196819963920422) (lf 3318163)) (node (lf 7315234853) (lf 128106595147913) (lf 9445818464107210014928) (lf 1245208))) (node (node (node (lf 10335994004) (lf 138555109113976) (lf 10335994004) (lf 10335994004)) (lf 12752044182) (lf 51132995510293) (lf 3219847)) (node (lf 1946378261) (lf 68723570810925) (lf 68725718605901) (lf 3391803)) (node (lf 3557105701) (lf 106115557105825) (lf 130857723052202) (lf 3162479)) (node (lf 3288719399) (lf 13893214411) (lf 141303956185273) (lf 139649252048936))) (node (node (lf 117110136316053) (lf 12953526441) (lf 52232641470535) (lf 3260685)) (node (lf 14832345237) (lf 139101174472877) (lf 1135028616763637916) (lf 3227973)) (node (lf 31339370061861) (lf 5167980613) (lf 139104396091565) (lf 3539315)) (node (lf 16040452263) (lf 14832771277) (lf 68726792364093) (lf 119859250413626))) (node (node (lf 14429708439) (lf 9150449853405299277976) (lf 119311441666201) (lf 3162395)) (node (lf 10805829783) (lf 69823216705583) (lf 140202699579599) (lf 3424597)) (node (lf 8560118009301034107016) (lf 12027664488512367419458) (lf 17114718383) (lf 3506557)) (node (lf 132504104607917) (lf 14966989007) (lf 69826438225983) (lf 117661166649416)))) (node (node (node (node (lf 1679533) (lf 1785946) (lf 1679533) (lf 1679533)) (lf 103916265447573) (lf 131955422757064) (lf 141304224751857)) (node (lf 1270064574955225115) (lf 35738222026781) (lf 122610379350171) (lf 3244331)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 136904835670185) (lf 3391845)) (node (lf 11611234469) (lf 119310502109321) (lf 9445818463007429755056) (lf 139648178307096))) (node (node (lf 46732801155093) (lf 66524816023605) (lf 12544200348022960848916) (lf 3350935)) (node (lf 6241394717) (lf 106115557187765) (lf 12839352759550854397980) (lf 3277119)) (node (lf 11544101029) (lf 9445602264933595480224) (lf 7584194605) (lf 3309935)) (node (lf 4228243499) (lf 1679437) (lf 140754200363192) (lf 116560312827956))) (node (node (lf 47830836387863) (lf 16711622825) (lf 1540282755446259734) (lf 3211535)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 69825364451415) (lf 3457353)) (node (lf 92919941079177) (lf 117111747322053) (lf 7584211023) (lf 3424633)) (node (lf 62126769446959) (lf 8707854109071898132676) (lf 14020088513050138345532) (lf 138550948364346))) (node (node (lf 10330428896601853558792) (lf 94905178124558541550665754) (lf 136903762026649) (lf 3490079)) (node (lf 14966579355) (lf 12953575611) (lf 1144036915530088606) (lf 3359063)) (node (lf 11745468587) (lf 14362984647) (lf 1657386792662171728) (lf 3408255)) (node (lf 1080969475564880044) (lf 16040714443) (lf 1720444884026638398) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26862f785ed099e255247cc2d911f1267e12b822e933b0f4c1de499b8ff6266623a8814932f0f641b249959326155c2aa887d00420b642f749938bd617b416b887c9323090400280828723119c1c8846c90fb132c43e498f86161832355c2d504451a5634a86aa931b11cc234493781a60f7449b498b83f20cea4c4c23f0b5d261e45085aa930b1d742d549838c9617f236fc74b0dbd260609e822492ff23a43ae497d84c217024bdc26d0b8125e613685be92ef237c3b6497588f2170a4b9c56b114d1a563b8869492e3232422c496f8ec21c0a4b6c86708b11bfe3be86fe92d722d438e49698a3618aa35fc02705f6198c39e86be8a2f051428b492586e214421f3c3e507cd240613189248e33098c48046678e3218fe013863f0ccd259e153827e92cb02bc25649638b4a10f24b0c2550b85257e16585f092bb0b542f7495b8aca17e234bc7610d2d256608281d5063d255e47688b292ab155449b49538616240a4a8c8450d59253e42286f6929b1574288494b8aba144a4a4c2ff0461192e3bd864b0eb616aa4a3c93b0ce123f630588fd0c1925160ea802e9107220c3bd494386d214424a0c2550b8124fe49d86c68c8f191c3b285ae87cf0f9c2fc493d84ce170249dc7710d5524e647b85f88e3f1dc438f49378aae008233ac71b0ce9238e2d6855d11c524d628c85bc926716b4321c6430ebd19de3b48676926317f41f885fa8cbf009c04f865f0cf31dac33c492f8a761422494c9290d5124b62d788e191c217f2495c45907de17e2494c64b0ef617f2493c2d5049e0cf2492c1f90681248e16582909243108421e491f84aa08c234cc2a10bb919163228698923b169c354877d0e99246e2768919877612b248bc2c50521245626685ea922716c4488c5dd121f1d743b7c7710edd243646f86a8921711c42e1490988e21702483c2670b7d241618288549207093c118490183f20d0a47fc8bf04291ace32486b291fb13e437ac573005d190632086f491f7192c3bd85fa8c8319043ae85ae91f30b5c01048f791c216ba47ac251046523ce21e88f18c8e1bea477c6210b8123b621e87238e461d2c37c48eb8e361ac2474c7710de9239e13585c291cb142c357c8930d5d238e2fd88e18eb6237e3be877a91bb22d43ad48db8ebe1d843a348d989de11b246bc36f0a211a3e3ac868e91ab1884469c25b0b7d234613e86b58c961ad2467c64b0eb616c2466c25b0b81232e1ba845907e21442464c7030ec21e02463c267118b18942df46dd8eb21b7231bc0270c6e197a461c42709ba0dd422c46378c6e1a740bd48c188de11a245fc5b1113f227c35548bd84aa08ca45dc61711730b542f648b784060a9c10a48b58efa1c9a459c3590a1522c616982d185a200821e9c3d107a522be2388466915b100c45448ab8256089a454c1d9005d229e30c860887a70f4c2f548a586320c5c01748a38ae2185430448a18e3e227e3b8875c913b1e5c01f87c491371d2c3964865807210ea0b2c8650a6a059244cc0d90521225e05784a6912b0c5414848938c8a1c8a443c5a110f30d6421c486791061bfa0b2c86702ca20bc2e7885282cb219c0b2882d0b96214e057881e82cb219443c888710ca219c298886503020334010828d10b60f641eb8879030617b430880350152184c017840109ee2054429875b046e08c4325814502a2059c0b287270a2a0ea4448c3710ff5223618a860e90cf223443384ad103e173c417888f862a1842446c87910ce12b440f85cf105e21c418c8290910f14ac2f8486790f221940c1818110ce207c2e785cb105e20b429585ed0c0e0a42433c4ab111620bc2e4882d10ce132c010487990ca060c1458879105e221c41685cb103e12b4445c4f5111313cc017488790f220bc43282870516060c16282cb0fd61f1444386130a62182a443c82b047e0a642d185ad0eb61d7432586410dfe1aac10b80390b4214c4308803709b60174081802f09ee116c40a48858c821bd421d48838c961bca440c64b0dfe116243fc145046d217e001813910bd21e6432828b030217242e7882d103e0b3c43f4867899212aa432c865052a219c43c882f0b92173c416881f059e0b3443fc4ab10fb1324010487990ce219414a829706320c5c438802f0a6e21ec41685cb103e13cc256486790ca0a5414b8867105e0c6418b802f076e0eec43c487b859e216a43cc81f0b9620b443bc2cf059a0082433c5c9105a0b3c43b4865815e21e4065881f10ce172c4324879815e207c14785cf062a20ba439c315051d219e40f85cb105a21cc14c828901960b1416682cb0fd600843e283d10152207c2e5882d0b9e20bc2d185eb0c2620ac11f85ad0eb61d7432586410e4e1aac10a813710ce1eba43bc5c90b9e20b440f82cd10eb0ee401048738a6e02bc054881f0b9e21c44174867903e172c416885b006a219c11b48718aee21be2ba802e90cf051443383b710db053c017486b8cbe21a600c86538c6e194a433c5370ab6144a432c85b105918c6318800290c70104430c00310bf006431887690ca1217632e87690dd1216e2a98551004121661dd885789e6129242ac2bf0521214e2d5882a90a314ec427c2b10bb521361ac87fa9097000c01386350ed6197a424c65f004d211e2ec88458c861dca421c5a70b5a1d343be875a908301bc234483f80ae113a41ec0c90041) (q (ReplayFast.packedGroup 6 0x20ac3ec882f0fae2a645518aa7047209642d7875d0f8a080c3d7893b155e201c40284270e0d2abe3cb803f155b04dc10c4aa7954e20aa494c2f112521c3a553c7d7154e1f62555c67910912a9e55387af04861f12553caa30f8a1ebc2d7875d1276080c3ad86ff0ec6191409b821505320cec0ee8159028a08d402e8aa7100e2014554c42708b52a9e40f88150846116a551caa3154b2a94124823f0f412a963d282430f752a8e2d7875b11be17f417887ea8e1f0a6c38747d78ba2173c3eb4a99905e207c26f8814949f05fc29b491789ee13e4017477d87ee10041d6439987320e742cd477180b20b4c111476b88020dfa3b4c4050af213fe014850289f713fc01584fa8ec317342e487e08eb31d5c26b84488eaf113c06b84488eab01d411847538b9617343eb47518b9a14ec2ec474d854e173429d874b12a2176a3a5c137116d1cf6028871b844a088c0d5813e8e2f0ee424e836108911c3e101823b026e0852385c1350a111c2617f89168d87072454c40198d860062001c6c300051a4e3618692804f1c5c013463b8e2e18ea32bc73d0cad18f639e863c8cc71d6433146398eb218e2344c7590d1119b63ac866c8cd31d64334464f8eb2193a371c76b0dc51a763b5869c8d371da434d46a38ec21a8a383c771149d1bc63b8870a8d6f1dc435b467f8efa19fa366c77d0e111aee36686ba8cb71c6c32d40f38e3603ca377c71b0e1d1b4638d8706869f1d2c1a7419b8e96066a2d3c7570b4d1b3e3aa85a68d471d442d3467f8e9a169a332c7530b4d10b6378842c8cc71bbc216434f8d9e0d3a32dc6d1069d066e351819a81e719fc07940278cca009a32bc663004d006632d80188cab195400c463d8cae0062001c63d000518ee31d80028c7318e400149958c4626524dac23d13692a8612c8a42953f17244274a9d8b9217ea54dc19f028529de3108a76953306740ff4a9781b2136454ac01f05d10246006809095270eec2524a918a9617b22ccc59907f2167a547c3830afd2a361dd8406951714b425546ad8ec21ab2544c427100924de2f689370bdd2a1e2a6854f00412a1642d85ec95070604147465d8cba009a540c2b90bb929fe01d82b9042d29f606182168cb3006438b865894f7137c213845894f30d441c3474f8b92176a31ac6350005194e00c86530d491cb63b1874b0e5a1d743b8874f0a22169c1a683768daf1d6436b46d58ed61b5253bc2c50bd929d628f84750b89217642e802694e70d442854a7189de1842537c1dd028a05c2536c0f5018e045a46ec8dd0b5529ae2c0812b03ba05c2534c51b0b7d27de29d8a608e4f27dc3934a678a3e2782532c51f0b85298e213880694c316042ed876f0e89297e25384a5035e032c1e9802094bb0dc42d589d108bd296e27485fc94b31ebc414882f0fb2078c178832294af0c4c45648ff8b4623fa52ac4cf099a0082529c01d003e0b7a528c105063d29362d688dd0a29290e184806b0461271628d89c491fb290c30c88fd06362932527c74f0b4d29365218a4b863a00ba524c573062e182a523c51b148b097c2df4a4389ee228a520c5730636182a51fc42310f128f623a8934947711c42264a3987ae167251bc02f063a13e430646af826e1abc4f4465d8ed21972357c6af042925ae288896b0a0d28d606a895493af169c4eb84588e6f1da439b4a3384060852391c4390e46142a518c12b0a1128be29f8508945b184c3044a2b8c3216f2514c5c90bb1289e0f18586944b14ec1ac85d9129e10e237bc7610ded1c863b087208ce71d843394a23943a1e0a510c61b0b81287e29a84ac93f3172429d894d13f2176250ec89b0a21286e29a8296943314ec3194a1786b2110250ac37108b21444382c89b0e09233e4678726942725344ef85fc8ebf14ec3af4a1192661a62507c2eb045d1c0e3b0870308b11d263a5874891d716ac4bf84388df71bec4758216941b0bc42fd4a0b8aba0dc44b885f88cc31984013475f8ebe16aa337c90f0b55018601386630e7a19bc030434b86960eca504c2450b5d281e30b898e940b15ac3084a0384b60d02500c5cd054e177234cc5cd0d3127fe18a860a93fb15742fc49fb8b5a14ec3af49f9916a1db23bdc77b13ef1df43a149f592ee17724f9c75f0b5924ce499877293e3157432585f893df098404849eb807227aa4f6c051044d2636037898c93d70d4422749e9826e14224f3c47912f527960aa858093c714e428349e188ea170a4efc7810e571d8439549dd80de096404849a9935216c24edc06f0121276612585ae93af1c043b8874e90cf10841b8835908b2219c21c49d5853217724b6c96d1385274e09b850a93a31bfc3ad49cf8c82270a323c45b0c8e1c1a4e6c1e30b01272e21084389393136c2ad8608938f097c11949c584d616fa4e1c421087527064c38508937f228428449bd8c2a17b2365c6150bd5192632486ca908b211439049bb84aa08824dcc5390be126de14c8220936b043401d807c9367000c34686358ed618d2435c86b004d26c601d8216924300fc4904847847e080c14d82148ca3194400c475f908e1d7a4d7c421007e10ea319c3590a0d18c63198630935b0dc422c49ab8b5600fc4d4c76511e210ea4d3c2b10bb9269601f821693470d64283872308711b863b486e085c70f3c1b242e185c6006c17049158c46268447c85551229) (ReplayFast.packedGroup 6 0x1ac234ac7af01ce080c51682a704f21d8440f86950e961aa435986b511be1de413f85fd091a280234ac81f05e21fac59c825b0d2a20242e0847115322054213874b0d522244440470386e21c0a34ac4b30d2a280259cc2a7161a20aa59ac0d3012523464bb85fc8e230ecc00c86e681cf039c41741bf81da038c0404133837e05ea073c0e7091609e451687610f5e2024099865f048608ec120882b0e221faa32fc203054e23443b9876d0d5a1ad446f821704fe17ec2fe8931016e159c075865e91a3080c1538a010bb60f2c46884bf0172030c13f8947842e1ab435c413390120bc43f5813304860904415871195921e5a099c2f10fd6202459a882b04b61704564847b0f2e1fec00281330d2b1dcc356874a8267080c1538a010bb60f2c09984bf017e030c53f8947010512fe25f863d0e2104ce09982a303261a540ad4b3592660a9c1018a010bb62cd459bc0c3117f22fc10b4b35879612fc389836d0031234610188d0831704840c5817a966721142ed4b3188e211fc3c94b2994660a8c0968860957f0a8c2e2c63d0cfa027a1b6c8bf15fd039e4178203145a09e43b0836d0f5e2ca42e280e7047609043f58797157a205421084e9157e17f2073c203054e2cc42fe87810efe1ab44b7876f0d6e085c500827f007e10cc073879708b625f440a4b3184060a9c07584e904fe205435c86ad042e00fc4be87968b8b2ca43d7848b04062cc42e2823b04821fac3cb8abd102a10842b38abf0bf5171610182a70ace17142fd4b3196521ebc2458203166208ec12087eb0f2e2af440a8421157e0a9c498865d166628042ed84bb097a151c3284b3384061a0a598c203054e2cbc49885c58f021dfc356876f0d6e2c4c1518a0104fe12ec2e286770ca12cbe10182a70cae197433e8b2f1402176c25d84bd0ca22346151818d11a21aa2597c2030ee61db435686b50b8a09fa594c7af054e20ac1218b0c959b010410d45c59626027a1b6c279145a1d8417c82f705e22ca43d787eb0b8a09043cb8abd06d9264644d866486db20542108203054e09e43b08991097612f434188150bb6151c328865d0f2e2b3424087fb06da2caa4c8c2030d632804341c6a30ee517163f587af04060a9c5978797007e085c35486b30ef228042ed84bb097a1714210867e8b8b0a9c10182170d6219d43f5825b0e9a151c41488690d0604444c887fb133614642e24b2f8f5e0a9c3a586a90d661bfc46f87791402176c25d84bd0a8e194432e8abd102a1084495c4e712552cb61f784589657139c4b8895a96531ebc17b82f9091620ac12185af0486080c153875d0ede24ec35b8a010bb62bfc5198b13079604b432886770d36027c0bd828286a719741a98848945b28b43e24b27807a020a1a9c65106a618d2516ca2d105a20bc3d7848b15461fac592c70f04760a6c17885d104061aa449d86b511be1b1c13f827d0bf617f419280eb03820fc405a865e9647109431a4b2188f22bba58fc42110392c7604a84a6963711dc5774b19837607140ac4353884a0d4c21c4b178842116a58ac4210d452c4e10182a51623010410b4b0f828a056257ac13713d2159c57a4b0d826e22fc5194b0b826e1432584c4ab160f00cc2284b058382197a52fc5ef14be17aa551cab90992132c5514af7898a17bc2f581af15ee035401083d3160700cc2554af7898a1134228847b07b70f6c1b04a2d8f8a2bdc516882b104e207c40487af158b090c2118ac4954f12c45534a2d95ee202440f8423145a209c3d78203123a04dc581820304321c3c01f87eb157a1e5a581c2390482170423c8796960315744144aff84860a8e10182a295fb086421ac4350a152bee2128630957b11e455e4af980de02324bec47912f92bde413882d103e1f1410187af105e2ad43f582f10e1e0a6c49486a90d6a09fc248867e925b0bc4124892c95eb142c42483c910d11cd62a480190e692bce55285ac95e311cc577c06f08cd2bb6215870695d705240a3884a95d3078c1914ae780de08c2151c2a315cb04cc10a4ae394aa17aa570c1e30b092b7e06c84d295bb23242fc4adb94161fea56cc6490f0d2b5e0f1823b06452b563bf85f895a72b3c4154abb8e0e2612516c4fb04f22aec5164ad185f20bdc4354acf848616ba4c4c70f113e262255dca9915752b362e0825b04c21e3a55dc82715752b2e23f897c959311fc55e4ac38cd2195255dc82f105a1ebc3e28929156a1faa448c25b0b8211ec4484ab59572133c2668aa390b623e42f64a2d95460bac55a87d91576174c3d687c3104a04dc5168823048623fc14d8ac2945b28b4563c1d90aea292a562c20310852aee55d87a9100e20143df8427040619fc354870f06161f9255dcabb10292b0e18587e8958312044be4abb88421ebc3e282030b4e1acc387830b0fd52ad63ec8a99104e2aec4088807100a1efc2fe842715692afe351878095772a6455d8814957b09cc2e04abb904e1f1455d85fd105d2aee2108ab595621dfa551caa30c1a2ad43ec4aab9556027255bc2610b7d2ad64138ab50f89209e2e885d3104d2ad61018a99156e20443d4880512521f9440384270e0e2ad255cc5eb0bde0b6616c885a956b201c2138ab4956f207c3d784231532205441789290fd62ac455ac70108b60174559c25b04612ac61018706955f14e425785ea954f0d6c21c4aa38c1a))) (q (ReplayFast.packedGroup 6 0x2d9609b88b296c711e45b0c2750b812d7e049808f01ee04625aec51500be2baa5adc35b06aa21825acc3fd09552d5e1368b5580ae088a5a9c45d0e0b1c1428a4b5186e60dd44254b4f85b60b740104b4d814e12aa5a5c0cd05292d2614881a1052d27e609b89f8951f273438f87448cbf103432f86ea941f176c2ec82b505660f0c56649f98e421422494c1650ba61f6242fc0d500411d0e2e6872782ca1f62352c2050d451a2e098885e8817051450743e7856e151c2ed4357840a1c1a0f2c5c90a7615740f285fb0bf203c439383570a2225ac4fc87290e560f1c38f876f0e8e14242ed857f018a065432883e70cb90d5e2ae85c903ca17ec39385f90a760d5c3a387450e421dbc28485070bb2176c1e380c5032a102a1c1c255045d0d5e2e4855d03ca17e41f683570bf61c9c078853b0afe197437483830a0e224c3ba85d9078610321c1c3ed078210320f2c55d0b9214ec3c0877f0f061c84395876f0e921424283894b125217642ed8581032a047c1e381b7018a21a432c86a50d16079454f813a86af15742e4853b06ae17e43c087830e421d24547850686af0e0c2ae85c90a761d1c3a287430e421dbc46f85090a0e17642ed85fb032a0d5c0628727081721a45a343838aba172429d857f0b02102c1c185070e3a224c46f87750bf617642ed8727168e03140c888688e4f157429d81c30372252c3938580968f0fb4078884885a31dc41684b4386be04b25a0c4e312b52ce6234840188020dea597c42309292c960fb859c913f00fc504889f042d191e2108646961b1db4366849296171aec3bc4af984b22be257fc8f10d9d2bd60ef8322934b08f44d24667871e0d82275c66709d52ba63958924959f174417b85630bf52b3620680190dd92afe24d8493013212c443042a584060a945664a618eba2b3a52cc29b15d1039e07387c493d70aac2ee49e58552150c2ed4929929614ec4f285088d8b051c28946b3879e0d8232fc70b10d118de58384a681cf039c417415786e20e1a096c46f08910446262844c81cf080c07385d102221ebc096882d054e055c31287eb05e208ec31b88090cbe17f449885fb0ace1acc36287730eda1de435686b50c922c4c13f832501d62d0408746c5940212cc592465f84760a9c10187810efe1e1c356876f0d6e19245898a0104fe0c9425984bb01be2afa31bc23b05e20a9c2e8842f0c6e197c2458a990d8a28043b986ad0e1d18de2e8892882af039c088812d105a174441481570c6e15742fd46b3854e080c1208ad30d521acc35a877904fe280407584b3165d18de1538636928f1dcc3908137125d1b1610184af091a28ec13f8039128d0a8e356821682af039c088812d105220b43d7815710120a8c26d8a590f2e1b143b98b21102a20242e8820316291b1626d82a70ba228042ed84bb097a150c5688b2109ce2052151c11101ce04b4151415781ce04440968829105a0a9c3d782030d8a055c50087730e421ab452c879708fe04dc29d8b0b13d6086a0abc5f7054e174410184af14b21e5c23f844d007214ec2ed8a610ee61ab410b815704352966120874c8d8b0444073812d10520a8e41682a70ba20a8c31bc77f0ede14ec2ed42a38ba227f2096c7af0ba2080c13c86210c3e1fac178829b0476296436486c70d8a1ab435b88df054628cc13f827d0bfa24c42fd812d01d6070431b495192a2280256bc5190b852b4e12089a4958b254410b4a238aca0dbc511895a945b108422c49ef80e208c24dcc06f08f227ba396c2610b851c562f184a48dbb0bc414d8ad68d0b0bc42fe435396861292088c82b02221ebc1218b38822304443c0864315a61eba088c0e706a620b43d7882b0e2a136c08887970d0a2bc454c46858f2e1ebc416848b0d0a11cc51646858f5e20543cb820309b620b41218acf0eba24ec562847d0ff61d8c44d86b7098a129c04a85d106e21a1413f88e3053620a431187ea8d0b17dc288411189b626e440f84df09ca138c41582430b5a1d7449d89b115fe1c7c2e8811115ea17ea088c75d127626c43b286750ba2080c17b82f10bee198432b866d0dba1a14088872d000a018c04049b990561314253803308a20d44504875d0e3e090c5868b0b053226e238ac5d10e2a039a5a2c0ff006d2d0e07f84aa9683195c3424b0591f217c2516c2430b5a136c101875d127628b4562c4c5089a129c01c80c9042e0a64556c85b0be129f61018a7c945b2a64578879486a71744073882d10560d4c38ac5fd0bf20bc43f5862316010d4e3d782431012080c1a9803f159e1d7449d8aac86a720243d785d101ce0d4c562881e86a71ebc12188090ba2080c56783530eba24ec09b821908661c1a28bc20304fe09f40758b0486a71ebc12188090ba2080c567875d0ec6226c1a987eb0c4620a4471848b0f2e0bac2fb82590e2a139c1f6881500de145c11a471585ee0be42e886570e2a13ac1b6c4210e0d0d4e567875d0d6e24ec474836d145a174410182f10536211c2fd893104fa09fc09681c101d60d4a53ec2a514f92cfe1e58868967b0fec1bd4b3b825a08624d8c203054a26c2516c2430b5e227c589436d84860db2073c0e70f89224615485db031a09f2440c2f905ee21223a5c5470e151ac602780da8d2b0f3420c40e7905e1ebc34a82410486039c1018279145a1d8440f882b0f2e2b2c40484b30846) (q (ReplayFast.packedGroup 6 0x337666e8bf9168a216c06b85530bd214e45ee822718b61f725a2ccdd17f233542f682cb0fae1f8466f860d0c1610142bb802f168a040c10f823099bf33742f682cb17f233543eb87e105b62d3c1e88ac719b533765fc8cd50ba6207a66dccd70a6d33662b585370c16335e0e9818499ab13242658cd3969e2a125fccbf90bd533461658a850bde035c1114ccf8c422a8a5e5c2710c4a2f2a5a2c103168933361fd83bc999704ac0d84cc9820a3302663c359070d3316053829499870de42324cc181fa129a65fc31d197b0c6c0174cbb8932124c075809c997315c43044cb782f206c265ac101006d0fce1f98694996710845124cb1829e267a657ca0d12ee30ca094c12902f532b64bb868492d70dc44b54cab8d061762654c1370f45329e00d84d8994b14ec3ed4ca38bb217343dc8bd70f9d328601f8c7a915b18344568608993f2024259881e879b0fcc1e6841a993b0b8c25684a5019a0f6426c4c9b829e08ba64cc1190236033c006808e992f03541744c9584be054252cc103178124fe387893f14b1324e18d8c8e992313dc2ba8608991f15dc3054c8d87560eb41ea8364915b04044564c8b8fce205c3d582b10a7608ec3574bc183ae00ba55fc5d3157d13560a98bc089a3134400e84d4957f108c55f48918b9a22425b4c24316d11a162e88684978f08ec5e34ae584762b924f2c5cd13c931d62e68c749683173c5a04b6f84ae2dba644c1d10309321e11d874c990b0b142f74c83849e0c2c1174c8191d2272a47fc23f056223fc4d34c7f862a08ba63ec06f04a608ca63dc5cd054e2b1263cc05704d2089263bc251044131d615385da98e7098c1104c7188fe31be13a85c29593186c564494392860e9a636c47d089931ae38f850683cf09542df41b9864a0cac0dc81e698d315ac30e8c67860a182a632c61712b9318e08f8508936726cc0a64c618616267a62fc567153a070c2894c5d8a8a21aa62dc12b1381316631088cc98af0d6c47541918322079a62ac075006d314e12485ac98a314fc3284c4f8f0225bc58b4143828605da626c54b0bd5312e05f832495d32ba43c04c49884e137c4d64c478bfa3116076845a98870ad4620c4bd0bb930fe04a829097e3077c5f845438a8607842c04c3d884223aa61dc039011530e65f98324986f00fc10e4c3580be13a422d4b2d87e22cb2495c6ff11be24aa4a7c94f172d30ce2e682a10bb530c61f283f10afd23862d785d105e22382617c1e3065530b61ac8c269857065c39a49638062089244fc245113e00fc4b14c2983260c8a0b3c23702ce08c2613c5ab184b22842854c2382160c92610c0af0529307e12b823093a327442d54c1d8096121a609c53b1826141a60dc5a310a1306605784aa982f277c2fd4c158dfe26b2609c8930eea176259dc2051675304629c859a981f015c2264691804e1a440a64c0d85fe30340648854981b093c1114c0b85960a3a604c233175208c2602c225044203546024c07858e0b240104c05835e00825aec8b50dfe301422c845f0aca10a45ae4c05916a1442601c26b04da003a600c0ab094d2ffe23884488caf0f7406c8020885710ac31c43eb8de2173c2498b2f0bfa0fac07480b7038e195c330867d0c720274103870695570b342f6449b8936124c07480b915552ff62f785eb059e25525fdc42310852fe642d82dd0bdd13e627c8bf7861e18325fac62303f2167a5f9c5fb12622ebc0dd884896b32d642534bf183c221aa15bc139056d2fbe06c80cd05252fb62e784df0bf12fae2678a8497d30f3c1de4be7834e07fa5f2c19f03092f8e1ac88ea97c30b5406985ee97bf034c08b4bdd8446089c135813e97b7094409f4bd989d20bd42ff4bd785621782345c35b06aa1a2a32dc8cb06e60ed432d4bd397aa2f4c58c8bd697a714243858bd297af2bac4248159032621a258cc1491632144a5eac13517a704bc4304bd18262081410c4bcf84ae08d24bfc97f087923b601f88ec979b01dc1184bcb8a36171a4a8c951116d2d9630a860a856f0f9c15b88fe91db0d644768b64855b0ab409c821c9793017c2708b16977700145dd4bc78536080c3574bc589ca17f25e1c077046d00ee15c803b04392f062fa80e689cf139c4ad4bbf83ae182a5dec42709be116a5ddc36b07112ee617a886a976f173c26f85fc976b03dc08b4bb38c3616fa5d8c57509e618425d7c0e301ca17f25d6c6110b1218325d5c25900de252237ec6490df92ea60ea8150974f075c0a846c78646176c3b786c6974b17342ed4ba38206054411b4ba18c3a2dea5cfc1c3036e0c8a5cec3e3081d2e6e1658226973312cc2e585dc972f108c259843a95cb0ab45724b95831e0c8a5c9c56b0c5d2e46239844e971f060c14b4b8d87da14425c5c183062e0a5a468c5c90966137c4688b6a97130ac41914b11855e2c424e8c9d113592e1e2fe893109d52e1631a8b468df700fc37d89ae958b2b142ed4b8396462122004c6d30c9a002401f835c9703274422e46bd898a114215ec2bd0c7a1af24c5c62313150aee31e86bd05752dfe236846f06f52df60e781fc96f70c2c3054b79848a227a05ec329017a0c8a5bbc3c10786272a5bacb73064a02fc05d89c296e7031406089c296e304c45914b6f829e0c1c11a4b6d82720ab410a4a0d8ba228325b5c5c9134d2da609b89bf937e16b25b3c06d0231) (ReplayFast.packedGroup 6 0x182c6e3839d10b237246e5835f089a008401984ab00a214d46c04dcb85c600bc29b84ab03a237126e4c01d06ca013c2264dc785a215ac35983610a6e12ac00f8c891b8b00d411b49df8a4e09443208161046918064ef86009b871acc1b083d90949370601a81669b7f1f7c17887f09b7b04dc3e54dbb898a265a6cec1f10b392c9e0f788c1829e076a168c8c107b22c9c168866706ca0d84676839b030236ec6ce83bb1a55367629b81d91b3a10144b24dbb862e0c646dcca8d005d36b628c83609b57074c0e681b09aef101c0174b27918236b46d583d9164e36dc16884c505d620bc6bb85ab0eb6237c0b28d689b6f14741b04b27964e148a6dac3bb005d2c9e16882ff11820f641b0839b1b5636b467684c505a218a45938313030236ce0178cf7077614da546c4f30aea2a326d8c4ef08c936b64cb88c09b570c541684da781ce1f62585c5cd1b5e2c2c5004911922216aa6d0c80f0842206a68fc0d701b2089a320c2510449055e0ab87fa8c4f19044e5436784a60892168c8c10c4e12746ca8105132e33b42628447093e0d9c1ec835106c20e8468f88890a060c7c2028537006e2f940ce822b045a0b440b88d64911304144444d758b9a304a68fc1050a32147468f831f1adf362c6abc0e70fba32a46134d1f89e632fa313c8c107b2199c1a88da9073a0e841cd8997088e13146768dad1a3e36cc313851f1aae07646ce831f0776096c5d484ad006a08ca6abca8d005e36546b78db08c4f189c2578d570ab6076418f802f0776148c25681f304ae00d40478a6d068606ac0b881451aea16ac41c8d6b1b4135d63b1889b0a25355e25782eb151a36ac4a281cd1b2a12842918037045605c40958d571ad635d46d04d1f898a146468f856f0ada369c184802e9b4f36cc6d34d1f951a36cc68f8da69b67040407e80369b5b23046d4839b07b2199c6d64b0b961609f26d8c4a1006d36be15382a10f7536b618e831b10de36ae546802e9b530f641b0436791820d9c082849d09da36966ca802e86cf23041ec866706ce0e74232436787b20d9c35984431b49369e18f8629164f07645934da588d6368e01a84ac9b4320dc60988309b3f203c40d8c3d106d230666488c11b3e364c18888c09b3f225c4604d9d8a3215e26cbc537051a12aa6b3ccc115272a4c01748c19182359c6648d9b005e2d6420280331ac21acc6cb83609b37129425386b300663582460cd67199200b46ca86b3073a0e3c22680330062129c460831b0a05366641c8d779aee20da6b3c2e31ace365401784a5080a0d946cbc01f19b536560ec8a4f19b5364e01783fd18310b4612782d1044136462ae87da9b1f080c14d827e9b1b18a42ce8520995332a43dc4d8b849e1c6a6c4c6251199361e1c780751181360e6c1859d0b6a18a26c2c2690445360e1cd83d5083136062ca851d0c3a050417081b09aff05040d84d7d8c4616726bdc12b02e135e64228c329aef07944184d758c9635a26b9c01d003e0b926b8c38f06c535be183822b0c5617026b6c319005d35ae3b085d10fbd35a658085fa9acf041407e84a89acb358c07387e103ca1f6a6b1c0e70fbd35861ce844c92cf080c4b3497f92fe16aa6afc80b0842205a5f7c30b17dd35764588d5b849e08826acc26516a9355e61388389aab07ec314859c9aa709ac1104d5186e21ff26a7c5f10bd60b143164d4d909e1faa6a5c2cf004133166038cc485cf007400f82e6919f233c2894d49860e0d026a3c2db0aae17b245fc451007222fa6a2c47310c2015c22683d914aa2d3c6a1c13d04512e462398c0e85fb1b0417e486180ae2e4204cc09910c1350606580b09a7f18546824d3d80ce09da69dccbf0c1934e6056802e9a6f01bc12c823496cb15cc5b24cc388de330a69ac6a7037134ce0a782369a63245c697c14f046934b618e8071046d2b1601f8ac497870c745e14d2b862234a6189802e9a4f0bfc1484d2591f217ca593c1cd0b3904360868b269a4701d42364d218612347e183802e9a3b1a2432a42d385a6045a58ec69904fe12bc58e4b9d87122e741c6417382ea05cc0d281fe9a37094464d41fd834a07f25f7c62f0c11031e04580c702310a4e1ee862117de0cfc19d80d304e600840d18a6d05252fbe1ee81a900422fbc0e4854b03f93466138833b067a07cc06980209a2f061429b4bf384b225225c0c421170216aa5c4ca490c1615c40174b3f8bd2088c029895492f716542c781b08d93129c25280a710e9064e15885c90d921dcc3c08b89064a2a7c4d3819317e602fc59f497992f225ec2408524947b189451e4d1584c2097c0074d13859a2a0a688c51f08f6343e12f85c29a1b09446024d05934234146844d0b88f614645154d098bda17ac2668b4e9a0f17bc2f58d058aaa2d3a48ec91d0e1d340e3108ab49a03185c55a42c385860b040104cff90ee17c267ec61519fa26841668a5499fb18545fe4cfb85fe08ba614c19918512e560ca8b9499f30a3466b4cf78ada15bc0174cf5809631b2421c421108533ce10a82190a1603041e4865499e304e428481990429276e12e89da99df152c29b4ced898e130c0104ceb81a22d52674c203047e210a673c1ad044d339627a802e99c706ac670c0d905c9337e0d781ad045133761ff8cd1895a00d446c4bdb898612aa5a2cbf9168a17a442d855301ae33746688bdb044d)))) (q (q (ReplayFast.packedGroup 6 0x168c572863919e537fe12185ad0ec6226c28885130eb6237c49c85fb07da03c45754b47855e087236ac5ad0eb6237c3b1889b1272144454e8b47068a1b541ae4dfd9a4208c26fdc24904961e226fcc05108a137de2f58b050c5910b631685ea8007000c2164df588da0e542334df39bde33b45834de980b237a21c4c63f0dda0e226f8c2a7040609f21c5c243049a1e2a1c4c38907160f04207452d852a14b460c4def99da129a6c9cd93112d37b618a8296997313cc65c4deb8522127c5d64de999da11426f3c0af112e2d2414884ad19da03641e884d8994f2cf42364b258892114402b848694372d246764933803e329a19fcb2500410446088833e8397072c0a842d1847e24ca088ca1b05a2044467680af169120ce3d888330fb61f1c3cc8137048225426f2cced09ea13cc6ec49938c42264a6f1c82d0fb232b43f541cb83a2072a6f0c9f90ee5377e13b82308397072c0d84ddd884226b26ebc3f7080a16726dec6191491286e08882d11b7a3064251c4a31435375627a80af1716364a6dec897022136ee0fd859c9b3b15cc30e8d9c9ab32a9449c4997859a17c237ac16103b50f3e6de87b4871f0afc6ac43659506008219fc99702220b8c60c42e798be21aa088c2d1071e0b9c19f8dbb0bd617c42da85b70c420f3c529836506c2044428f8b031b360ff43aa8503020630221e7c33f1b760e3c2f88b4f079e0b4448f803509550cfe1c7833f05ce1bd428c8dad0d66007c1ec8d7108e212941a98503005a15b468b44ff805a13fa37ac38f067e0b9c37a86b306c2007c1ec8d7108e2374625283531ba135c6581844c8deb0b9c1c7851f1aca1bd419f838f0a3e099c39e46f5871e147c1738d6505ce18ac1c7839d1281111e0188c08867f0e3c1b18519073a35c4171899705ce375425242e785ce0e3c3098af7132e17aa173c2d1071e0b9c223839d067e14ce12d8a20888f1acc1b08dc307b213d42798b03005e11342bb85b50c150cfe1c7851f05a20b9c299844705c21bd4676833f05c2375c1008151028206c411785310b6e182a19fc141067d1bd628f839d089a2c0c297860b006216dc60445338c322eb430584f509e61bd2223c4470d660d8429283d91ae609ac5818222888f147c299844716fb095438d4533873a1134018891e867f127430885770a6608040d842e785a20e3c4cb836506c60b8c00e801f073a146428f8ddd0c3624f4306860b05ce13d45be833b067e09cc08b4ddd8fb237746ef4c878f521f9464387be9bbf377c41448e5826e23943874ddf905a1ebc3e28c870fd537766b9801f16062f72656ccad0d31376e3b085dc9b971a644bb8a0c9b8f095c19d4db58bba36bc3dc89a70f9d2b6656c8a0c9b0717443428d830bf110062008466963f2c7c4084d998fd628343ec4d8780aa11326c1c55d0fd9347617887d8994b03a404f4c2f8f5e20a461787ea9243202440a87c512421e5a099c283026609fa050c0a1004132762e68db494db15ac307476986760cfc1378a6c8b13347409d439b92fe030c475438f873636ec2c4838f06a60ee42f888f90bd618b41cd8dbb071e0d4c17186b3073a044427a8dc6871f0e6c2c482d10a42148c1ce838f0ed204440b3c03102cd1da66dd82e3094a3754279802f0aee372a1cdc2d11b0632741cd810302cd0e6e2c48521073a0e3c64e839b1baa0d446c387690a0600b41dd853717ca06140d08ca5088e2c0a652cd99105a113411384af1949361e2c48521193a0e6c1ce838f1b0e37564cb836505c6007c2558353006a11a46e8c7690a0614dc0168184873716246c1852105a232741c7839b151a374427a8dd519da376624e802f1baf15dc5274dd58b12360c290839d071e0e6c5468c9d09ea0b446e8835f089a013c01082d1005e15dc460c1eb02fe23026e8c4f5132e0b8c69e84aa993b16246c18dd1193a0d446cd84af088e33b46ea8d99194a20b26eac13d0c8115e601485789ba31624290839b071e0b446e84ca58b561d7438f876f1ba917862f085dd0b9a32926eacdd30a76141a6e9c7db14021f1a6e8ca8d0c2215dc6e6c52f095a02ac0174db78a7631d26c1c5890a4534f669e802e9adf211463a4d3d829e3712612c13d0441307e0f287ec974731d43e249df844605b411346678342089a2c4c2d10cce36ec2c48db70a3a0f3c1b184ab160617c448a803513be294a2c4c527071e0e7416886671b761b2c6268589183e04445818dc70776360c28180291745307e6dd836505c6007c25284ab06a634f2333c3510cce309460f83d9132e111c6db8d6e9aaf01442264c1f983e0d4c359839d077236dc171866706a211340288d56983f30941688dd11b6e0f3c2558035183d36d615382829b0700c42344d3d8a6e00d40c28469005a140a612c667184a0f644cb844719da0d841cd8d3d015601c401b4d3d8c5233dc2ce819d03da36d429b4c258cce30946db851d003e0f3c1b18b0306a633dc29b8185089a00b40f78d82995308dc69e822e984b199c293839d05a23734226835100a2039c3ee8ca9154a30942d64dd18a4e0e741c786671b9e0b446e6844d16060eec2818d9a9b9f01d42344dcd86ca0b8c00f84a5095603fc01a8cf70a6e360664482368ccf36041ec866706c20e6c54682d1132e33b46e4c56b175a13d424e8a4f005d371e01984a69b030b445d684f50ad6) (q (ReplayFast.packedGroup 6 0x24ec2858cf1043208541e480c1057924b629381470daa07dc49685ab01ce1b5441e875b11be17f417587d905863852496c83d0e7b093c39e483d8f5e1c9c41e8af3154a35643ae875b0aca159c46f87eb0bfa0bd4424882d12761dbc38f86db0e9621a415a87c50bba04dc061821c907b1c9c2d5875b11be17f41758e170fd624b43ec470b895e33b42ee818105320a3a0fbc527028e07dc36ac54d0772105c1af84c307bd07de0a384db03ee153c6768def107a261c4f1845083ef07dc2e4882c83ef1ebc32585ab0222149c0a3848b0ec6226c70486d503ee1c2c2fb86c50a220fb40788b5109d51c2e6d38763113638243ae8df9095e33b40c3882d12621dbc36d85dd09b61f641558869109213a440a846f1c1907de16181f70ab617ec1758e1483ef0b0c26d8ae50e161b240fb81811afd1c2e161870a8dab1fac08881470daa352c2fb8d989a9709243218d4b01ce358c0c987b89a9737e4257875d105a1dbc629c6990fb11b561248763113638243ae871f0ede149c0a3842f0702314c17585f71c2a301c41686db0daa142c09b87c498a7051c26d85fb0ab6225c257870b053217744164ae589b6301c44b870b99da06046298536828f1c2c29381470f5e152c088872715c92dd61f1851095cb34945728b751c21314e250829496eb314c496875b0fa6237c2fe82eb136d2b965ba8c530eb6237c5724d258a960ee420b84c907bd2c463118d2495cb17f42a585d50af62b9470149eb8772105c1ef49b79c2a344c6a54939969e17c20a3c7af10121c9c0a342fb8f960f3c4f48cf10a160d5458841478b56051c12682430472355438585270eba1d6c38f876f11be278c2fe82eb05f6007c2a683b9082e0f7c257813f12721fc43e5879d1207019c48149398bba26dc3e242fb8e16051c1218d550a4e20b43ad88df0bfa0bac4ad8763113638243ae86ff07021fac3e289eb1c0a108458b84590fb21c1c076820716a1051e6aa870b0a4e16b449c875d0eb615942b3871f11be1bfc4f185fd05f61fac0a38e07077e15341dc841707be12bc24f882d0eb6237c2fe82eb0eba1c7c3b7874b0bba0a641488e0f8fb20aac5684e078eb6237c2fe82eb0eba1c7c4f1838113d6206c27684f1005e381c6b182c303060a3a703c4f109da00bc0f882eb1162093c7078ae712060cec00784610b260e9a0a3c52707021c2c6aa87eb0b5a1d6c46f85fd05d61d7438f89e31c0e007c2a683b9082e0f7c25784ad027e051c6f380331b16358a0a3c5ad0eb61bfc3ae89390ace159446f85fd05f61dbc0a385dd05321f1401982269c0f149c1c0870b1aaa1fac2d6875b0dfe24e42b3856511be17f417d882d13d71d6c46f85fd05d61d7438f876f0db61d2c0a387c51c0a1f6456884bd13d53556385852710121c9c190862918a609242bd89391c0e156c00f854d0772105c6aa859d039214da19fca87067d38164588e0510a9381e190875d0e3e1d6c46f85fd1c261d2c7034e17980e38561488e05851e029c7024e1386421d8c44d8e090eba1d6c46f895b0bfa2a74703ce0715ca1f2a54ec76f0db62ee2385c527153a1ebc709870b0b59384e1248b748e171c2c4044e11932a1f925b9c2eb05e21f4c6898dfe8e17152c2bd8b7316ea1d7438f870b0ece19242ea8ae51852380e70187c496e7152c2bd8b7316eb26543f54b738e4e1d7438f85d515ca1f145ba835b0a0e2dcc1e58c3d10291c9e2e8872696eb380c3ad88df12622dd2701c2eb05e21f644af8d1310f92dd63b1889b1c121d743b3864911d22dcc5ba881496e7136c7004a9d953a1eba58dc54705661d3a54ec5ab0a4e2a741268809105a1d8c44d8e090eba1c7c3a5875d0db617243ad88df0ede23a426d848b1c062c6c4988b7310292c6e58d8796953b2a7441688090eba1c7c3a586db0b921d8c44d8e090eb6237c3b788e909b60e0424587eb1c0624c45b98815028e1f146918e0f849e0de469087549c1b01d42334a9d864218a4416875d0e3e1d2c36d85c90ec6226c704875b11be1dbc47484db091620247018a9d12620e4c1d18b7308ca205254ec75d0e3e1d2c36d85c90ec6226c70487670c921d6c46f876f09b6122c62188691c062a74498855b10920394194832503ba0a842ce87d90a72153c705ca29095e1b22704c1490ace144a703c2eb1b7e301c1478291030204fc41e822696eb13a45ba886a9b3f203c1ad8d9f181b0f2c283436591620bfc60683649c0b06040104c4b8ece19243ae876f056a312c2ee46db8ede1c7c2a28507078e28a20a3c75d0e3e2cec3a5876311361dbc09b8c410a1621a432a83550db6051c31c4e038eba1c7c59d875b11be1d8c44d8c5f0ede23a42fb80f10a220fb42e48b7309d5380603a8df49bff21f43644cf387720f7a620c2b91881278e1a889e302211b060cf813e85f72c5c421842101da11640138b510d82081c17d4bb998862ee25b9c4e9109221a41bbc4bd16e617720a3c001028e0ddc28a4b3b86b615142834b118486152439787330cb2010459d863095cb04dc12185ad0eba1c7c285835516d20f243b1889b0c8a2c643b386490eb6237c49d8ae50aca37fc17a8c2919e615242d18733162219626ffc2430cba1cbc2a4801517a533ce61485490e5e1ccc32e8659175e0abc1924ae5826e090c2d6875d0e3e142c1aa8763113624ec5b486c51bfe) (ReplayFast.packedGroup 6 0x226044882e8e17074c14845f3840619fa0bec17d051d14b62628c4c884b155c16b85f282cf2a1c2b78a4e825b1c7c49d8afd0e0d0226415852d011204b40b38424867321f424f8b8282cf2dc42a581110e1624542f885eb08a20a642c980d50b561d6c46f8cf312720084166833902ce168c2e888bf047e1f3a0b3c5fd05d6059a385c5d50a3a15ec60c8a9d0b4217443e887d30b560d64616875d073623ac38f870b0c652a7628e8c1916e2152c0888bdb0b561d6c46f854b153a1f4c3428b110fc92a762a58939153930665b885ab0eb6237c393854b022217f417589b717b70ee41ef85930bd52f3e43b85f296e321f424f85ab0eb6237c5b88b83859a060414a44258a5a10940444b73842225fa54ec5ab0eb6237c2fe895b0eba1f6444087fb0f8a1da41ac8a9c884b16ac3ad88df084a2dc64ca87d9169b1a143f5452d8a5a20aa572c03508d92a7638f870716e2142a296c0890a5a04b2325c0951b1d152614d823f064514b626d852d0a960444397452d8a3a152c088864b0e4e147429685488ed31f6410187c48a9316ac3b1889b0a921cc63fd8925102914b628e84af0a5a1fec40483591879192e26d864b0e5f131431b464b89b616ac3ae88e90e3e17542bd84250c9616842e887d10fa60d6461688870c660e6c385c3cb1855192e2d5876311361d6c46f8455091614b42a485fb0a22144c07881c307da13aa2a4c4db094a0ee41dd84190a9624e425380950b5610943ae86b70ab617dc05587d90f8a00bc6c781ef1afa1faa296c5ab0ff6136c212876311361d6c46f84af099215242fd85110a2603c40e183ed0a5a0d6461688eb023e2e0a296c2eb16e614b43f2454990fa07d4257854b091617dc1f885670b561d7435b87d9101213ac1ac8c2d01d623ac09585a504fe0a1414c8cb68a5b23e412b898a884b37fc1668d38837302fc0dc40899056192c0448d6b1af61094398812d0a3a1c2c2d5875d0ec6226c296876311361d7438f85fd05d6278c59285490ed236fa296cd6b0bfa0bac4ad852d0e5e1da640d837114ba145402e8145179d1c2e0448d6b0e62109409685ab0ed21c2a2a4c95b0fb215243e247699ad617f4175873384ae1d52397cced030e12bc3b786db1c1e376a385c75d0e3e17f417589e30a5a059c228452d895e378a19cc7b90d0a1eea044c64b105a14b42128731025a14740a985c90bf217f42ad82eb0b561d743b3876f0c921c2c3998a9d011217242fc85fd0ede071c217857b0916256c36d87c507ce1cba044c51d03f21da4224848704de0b0c19c808908a11cbe3f5823f0e5d2a762e485fd05d62b923b4c54d07722f6c1ef85370516164c3b4452d884a04b45dc852d19da21d61dc8c188e6704443598b4d150d14b65dc852c8e5f17241588d348a5b33b470b8cc500420a346f4852d02211096415812d153a10922a4c203054e1d743ad876f12761adc36d88df14020aa42fe888115a21a7406180b9043604c409944258a3a054c2bd8d7f1002203c43a87cb06b230b409c8131084a0f2c2a4872f0e662bec6b04d7f8a3a16ac3ae875b0ff620242e486db0ede23a438f8359185a18cc0cb8d7f0f8934d64d382f5097e009c05f8d349aff3104098865115f619fc639c21108792a764168a9d1ad61cc46bd8a230b561d743ad88df101217f436d876f0e3e18cc2a387d915a212f41558dda953b20b4398812d1af620242e48a23185a16ac095875d0ec61d6c38f889b11be18cc62f85fd0a8e2a743f582bf18e535ee0968d638a3a1fea6a5c513038617ea398c73110552ee62a78bb89a73060461042a98a8e0aa43a74987827a31da43ac9871a951cc63988a870a9e14e426d812d0a3a21d46768def094a03244efc6b308a121d62d5875d0e3e1fec31988088e6320b42d58d390e62136c3ae876f13be33c4257887493bf1cc426d89df10eb129c25280a510e935861cd865893bf04b469c8d6b0e621d743b784db095e177414c89df077200840b6c0d702da347a4efc4ad0066277a0b6c16d04451cc6398882c98d70144320473189b61cc408886371a7235ac09684af18d616ac3ae876f19e31f6450087c498d716ac3ae876f027a12bc4ea8c768e63136c096851d126607d400f84a7094a00d405583bb19ee2a4c20c8b6f1b191096400880f0f960d6461685ab11d604c43ae8763084a18e457d88e918d61b7c398864d0882152401f8cf09ab31f4434c87e29a73136c096851d1a7214e42a781470b561d7438f876f1a9614e47054d4b900218cc4074d39825a147469c84db028e07d40c0801f015e379c61084ad05820eec31484190b3a0c4c67b4d3989b6352c36484db1a72060c6ac84d9077225926acc0d7014e12b41dd8cb59bce32d40174d3989b6356469c84d89ab3029c06c82949aab35ec6164d39877214dc2b6856f1a7212b2662ccc50041352e499889699e3001c1e2838c85a30b444d34bb9858e07d40c0813d036114b6603852c95cb02bc6f3891b052e24b6278883d830600ba1b2c2f317710af62b283750a2104b6096882a83ef1d2c4228b1a828f33b4364412d8a4e051c36a81f7098a24542a5811112721124096845108fa00cc13b84a716b200c428184ff1992054411a421599da37a402c8d6083ef051c0fb85270daa20f4190892d0b4635ac2e885c90f6a0d943e583cf04862da42d6875d0e3e))) (q (q (ReplayFast.packedGroup 6 0x841dc8cdb0a6e3224654483d82da31542938111011220f430a8d2510fa2f3a41ec16d18aa02242b588dd0e32029c4ff808918b613d42798607107a0a5a46ec0890ad62a5c4ff80890ad631ac1dc853711ba37aa635c08918b6181c70a4c5b81120c545d64c55811215ac5848c550c2a32e4304860b09ea369424e86ca98ab0224584856b02820b8462a8cb90c12182c27a8dab005d3156044893316120b840a0897b02fe222c615cd6717592c2604482158ad6060429b831509462eb20b6c16d16122a1c2a78c53042a0f6a584c16d022230ac5848c53803637a2584c11118a60ee42618b0898a70084616c13d18d530ae0b685270daa30ac10a8020985702240b681110ad637e46158609197230b2615c593011204446158bb11b9130b627a8dd89857149c0448ba900a2113c696831b072a36e20b6c0890ad605b42c7c58f14dd2dc62ed85cd0fb12ac6277860894df324c3058cb9149521565918020874f0c3c27a860e82db05b404482c78ad62e820b6c2c702da0444044856b10b20e9c28e80a5094e12ac27a8535005e07bc34a86071a350e9e044852710aa003c1d34855803604fc0298366858f0224163816d14de216442a8bad09ea346c0174a6f8a4e003c044856b02da044442c83a7874e215642a8cbc874f02245d6860b14e21dac2c983a690ab13d466042c7858e05b40448a6f10aa2ac401082e507722c0c6c24ab1827a09a4024822490ab0124218c2530e350b2621087d90e8610c2163c089058e0b240538894858f05b4044871903020b1c4394719822215ac01083b919e6365c2c9860a82db0224537856b02da24cc30e885516e20364069871915612dc64998b2309b12156182860f093e2152537c61518312926524860b14d732e46b64185976233920b6c08914d6149c537816d03092a6e6ac8800830b24cc2b584d90772336c29b8d1b030929be537816d81b205b2537c9330ad613641dc85370306250c18c88dd197200ba535c9330a3a29ac5378ab11266022426c8a9b16470ee466c4a6f8a3a24cc044813f14de2a6c06680d911292a6e2c9851d001e24cc08880890ad613641dc853711ba2eb4538876b074f12141d34a6b8a3a29ac54d4b0598a61faa54dca9b01ae036456ac25304452ac609f8d1e953724cc172813f0092089a535c0890a3a24cc09f8a6b14df347c499856b09b2105c5248dba94d71474499813f011215ac68f84d9077214dc0c188dd12872ec46728bac91bb181c67c84ac8fdf015463641b791361d242b08513036e160232dc53d0ca22f4410c8afb0a0a10f2044c82f011220aa234c85b099610b643d85ee869b0d3428443938b5a1d7438f89bf069b1a2c283412580661132044c0890a420e045b8865b024a14e442d80b30f8a0d342d5855d0eba1d8c38f874911361424283857f129a04e41e083e3159904965b88089024a0e4c216801f0772353c6e8442d81122dc40928df6872704940888b71011214842168b0519e60e4c1d18dce885b02245b8842d024b049432d8b71095e131423485ab0eba202447487c5102a26bc3cb44698cb62dc426281250996016c234849f18a911a60448e010a410e7626488770bd90b6643e85e303e60cea092c125105505c62e881bd15a904961a680890a4614845b8812504de003432d82d9074611f41ce84770b561d8c3a4889b12960514234853902e223e42648cf282e316ac3b1889b129605143ae81710be111a62ae8a6b138105c6137887d03e605c454d8809102a1f146108421037a1f6216cc0890a422dc409287ef058a23e416b82d909920ee408883df07263744255803508d11fbe1a680890a46148400687ef0a7230aa3f7c7ef0be22dc23f7c34d0112148c2908b71024a09bc006865b099221f42a981f30b561d743b1871f1136252c4a18145079a106c0b883f9153614da1a6c089105106f62e88ab0824b196c5b880890a46054c46e88310fde29bc14c862d024a21ec59141258aba1f243ee85d105e2080c50687810efe1cac35186b7129625341a6827d024a06f44d94b2390ee13242f54a6f81122dc43168a6f10b6132c2f74a6f8bda2dc246ecb2311ba14e404485210a46316c2d5855d001a1d8c3a4889b0b02252c12e8a6e91bb022431688dd0bd62dc2591cc2d11ba196c5b880890fda1f1c11f85ad0eba1c7c4f1862d0bd6216c43d80d508a22c8a616c8dd16e2022431685ee96471fb43e38b2305361f6a615c5ab0aba1d743b1871f0e92226c2bf8409128715744f1894291bb196c5b880890a42148c262887d185630b414c82cd034e097400688dd02e130e63c0872b12952376591814511ba252a591c7ed0f8e202c3ed823f0b56174417882030eba1d6c3b3812d0e0e237c3248131164630e42a44c2d81122dc431684cb150930ae0448b710c5a21f426581ab1509196e5b880890a4630ac32d82630d560b542f8804d10b52a2e0538a8b1989196e264865b10f930ae5b880890c5a306666a8bf896e32dc44174bdb99be33b25c1c2110a151c4e26d8aee8983006438984c096e302244168b1183ca20a257ec0cf01a2088a54ec80b03ca203a40dc81703ca206a45bc203054e22dc098818b026632946f846958b3a1a5429b4a4f88fa303a32dc13d1ab910c638382070e3e2cec25e86510dc210c432d8630917f0da428a443186aa10c438382070c61) (ReplayFast.packedGroup 6 0x18442da82eb0b26112422784af007236d4585877303821ab439586a30436145421481311365112e55880891152270c524844b074738041d180888897112c416851f143220a43ec853b0a3e0e542e6877316122c463e0820319152c2621087690d4528664058c870fa5112e416880910521f6429d83950b9a1dcc3b687211432112a558c9c315452aae2528b3d1a452a8e4168a97962220ba2bcc02b0af1286e1ee85589303072c6ca82369153022450d825512f6147c6e18df900a2260467643a391ba16d43068609074632444544a6f80621c6a4b5c0890a3e348c03a8b3d117a12b40b080330c8121562108359124a25ac394853f0a7a21524a1c91f00ba250a50dc82d1436270c0448a6b0a3e1f644178a49101220a429d87fb0fd635e450c4a6b92f60222524c61b131d287e09580390449286e4e18b10940b11c446e495786b2088c11080390256255a4f5c97b01cd270e04489730a36267e4bd8da691bb2374233497b84aa111c5be485591d221544e5494396a60514117485590aa10f246ec465167a368a42ac0c309811a2e020868a901f14840174089811220aa3c5ccbd0c211ce658a881883bf077c2b089f68d970c6c3084521863a1842044c16d0112148a063c1ab01960082044c089018e15d469d80c70112181429786ca861f01dc01740c7861e022406383c78c2e2a8a1b6c3c718190b2611f87ea818f022418780c718321d0439c8610818f0224187816d0a4216ac3b386490eba031c16486090c220c74700873905d61adc49d88e9095e21f426585e30bce04643ec880f0f161f943dd87e704060db23c5c239047e092c3df87c10f16270c00680671875203e40787e50f761f9c1018842901f1f142a4c203108e0a6c2a4812b04fa077465b40c781120c3c164816d0a421824308831b063a031c549874190fa179c4c340c78c221f64063873990b232fa063c611063a0bac30484af0bc632fc3ae86b70b4616841dd84ad0a6e00d4019809502f209ec39c87e50f7626ac3c7800d04ba031a39cc29b0f890b2626282c88deb100c66e469583b2292a187c089061e0ffe3068ac70c110c3e1ff816d0a460224317830f0b561d8c44d86950ab6144c0a2899e8d2b1844187c30d061e00ba1ffc16d0a46022434a861107fe1b2e6e084ac8d2b18145f7466397de1842307c3191bcd17ce06582e48b2b17346f8455790fa155c55541d383a633bc24e8c4c8673185419c45939b52366a0b6c16d1055163e18a8b888943156c447449f893e286a225c7f50fee1ef421085f2874f13bc5588cb9175a15cc01783a389de040407e84ad1bea329a0b6c16d011215ac2c7433f8eba1dbc1ca833f0fa10e566d78ba4867f1d6c37f875d0ede1ee43e787d50942213a164cd9b0c6d0856649802e82db05b439c80890ad605b430e83a7042a044430782c910b20cfc0178d9d0746112219fc0890c3a15ac293869503f21672164c0890c3a183c2b583a7098e33b419f8695082a37644c7416d842a0e5429682c9011205b410a83950b26379427a84f30c1e15ac08885950a3a00bc0a082e10cc6112c42a466385c215ac6d5860a8b2b149c20c859d03de00ba2c9c08906720e5610a811102da02242b586150b260b2417083950a4e198c27984f50c0e3794679802f0b2a1a4e0108679809e11422cac5950d9605fc37a4663842a044431b82c9072a05b4044852702a618542c98215095e203c33c85ab0ec6226c3ae876f0eb610bc2bd85f5091600bc1f08a8d06d20df422a85110a2a07142b487410e761a4c0a68001024e047c331867f105a173462d480f81121c6618d8a04872b022430a816d05920b8410a81110a3a0e5427984f50282379401786d50d960084225c0a5009e112c06d847d02351b2e0bf897a872b0854088863701122eb410a8ced011218540b682c905c214740a0897b02fe164c5258111151a0eec1ca84ad0d9300cc22742fb862a2812164c21501122c246768dd50d910856044856b05f6147410a82c90c3a07e42ce860f0d2b0ce427984188c1f007400f8854859302242b582c9042a0bec28e833909e613d401781ef0b3a1a5420c817f16450ce62b586088593085417d851d02da022424586150b561d743b1875b0eca1dbc44d86ff0ff60ce45d684db09de2054365860f0fb236bc5b8854705922022365cddd101d183e6da84a18b4226b219cc0890c0e085430a8339063630aa19cc56b1266336c66b83b90942008406b8bce842b022463480890ad6085430a87190c1e0ce436547198c2a1c6210ac16d011215ac10a8a488e330c5c5354215842a23744f58719014e250c14b49eb952e0a3c4a1c1831285237618b83190c0e364c45bca97107b02bc50f8c2085f7022416382fa8e7331a404442fb82da022462a82fb10fa1b2a17dc0890ad629bc044816d0a4e20f446e8c55022227ac010856b0af6165417d4679863a2eb217dc0b30bea029442c84ab094e13d42778607005e14d45528af30eba20540d98763113624ec38f848b03b605143ec85130a2a0fbc2b483730e7219e434e8635040e22dc40787b51b3e0bea45bc7d90d6e24ec3b78daf0b9a2dc44218547116e1efa62dc7b911fe1f3a46ec08902da20f462a856b11ba033406b8c5b17622eb427a849d005e14dc0e88ca898b7335c5e7c03702020c6c6d948dd82da315441e80890ad6)) (q (ReplayFast.packedGroup 6 0x1e04395851292c7250c00184ff14a2136c3e2891f00ba20bc3f58c4f0d09250e00184f509e61f14017831b1561164e474876f0e0e275443245838006160c4a1859315ed250e27f8a5109b61f1448f8103005e0fdc202882d123e0e0c12a88150842258c3fd83711285258e210805d0a32116c4b187010ede054456d815d1821160e2c1800295b730cc3f54ab19a3625ea0b8c1711055286612e8d2e81b7029406d43498a360d224e1cadb105d0e8e18d8a1882e3270c1d188150fb2202458a8ab109b610844148171105d2c5627a84f31617186c0178b09861a323a558c7d904122ac457fc62514d52ac627984f5005e0c3450cc6190ae6182a1d1c7d91562202450c882f105215741d14a199386286427a84f3105a184c10a4a458a3e2912558c7d9138628645588209105a2bde0738ac58c3e291a558c9c31432186427a84f3105a00bc2b981d383a62d92545c1a70b3929ae52380e694bf14642408a2a94331f6452f88090fd628642e682030cfe20a43b6885094bf1f6426d82030b9a160c404881508421a8c3c08a318fd61a14417458389e613d42c14a19884220522c1c61904290f961f883e50b0505c62ae8170942f010421d49f98a7e04e428449c3800620aa1f5c42307d50a4e1498a76936709a46a2465b8a7e196a28bc3f10a2d0d962e4836493272a2c0104991815e32d22f4c37516550a4e2f4829289ab082426a496b89de33424b3c20318f51fbe26387ee82cf006c0b3490d84063272462c5cd12cd1f6e1998be0884b188c2124741898a1122355c24f0d55195e0d78656829721a432888490c6215840a5851287ff15845cf851285c7157c42440038112000c46287db07fe0b8c60c897b0e822aaa171c47508ce170c6d18c03079a0b8c1d743ff8fb223140018ccf01121f6c4b588dd08f20ffc414855d10121fac3e287690f2e0a6c506890d134925ae23a84670b86368c1e682e312d51f6e4c880030fb630624c8c3ff0006333c46288290fb2157440487c50747174410183a30fd50ffe1ff882e8fb723144bd8741094a0f3417185290fb5254623a8e0c874728341d18814918b0ffc001861f0b26291c6d345f38b3e166420c43ff87fe000a2e3c6090c1a32e42b985f2869309d42e342a38dee2482063c0db01f2046a001c2a3149220b40018255000623143ec88290fd614ec61987730e4224bc09580c7044208946b9804d09b2129a001c8c500062544590834904721f6441487690f8a1e5c29d8ca092d711d468a83ae92a325441a4c25f1431000e4b58089118a278446e847900061f643a188290fd61da43e287971b5e14ec11e8ac4800725ac22a88c509161f4c3f287bf1016173429d885104061dcc39086a3125e141c1a4800292d7231440489518e8620a43f58769102a1f14210868310a123164b982a28be711d401780fd0202329c25642a385462a8a1d1cb150f010a8e46283a3105a20243ec882f0fd60bc415082550f8a1da407382a304ea1e5a1d1c8c5074620b440487d9105e1fac15082f112a217cc3e2876905462c843cb42a3847a00fc151819292a320bc46287eb105a1d0c3ec8809102a10844a887c50ed206f4351877f0ee6366427386851a9a310c58d856709d231724a8c3a3118a17ca063c033044608946b980c68be7129c019822504462df409e85f2918b096c04488c491f70bac47d43a392660e8c3128ce1095e122c41688090fb220bc3a187eb1bc62c1415082f11b960fc43b9876d0ace1bdc35a89510ed20954432495184fe1a8c075842109d522a623c8c6e90cb16944328222874702242df825504be369a0f9c359123103261ee83d70b3d022604483a303e62bdc26285b5089a129c22480c910b604420f9c1f3074602241ffc61307fd220e2e0808b09050d8e3098c1885b301d460441f3811222a428f895106c60e8c4b58b2111ba16d452f84af03e620bc2ae88090fb21fec3e287970fd600fc5068883142d07ce43e84cb0992097c4c988f903e60b641a18309022d25ae04488a90a3e25441d185d5091620bc2ae880912bb1fec42a881492a30224454851b1051246657f843891530d8c6d347a18f4e1ef45e387e2883b12bc62643638f4229ac044851f06c60e8c044851f105e1f6460c87410d5e164c2ae87eb141a1e04390872b0a26051445e838302020c7c016841d0fb614e42a88a311a191f6e67989388f4329ac4b5808904d6147c04483a30b26202c3fe8d5f12ae2d3c26483b909491abe12a89930c4225741ee8c05035a21f22c9c61f1a8e21f4683444b932224921d1c44b07462ac2225c82d0112270c454844b0b2611ec28f8d650fb614ec52487a10f461ee43e7823b056227e4357877318351e860448a490a76147c23d83950ee61dd4390874913c6113c3d089e90f5d1e863d087bb139a156c3088919197d1f6e3ed87b10f8e292409b87ed04762f1c4d989508b27164c41649b3895e14e40888448800704c400145938b26022455889c30a4a22a44d98814923300cc48c49b394921f640bdc53b02a617341ca87730eea1db4390872b036e1ad449787c5040604c409c86a3085218e431a869f0d1a053428a851306e20fbc0bd87e30cc20bbc2ca45939562270c40b89c311521f1c6a887fd0fb60224225852502a6164c49287290e3e1dbc4f18dd3095e18da2c9ca49054e080c2e6855b0c12) (ReplayFast.packedGroup 6 0xe8402580928e2f012c22746038fe21ed43ef8bc70f95107e044888f174e31fa0e5c1cb030a184c41641cb830a184c307886d039608e412f85b904aa0504170841f09e613d438b8d71095e33b42618361089e00bc01c8031130214e443787c512ce2f5c6f087a2883f061412a825f028216e46e1812483d735d43dc4125824a21b40c286130c1e0b8430c844f006612b429785290a6a18440d8831b0401072e0c286130c1e186443688890b8607ac26d860710aa25ec0e586b3088612ac01a8c0883970b840a08c09045e01740188451095e33b40e5853919461dcc3ec896f1622117c1b887a083d7061430c8dc303d637cc00f841f06fa2a346048da300e214bc3c541eb9b86061430c86130c1e180c0088df3003e107c1be8a8d197e27bc0f548898a4a21540444603830a184c307861908fe09842e18525011213cc27a86070c061c5c0178d71029e076c676485589e613d43038c9b005d183e50d860f005e13cc1dd896481a7046406780d3089904966f78ced024907ae3088089176200bc5e0885483b705fc0f581da907f11fc607805704da2f6c23f826d107e04442e1486f8f9e259c3dd4185992621bc0c2860c90df324c18e888910de1822469c6b307b614da1cac39517ae1ee2456c47f16c121b630d886d09e6263a436c86d161521e61858ab290db186c27a8bf6907b2bf408c48358b9227d42fc47fd8f8e202c6af87990f6223b43fe4803803a2a523e6c62511a51e763108c848e9f204440187cd0f6e23b43cf45c7805e136612f885c801300243ce43a78b9217f44bb874e852700440bb400983ca1e62001c009052613bc00183a708ea36c42338379115a184c307802f062e379a1d3c009052613bc26c8619074e171c2de44d980120a4c2778003106a136443c84ef062a18344478bc106f631fc2dc8db089b300ac26c483589de184c3a8c3150c191d1e3a88dd28e1714ec41a4293873a0024149800309e213b412d870a8d4b07c418386a48e1700bc18387548aaf09c43128a6885270e7417f825b0eaa00220f7c621052632120bac1ef029e05d21cec70b00120e742ab800309da13c44bd851b11ce118447a470b8012155c001839d0e16155c6d3470b89e213b428d825f10da170a2cfc70b0529155e004855708ea0e7428c85c304aa002441e8950839f167c2cb81cf03f5155e00487470aae22de12a82d88aaf0e742ab8009116e20f627884ed107a00ba45bc009116e2aaa4c9c3ad07560f5420d497584da25d24b6c7d910121fac3cb87c5053626924aec51f115125164a288bc91eb23d44a2c945123d24b612f8a64873b0e744cf8009073a000c27884ed04be24b4436c46110da08ca496c009073a000c26d882f10521c9c2ae85f90f021cac28883691b9d246e06b805a90eb097c53a485d8622326a1efc5f107be21da41ec0af107a01d418880370522035402d4855839e05d21cec009073a2a8a41ecb2104c22b9c2768d2a873b0e74057885512360a54496883c8e8f1d1c00448558bce21d443b474784be1d5405780750626246c4a282328d4b0d0419d80d1022d01fe17f828e801301fc2d4858300120bfc12d82310c4a234c466851900ce120a1b1cd19052501fe00485a90b06333c1b1861b10f2286c03f43638012333c551415d8c322712004c00912f600241b185a90b0605741888ab082bb19cc67b826b005e364c1dd815d1aa6089432b80310a6e0a1c48f415d8ce600bc05783bb095a0fdc67b851b04d61a9461082230a5600c42cd815d11791a96339802f015e0eec25683f71b2633dc28d86571b66166c143815d070519ce1898071123d1546210896c89ff0124032803686c716a42c1800909fe0d8c57b44ff8b52160c0048aa309cf0b2c69c887d12be15444c9446986e6144203fc02f09ea0c6430640098f8a1fac40a8b231012108427f8469162a17542d4858309160594417855d10aa01fc3d781e3151e14f429f80090e8e1e042c28bd91ad2139c20682f310b9002609b823b0e421a5c35686a50a16056c1aa86310ca200245a3407f8baa122c2ae895d10aa059403f87810bf235a426d82eb148a097c11880350522179c253407f8a3e054c0b284210ce61cac352894d12960dcc0a286310c9a097c4e3800b0b8601742408797007e08f403f4b2389fe20a2369c55d151e14f4390872b0a162534362834506ba18c43694a8f951e27a2234cb150b52160c309839d88d20e742f54b1589fe2a8c27f85a90b062bde43c8a9d8c1e00bc50dc0af1715183e27a860e9323120428f8c6e90f313cc5d883bb0aea215c256893314360a3429b44ff8b52160c27f85578c3e155c5fe44ff8f8a20b440a8991105e13fc40485c9005a00ac2d485830fd621e42578d9289ff264454e850309fe040c0828ad78462325411b4a9d8f8a20b440a8809132220bc2d485830b921fac43c84af112d21e621089a70ee61bdc4d7879704c22a7443c87fa953b120456b49918b52160c6de8619197233944b944d9805202b425384ad07a2136406b899094a32a74408483b8b9a174441d49438b0a14f420645838b0620aa357cd1b14de08c22c1c1710b061f144a189d50d5e2a8a4eac625148e25ea4b1c6f70875250e00184f309ea186c1858383177e00ba2c1c7d90006136c0b888090b06250c27f8a5112c61f0440e87e7102e0e0c342855d028a))))) (q (q (q (ReplayFast.packedGroup 6 0x122c3038df906a2014422680df0166036c14c86af047220ac2d7875d0e3e1dbc3ec8507105a17342ee8c27032e151425f40df950e00840f6839880e7002c4458073015733b424e816680e713d4080800b19ea046c0f5874d05c2037c06d81110202002c0558cf50ad62a1c1cc844d006201ca06fc6d503da00843f7811b01b502ae00580ab19da12740b3888a8157222c649888b0c0e002c0f5874d05c2040436a856b015619e4543802102fe06c4593814081b7029435840ab83da1a4a039c31b00e5028612e800d02e901ce1978dde80170404186835f001606bc02880db0c1e022406f81bf024a00ac05580a1094e13fc01b844300e60eac616800e824b00bc5498575024a33b20dfc101061a0d7c00581af01b60f0a06fc0df0ab1036e2628c0101b506be0058101061a0d7c08884f309ea0144017857701b60bea06fc1af035a27b206dc051020213146808939169e33d408d80db10b5002e06f800b022206fc3338662837f044406f800b0729037e00584c518022a4c040c5770d95002e27984f5005e286c18683510222002c19f83870bc2309c04083cf026e14ec3e340818f6a14ec3d8400b822220ac27984f5005e0c6c088830d0202131467a8d01143606cc1a883810b561d743b1871f1276226c0408aa504ee32a4118814500ba00d425585290be20a6428987d90a16002c3e2813713621e22005c5ab0eca19d4552875d0d6e1c7c2f0850b0f8a04dc101878900161ec2040c101061a13cc27a802f0aee13bc2628cf519260c6c50d81b306be0d441c0842f02a60cbc69e8855029e0174255823903b614a401085f101660a643ec85ab0ec6226c3b286750eba1adc49d871f0bc2142c0cb87c502620204289814d0d1a21a431a853d08d2205a040c1970406085c20488290017065c29e855f0ca2195434d865d0c9e062c0058081037e037c13d44098f32011429e8ac2867f20c441b853b067d02860508dee867f1f243ee88371ade141a186c52f061a0cfc20486678aea373231bca1d0ec514be088833f098a0c343314409898a0f0e08883958aee198a19fc637061b0e54088830d09e60cfc261841b09de0404445837f070e06921cac10108fa1c5a1c3c14f19263184317433f911613bc2288b030ed60f34080844908fa04440d28031065f0c6c699430d89ea13cc2778101022213143a086bd08fa1d3458183b9061a314c42d8938861b1dac1e681a51a0214bc29485f10bd6035416f8607118200ba048c26f01210bee18d8d1b0c16362c317421592722d3c67341a58a46003c1d441578e1e1eca080c1111056055c08882150ad605b408082fb005630042638ced09862a1c20c859b034e06944f642fb8202085417d856b02ae0cbc2638ced150e0cfc092c02d077614dc0288be50ccd040610a811102da15ac1868a71070e0dec092810111b10e1e2b588590776131c676896b150e0fd4437412582ae15ac5388125005d0c3610a856b02ae184418e830d02ae085419c82fb0b561d743b1876f0dbe0cfc42c84af06fa32e4546861d081236d454d85cd0f721f543e7837111fe0e542828386867f0854088816d005e15ac0ab81250c210cbe6e18636824b07346e18637098e130c5438124861b055c10a833910590bee0ab82fa842b055c19f82150e8e0c341e18157061a2374088802f192221645d8862f088a0cbc19882228787055c08886630a5e02ac256421587861cbc2d5875d0ede20b40ab87d91b86085431b47478e8e156c2d5876311361cc23a3c72f0222055c331472f82ae0c321e1c157028e0f0c39783051bcd1cbe0ab814707861cbc2ba8a9c8e5f04440ab8147078618bc44643c3898a154c4cb433f8222055c2bb8663061b370c3974157822220ac27a84f3005e1fec26d84ef02ae0c343c54215895e1d1a0e4c5a504fd055e08881571055061635983610a6e0f540e4415789e613d4017811109de13cc10a81570ad605b44448051089a121c18d80671065055e0c2835109e608540f584ef09ea136c217874d105a00bc3fd848b0b561d8c44d81570fce0dc452e805d0a2a0c6c43f41578b560cfc2d587630dbe1d7449d876f102a1f643e28cf102ae211c11f83c314fa065c25f418589e608542b5811102da222427781849113131c67684c3093a2a1c20c886f8a6e06742cd41c98392166a0c2c18508a108560888215105521b63178c928f4316ac3ae876f1609085608887a109e613d431782148f4313143d085eb0bde216c06580d509561acc35e483384a608c23d0c4db09de181c3fd878b902a16ac3b1889b06e2297402e887f0a291d3650d888a8c0707d409e81768453015c11445e18b562284283441f83ea05dc0d6859a83d7185429641cb97461f620c2cc1d0891049620c859a822304442778951022213bc5024111830a1864309886d039611ec688860f12f6044411c82610b6e34540928351075621645d883bb095e0bac419841f09e612b404a81ea883f1fc43da87df127e1f2a0f5c1eb083e1f3c3a687a4883f0ac42f0876d0d6a23143ec43ab86fe264a092c1111a2a06142db81cb1a2225ec0a0847b024a1dac1d54111830a184c30c81cb1a2225ec307847b10da170c20f84f50c0e034c3c587a1022214e42948d71095e20cc301835103d621bc6ba87ce90df044429c8bd70ee61c844f147a1889e00c4118478b8e2e) (q (ReplayFast.packedGroup 6 0x187c257843b0de6237c3668495012a0a4417586068d63000c268840b0c26187c02684af0d621f144048a99102a1e5c4d786f311be0dd2358c00303b61344205861313221ac400184d10816187c41446b19532205440f8929138512762ae8bec8817000c2688ac500061ac44048875081612bc40f842304be127437988df0eaa0c541ba46b19012102c2578815148a219c3fd440b9012136c3a8882f0006207c21185cf00062a6443a84af148e097c41484a90de6157446f88b50bf6102c2894363800613441628a770c420f7417f8d1885870b0c31083628d5f131c001469b95fa045a17bc56705ee17ea0d6c1ad027d0c0e181802e8d27188448344ff884e13fa33cc2630ee222c41d546738966204232dc0c50cb5199e3c987ab0fee23b4402466399b61842327c25315cd18de5db88c9177913fe26f8971176d139e0068aef00de276c07d8c98889717e40e385fc842b109c22541a38fd21c3c3d6416184ce23ba026c2cb0c6e0b2c27f861309ce08540188033009a216c4af8295034600841e883d70a62193c22a8255117a25ec110816111ce207c404899b0846255a303c5ff0c0e17f2327ca9909f6076c40a8673117a25140a2840706d21c1422c41a3803e068c269895e842b139c1658bdd003e006c26982148c6f01442eb460f83c6091c0ac46078b9e157441045d784aa088a27fc2cb0bde2a1400d80d717b913e64b1878088d71df44c9430d8c362c2464884f9005d05a64ba847909fe31f40378169061a11aa2c0c00507111566098842b0e0d126e0d481fe8697109c26f849b069611620c9c23f03251526101891c8a5f2ef426f8adc8a53109c2e784df1415063e23d818e8a43188c54845038b8225a42e144fd889e0f6451d43eb8b9e0fac2fc409388e209b40b3805709fa023c049862116cd13fe13689b915ce03e441e420f8ede23a42e584231732176421c819901820f2431e866b0086083c38343e987d20eca27ec47f02ce20fc4308c0f09eb0f6426b44f38036135a059c29f016513be640870089831bb45ce44a9901212760888438881320542108808878f2c7c00581db878e076c40243cf86b220021e3c1db14c50f0e01681fa8233053c63040f59692325c14840d181a203d408c439988e20e6468743ab984a00821ccc51f072f01d41c9c47107250e56227803107272ce445743878a7a31421b7c36b06de212a0c7c62512690556284858118c6063c0aa858886eb20a440f892913fa20ba19fcc9f10590ce63038d30861b0e5c00942fb92760d5c10e8631055e1942170c6571a110b1e5ab80570bce2d3c1af845284f7287c21e4217820607b627e800b0a0507ae1ee84d283b7108c210881283a716ac41b41cb9162350c01041bf903620720bfc53b166624ba0b6c2670ee1059e02c826d08fe33ac049414b847a0ac425986fa823715d41bd40df8f4a09343c740db941e289a055c31b0c19002e00580031056037c055811b02da1bd453880db02fd037e30780db82da046c05580db00160eec64888591762059c1e3896b095e21f42f385e305d6037c1bc85ab0eba1d9c474893b0d6e19243ec880902961faa0b6c0db005e0c7406d811b14e2156c017807711b20da431b85aa82971f143fd88870a91046e415816d0156046c0a58575176205fe304830b02fe18ba0d9cadb0fb105fe1dd8575001621642568933014a2a1c66d414b823605b400580db015606cc185817f0c22156c40a85ab0eba1d8c44d88090eb61bfc23487d908421dbc38f882d0e8600bc41480dd13ca1d7c59d88cb097a052a0d9c0ab01b6046c52581af8c222e4c306417f8c3a29b208dc16d02fe002c4048815078e1f643f585ab0eba24ec05580db01be0f1c19c85d5091620a408d87c5027208fc58983930a7a14142608c3c81bf15d41dd860901be216425685370bce00cc5f2822682ff036c2d58763113605fc2ad802f0a260514696417f8156036c407416d815605b418a8de682db036c055816c82cf15d40b3860882db0c545d88d13136e00bc43e83b9015a12a20b3c3bb10ae37fc2f18125830214da08dc7d90fd6211c3e2406b80d620ca088c84d101104061508b1c81bf14a438a40db81560202059c29d10d102ae27a84f3005e02ac0058002815713bc40a80ab01b6286c277800b0b06136c2bb8ba1078e286c41687d9105216ac3ae875b0ede24ec37f8a2d162e0dcc02e895316de072c67887c50f5e15042eb84bd04862ca2055c4ef102a002c2778a1b0b0616ac00584db09de286c2c180ab10da036c3ec857b0ec61d6c059889b0dfe0dd41b98b1700ba0c6c0d985f5105a1d0c11882370472051428988430ad2081c31c873a8157037c3f584ef102a002c27780db1436160c2d5875b0dfe0c6c05584db09e60dfc58b805d065e148c2d5875b0dfe2c5c02e823100e61f640808253090a003c64640ab89de136c05541018b561d6c37f8b1700ba1d9c324875d127606cc3e2876906ea08fc14d896d16f2286461780e100c1037e2bb861503a5036e005880881671d6c37f80ab945a2052039c8090ff6377440a400b801615ac039852102220404005816d015602cc2b58ced098e2a1c0178415077621ba059c859015601cc600802e815701cc38c800a80e701cc163800a80e7222c00580ab192613d40398101149e046c0888a1b00161b542b581eb085e) (ReplayFast.packedGroup 6 0x2e6236ac03f03b10b8621282e117f11b4612f85028d9f378442746cb826204b41ab45918fbe164400587528d7b0db462b43f18ba21f62169c3f103761972012c4230b961254249809d004a0eca07bc1f90c3a0c2c4a986bd120203dc16946bd8616371a34ac4bd007a26a2347c039006d12ee2d7875d0ede12ec31383c91451199e2b3866685cf1b6c173467185ea296a2b1c5630ccf0bcc2fd420f91d2083c5cb44e784ba11dc273412d8b421694096456f8c26182a28bcb130a2d04062e68100821b00f408641858ade0612205c76912d90bde2e882f6847b08f420542c385861e72040c02d005207b4040461f8bf2360c6c8433d8fd6213c3e241cd8686073419e45ef801620ba2c8c83b0ec21f7a2c5c421125507f663283dd0bd907360e681fc8a5b015c63282651a12337c52a450d84c20b621b3c05706cd118e23f85c284e709cc5104461884a0b3443d8ae2884b2fac2f7441d80ae2d7a1cec47b01050d06599850c84170d0c19d80f917bd07be4a3885083b3327c4a789a6822b307c3f8400980121e7a086c10d096a221433840c98ea636d2042c0c9122a021440440c9810a187c08a80c9128211c440440c983b2187c08a80850df614b406485190a3607bc23886fd072907c607387a283df1af43e941d9810a076208ac085022a07661058808822b1f64042880903b21bec29680c90a3604540f787ad0fd21f0c40981a30d52152437f8827135a136c4b941ef8192146c37d85d303b2045436a861f03de07c419a88a309b626b436887c5046b080c36741f18ad60e720f7c0c90a36045407341d9810a1bec29680c90a32146c30f87f90fea1f442e98d050d95045630f8d04810b187c064841d04b604542f588cd085e14b4042897d0d1e15fc1e983d703b208c4230807708c600bc5ef84070b160d020ecc0c90c3e107412d8115061233dc11a41158aaa164447c893706850216296842f083a109412d861f119a032428c848303b2045404281ef046a15542c888f9068507be30f841d04b607c4064851b03de0cf41a088f90b220cb61e98d16822b076420e825b022a08d41184115883a187c46680c90a3210bc2418955022a03242c8841d04b610bc28c851b0026187c4418a35068508d620e842f0a5a187c2f685eb0afe0cb451c41d9883a187c46680c90a3210bc241825b03b215b42b941d983b2075c0f88085046915ce521802e883b15cc064861f148210745d688a3149510762b9861f0d2a1bd447e842f0df6032428c851b09b6120c4a0841d0ccd1a562b9861f0e0a10bc34a854b0a5a187c2f68a530afd1a562b9842f0c3e351c683826d11fa14b4064851b14822cfc0fd857f07ae16742b883350d2a01aa382c75104c20c54118810317111bd606485190ff515ce06485190ff615cc064851b116e1bd42b9842f0192146430f848312811bd630f857313ce14b454c881510ce12bc5fc45738c3e1bd44be86fb0a5a032428d85730f5a1f0c47687948ae7032428d87af0192146437d851b085e187c37a897d0e9e173c2b987c506b223b409b85490a161e343928bfd11e212bc51f46f58df614b4064851b0e0a1bd4417470590261eb43e18359026e142c38e8a9918291bd606486fb0a5a146428d861f0e0a2ff454c84af06b210e437986f90dfe224c37a886713a61f02382c5cf01921bec28d861f0daa137c20e46fb8a5a1bec4048423103d109600f801b09a6109237dc9150df611c430f80c90a3225041ca820b0dfb268452983608df714b440a8427103d0cde19b811319ee35f237ac7a7135a1eaa35ec8070ba61af220ec41d10cd1b563ea87c10fce15243d546cb8f7a1f443d385490fc51af63e987a90f7e15243f2452d8c3e14b4001420b8c3e082c4d046b1912622ca333c6670f8103262a580c88ae71e3c3dd88ed0fc90e7630581050c110cd601781ed0ae6229a135c26b0445032630f85eb0bda03642de80c9004223e40d385f308f615fc005839c8193187c2df80d9003e032426683d7066a073c10889c505bd1a9630d8c668d1f00a4352465b8462249c07b869a83e307c46a441278e0e049c28a41eb8bde07ac2f646079922324c51b405380a62cd22bfc5eb15be17b22afc1fb0b350bee0298ad4847710140f640838b86170428c862a808f011c0414219847604dc38f893b13d2142c156821907920d542d185a505f505a61308ae718fa25640b444f994121d7449d88e9007e091429f84f912fe227c2d2865a89f300fc1228bd10a0a08740628b5a89a32c342ec443f8abe2dd42bf440b856230da1bac25712910d8e1888b8e80ab015406c844c841721dc30f84cd17f9055609384b1096a055432a8b5b0d1e142c2c4820d041505564fc853f02a9082e093858904160ffc0a642118006134402687c50d62000c2578809103e108c10884db16421e5c01f84f9101212bc00186b1103e108c10884db16421e5c01f837506c61bf421d437588aa1fec4cd892c86c72024257800309a20d8c205861f0c261ac440f89290846084426d8b210f2e00fc3f5823d105e0e0421d86f30df222d444981110fd624641028829116608342ae894d07fe17ec1b58b8484232024001881f08461344205861312521ac430f84af0c0e25743fd811106ea1e0439086f70d4622cc108843e8c0f20243cb803f0006207c21184d10816184c41789290bce))) (q (q (ReplayFast.packedGroup 6 0x123e1b084cd089910ce1348d4288330c546e2889483db178c6c3885a82fb36ac0be40ab83da02ac01743eb8dc621221e1c1cf0be60f0c20c43a5846208dc1b5c25102a10d9606284be820b02b40828def06262d221a9c8cf107104160828103093e0d4c056829116920ee43d18020865b08cc118814506590cde58d8c430ca10cb617586010a2509f62e485e909be12cc2fe844b0dfa18fc373827d0aa228b42778701054b0d541f5427d89be12cc2e48373075e0ecc26884930a8e1bbc3bb8364843714741d2418d831a1642101c12b1ab506363a985d3104905c60158342823f152c042862311721f2408f81710bd9047e042854b0c461ffc2f680850c462ad440683590a9622e43e4857b058a1f744ca82030866108c2e9818d023e07e433f87b30e3a274a0c6c8f90c460f5c55c411f810a0b143ee857b11f2265421985d30c462ad440684230a9622e43e48203077e0a641ac818d1afa20e42ad81bd0cfe169c394871d0d761c1428885130a160dac08f8139013218d4440827e82e323e42a58085082e05c43d9851d17e905c604288f9082e06340b88838831b0b5c47c82c50c46152c2b58d9d065905c609b80850c462ad4406857b11f226542198423058a1f7410183bf053217440b888190cfe1aa447c8417010a0b143ee82030532188c55a880d0a962b4c10d879b007211dc19b8af882e302143ee85d1026e080c406857b0baa1154210873902e219fc0de86b908661c7435487010e52137c28482a515a6382415e8735031a2c5c13e80ed00c110ce410808510450cd616285208507156c5bd40fb802611fc0b0816681a711fc57889b901f6034a0c5c04514c10486022898481d303a425c84b70cb103a62ee85d9056a151432c409f8e3a1db428485db02560a646a9405584ea015c5aa8c0f107e113c02a84f4808b04044178433008a1adc49d876f0b9a0a9c1018c750bba027c05c8a7d04fe243411c82eb02422b9c2478814813f1dbc63a85cd054e17741e58045032e1adc101863d0cfa0cd4074812104fa0a0c17c809e81d301143b78c75032e173415385dd07961964350863d0cfa1adc1018133013e008c074818a891f065c35b85cd02661c1c35084290c7510ce2198505066a1dbc2e682a70baa177419f842f091e1e52282c48b08661dbc1538c75008a23a42ac85050aca227c3cb4565891e1e422acc42f0866122c3cb848f8ede31d42e682a70bba0f2c02281971276080c1228a7f097d10ce02f882a866b01143b78c75032e173415385dd07960cd43b540459276080c153821b0ede17342ee80c31466017c2478433008a1dbc2e682a70bba31d41e5866b07ce18f2247c2030b9a1c1a022c045048a20aa19ac76f0b9a0a9c2ee86b704060cd4383418b8316165222fc53b10150cd6247842b024224320d1c00b103d0406005881f0346017c3b785cd054e31d42ee83e7079620ac25c856b0caa0404138cba10fd5040649d85cd04061564423405f80be1dbc63a86b7020214e42e682a70bba12bc13882938a7620a2138c6191a1625cc2b5860b05d604142ca81790a6e234c1fe8bff06690906005805f80be20ba0f8c60b10f215d410b405f8202017c49d82a703461fac31281f11466090452387ae84830904565879683e304ac09b82710f5d068e3b78db710510406001876f0baa0cfc500405f8d6e1dbc2e6820305e22dac46287cf00be000c3e1880680bf24ec38785f5041209e40f882f10d6e1dbc54f805f04060404462809516d612bc5ac848b052602e41e5889108be07b406e85c480bf1dbc5b586b705e22314190805f1276173410187c30345017e149805f08bf146c2b2405f8526146c101876f16d62a7c35b82f1118a02e41e588910bea173454c88150d0a1e044b7872b061234443fd83711892071422f8a230f2a017c43547cf8ede0a9c2178b990f8f000c40f42938ede1734428882884e32f2c28d827103f211fc23d82928f87123c38347c18972244a3decc7d17522b9a3ddc2a112251ec616a8d5a8f5b16ac46d85868f4f081c33f442d885a17aa3d2c63d0caa19f431c834719751e8e06a8036835706ac42f477d9c12159c1798c16875f15143be8b3a81eb113c1d78033082a03d41b18d288d93295416681810d920a523ccc26714de099c6044793809611323c6c1a10a6d1d3e3a78584868734ac147411780be212a07cc62104ce0b5419d834301f21f6c08b44ef89de28b23c5c05104451e262388a3b0d3736a4227465b84ce2eca184c26108c509ee1b48a7a84171c7c474827b0a1506a652a86570352082a0e6c65b039a0c2434d416784da059a3bec8451451128e44b80af06c612ac5ac802f1992128a0e6c2d5039a08823bdc03301e9127661c849c8ee318243058317122d1dae25c865485c7158417147618a7630ca11ac35911e608d23afc9cd0e9f1dec5f6474d8ae235b43064747884e138402f845a841f12cc107441d84d210720e2c515038a14423a0c25316a91cee2388394814311dc00680a113ba044c577877d005d1cbe21185928e4b12e4540456588e2343a220c4e9188d059e02b847f02ce2d7a1c6c95b0aca2e3201fc359184e18cc09b813902622bec326865107960f14220838d007e001a38cc12302751c562d5890f18811c162b288d68dfb139417a85fc8df71c7c3b78707125e08342ed46f58562) (ReplayFast.packedGroup 6 0x143a187c5012e04743b988510bbe1fac153810c823b11d43e2872113d224b43d74097884602ac414853b000a1d0c40a805f023a26bc3cb848104e61fac42882b11956304c37d87730eda077c10283550e521d1439086cd0c720d3421f8495012e198208ec53b0de61be437b867f11261dcc497820d0bbd04360ae87d8815710bc0018005015611d428c8a2b0baa28f436887af13c209543e282610f2e1fac40f86f50ee61ab409b823c815704344178619085e000c40f8815000a146452f85bf0f2e1f343f5825501561f143b4814a821b001428c8103102a10bc0018c9f103e102400285190e861e5c3e687eb0daa1f1412a827d0b261dfa002c10d023a18940028abd0ff610bc0018c9f03cd001621787c7000a07044144005821a10bc3cb87fb0af6155c08880030f5e207c64f8005084612a439189a30df204bc2a286df173a2eec31886e882bb1a9430d825b0ea233ec4a4840514b1047608e8828821b1d0c21787eb021a1f140ae889d000610bc0ec881e82bb10bc08681cd105205740f8800b193e079c3fd41f18c3211e41a4850c82bb01e42ea882f02ba11e4368850c82bb04343e287eb085e205402f840900060ac4217881f193e2344107883505ea0bcc3808b2d00c22ef2086c2090fd610bc001881f193e0704086882f0ff60ebc211842f02221d0c25489a30e4607cc37986f70a8e048c46f877316821bf462183370b121df432e410d8ff6079c4148423085e044430c815d0f5e279c3cb84a9000a091c4d186f9021a15142a386df003213020f3c81500be219a0e6c7eb0e8610bc3e2811110a214ec3b987210a0d070625984230ff61d0c512419b8ff614a440a411d8ff610bc001881f0846172c2598a24819f033c08e417f8e521d143bf838d1c1217e42fd84e50d7e19744e681e30dd2250a0bac70112de23a43c089cb054a10ea09ac6fd08962122082c4a3020a1abc6768cf7150e079a094c47b14c9040e240872c8157040c05540b583e2292204fc283142902260058393011211c41ec839481130d8427a405f802a136c524882f00be1f642fa8a99002a136c04481e51052231c57f405f8bea2a6400a84db000607944148625031e09a200ac7eb039a017c54c881f0c32172c04f87af105200543b981ef0a761f140a385da802b205402f8a9909b6027c3d781cd0c3220a429d87eb103e172c0ba85d90eea1d244e6855b0c220bac0f183e50ef219243b686b509c205fc09a8015056a0c9c05a888f0fb20a0413f81c102521a74424417f813e1ebc0e6805f15321864414853b0fd6207c2e581750bb21dd43a48a270782304a09ac05f103e13843f581cd15321864414853b013e1ebc2e581750bb21dd43a48a2703c60f944e6817f101232cc20686e90dd6197443481c1056604d40cd417f80be207c54c84db013e1ebc0e68619105214ec3f585cb02ea17643ba8749139a156c30882eb144e078c1f281ef0f8a1c840bf865f0ab20e04123801302ce1e5a0bac09f0f5e017c40f85cb039a2a6430c88290fd607bc3e284db095e327c0ba855b0c220bac0bf85590472091c3cb805708c6059c23f8525030f0e84229417f80be2a640a387ea82eb017c40f809f0f5e172c0e68a990c3220a43f581ef0f8a078c0a389f6813f054c02f881f0b96073454c86190fd6027c41487c50a76214415887730eea077c3908749125e30c409888150e5613843488b510a29027e02f881f0b96073454c86190fd6027c095814702fe20a20a3c29905421f6418a8895006a247a04fc05f103e172c0e68a990c321fac26d8815084e138426e88290a7608240a989bb0c82027c14c80d50cfe176c0ef87730eea198439087490d1224bc38c85d5030e150c25082e480bf051c3ec805f001627aa02fc00304be07342ea800b0c56146c3f5882f028e1f6417884db18e2344400881751b86017c3e2860318a601441728bdc80bf146c63880110fb2002c41785c900be37cc3bf854f03ea17ec0bb855b17ca107c1f98536828f002c0e685d50c56000c08284db028e33dc2a781e7830214dc05783bb06c600ba0e6c4db04ba07344b98a9903ce1f6400185bd08f609a20f3c1cd04ba136c4b981e714d5073613284db04de0734417426f84ca1f6414987eb160232ba12ec4db04ba099428c826f0157183430483190ae202aa137c4db1532000c134c105028e33dc2a781810a6e30841f98a8a84cb175455184db0c1a182418c85750155097626d825d01122a6212ec4db061908a6663857d0c6507b61328228811f09143cb408d904e1f5c3f0406988e6097455a847303da3404681808f1a9e0b1452a8181009601a4147833306620232047c473011e1f6212ec04b091e1c5a047c25d04de00340258069011d097668080e684670974033823280a700341348053083915965608525156d157e36088728747186413c81030745156629d81e30d8d154623d8dcf06f2254403a8501058f00a41898ad681f711fc56582c701f50e4e51d8031072513d62388bff0eae135a1d1c7d91b7a1d343044103862a0e8c2c7810315ad0c363a88973039907c6186830b03e10b0e3ce8a7707ba0bfc16141cd9926182427a860c81f3021412a87b10c4203e40b581cc89eb2b1c27a43eb87d60eca282c78d19b513d62bc831e89e715743af44ef89ee330a268c02d0ae2157a24fc01f09e5)) (q (ReplayFast.packedGroup 6 0xedc1ea8406809b0b0c026808509b205ca07ac05b01ea0334416810d103e20bc2e78125099a0d84364412580b613641cc810d010a1134224804f0062049207ac0cd105a043402d82c3009a021440f882f0b9e050407a83a114aa11342248033009e00c41b18125955a2b5c17582871ad2234c3c0855b0699043602d82c3009a0214688847b0282097407ac2cd0aa606040d8817d040103360668a970aae0432066c5d51546175402d817f019a200c07a835f0d660f541cb84fb06fa04941478291030600d456b412586260c4409240f5819a016c0bf85d501ea050c2248189072a0f5c1e88313062213ec1be8124828717540bf80f5019a200c02d81d708e211fc27d837d0022050c22880330ef60d8c14a8313005e14d4298819a8287016c00f83d707a211140d580370286097c2dd85b9039d050e6048231148e146c0a1828d0b1a14da0d5c03500e20d8c092ccf71aed033602d817f0baa075c417881f03d6049407a875903e211fc00881ab08a2135c06680d9006e076c14841ab80b6013c0188021181206040fa851b035605da0f8c05b0eb2097c2dd85b90be60f0c0d3849f03022c1c14a40f580b60e7423d85191a2a03d2092c05b02fe17540eb83611b5a0e74688847b1a2a0624189831119ee00bc20a83ad0b36333409281fa83d7016c2a8839683af05fc02d85d5105e207c2e785390a9a2a1c19e876d11be075c2a883db09e9075e41780150bfa028c175852b052d05fe2ea805b04aa0e7402d805112f61e2413584fb06fa301c0bf80710b8e33dc1db819b8826101a0bfc91f02070a2401b40b58f8a1ebc36787ea810f207c2e781ea80b70e4c001805b058601340428087103e09e405a81d703fe040c0cd856f105e20a41c085cf0fd61f1440487af1602227410c817e8337021c02682c30702000c042881f05d60c544178a990b9e17f43c0877f0dee1cac580882903361ebc36287eb0f8a07c449041ff810a000c40f81ff05d60c54116882f102a13fc2ae8d5083ff0214043804d000615bc4178b01103e20542e7852f00ba08c411b8261028a12743fe41d780b6021c2ad81d702a208440ff822d80060bac18a882f15320eac2ff42118422075e18881d68423021c05a8103001e016c2ad8003009a05440ff82eb06260c5452b802f105e2a641fc85ff07521e041a882a283ff08dc298826883d714bc40a41758f8a20243d787fb11da1e5a05ac00300b6021c40f81750c2616dc4178c09016a076e02e82eb045905d604280870a4a01340018565085a246c0f5817500ba000c40f82eb062a08ac41785c10c6e26620bac42d0006021c02680850aca246c0f5805d095e016c0ed881f04d214c4305882f1532202440a817508b507ae2168037019a216c54284d305120a2c1e982370a6e075c0a840b5810e02d20cdc7e50f521efc09b86d280b7016c23a800312a201d46e78379058e00bc28086131925016e0cd804d010e143400183a105b216e403a85ed0afe0b3c1e9805b006e0a241458237174e14da0cdc003033607fc2f1865703d614ac5a541ff885a16e41d0419b85b2021e12f84d90726021402682c3042210b40cd85b5010e299c454801102e62ab42f8801b0936050a0b9c2cd17ce050a043c393010e07fc01a805d0422000c1cd842d033616d4161804d010a136412f881f073e0bac148887b02e601c4017439f905e08b631b881483ff0e4c108839b0006207c41785cf010a097c4e38231028a0bac6b487810e56252c41441738be20b3443b8be7028610441db839f07bd021e1c982110736000c54c842d033616d441782c3009a021426c825f09060ebc0438173045a344c0ff814283370e4c108839b000620bc042881f125a0e840cd8828875f207c2e7825f04620bac6b483ab8f0225bc03943a180ea10046e7439b8c2610b209acb4102690e4e416800510110d36395873084bb295412e4349847e2db21a2c23f038204e42fb8c270c6a0d14288406380c626d219bcb4f05f60eaa021c65516b619a4021433384161e9c1aa863086630de4017432780ae361218cc5f1062f0a3c0c08a5483b315ac30a81d90c150c3623e825c86070afc113822304c604fa180c53507fa0fec572829481af035c35542fd85aa148215dc24f045d0ac6439888f0306245a153c0ed01e22c5a152cb8312fd0a0e025805104ed09f6180830284e71514434426f871a0b9a029c47d00a6293a060c0c1057509a601a829683af075c6e28362808710f41cd804284cb16bc3ad85c9125612ec43541ab806606ac14a425d889211341af804f004108f601382fc841b14540e2869083e30d6c1aa871f043227e443141e78a3631c20efcdd71145076618c8317005e15c42a588a307fa14dc14385ec81bf37ec06f40e38646038c19541cd8aee245a0e0cc29172a27020c4c77b089a113c1ec84d7019a22620a5c5d504121b44073414783121942097c6fd1682197208ec4df116a1bfc3668b5d1c120af461a849306e60faa086c25b05fe08c405ac22f006a0d8c0a840ab8c3602d204bc0b701390016002810d0a3e25ec2178003103e327c05585d5012e2a8a086c0ab085e17540018aa3103e108c0558829085e327c29d80050e86025c12a89610cb6040c4f089990fd61e5c2ec8c1300be051c3b983550d46077c390896f125e230c58b8123022d025e05588290a76) (ReplayFast.packedGroup 6 0x17c667882c810301544ea8002800b000c02a8809000a20b4667881f084601c416a826712ad01ce07c8692802b2b243cb400380aa01cc0018557001602d2001c01500e6002c0018399016900560398055199e20b402f807300160154667882d105e016c00a87d916021f142fc82410efd01ce03980550102202423880850a6620ba042c47100aa17d462c8d8915450206039881f00e2015400a87d910121f1440a8d03084e20b402f80450e0226b2039c81f00e2015402d8015000a108c41686210ed22ae425781f280e31fec03880ab00a901c60388073010202d2041c05504b608c45da8a02810301543cc807380aa147c2ab88d5105a001452840718ff611ec02a818f04b6015451088ef1545016e00a87d90ba617442f7881e80ab015412a8073002a1f6407387eb00e6033400a87d90fd602043e280730f5e01c4414805b105e002c40f85d3010607bc416408380e6020403888290fd61ebc00a87d90f8a016c043882e8103095402a407180aa01cc00a87d9010a20b400288090106020468580708107015412a8085105a017c0418781011201cc06687ea8113005451887d8810700543ec87eb00aa01cc3d786ad04aa1c3c3e240558fd600543ec8089013220bc041881500aa20a4042882d000a017c059880880ab026441780150fb21fac17885d10af635a403987eb0f5e00543ec8099105e078c1788055048e1e043c386970d5a192438783230f8a0a642eb89bb025605640a28031117902ce342839d0f021c0c3fd4083802a1f643f58099105e0bc42e8805500e61ebc123877d010620a458081e3141a1e043c187870e561d24324894d139a161419480bd070e0f8c085865c8107021403884750105026600a87d90016207c2e9808900e61ebc3f585490f8a29bc604408980aa1fac03987af048e00543ec80891052078c04c882f05e22c0450687810f061e1c39587490c92144428989cd0b0a0c8c194814907c60f14059810b1091026603987af011220a42d087eb0016207c2138423102a20244848613105a25ec0f787c481130214416800510120224005881f0c3202362138909102902260398015133d01ce3f5815300e6097c044882f0732299c4048005105a021441480150fb217440018b01103e283421187810f061e1c39086f70e561a8c3a48649095205544a5408980e6021c12f8073105a00144048129011101ce12f8073010a20b4002880900be00543ec87eb0542173428d88150b7e04a430c87fb105e0dc417883a7169a32b427f85450a8e1e043bf84bf12de1adc05c81c9135901ce40a805500f21fac00a87d91052097c039800b103e174c213808d105a184c52285c10ff6120c1b880990ed208544e489d68133184c170408d902a00543ec800500be202468887fb135a1c043b7876080e700543ec882f0ba21fac1788d690f021cac58085a900e6207c2c18d110e6101ce00a87d9105e17443f582f11ad21e0439586ad1052205402a80790a521fec688840b0c6e017445e81451295015604680550f2e02644c880850fd600543ec8073105e17441788b011ad20d343c0408d8132015404287970fd600543ec839916c6000c4048613103e02344178423160228343c086a302d21da204cc0550132184c3cb897d00e5026604c80b5802a369a04cc0b51012000c40f80150fb2174c02a808510521ebc3cb826d0fd6078c4bc8613105e0bc42ae8a0d0efa05a43c0877f0f0a205454c872b0de21d3c2798a13065a11a436282bd078a14fc02e8099157e2d44388810901e502d602a879701f602d202dc05b0db902d63cb8055002a1f64565861301cd015605a8797105a0014404847f04ea079c281882900aa00144048991002a1f64456827502f62054578806f067102d63cb882d000a202423f80150fb20414184810d0f8a02d400980d30296186407a8828816b00543ec85cd0a3220a429d80b4821b0c2423f801502ce015c1b380130bae338c0c34105800a2b2c40440738f2e184c08687010e520414456899100e62724398410d8c26205438f88e9020a22b44c888090222141c55789ca820b184c042856481eb2054005881f084e00543b487eb0fb2174c41686830ec1033600a87d90016207c2e988150f5e1f142138548810f184c303408184aa039a038c085105a0014404897b0f8a00543ec87eb0e760d4447287ae80b7157456c404f87ba0f4429b404d877a2fa41e88450806b11c427e401580b6005400584a3098a04145514015903e020441685cb009a0e8c0ae8315009e097c118805d00b6344403a803500ce01c40188015052e225400888710d860a64305808708a211341a885b502ee04ac414853b0681021e14c881f0b9612bc2ee877312de2aa440a4081809a020402d404f809a016c02780818c261182027c04f009a0c540ae849f019a02041c1891f006a021c14b40cd862a21cc44a8035046e021e0e8815081030364174404f80b601341cd831502ba25ec3bd81891476114423d808106c205444018418809b03344168085103e20bc2e7805b01ea11c454c8461009a12bc2f38a550302344c14a82eb012a35a43bf86f1092a109c40a404d80b60334416810d009a2ab42f8804f07b61142026c05b01ea11c4066882d021a0df423085b50b7211fc00884fb105e21dc0268c0900ba00d40388031010e0d8c01784510ab6)))) (q (q (ReplayFast.packedGroup 6 0x54406940a7814e05b20c6c2430f5d000e0018446831701d4197891708d906261658c0b124600cc111822704a21b020aac15902aa00ba0c3c5ed0bd6057447c40ff81fe02c20bfc03302d900b621586548053002c29c87c502fe061c00ec31b1a3600a401681a30aee01d416c823703a2302c29b8173003a0f4405885f1043e00da0c3c31b1a36181c0448185849e0b620bfc7c50a72006a092c4af0bce219200dc9170346181c092805100ea00dc1d2846d01fa32fc18a860507f602c400d8662824b181c09288710c0a2f0c03b836b0461049648b8611197e223c03a846d08ce0de41fd80850a0a198c092804908650196032802e82fb31f40ea864e81d3172c07441418b4a050207dc61701f505ee245850082ef122c269417389160ef2058c48b016105be24584fa82db12ac40f4169894e207a052c0a5103d059e261881e82cb131c40f41638996207a053c0a7103d02b6056881e82c3131440f415d8992207a0acc4f1103d055e1dd881e82ab13b440f41518772207a0a5c5d500e617720a4c5d500e627ea0a1c5cf0695009625980248283168c65d41358b9e04d2097c5cf025d04fe2f181a8825309642b9412584a61ef2086c5cf0df9028628e80a082130c1c658410584a60cda080c24f1bf903ee16a81fc81f3185c29640f584c6072a079c4cd1685039e5a2807281b30b243e240d3894a207a066c4ad103d032623683f507220dea05ec5d10bf902e6117824f04ae039a001c003050502d600183528167000c0d740af80060692055c0031649027e0018276813b000c316409980061212049c0030c510226001862e810f000c243408580061222026c0030a45008e00185268017000c0438085009a008c41585f5078e002c19f8073103e20b440488150b56244461e875d0ec61d6c15082b505660d541ad86f111361bfc32888cb0cee1b841d98cba8047000c41580230016207c0438085009a01cc2bd85ab0eba1d8c3ad889b0dfe022440a88c30f8a08fc416800b103e109c3b785f5097212dc15b83570caa194431c8737010502260118087010a01cc41682d10f89008e0438085009a01cc2bd8023006a022402b832718f20a6409585ab0eba1c7c04984af011b29cc22840898016207c2b58087010a01342bd8023006a054c03985f501122054213882d0f2e16ac125875d0ec61d6c3b386b711361bfc32488cb0e8e023426d848d0016207c213888f0c221f6417582a10f4e0a04191820d036a2d42046c00b103e2aa402e825104620c5418e8051006e3504111408980e620b440a87970b56109c12589110eba1d8c3ad87bb13e60ad415986f111361bfc2a2865111961d1c33b86e10e6e027404183b30931008e001882b0016207c03985f50b561d743b1875b0e3e1dbc322889b0dfe022440a88c3105a12e425b87af04921d2c07486550e7e008c041c373010611a2011c63917a61b140118568811320b4039891105320224028855f044d022619087a080bf0144044404d80be0132044c69b1aad013601a804d010e0214005881f011a02244168251130a0cfc039876f0d321cbc3e9408d905a02344c2405f809a15ac447805f122d0226005825100ea014401b8231044603f46a0404d800602240438085064201cc2b5800b103e0264016809f0c22136c0558183051e14dc14c83b1077a2e2c00f8803012a00cc09f804d044a0cfc11c84970e1a1bbc32187770b5a177441b40ab8006027c042808700e6002c05580af0c9e1e5c415882d0fb2092c3dd40af80060c8403980af0f921f2c3dc8aa50f7502be0018321015e03243b986ad0c862bcc0ab87dc815f000c41b87df13121ed2055c0870156000c415882d0fb21ebc0c587c48157000c043800b067e12bc04c80891aae014423784510a4e061204fc31b013315ac48b8611013232fc0018089010a0c842b5837907f60fd429385370b3606742684099922e15ac308846d04560b62049c911105902363ec81010f8902260018087010a14e4044882b105a19bc61987d881132a1c29580a31bd9021e2b581d90c2a152c62689bd01120b5c04388f88113185462680890a9607642b5800b01b20b7c0d381a103be267467740898a9618540ec856b1a8e17b45fc8b4f010f182c1e88cda80ab01545c840858ad609c2041c1c50ad101ce03981650319020600181d280e7002c41685c9105d01c6125879e80bf060c1888b2680b710e421d803d16b5015643083d9064e31e44d98c0719c500d6001882a802b08c411b8239028a2932009c037015e02a42808b7f08cd001614c82028007020403883810026054c292807101020154001800504ce016c32d8693121620bc416805f002a2c0457485f8802b0154001800504ce242c40a401380aa000c002826700e20e04039801501062cc449e81610b86021c0428057012600d4009816f116207b2042c0810011020e0398003000a020c40f883f0f2d020e0398015105e0204414852900e1005602a8015000901ce0418079010202140398aa2810b0154001800504ce002c40f861b0119020e03c80550006001413380850112186c32d89090f56320c185816302da020a044c07900e602045514087810206fa042c087010a20ba039c05500e6000a043c05508aa021c416805f0c36027c038408780aa340c002408580e21154040805500b620a42948a0b103e) (q (ReplayFast.packedGroup 6 0x4345a085630d2103ce1948191064902ee14f832b017602fc4e7404b854e012c19440e190921974434838706b6141a06ac3c90796272a015c5af0ec6226c234875b11be2f64210858b0ac619840158aba81a71eb451381e10275033e1aa884a816b0bac0c440958dd20252057c71f11d21c1c63988b2813f24941b88228813704dc5874095870e018a045c423154d018e2068bf10b0d012e27080e10c8d00ae1028638802b005401a401d85da2bd200ac7eb0056036400e80150f8a068c00585ad0ece19243b1889b0eba1adc49d876912521f64414834905361c3c4238aed07fe33a4098842b0c6a1a7c3468133029a026c17188ce803b005400e804b01e611bc2778877114a02ba025c015003a012c239898d06f613dc577404b802a0074015831500ea08c411b809f029e062c48b811b111d007601a804b002a00ac3e280d900c60072043c131184d00762d7875b0dfe1d743788cfd034624a440a8829084e2aa422c835700ba230c1b98315046e0514467801d1a26158418681170f2d018e01580d9002a33f43f5882909b616bc3b386490ec6226c3ae87c5034624a440a84e1084e0d5c447855b08d214443188b5107fe06dc1578386809700d400a804b034620543fd842713a1012e26d802b01b200542d68763113612843984015905e00d43f5802b002a012c04580d900c5012e00a83f1005603642d7875d002a1d6c46f86b702c2012c03285fc80971f642e884db0f8a1fac3ec816905e2192a00ac82f002a00d200ec461095e29542f384950302025414a4015803a012c01580d9002a021c47b84db01e621dc23785cf0bfa0bac057c28f03020972043c015003a03cc43b846f0096118404e854b03360604043817119ed021e0c080f319de330c0b9401d809600ac06c85af0eba1d6c46f801d0b9e237c0d081c70dfe1fac40a87c5021a109c53d835716a1012e0b08461013a152c2f8808d10ed005641780350096005401580d9010e022e06c85cf0ed21fac3ec87c500ca0a6c2d6875d0d6e09fc24881bc809700d401580d9002a058402584db010f1fac031c8e10fb1005600a882e8063070c05a4015806a021c2e780310056036400a847300c611842d6875b11be17f43c982eb0bce0c5a031c4730e25005601580d908c202742a580870b9e00c42d7875b11be00542fe82eb063221dc1df80d90b5e1d6c46f85cf0bfa0bac22587650cea1d7449d84550fd61fec3e28797021a01d411b8a23026a05143308a4d0cda0dbc0318205069221a200ac02b01b216bc3ad88df0ec61b7c3ae893b08c202742bd80870b9e00c426d87fb09c613943f587c50f2e01d4236866706d20dec59e8581149a15b46778691002a0a343478bd0810f00c40b0804b02b205540b08461030602740af854b02a233fa025c16901a600cc4ef4031905e00d40258031005603642d7875b11be0074032c0af0fd5012e0b08031011600ac2a585f114a60d8422884490096021a018c031105e00d40b08a55059a00ac06c88f7003a0bac18b4031811600ac2a585f110ee00d4046816f105e03642d7875b11be023400e81a105d6156c018844d08a2021c35983d511a6060c145837d006e101c03240318096021c06780330062112408386b307aa234c0c1837d1aed02360a8885302d9022e015882f011602340b080350b9e036447b81a1003a17dc30f408d8116027401584250bd6294c42d80d506c21142045c09d08c1017e06a80cb08a21acc0b6402b811600d402f8b4f099a00ac02b85b30eba1c7c1b3812b011902be68e882e8057017c5a780af034605fc079802a82ff017c5a784cd02fe06a61af8df8834f048c2c4417f80be2d3c2668143810e355a057c7eb02fe017c5a7814301e60efc1658035011602bc2d7417f80be2d3c0a1835f099a05fc228414380be050c0d3802b85ba0b2c0288075005600da0d3c143034e017c5a782db05961554266815101a601d40ac815502be36546c0419f8eb61d9c46f864906460c9441785fd0bf624c45d781bb09d5050e02f8b4f077e0b2c01a808b010e050c2d787eb015f1d6c37f88df0eba1bc40cf882f03420bc405783ef14f61f520cfc75b11be00744174143899a05fc22640af85ea0bcc17888490faa1b8c0a1405f8e820b8402f81a914aa13342f18987001e06b469f801b009a27b40cf81b1035e02bc22183ac835f0dfc1fd81ae8363106c1e681af8aea14da0d6c08b006a06a452a85ad0eb6237c3ae86f105c2178c2678161095e017c0098815105e109c2e784df0342124c2ad83b10a6e067c4f641a98be22ab402c8227044609440d641a197da205207fc75d0eb61bc446f88150163109c2e7801d09be0bac61f849480bf1d0405881a114aa154c00d808700bd02c63a082e10342027452a84cf02c201440d48227033e01d401b81ab005703fc058846d00560dea0d5c17106860c040af41a9899a021c1b0844e834f0274170401d976e205200dc01d0035004e23780511b9e01d41bc8013006e03fc23341a18be22ab41ed805908a105fe0a8817e82bf33dc677408b806a022c068c79704961faa045c23906ce015c3a081a100ce00dc068808b02be08ca0d2c2490f5d068602b82390e3505ae2cb859d02d6008a0cec0f11889066e0108a55089a03542f8411382ae034a036c11300d9024647d875a80db01b423b8090831f) (ReplayFast.packedGroup 6 0x21a01dc00f0b561d8c44d875b11be317c1c6875d0ede0f9c37f893b06ae11045a882e708ba08340308137048600ea01fc063001e16ac38a875d0ec61c7c47486df00960d5c210803f0fed018e0068da110020f3c031875d0101018e00780ae809b16c43ae86cb0097003c2d5875d0ede0f9c38f87151676194457d8abb16b62dcc6134017802e16aa021cc270a0e065c0d34041801e16bc3ad86ff11be11041324017841e1d72007c073001b003c00b82fd0019005e006800f00160cd46d38041001e010c00686230a96005c0c34043801a095c16282ff1315005e2e78043001e003417e804b009a0e0400b8808809b173c021800f0a96003417e804b04ae07e43118d630b322fd4690833b11f2105c00b87f48097003448a800e8087003408f800e80830104417401788461f143fd87690fb208d45fd866504261ac2007c035001a005c00780fb18ca068c02180d702ed010e0068017001e093c00688bb18ca03e409f400f8086003400b8a070c2e0c2c30584050ab61f140c685f50c0e340464983c7025216c43b1889b0132003c026851106d211ac0ba4043802e0106006861704ae0c2c503860b080a181c10b8230802f20bc41480170082003402486aa8083005c02085d1008600343cb8b010f5e093447188cf05d6051415d40438082174400b800d0d560b544c3824f1602010c40a89f109b6137c01980b4808716ac04887548083005c3ec800d05fe0622015c06f005601b45b78330805711dc4204017802e00343e2802b0fb2010439385ab0eba1d8c3ad889b11be2c044a585fb037a05141758d37081101063e2802b0fb21c9c0068069102a16ac3ae8763113625344f88457037900ae393800d1756029c40a84df13e1005e02085ab0eba010c00b87970f8a20243d78137025a00ac4d540438082054c2d5875b11be1d8c44d875d0e4e1e5c3e28809048a1b2c58088e3119e27c41c681c301e21a42020c04107e21e5c3ec87c5048a13542d6875d127626c42d6875b11be2b3c3b1889b0eba1c7c4fc88e312960e3456882f90d2214f46314041801a1c2417f82c51a2629540518aac8037055400d402b89f22da2014c7470d7d006e0898169015a00ba00bc38b0f5d00562118a88801b00d405d801501b200343e281a3002e002c00640178b5e1d7438f8423105227e449485af0eba23a4031871f06ae2aec5ad82a4802b00d405d800d0346108c00a85ab0eba23a421d80390ec6226c3a4875b17c6082400b86070052006c4e085e51155005e00681a3084624a401587d90f4e002c41487eb11d210e41aa843b01161bfc3788815119618c431c86e50766124c24c84e1016e025200ac02b001a002c10481a3095e1fac5fc80bb084616ac25a84b10ec61d6c3b3882912521f643a4889b0f4e192400a80290036270421f85e10bca216c095835905f631dc06f8040802b003400581a3017620a42d587670c9200ac3ec842312521d6c3d386ff0ec6226c36f87490eba23a438f84b1096a1fac1048815013e232c00b823904960ccc02186870dd20e1c00a8a2e802f0104283850b0a7e045c2c4801715c101061aa8b5b0c62078414e80e3012900ae00683150311005620680d2801b00d44178015008200342e780d90b5e1d6c46f875d127623a43f588090f8a04342118357009610ec21c868b06aa211c31c867b0056025a025c80901b216bc3ae88e901161f14031875b11be1fac49d871f005604d44348139055a10dc285402b901203642d7875d11d2022c3e280630846173c1ab875b11be1fac08687670c921d8c44d84e30cce04bc42483450ca1003601a882f0fd6010400a802b009609244048423049608e43d78797020a16ac3ae875b04161bfc1a881110a3a00342738417102a09ec1d4404b802a01042d7875d11d200ac2a5880908461d6c46f810d0ece192435b85cf0116012c3ec8065017a28343d3893100f610e41aa8667109501ee25784b5091a17c414c832305020b4c0a3404b8082108c2d7802b0a960b2c4af84af135200e41118b9b04a21b040d580fe808300d43f5882f014e019405d80150056029c3ec87270a9616ac4c1875d0eb624ec35b88df141a010406c804b0f890106393898309b601ec020816302ba179c01080d504720924110813d0f5d03560ae81630042179c39385ab0eb6237c33387670c921d9433a876311361d7435b88e90e3e260c0e080d51576210c2048b87013a03ac07280ef0f2e0a14194807d02f20774665843481ab081c06a4041808224e206ac5a5095e049402d82530f2d02ee00a8808814f214c053815d0119029e1b1887705220a541898181005e00840ab8163014d02d6020816902c6008204bc42311d2025a04ec09d02fa055204bc6f10876025c597409d98fa01bc0a288bf08d900ae0158034808305740c7402b8fd620bc00a809d01b216b43ae871f0eb6237c3b1889b101220a43938b010f8a158c36588cf11c60e342fc802b13f20bd427580e1020e010410c409d813a039c4178b010b561d6c46f8a0d0bf602d43ec407b97f2058c0ae8cd28063067411e81c70061018e21184b5142d012e14d8516802f15842d7875b0dfe230c3b386490ec619143a4875d11d2078c05d804b0cba1a0437480d5002e0a74031832b032e043c0ad860f00f6143c5c040d58ca2045c06a8a26822f2ddc56641078b9e))) (q (q (ReplayFast.packedGroup 6 0x3409e805f0041010602a800680230044034402b8f6e09343cf4011802200762d5875d0ec61d6c44d88df0ede00743ec4011905e00ac00885ab0eba1d6c37f88df0ec6226c3b7811d081220243ec881501da01f4154804c8057004441787d9102a16ac3ae87630eb61dbc44d88df0552023c026807d101200ac003867902ce050c003867902ce06a2015c0070cf2059c04e89028023004404d401f8f5e09343cb40118fb216ac3ae87630eb61dbc44d88df0022007608b804a80231f6400881090642055406c801d010a383200ec007021205540338c7d00de11b42018049006e029407a801f1912013c0c74011822a00ac00e80410f2e202441785ab0eba1d6c474876f05520042033c007061e0402020c00708de19e420b835f0435007608a810902aa11b403b802f082a15b405c400f80d2025405f808900ce003c0d188290fd61f643cb85ad01022844150875d0eb61d9c25c876f0dfe19244f2801d0082194432e86071186205205fc0950b5a02f63ae871f0ede001600380051051019e0338068814f001c02b8d8a80cf02542d6875d0ede019c050c7d910521d843f54067801e001c0338952812b002c007408b802e1e42032c75d0ede02f2020c2ef1845003e034882f008216b43ad88df0ec6226c3ae871f0ede025c00787d9102a023c02687eb00ca031202ec0fb11360af407686bd05ee033c045404180d2010441740058a7624bc002803e80831f64007805d0b5a1d74474876f0e3e025c3b1889b0eb6237c62f804080fb12f4155814a808320544048409008101762d6875d0e3e1d6c46f876f012e1d8c44d87650cea1b7c003809501de317c36d81e5049e205404782e70c7e0aac37680d5081e12bc06180bf013a01743fd80ab06e229e202ec007149e1e5c03e805d046102761758d210142136c089405b80da2e640608b968023108c25980fb00b5003e03485ad002220bc22a87d9012a1fac03282a1001d0046008809b830a001a008c153002216bc3ae876f036614ec41780270fd50046417807301361f6400385ad03f21d8c44d8109014e02542ad809d02aa2024008846508da021403b802f082a02e60ab84068023001c1288369022a145400887fb028a355204dc09b00d1029e2d6875b11be233c053814505d602e204dc09b0fb20a84065809b0b5a1f641508455001e0bc4417409b81361fac08ec73d000d026e08e832101350476003825101b21f6406582990f150146028800681b31fac00386790212059c0aa818e819716b406a875d0ec61d6c25c889b11be012e025882e8137001c12880510f1601d461680370196026a036c209000f00d403680d9000d03c61608a8280db01b401a404181e2010208dc3e9004902f603d84b31011023e27482f9017901b63e2806d011e001a036c7c500da019c5f9406d80da01a208bc2ab0972376a08ac3791a421cca088c0171011043e1898bcc820f059401040b399221dc445281cd0165003e007819e820b003c4c140ff801e047207dc00f0f4d03e600789f281e7003c3d240f1801e0dda06dc00f01b503be007838c81db003c22040eb801e1df2006c00d19c5039e007891081cb003c3384009801a0022071c00d02290386007812681af003c55d40d5801e244a059c00d0165034e0068a50818b003c62540bb801a35ca05bc00f197502d60078c42815f003c38340ad801e19fa053c00f0bf5028600785fc812700340494089801a022204dc00d05c901ee00785d8807f003c2ed402d8a8e09ca003c00d105a001c3e2803f085e00b44144007801600345518007105e1f14006882d0af6026c00785ad0eba24ec15c87eb1226009c09b807a813716b43ae876f0e3e025c3ad88df0ec6226c321804d0fd60bd40c9400780d21f144178007007d01160b3808c800f10bc003800f0b5a1d7402287d90e3e1dbc04b875b11be1d8c44d864501360ae4392891310a612bc1b1801a813701143ec82ff18be1b6c190857b0cb21a9c0f4807506ea08dc04d87ae800f001c40a409f90a6349a04cc8530522167c13e806182aa00ee0ab80cc805b003c2d6875d0ede0f9c38f853b02921bec49785db06da04c4062802d06c9001e00380610b4a00ea003c00f03ca16b43ae86db0ede0f9c0034027801e16b43ad88df0ec6226c031875d0db61c7c3b780970ece19240138baf05ea312c32980f2804f003c1c68063009a009c15a86a70372244a04bc00f0a8e176c0ca8508812b003c2d6875b11be1d8c44d875d00960aac3e0404b801e1dbc154838d0db60b9c5688bc4800f001c025803a8123003c2d6875b11be04bc32882b50f8100a60148bb68117003c2d2844116a218fc4248a7b0dce18d41da834e810f002c4144081801e150425b89f280f7030c062821c807f00d4404803f00d201cc0d184b3130a003c3b782930bb101ce0068aa280db04843ec404d801e09ba01fc0351012013406c806d0f8a01a4122803f0b561d74022879717561f62036c00b00d220bc03680d90f8a063412287970142102401d881480db2024026c7c500d2003c0264069801a20b2031c00f0ace352a003c00f0b561d8c44d875b11be317c1c6875d0ede0f9c36f8371007610a428a85a500c60b9c32e838915d601843268245000d018e00784e9130603b452e404b8852012a030c00f05722cdc489404b8032194436c863106ba) (ReplayFast.packedGroup 5 0x108c00f807b0d2a1c2c08680408043003401087908073010c2bd80170026054c00680530b561d74474876f011600845cb8b9900720a6402d40218fca0084408404987660502021c005004f214c029810f06c601840174017802620241908017003f16ac3ae876f096601ec21184b3000a09e42d580e711d61d740cc83c9003d004e00980531382013c095829900b9004e29d808700250086125802680270084006801300a2010c02480318b561d8c3ad889b11be1bfc02c4013804216b43b1889b0eb6237c37f8051008601643ae871f0ede00142178153001a09e4031881d0f3e109c2a3854501d2230c3a380ad0e7e00c404180c5005a195400988490dae0d741b881c480c7054c0134059801a001413c87f30f1e1f9c014cb4100c600a2021c04300090146002805300ea01f41188051020500860a9800d000a008438580430022009c3f6404380ae015403e4021800a0034032804510a6017c0378021052201640b280c68083151c173400d80da010400680050112010c18a875113fe019c11d406d801a010404480050166010e0208072802701b402140078026001a042c9ed000d01f63c5800680f30c0c00340779ab6001a038c905000d011e036804680df19e4003406b80da1622033c06b000d01965dc800680bf301c003405980b2001a02ec221000d016e111800680af0afc003405584c6001a029c251000d0106005804100d1012e086804a803b12cc3f584b70f5200740fb80eb0121010603c803b0222010400380570861012e15a804c808301a4029800d0126015403c8111000e001400683670e82010414c8c07009e012c2d585390ec605ac44d855b0e61014e0038055001a014c03c811080ab01a401dc82f000a214c1b18055000a214c14882eb0626041401784db0075015600380050532301c07384af0119007e474876f00b5005e0038005057e027a007c007057e0262006c007000a0e3c15f880900f201a400b809e800b001400685ab0eba1dbc0508068800b003c002801f00d2017402a800d8016003202ec005014d015600681a3052601942d5400580d20034002800701ee02f42d54005801a01542d5875d0e3e1dbc002806880ab0464550802f061618742b8860a803b00743f240118022038c1258008809f16ac487803e801b0034039404b800e0f5c1ea80aa803b09243d4401180e21fca006c011001a003c0d287ea801b01a400e800d009620bc2d5875d0eb61bfc46f87630e3e1f6440a88090812017406b404b8022003c06880070022139c0be864f00de055418f846d01fa2cf4066400d8022003c00680d08093092c3cb400d800e014c3a083670176)) (q (ReplayFast.packedGroup 4 0x2122007c00d000a09e42d580110ec61d6c3c88811100a226c46f86ff0051001e0018001001a001c06f85ad0eba1d8c3ad889b11be00ec00480f901aa066400887e500962042004c01d0ce5001e0028003001e00444044003800a00240018001000e00c4000800d01be16b43ae875b11be1d8c44d86f1000a004c06a8815053202c441740138e3e12e440a87af105e03943a5804c800f0114429805f052a1b040424003801200040498005002601d40018037014602a4543800719ee008c2cb80c907ee05ea009c04510a6017c2cf82950036060408340098002001402b807f0d8201da000c00103460024008c4230966001413c85ab003e039c475875d056a0acc3b786f100f60f2400c863d0dce19f405b83470235002600980010012002c0d18153001a00143f287911016117c4ec824b010205244df875d0ec61d6c25c871f0ede1d2444d81b7007e025c21f82990ca201ac32e812301ba02b443882b100290026002805700aa01c4019805a800301cc00b80130012054c2bd8021007616ac3ae876311361bc43b788e9000a09e4018801509662e6405a82b3087201ec1e480f3003218f400080e1015e1b9c33e802507da0122004c017001a00e400885ad0eba1d6c46f876311361dbc004801301a60014029810f10ba00bc1f080270966) (ReplayFast.packedGroup 3 0x6a01a40038003034600040068009000a037c2d6875d0ec61d9438f876f0e92226c33a800b01f200fc25b84b909661fac40587910f520acc21f8507144e06dc434865501b60e1442486690216011a005c01108bd00160028071060a00cc07880788013001400180010b561d743b78009007e0a642af808480130a4c003c00b000701cc000800d0006001c01d8015002616ac008800f0eba1d6c3c887a9100a0c8436d800901fd004e006800110221edc3cf802b103a12cc31389cf0b5a0d6c1aa803d0eba1d8c3ad8bd50e3e191444d86ff0a122c645e488c3005a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h48 h52 h53 h58 h59 h64 h91 h112 h113 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4111,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1214 u72 72),(R u71 Z2002 71),(R Z3237 u59 59)⟩,⟨(R Z552 u44 44),Z1452,Z2269,Z3469⟩,⟨(R u71 Z729 71),Z1562,(R Z2432 u112 112),Z3718⟩,⟨(R u117 Z1039 117),Z1799,(R (R Z2881 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4136,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2067 57),Z3303⟩,⟨Z610,Z1485,Z2311,Z3524⟩,⟨(R u1 Z798 1),Z1587,(R (R Z2694 u114 114) u115 115),Z3778⟩,⟨(R u70 Z1091 70),Z1841,(R u57 Z2924 57),Z4032⟩⟩,⟨⟨Z440,Z1389,(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨(R u6 Z650 6),Z1509,(R Z2353 u48 48),Z3611⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1638,Z2767,Z3825⟩,⟨(R u7 Z1126 7),(R u6 Z1918 6),(R (R Z3101 u122 122) u123 123),Z4053⟩⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R u91 Z1411 91),Z2203,Z3385⟩,⟨(R u7 Z691 7),Z1529,Z2395,Z3661⟩,⟨Z981,(R (R (R Z1742 u66 66) u97 97) u114 114),(R u51 Z2813 51),Z3861⟩,⟨Z1178,Z1958,(R (R Z3184 u58 58) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4115 u48 48) u112 112),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1269,Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨Z566,Z1457,(R Z2275 u112 112),Z3491⟩,⟨Z742,(R u91 Z1566 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨(R u6 Z1060 6),(R (R Z1823 u44 44) u52 52),Z2890,Z4015⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4143 u48 48) u112 112),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),(R u57 Z2078 57),(R Z3313 u112 112)⟩,⟨(R u73 Z618 73),Z1490,(R Z2326 u125 125),Z3563⟩,⟨(R u1 Z809 1),(R Z1612 u64 64),(R u117 (R u113 Z2732 113) 117),Z3786⟩,⟨(R u70 Z1099 70),Z1848,Z3052,Z4037⟩⟩,⟨⟨(R u73 Z450 73),Z1393,(R (R Z2164 u105 105) u122 122),Z3339⟩,⟨(R u70 Z664 70),Z1513,Z2363,Z3616⟩,⟨(R u51 Z905 51),(R u1 Z1649 1),(R Z2777 u53 53),Z3829⟩,⟨(R u71 Z1139 71),(R u6 Z1924 6),(R u57 Z3106 57),Z4060⟩⟩,⟨⟨(R u73 Z504 73),Z1415,(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨(R u7 Z700 7),Z1533,Z2401,Z3689⟩,⟨Z987,Z1746,(R Z2830 u53 53),Z3866⟩,⟨(R Z1187 u8 8),(R u7 Z1973 7),Z3204,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4122,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1277,Z2038,(R (R Z3263 u123 123) u125 125)⟩,⟨Z578,(R (R Z1477 u89 89) u125 125),Z2289,Z3505⟩,⟨(R (R Z763 u8 8) u48 48),(R u91 Z1571 91),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3746⟩,⟨(R u6 Z1071 6),Z1830,Z2898,Z4021⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z4162,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2122,Z3317⟩,⟨(R Z630 u69 69),Z1494,Z2334,Z3569⟩,⟨(R u50 Z854 50),Z1620,(R u117 (R u113 Z2739 113) 117),Z3813⟩,⟨Z1105,Z1852,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4044⟩⟩,⟨⟨(R u73 Z457 73),(R u91 Z1403 91),(R (R Z2168 u105 105) u122 122),Z3372⟩,⟨(R u70 Z673 70),Z1518,(R Z2376 u112 112),Z3629⟩,⟨(R (R (R Z947 u67 67) u81 81) u115 115),Z1693,(R u117 Z2787 117),Z3837⟩,⟨(R u71 Z1148 71),(R u70 Z1940 70),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u91 (R u73 Z512 73) 91),Z1419,Z2252,Z3433⟩,⟨(R u7 Z706 7),Z1538,Z2421,Z3706⟩,⟨Z998,(R u51 Z1754 51),Z2840,Z3875⟩,⟨Z1198,(R u7 Z1978 7),(R (R Z3209 u122 122) u125 125),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4129,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1293 u58 58),(R (R Z2059 u72 72) u112 112),Z3295⟩,⟨Z590,Z1481,Z2301,Z3512⟩,⟨(R (R Z789 u72 72) u112 112),Z1576,Z2690,Z3757⟩,⟨(R u6 Z1077 6),Z1836,Z2907,Z4028⟩⟩,⟨⟨⟨Z421,Z4166,Z421,Z421⟩,Z1375,(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨(R u6 Z642 6),Z1500,Z2339,Z3593⟩,⟨(R u50 Z863 50),Z1634,Z2753,Z3820⟩,⟨(R u7 Z1118 7),(R u117 Z1886 117),Z3097,Z4049⟩⟩,⟨⟨Z466,(R u91 Z1407 91),(R (R Z2191 u44 44) u59 59),Z3378⟩,⟨(R u70 Z679 70),Z1523,(R Z2381 u112 112),Z3641⟩,⟨(R Z973 u52 52),(R u50 Z1707 50),(R Z2805 u114 114),Z3854⟩,⟨(R u71 Z1156 71),(R u70 Z1949 70),(R (R Z3179 u58 58) u64 64),(R (R Z4082 u48 48) u112 112)⟩⟩,⟨⟨Z527,Z1428,Z2259,Z3443⟩,⟨(R u71 Z720 71),Z1550,Z2427,Z3712⟩,⟨Z1004,Z1777,(R Z2857 u115 115),Z3879⟩,⟨Z1207,(R u71 Z1994 71),(R (R Z3232 u59 59) u64 64),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4112,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z3245⟩,⟨(R Z553 u44 44),Z1453,(R Z2271 u112 112),Z3470⟩,⟨(R u71 Z730 71),Z1563,(R Z2433 u112 112),Z3719⟩,⟨(R u117 Z1045 117),Z1800,(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4137,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2070 57),Z3305⟩,⟨(R u73 Z612 73),Z1486,Z2317,Z3531⟩,⟨(R u1 Z800 1),(R Z1609 u64 64),(R (R Z2695 u114 114) u115 115),Z3780⟩,⟨(R u70 Z1093 70),Z1842,(R u57 Z2925 57),Z4034⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1390,Z2154,Z3333⟩,⟨(R u6 Z651 6),Z1510,Z2360,Z3613⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1639,Z2768,Z3826⟩,⟨(R u7 Z1127 7),(R u6 Z1920 6),(R (R Z3102 u122 122) u123 123),Z4054⟩⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u27 27),Z1412,Z2205,Z3386⟩,⟨(R u7 Z694 7),Z1530,Z2396,Z3663⟩,⟨Z984,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2815,Z3862⟩,⟨Z1181,(R u7 Z1965 7),Z3198,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4119,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1271,Z2023,(R (R Z3259 u123 123) u125 125)⟩,⟨Z574,Z1462,Z2276,Z3495⟩,⟨Z745,(R u91 Z1567 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u6 Z1063 6),(R (R Z1824 u44 44) u52 52),Z2892,Z4016⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4144 u48 48) u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1354 91),(R u57 Z2081 57),(R Z3314 u112 112)⟩,⟨(R u73 Z619 73),Z1491,(R (R Z2327 u105 105) u125 125),Z3564⟩,⟨Z845,(R Z1613 u64 64),(R u117 (R u113 Z2733 113) 117),Z3787⟩,⟨(R u70 Z1100 70),Z1849,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u73 Z451 73),Z1394,(R Z2165 u105 105),Z3341⟩,⟨(R u70 Z667 70),Z1514,Z2365,Z3619⟩,⟨(R u51 Z911 51),(R u1 Z1653 1),(R u117 Z2781 117),Z3830⟩,⟨(R u71 Z1142 71),(R u6 Z1925 6),(R u57 Z3111 57),Z4061⟩⟩,⟨⟨(R u91 Z506 91),Z1416,(R Z2221 u123 123),Z3417⟩,⟨(R u7 Z701 7),Z1534,(R Z2404 u48 48),Z3690⟩,⟨Z990,(R u51 Z1749 51),(R u117 Z2834 117),Z3868⟩,⟨Z1190,(R u7 Z1974 7),(R (R Z3205 u122 122) u125 125),(R (R Z4094 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4123,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1283,Z2040,Z3291⟩,⟨Z579,(R Z1478 u125 125),Z2297,Z3506⟩,⟨Z771,(R u91 Z1572 91),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3749⟩,⟨(R u6 Z1073 6),Z1831,Z2902,Z4022⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z4163,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2124,Z3318⟩,⟨Z633,Z1496,Z2335,Z3570⟩,⟨Z856,Z1623,(R u117 Z2742 117),Z3816⟩,⟨Z1110,(R (R Z1875 u5 5) u53 53),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4045⟩⟩,⟨⟨Z459,(R u91 Z1404 91),(R Z2169 u122 122),Z3373⟩,⟨(R u70 Z674 70),Z1519,(R Z2377 u112 112),Z3632⟩,⟨Z951,Z1698,(R u117 Z2788 117),Z3839⟩,⟨(R u71 Z1150 71),(R u70 Z1941 70),(R u57 Z3124 57),Z4079⟩⟩,⟨⟨(R u73 Z513 73),Z1420,Z2253,Z3434⟩,⟨Z709,Z1543,Z2422,Z3707⟩,⟨Z1001,(R u51 Z1760 51),Z2841,Z3876⟩,⟨Z1200,(R u71 Z1988 71),(R Z3210 u122 122),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4130,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1294 u58 58),(R (R Z2061 u72 72) u112 112),Z3297⟩,⟨Z596,Z1482,Z2302,Z3517⟩,⟨(R (R Z790 u72 72) u112 112),(R u91 Z1578 91),Z2691,Z3763⟩,⟨Z1079,Z1837,Z2908,Z4029⟩⟩,⟨⟨⟨Z433,Z4167,Z433,Z433⟩,Z1386,(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨(R u6 Z644 6),Z1502,Z2346,Z3596⟩,⟨(R Z866 u2 2),Z1635,(R u50 Z2764 50),Z3821⟩,⟨(R u7 Z1120 7),(R u117 Z1892 117),Z3098,Z4050⟩⟩,⟨⟨(R Z473 u66 66),(R u91 Z1408 91),(R (R Z2193 u44 44) u59 59),Z3380⟩,⟨Z682,Z1525,Z2382,Z3644⟩,⟨(R Z977 u52 52),(R u50 Z1710 50),Z2806,Z3858⟩,⟨Z1158,(R u70 Z1950 70),(R (R Z3180 u58 58) u64 64),Z4086⟩⟩,⟨⟨Z532,Z1449,Z2263,Z3445⟩,⟨(R u71 Z721 71),(R Z1555 u27 27),(R Z2429 u112 112),Z3713⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R (R Z1795 u67 67) u97 97) u115 115),Z2859,Z3880⟩,⟨(R Z1210 u72 72),(R u71 Z1997 71),(R (R Z3233 u59 59) u64 64),(R (R Z4105 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4113,Z161,Z161⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z3246⟩,⟨Z560,Z1454,(R Z2272 u112 112),Z3472⟩,⟨(R u71 Z732 71),Z1564,(R u50 Z2560 50),Z3721⟩,⟨(R (R Z1051 u69 69) u81 81),Z1812,(R (R Z2884 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4138,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),Z3308⟩,⟨(R u73 Z613 73),Z1487,(R (R Z2323 u105 105) u125 125),Z3546⟩,⟨(R u1 Z804 1),(R Z1610 u64 64),(R (R Z2696 u114 114) u115 115),Z3782⟩,⟨(R u70 Z1095 70),Z1846,(R u57 Z2928 57),Z4035⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1391,Z2156,Z3335⟩,⟨(R u6 Z653 6),Z1511,Z2361,Z3614⟩,⟨Z898,(R u1 Z1644 1),(R u50 Z2770 50),Z3827⟩,⟨(R u7 Z1129 7),(R u6 Z1921 6),(R Z3103 u123 123),(R (R Z4055 u48 48) u112 112)⟩⟩,⟨⟨(R u73 Z501 73),Z1413,(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨(R u7 Z695 7),Z1531,Z2398,Z3665⟩,⟨Z985,(R (R (R Z1744 u66 66) u97 97) u114 114),(R u51 Z2823 51),Z3863⟩,⟨(R Z1184 u8 8),(R u7 Z1967 7),Z3199,Z4091⟩⟩⟩,⟨⟨⟨⟨Z187,Z4120,Z187,Z187⟩,Z1274,(R (R Z2033 u8 8) u48 48),(R (R Z3260 u123 123) u125 125)⟩,⟨Z576,Z1468,Z2280,Z3500⟩,⟨Z751,Z1569,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3737⟩,⟨(R u6 Z1067 6),(R (R Z1825 u44 44) u52 52),Z2894,Z4018⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4145 u48 48) u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1365 91),(R Z2086 u9 9),(R Z3315 u112 112)⟩,⟨Z622,Z1492,(R (R Z2328 u105 105) u125 125),Z3566⟩,⟨Z847,Z1615,(R u117 Z2736 117),Z3789⟩,⟨(R u70 Z1102 70),Z1850,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u73 Z453 73),Z1395,(R (R Z2166 u105 105) u122 122),Z3351⟩,⟨(R u70 Z668 70),Z1516,Z2372,Z3620⟩,⟨(R (R Z919 u3 3) u27 27),(R u1 Z1655 1),(R u117 Z2782 117),Z3833⟩,⟨(R u71 Z1144 71),(R u70 Z1935 70),(R u57 Z3112 57),Z4062⟩⟩,⟨⟨Z507,Z1417,(R (R Z2222 u105 105) u123 123),Z3425⟩,⟨(R u7 Z703 7),Z1536,Z2419,Z3696⟩,⟨Z992,Z1751,(R u117 Z2835 117),Z3873⟩,⟨Z1193,(R u7 Z1976 7),(R (R Z3206 u122 122) u125 125),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4124 u48 48) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1291 u58 58),Z2043,Z3292⟩,⟨Z580,(R (R Z1479 u89 89) u125 125),Z2299,Z3509⟩,⟨Z777,(R u91 Z1573 91),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3754⟩,⟨(R u6 Z1074 6),Z1833,Z2903,Z4023⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z4164,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,(R (R u91 Z1373 91) u123 123),Z2126,Z3319⟩,⟨(R u6 Z635 6),Z1497,Z2336,Z3589⟩,⟨(R u50 Z858 50),Z1624,(R u117 (R u113 Z2745 113) 117),Z3817⟩,⟨(R u7 Z1113 7),(R (R Z1876 u5 5) u53 53),Z3095,Z4046⟩⟩,⟨⟨Z460,(R u91 Z1405 91),Z2170,Z3375⟩,⟨(R u70 Z676 70),Z1520,(R Z2378 u112 112),Z3633⟩,⟨Z952,(R u50 Z1701 50),Z2793,Z3840⟩,⟨(R u71 Z1153 71),(R u70 Z1944 70),Z3158,Z4080⟩⟩,⟨⟨(R u91 (R u73 Z516 73) 91),Z1421,Z2257,Z3437⟩,⟨(R u71 Z714 71),Z1544,Z2424,Z3708⟩,⟨Z1002,(R u51 Z1763 51),(R u117 Z2846 117),Z3877⟩,⟨Z1202,(R u71 Z1991 71),Z3211,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4131,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1295 u58 58),(R (R Z2062 u72 72) u112 112),Z3299⟩,⟨(R (R Z601 u5 5) u9 9),Z1483,Z2304,Z3519⟩,⟨(R (R Z791 u72 72) u112 112),(R u91 Z1579 91),Z2692,Z3775⟩,⟨(R u70 Z1086 70),Z1839,Z2909,Z4030⟩⟩,⟨⟨Z434,Z1387,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨(R u6 Z647 6),Z1505,Z2348,Z3602⟩,⟨Z882,Z1636,(R u50 Z2765 50),Z3823⟩,⟨(R u7 Z1122 7),(R (R Z1900 u69 69) u97 97),(R (R Z3099 u122 122) u123 123),Z4051⟩⟩,⟨⟨Z474,(R u91 Z1409 91),(R (R Z2194 u44 44) u59 59),Z3382⟩,⟨Z686,Z1526,Z2393,Z3645⟩,⟨Z978,(R Z1715 u2 2),(R u51 Z2811 51),Z3859⟩,⟨Z1163,(R u70 Z1951 70),(R (R Z3181 u58 58) u64 64),Z4087⟩⟩,⟨⟨(R Z550 u44 44),Z1450,Z2264,Z3446⟩,⟨(R u71 Z726 71),(R Z1560 u27 27),(R Z2430 u112 112),Z3715⟩,⟨Z1032,(R (R (R Z1796 u67 67) u97 97) u115 115),Z2862,Z3881⟩,⟨(R Z1212 u72 72),(R u71 Z1999 71),(R (R Z3234 u59 59) u64 64),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4114,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u57 Z1234 57),Z2005,Z3247⟩,⟨Z562,Z1456,(R Z2274 u112 112),Z3488⟩,⟨Z735,(R u91 Z1565 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨Z1057,(R (R Z1820 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4139,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2076 57),(R Z3311 u112 112)⟩,⟨Z616,Z1488,(R (R Z2325 u105 105) u125 125),Z3550⟩,⟨(R u1 Z806 1),(R Z1611 u64 64),(R (R Z2697 u114 114) u115 115),Z3784⟩,⟨(R u70 Z1097 70),Z1847,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4036⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z1392,Z2161,Z3337⟩,⟨(R u70 Z661 70),Z1512,Z2362,Z3615⟩,⟨(R u51 Z902 51),(R u1 Z1647 1),(R u50 Z2771 50),Z3828⟩,⟨(R u7 Z1130 7),(R u6 Z1923 6),(R Z3104 u122 122),Z4059⟩⟩,⟨⟨(R u91 (R u73 Z503 73) 91),Z1414,(R (R Z2219 u105 105) u123 123),Z3390⟩,⟨(R u7 Z697 7),Z1532,Z2399,Z3670⟩,⟨Z986,(R (R Z1745 u66 66) u114 114),(R u51 Z2824 51),Z3864⟩,⟨(R Z1186 u8 8),(R u7 Z1968 7),Z3200,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4121,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1275,(R (R Z2035 u8 8) u48 48),(R Z3261 u125 125)⟩,⟨Z577,(R (R Z1476 u89 89) u125 125),Z2283,Z3501⟩,⟨(R (R Z761 u8 8) u48 48),Z1570,(R u51 Z2613 51),Z3739⟩,⟨(R u6 Z1069 6),Z1828,Z2896,Z4019⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4146 u48 48) u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2117,(R Z3316 u112 112)⟩,⟨(R u73 Z625 73),Z1493,Z2329,Z3568⟩,⟨(R u50 Z849 50),Z1617,(R u117 (R u113 Z2738 113) 117),Z3810⟩,⟨(R u70 Z1103 70),Z1851,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨(R u73 Z454 73),(R u91 Z1402 91),(R (R Z2167 u105 105) u122 122),Z3353⟩,⟨(R u70 Z670 70),Z1517,Z2374,Z3627⟩,⟨(R u91 Z929 91),(R Z1661 u49 49),(R u117 Z2783 117),Z3835⟩,⟨(R u71 Z1146 71),(R u70 Z1938 70),(R u57 Z3117 57),Z4077⟩⟩,⟨⟨(R u91 Z510 91),Z1418,Z2251,Z3427⟩,⟨(R u7 Z704 7),Z1537,Z2420,Z3701⟩,⟨Z993,(R u51 Z1752 51),(R u117 Z2836 117),Z3874⟩,⟨Z1196,(R u7 Z1977 7),(R (R Z3207 u122 122) u125 125),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4128,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1292 u58 58),Z2049,Z3294⟩,⟨Z584,(R (R Z1480 u89 89) u125 125),Z2300,Z3510⟩,⟨(R (R Z787 u72 72) u112 112),Z1575,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3756⟩,⟨(R u6 Z1076 6),Z1835,Z2906,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z4165,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2135,Z3320⟩,⟨(R u6 Z638 6),Z1499,Z2337,Z3591⟩,⟨(R u50 Z860 50),Z1627,(R (R u117 Z2750 117) u125 125),Z3818⟩,⟨(R u7 Z1116 7),(R u117 Z1881 117),Z3096,Z4047⟩⟩,⟨⟨Z463,(R u91 Z1406 91),Z2181,Z3376⟩,⟨(R u70 Z677 70),Z1522,(R Z2379 u112 112),Z3635⟩,⟨Z962,(R u50 Z1705 50),Z2794,Z3841⟩,⟨(R u71 Z1155 71),(R u70 Z1946 70),Z3178,Z4081⟩⟩,⟨⟨(R u91 Z519 91),Z1427,Z2258,Z3441⟩,⟨(R u71 Z717 71),Z1549,Z2425,Z3710⟩,⟨Z1003,(R Z1768 u3 3),(R u117 Z2847 117),Z3878⟩,⟨Z1204,(R u71 Z1993 71),Z3231,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4132 u48 48) u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1307,(R (R Z2063 u72 72) u112 112),Z3301⟩,⟨(R (R Z602 u5 5) u9 9),Z1484,Z2306,Z3521⟩,⟨(R u1 Z795 1),Z1584,Z2693,Z3776⟩,⟨(R u70 Z1089 70),Z1840,Z2911,Z4031⟩⟩,⟨⟨Z437,Z1388,(R Z2142 u58 58),Z3328⟩,⟨(R u6 Z648 6),Z1508,(R Z2351 u48 48),Z3610⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1637,(R u50 Z2766 50),Z3824⟩,⟨(R u7 Z1124 7),Z1905,(R (R Z3100 u122 122) u123 123),Z4052⟩⟩,⟨⟨Z481,(R u91 Z1410 91),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨(R u7 Z688 7),Z1528,Z2394,Z3656⟩,⟨Z980,Z1730,(R u51 Z2812 51),Z3860⟩,⟨Z1172,Z1952,(R Z3183 u58 58),Z4088⟩⟩,⟨⟨(R Z551 u44 44),Z1451,Z2265,Z3465⟩,⟨(R u71 Z727 71),(R u91 Z1561 91),(R Z2431 u112 112),Z3716⟩,⟨(R u117 Z1034 117),(R (R (R Z1798 u67 67) u97 97) u115 115),(R (R Z2880 u52 52) u64 64),Z3882⟩,⟨(R Z1213 u72 72),(R u71 Z2000 71),(R (R Z3236 u59 59) u64 64),Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
